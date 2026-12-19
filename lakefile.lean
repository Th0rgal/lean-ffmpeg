import Lake
open Lake DSL
open System (FilePath)

package «lean-ffmpeg» where
  version := v!"0.2.0"

require «lean-sys» from git
  "https://github.com/lfglabs-dev/lean-sys.git" @ "231f074206a781cd7fc08bd6dfcdb9d8626c0ce7"

extern_lib libleanav_dsp pkg := do
  let simdOFile := pkg.buildDir / "c" / "leanav_simd_kernels.o"
  let simdSrcJob ← inputTextFile <| pkg.dir / "c" / "leanav_simd_kernels.c"
  let leanIncludeDir ← getLeanIncludeDir
  let cDir := pkg.dir / "c"
  let incFlags : Array String := #["-I", leanIncludeDir.toString, "-I", cDir.toString]
  let cpuInfo : FilePath := "/proc/cpuinfo"
  let txt ← if ← cpuInfo.pathExists then IO.FS.readFile cpuInfo else pure ""
  let hasFlag (f : String) : Bool := decide ((txt.splitOn f).length > 1)
  let isArm64 := System.Platform.isOSX || System.Platform.target.startsWith "aarch64" || System.Platform.target.startsWith "arm64"
  let baseFlags := #["-O3", "-fPIC"]
  let avx := if hasFlag " avx " then #["-mavx"] else #[]
  let popcnt := if hasFlag "popcnt" then #["-mpopcnt"] else #[]
  let f16c := if hasFlag "f16c" then #["-mf16c"] else #[]
  let fallback := #["-msse4.2"] ++ avx ++ popcnt ++ f16c
  let x86Flags := if hasFlag "avx2" then #["-mavx2", "-mfma", "-mpopcnt", "-mf16c"] else fallback
  let archFlags : Array String := if isArm64 then #[] else x86Flags
  let optFlags := baseFlags ++ #["-Wno-deprecated-declarations"] ++ archFlags
  let simdO ← buildO simdOFile simdSrcJob incFlags optFlags "cc"
  let lnirOFile := pkg.buildDir / "c" / "leanav_lnir_kernels.o"
  let llName := if isArm64 then "leanav_lnir_arm64.ll" else "leanav_lnir_x86_64.ll"
  let lnirSrcJob ← inputTextFile <| pkg.dir / "c" / llName
  let carryless := if isArm64 then #[] else #["-mpclmul"]
  let lnirOptFlags := baseFlags ++ #["-Wno-override-module"] ++ archFlags ++ carryless
  let bundledClang := (← getLeanSysroot) / "bin" / "clang"
  let clangBin ← if ← bundledClang.pathExists then pure bundledClang.toString else pure "clang"
  let lnirO ← buildO lnirOFile lnirSrcJob #[] lnirOptFlags clangBin
  let name := nameToStaticLib "leanav_dsp"
  buildStaticLib (pkg.staticLibDir / name) #[simdO, lnirO]

@[default_target]
lean_lib «LeanAV» where
  roots := #[`LeanAV]
  precompileModules := false

@[default_target]
lean_exe «lffmpeg» where
  root := `LeanAV.Main
  supportInterpreter := false
  moreLinkArgs := if System.Platform.isOSX then #["-Wl,-dead_strip"] else #["-lpthread"]
