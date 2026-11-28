import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice0x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x0 : Span (RootGoal 0) 0 16 :=
  checked (ok:=rootOK 0) (start:=0) rootSound rootSlice0x0Data (by decide +kernel)

private def rootSlice0x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x16 : Span (RootGoal 0) 16 32 :=
  checked (ok:=rootOK 0) (start:=16) rootSound rootSlice0x16Data (by decide +kernel)

private def rootSlice0x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x32 : Span (RootGoal 0) 32 48 :=
  checked (ok:=rootOK 0) (start:=32) rootSound rootSlice0x32Data (by decide +kernel)

private def rootSlice0x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x48 : Span (RootGoal 0) 48 64 :=
  checked (ok:=rootOK 0) (start:=48) rootSound rootSlice0x48Data (by decide +kernel)

private def rootSlice0x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x64 : Span (RootGoal 0) 64 80 :=
  checked (ok:=rootOK 0) (start:=64) rootSound rootSlice0x64Data (by decide +kernel)

private def rootSlice0x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x80 : Span (RootGoal 0) 80 96 :=
  checked (ok:=rootOK 0) (start:=80) rootSound rootSlice0x80Data (by decide +kernel)

private def rootSlice0x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x96 : Span (RootGoal 0) 96 112 :=
  checked (ok:=rootOK 0) (start:=96) rootSound rootSlice0x96Data (by decide +kernel)

private def rootSlice0x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2]
private theorem rootSlice0x112 : Span (RootGoal 0) 112 128 :=
  checked (ok:=rootOK 0) (start:=112) rootSound rootSlice0x112Data (by decide +kernel)

private def rootSlice0x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x128 : Span (RootGoal 0) 128 144 :=
  checked (ok:=rootOK 0) (start:=128) rootSound rootSlice0x128Data (by decide +kernel)

private def rootSlice0x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x144 : Span (RootGoal 0) 144 160 :=
  checked (ok:=rootOK 0) (start:=144) rootSound rootSlice0x144Data (by decide +kernel)

private def rootSlice0x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x160 : Span (RootGoal 0) 160 176 :=
  checked (ok:=rootOK 0) (start:=160) rootSound rootSlice0x160Data (by decide +kernel)

private def rootSlice0x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4]
private theorem rootSlice0x176 : Span (RootGoal 0) 176 192 :=
  checked (ok:=rootOK 0) (start:=176) rootSound rootSlice0x176Data (by decide +kernel)

private def rootSlice0x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x192 : Span (RootGoal 0) 192 208 :=
  checked (ok:=rootOK 0) (start:=192) rootSound rootSlice0x192Data (by decide +kernel)

private def rootSlice0x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice0x208 : Span (RootGoal 0) 208 224 :=
  checked (ok:=rootOK 0) (start:=208) rootSound rootSlice0x208Data (by decide +kernel)

private def rootSlice0x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x224 : Span (RootGoal 0) 224 240 :=
  checked (ok:=rootOK 0) (start:=224) rootSound rootSlice0x224Data (by decide +kernel)

private def rootSlice0x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4]
private theorem rootSlice0x240 : Span (RootGoal 0) 240 256 :=
  checked (ok:=rootOK 0) (start:=240) rootSound rootSlice0x240Data (by decide +kernel)

private def rootSlice0x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x256 : Span (RootGoal 0) 256 272 :=
  checked (ok:=rootOK 0) (start:=256) rootSound rootSlice0x256Data (by decide +kernel)

private def rootSlice0x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x272 : Span (RootGoal 0) 272 288 :=
  checked (ok:=rootOK 0) (start:=272) rootSound rootSlice0x272Data (by decide +kernel)

private def rootSlice0x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x288 : Span (RootGoal 0) 288 304 :=
  checked (ok:=rootOK 0) (start:=288) rootSound rootSlice0x288Data (by decide +kernel)

private def rootSlice0x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice0x304 : Span (RootGoal 0) 304 320 :=
  checked (ok:=rootOK 0) (start:=304) rootSound rootSlice0x304Data (by decide +kernel)

private def rootSlice0x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x320 : Span (RootGoal 0) 320 336 :=
  checked (ok:=rootOK 0) (start:=320) rootSound rootSlice0x320Data (by decide +kernel)

private def rootSlice0x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice0x336 : Span (RootGoal 0) 336 352 :=
  checked (ok:=rootOK 0) (start:=336) rootSound rootSlice0x336Data (by decide +kernel)

private def rootSlice0x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x352 : Span (RootGoal 0) 352 368 :=
  checked (ok:=rootOK 0) (start:=352) rootSound rootSlice0x352Data (by decide +kernel)

private def rootSlice0x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3]
private theorem rootSlice0x368 : Span (RootGoal 0) 368 384 :=
  checked (ok:=rootOK 0) (start:=368) rootSound rootSlice0x368Data (by decide +kernel)

private def rootSlice0x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x384 : Span (RootGoal 0) 384 400 :=
  checked (ok:=rootOK 0) (start:=384) rootSound rootSlice0x384Data (by decide +kernel)

private def rootSlice0x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x400 : Span (RootGoal 0) 400 416 :=
  checked (ok:=rootOK 0) (start:=400) rootSound rootSlice0x400Data (by decide +kernel)

private def rootSlice0x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x416 : Span (RootGoal 0) 416 432 :=
  checked (ok:=rootOK 0) (start:=416) rootSound rootSlice0x416Data (by decide +kernel)

private def rootSlice0x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4]
private theorem rootSlice0x432 : Span (RootGoal 0) 432 448 :=
  checked (ok:=rootOK 0) (start:=432) rootSound rootSlice0x432Data (by decide +kernel)

private def rootSlice0x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x448 : Span (RootGoal 0) 448 464 :=
  checked (ok:=rootOK 0) (start:=448) rootSound rootSlice0x448Data (by decide +kernel)

private def rootSlice0x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3]
private theorem rootSlice0x464 : Span (RootGoal 0) 464 480 :=
  checked (ok:=rootOK 0) (start:=464) rootSound rootSlice0x464Data (by decide +kernel)

private def rootSlice0x480Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice0x480 : Span (RootGoal 0) 480 496 :=
  checked (ok:=rootOK 0) (start:=480) rootSound rootSlice0x480Data (by decide +kernel)

private def rootSlice0x496Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice0x496 : Span (RootGoal 0) 496 512 :=
  checked (ok:=rootOK 0) (start:=496) rootSound rootSlice0x496Data (by decide +kernel)

private def rootSlice0x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x512 : Span (RootGoal 0) 512 528 :=
  checked (ok:=rootOK 0) (start:=512) rootSound rootSlice0x512Data (by decide +kernel)

private def rootSlice0x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x528 : Span (RootGoal 0) 528 544 :=
  checked (ok:=rootOK 0) (start:=528) rootSound rootSlice0x528Data (by decide +kernel)

private def rootSlice0x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x544 : Span (RootGoal 0) 544 560 :=
  checked (ok:=rootOK 0) (start:=544) rootSound rootSlice0x544Data (by decide +kernel)

private def rootSlice0x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x560 : Span (RootGoal 0) 560 576 :=
  checked (ok:=rootOK 0) (start:=560) rootSound rootSlice0x560Data (by decide +kernel)

private def rootSlice0x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x576 : Span (RootGoal 0) 576 592 :=
  checked (ok:=rootOK 0) (start:=576) rootSound rootSlice0x576Data (by decide +kernel)

private def rootSlice0x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x592 : Span (RootGoal 0) 592 608 :=
  checked (ok:=rootOK 0) (start:=592) rootSound rootSlice0x592Data (by decide +kernel)

private def rootSlice0x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x608 : Span (RootGoal 0) 608 624 :=
  checked (ok:=rootOK 0) (start:=608) rootSound rootSlice0x608Data (by decide +kernel)

private def rootSlice0x624Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2]
private theorem rootSlice0x624 : Span (RootGoal 0) 624 640 :=
  checked (ok:=rootOK 0) (start:=624) rootSound rootSlice0x624Data (by decide +kernel)

private def rootSlice0x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x640 : Span (RootGoal 0) 640 656 :=
  checked (ok:=rootOK 0) (start:=640) rootSound rootSlice0x640Data (by decide +kernel)

private def rootSlice0x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x656 : Span (RootGoal 0) 656 672 :=
  checked (ok:=rootOK 0) (start:=656) rootSound rootSlice0x656Data (by decide +kernel)

private def rootSlice0x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x672 : Span (RootGoal 0) 672 688 :=
  checked (ok:=rootOK 0) (start:=672) rootSound rootSlice0x672Data (by decide +kernel)

private def rootSlice0x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4]
private theorem rootSlice0x688 : Span (RootGoal 0) 688 704 :=
  checked (ok:=rootOK 0) (start:=688) rootSound rootSlice0x688Data (by decide +kernel)

private def rootSlice0x704Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x704 : Span (RootGoal 0) 704 720 :=
  checked (ok:=rootOK 0) (start:=704) rootSound rootSlice0x704Data (by decide +kernel)

private def rootSlice0x720Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice0x720 : Span (RootGoal 0) 720 736 :=
  checked (ok:=rootOK 0) (start:=720) rootSound rootSlice0x720Data (by decide +kernel)

private def rootSlice0x736Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x736 : Span (RootGoal 0) 736 752 :=
  checked (ok:=rootOK 0) (start:=736) rootSound rootSlice0x736Data (by decide +kernel)

private def rootSlice0x752Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice0x752 : Span (RootGoal 0) 752 768 :=
  checked (ok:=rootOK 0) (start:=752) rootSound rootSlice0x752Data (by decide +kernel)

private def rootSlice0x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x768 : Span (RootGoal 0) 768 784 :=
  checked (ok:=rootOK 0) (start:=768) rootSound rootSlice0x768Data (by decide +kernel)

private def rootSlice0x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x784 : Span (RootGoal 0) 784 800 :=
  checked (ok:=rootOK 0) (start:=784) rootSound rootSlice0x784Data (by decide +kernel)

private def rootSlice0x800Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x800 : Span (RootGoal 0) 800 816 :=
  checked (ok:=rootOK 0) (start:=800) rootSound rootSlice0x800Data (by decide +kernel)

private def rootSlice0x816Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice0x816 : Span (RootGoal 0) 816 832 :=
  checked (ok:=rootOK 0) (start:=816) rootSound rootSlice0x816Data (by decide +kernel)

private def rootSlice0x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x832 : Span (RootGoal 0) 832 848 :=
  checked (ok:=rootOK 0) (start:=832) rootSound rootSlice0x832Data (by decide +kernel)

private def rootSlice0x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice0x848 : Span (RootGoal 0) 848 864 :=
  checked (ok:=rootOK 0) (start:=848) rootSound rootSlice0x848Data (by decide +kernel)

private def rootSlice0x864Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice0x864 : Span (RootGoal 0) 864 880 :=
  checked (ok:=rootOK 0) (start:=864) rootSound rootSlice0x864Data (by decide +kernel)

private def rootSlice0x880Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice0x880 : Span (RootGoal 0) 880 896 :=
  checked (ok:=rootOK 0) (start:=880) rootSound rootSlice0x880Data (by decide +kernel)

private def rootSlice0x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x896 : Span (RootGoal 0) 896 912 :=
  checked (ok:=rootOK 0) (start:=896) rootSound rootSlice0x896Data (by decide +kernel)

private def rootSlice0x912Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x912 : Span (RootGoal 0) 912 928 :=
  checked (ok:=rootOK 0) (start:=912) rootSound rootSlice0x912Data (by decide +kernel)

private def rootSlice0x928Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x928 : Span (RootGoal 0) 928 944 :=
  checked (ok:=rootOK 0) (start:=928) rootSound rootSlice0x928Data (by decide +kernel)

private def rootSlice0x944Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice0x944 : Span (RootGoal 0) 944 960 :=
  checked (ok:=rootOK 0) (start:=944) rootSound rootSlice0x944Data (by decide +kernel)

private def rootSlice0x960Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice0x960 : Span (RootGoal 0) 960 976 :=
  checked (ok:=rootOK 0) (start:=960) rootSound rootSlice0x960Data (by decide +kernel)

private def rootSlice0x976Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice0x976 : Span (RootGoal 0) 976 992 :=
  checked (ok:=rootOK 0) (start:=976) rootSound rootSlice0x976Data (by decide +kernel)

private def rootSlice0x992Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice0x992 : Span (RootGoal 0) 992 1008 :=
  checked (ok:=rootOK 0) (start:=992) rootSound rootSlice0x992Data (by decide +kernel)

private def rootSlice0x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice0x1008 : Span (RootGoal 0) 1008 1024 :=
  checked (ok:=rootOK 0) (start:=1008) rootSound rootSlice0x1008Data (by decide +kernel)

private theorem rootRow0 : RootRow 0 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice0x0 rootSlice0x16) (splice 48 rootSlice0x32 rootSlice0x48)) (splice 96 (splice 80 rootSlice0x64 rootSlice0x80) (splice 112 rootSlice0x96 rootSlice0x112))) (splice 192 (splice 160 (splice 144 rootSlice0x128 rootSlice0x144) (splice 176 rootSlice0x160 rootSlice0x176)) (splice 224 (splice 208 rootSlice0x192 rootSlice0x208) (splice 240 rootSlice0x224 rootSlice0x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice0x256 rootSlice0x272) (splice 304 rootSlice0x288 rootSlice0x304)) (splice 352 (splice 336 rootSlice0x320 rootSlice0x336) (splice 368 rootSlice0x352 rootSlice0x368))) (splice 448 (splice 416 (splice 400 rootSlice0x384 rootSlice0x400) (splice 432 rootSlice0x416 rootSlice0x432)) (splice 480 (splice 464 rootSlice0x448 rootSlice0x464) (splice 496 rootSlice0x480 rootSlice0x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice0x512 rootSlice0x528) (splice 560 rootSlice0x544 rootSlice0x560)) (splice 608 (splice 592 rootSlice0x576 rootSlice0x592) (splice 624 rootSlice0x608 rootSlice0x624))) (splice 704 (splice 672 (splice 656 rootSlice0x640 rootSlice0x656) (splice 688 rootSlice0x672 rootSlice0x688)) (splice 736 (splice 720 rootSlice0x704 rootSlice0x720) (splice 752 rootSlice0x736 rootSlice0x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice0x768 rootSlice0x784) (splice 816 rootSlice0x800 rootSlice0x816)) (splice 864 (splice 848 rootSlice0x832 rootSlice0x848) (splice 880 rootSlice0x864 rootSlice0x880))) (splice 960 (splice 928 (splice 912 rootSlice0x896 rootSlice0x912) (splice 944 rootSlice0x928 rootSlice0x944)) (splice 992 (splice 976 rootSlice0x960 rootSlice0x976) (splice 1008 rootSlice0x992 rootSlice0x1008))))))

private def rootSlice1x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x0 : Span (RootGoal 1) 0 16 :=
  checked (ok:=rootOK 1) (start:=0) rootSound rootSlice1x0Data (by decide +kernel)

private def rootSlice1x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x16 : Span (RootGoal 1) 16 32 :=
  checked (ok:=rootOK 1) (start:=16) rootSound rootSlice1x16Data (by decide +kernel)

private def rootSlice1x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x32 : Span (RootGoal 1) 32 48 :=
  checked (ok:=rootOK 1) (start:=32) rootSound rootSlice1x32Data (by decide +kernel)

private def rootSlice1x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4]
private theorem rootSlice1x48 : Span (RootGoal 1) 48 64 :=
  checked (ok:=rootOK 1) (start:=48) rootSound rootSlice1x48Data (by decide +kernel)

private def rootSlice1x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x64 : Span (RootGoal 1) 64 80 :=
  checked (ok:=rootOK 1) (start:=64) rootSound rootSlice1x64Data (by decide +kernel)

private def rootSlice1x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice1x80 : Span (RootGoal 1) 80 96 :=
  checked (ok:=rootOK 1) (start:=80) rootSound rootSlice1x80Data (by decide +kernel)

private def rootSlice1x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice1x96 : Span (RootGoal 1) 96 112 :=
  checked (ok:=rootOK 1) (start:=96) rootSound rootSlice1x96Data (by decide +kernel)

private def rootSlice1x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice1x112 : Span (RootGoal 1) 112 128 :=
  checked (ok:=rootOK 1) (start:=112) rootSound rootSlice1x112Data (by decide +kernel)

private def rootSlice1x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x128 : Span (RootGoal 1) 128 144 :=
  checked (ok:=rootOK 1) (start:=128) rootSound rootSlice1x128Data (by decide +kernel)

private def rootSlice1x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x144 : Span (RootGoal 1) 144 160 :=
  checked (ok:=rootOK 1) (start:=144) rootSound rootSlice1x144Data (by decide +kernel)

private def rootSlice1x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x160 : Span (RootGoal 1) 160 176 :=
  checked (ok:=rootOK 1) (start:=160) rootSound rootSlice1x160Data (by decide +kernel)

private def rootSlice1x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4]
private theorem rootSlice1x176 : Span (RootGoal 1) 176 192 :=
  checked (ok:=rootOK 1) (start:=176) rootSound rootSlice1x176Data (by decide +kernel)

private def rootSlice1x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x192 : Span (RootGoal 1) 192 208 :=
  checked (ok:=rootOK 1) (start:=192) rootSound rootSlice1x192Data (by decide +kernel)

private def rootSlice1x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x208 : Span (RootGoal 1) 208 224 :=
  checked (ok:=rootOK 1) (start:=208) rootSound rootSlice1x208Data (by decide +kernel)

private def rootSlice1x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice1x224 : Span (RootGoal 1) 224 240 :=
  checked (ok:=rootOK 1) (start:=224) rootSound rootSlice1x224Data (by decide +kernel)

private def rootSlice1x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice1x240 : Span (RootGoal 1) 240 256 :=
  checked (ok:=rootOK 1) (start:=240) rootSound rootSlice1x240Data (by decide +kernel)

private def rootSlice1x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x256 : Span (RootGoal 1) 256 272 :=
  checked (ok:=rootOK 1) (start:=256) rootSound rootSlice1x256Data (by decide +kernel)

private def rootSlice1x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x272 : Span (RootGoal 1) 272 288 :=
  checked (ok:=rootOK 1) (start:=272) rootSound rootSlice1x272Data (by decide +kernel)

private def rootSlice1x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x288 : Span (RootGoal 1) 288 304 :=
  checked (ok:=rootOK 1) (start:=288) rootSound rootSlice1x288Data (by decide +kernel)

private def rootSlice1x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x304 : Span (RootGoal 1) 304 320 :=
  checked (ok:=rootOK 1) (start:=304) rootSound rootSlice1x304Data (by decide +kernel)

private def rootSlice1x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x320 : Span (RootGoal 1) 320 336 :=
  checked (ok:=rootOK 1) (start:=320) rootSound rootSlice1x320Data (by decide +kernel)

private def rootSlice1x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3]
private theorem rootSlice1x336 : Span (RootGoal 1) 336 352 :=
  checked (ok:=rootOK 1) (start:=336) rootSound rootSlice1x336Data (by decide +kernel)

private def rootSlice1x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice1x352 : Span (RootGoal 1) 352 368 :=
  checked (ok:=rootOK 1) (start:=352) rootSound rootSlice1x352Data (by decide +kernel)

private def rootSlice1x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice1x368 : Span (RootGoal 1) 368 384 :=
  checked (ok:=rootOK 1) (start:=368) rootSound rootSlice1x368Data (by decide +kernel)

private def rootSlice1x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x384 : Span (RootGoal 1) 384 400 :=
  checked (ok:=rootOK 1) (start:=384) rootSound rootSlice1x384Data (by decide +kernel)

private def rootSlice1x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x400 : Span (RootGoal 1) 400 416 :=
  checked (ok:=rootOK 1) (start:=400) rootSound rootSlice1x400Data (by decide +kernel)

private def rootSlice1x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x416 : Span (RootGoal 1) 416 432 :=
  checked (ok:=rootOK 1) (start:=416) rootSound rootSlice1x416Data (by decide +kernel)

private def rootSlice1x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x432 : Span (RootGoal 1) 432 448 :=
  checked (ok:=rootOK 1) (start:=432) rootSound rootSlice1x432Data (by decide +kernel)

private def rootSlice1x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x448 : Span (RootGoal 1) 448 464 :=
  checked (ok:=rootOK 1) (start:=448) rootSound rootSlice1x448Data (by decide +kernel)

private def rootSlice1x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x464 : Span (RootGoal 1) 464 480 :=
  checked (ok:=rootOK 1) (start:=464) rootSound rootSlice1x464Data (by decide +kernel)

private def rootSlice1x480Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice1x480 : Span (RootGoal 1) 480 496 :=
  checked (ok:=rootOK 1) (start:=480) rootSound rootSlice1x480Data (by decide +kernel)

private def rootSlice1x496Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice1x496 : Span (RootGoal 1) 496 512 :=
  checked (ok:=rootOK 1) (start:=496) rootSound rootSlice1x496Data (by decide +kernel)

private def rootSlice1x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x512 : Span (RootGoal 1) 512 528 :=
  checked (ok:=rootOK 1) (start:=512) rootSound rootSlice1x512Data (by decide +kernel)

private def rootSlice1x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x528 : Span (RootGoal 1) 528 544 :=
  checked (ok:=rootOK 1) (start:=528) rootSound rootSlice1x528Data (by decide +kernel)

private def rootSlice1x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x544 : Span (RootGoal 1) 544 560 :=
  checked (ok:=rootOK 1) (start:=544) rootSound rootSlice1x544Data (by decide +kernel)

private def rootSlice1x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice1x560 : Span (RootGoal 1) 560 576 :=
  checked (ok:=rootOK 1) (start:=560) rootSound rootSlice1x560Data (by decide +kernel)

private def rootSlice1x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x576 : Span (RootGoal 1) 576 592 :=
  checked (ok:=rootOK 1) (start:=576) rootSound rootSlice1x576Data (by decide +kernel)

private def rootSlice1x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice1x592 : Span (RootGoal 1) 592 608 :=
  checked (ok:=rootOK 1) (start:=592) rootSound rootSlice1x592Data (by decide +kernel)

private def rootSlice1x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice1x608 : Span (RootGoal 1) 608 624 :=
  checked (ok:=rootOK 1) (start:=608) rootSound rootSlice1x608Data (by decide +kernel)

private def rootSlice1x624Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice1x624 : Span (RootGoal 1) 624 640 :=
  checked (ok:=rootOK 1) (start:=624) rootSound rootSlice1x624Data (by decide +kernel)

private def rootSlice1x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x640 : Span (RootGoal 1) 640 656 :=
  checked (ok:=rootOK 1) (start:=640) rootSound rootSlice1x640Data (by decide +kernel)

private def rootSlice1x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x656 : Span (RootGoal 1) 656 672 :=
  checked (ok:=rootOK 1) (start:=656) rootSound rootSlice1x656Data (by decide +kernel)

private def rootSlice1x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x672 : Span (RootGoal 1) 672 688 :=
  checked (ok:=rootOK 1) (start:=672) rootSound rootSlice1x672Data (by decide +kernel)

private def rootSlice1x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x688 : Span (RootGoal 1) 688 704 :=
  checked (ok:=rootOK 1) (start:=688) rootSound rootSlice1x688Data (by decide +kernel)

private def rootSlice1x704Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x704 : Span (RootGoal 1) 704 720 :=
  checked (ok:=rootOK 1) (start:=704) rootSound rootSlice1x704Data (by decide +kernel)

private def rootSlice1x720Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x720 : Span (RootGoal 1) 720 736 :=
  checked (ok:=rootOK 1) (start:=720) rootSound rootSlice1x720Data (by decide +kernel)

private def rootSlice1x736Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice1x736 : Span (RootGoal 1) 736 752 :=
  checked (ok:=rootOK 1) (start:=736) rootSound rootSlice1x736Data (by decide +kernel)

private def rootSlice1x752Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice1x752 : Span (RootGoal 1) 752 768 :=
  checked (ok:=rootOK 1) (start:=752) rootSound rootSlice1x752Data (by decide +kernel)

private def rootSlice1x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x768 : Span (RootGoal 1) 768 784 :=
  checked (ok:=rootOK 1) (start:=768) rootSound rootSlice1x768Data (by decide +kernel)

private def rootSlice1x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x784 : Span (RootGoal 1) 784 800 :=
  checked (ok:=rootOK 1) (start:=784) rootSound rootSlice1x784Data (by decide +kernel)

private def rootSlice1x800Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x800 : Span (RootGoal 1) 800 816 :=
  checked (ok:=rootOK 1) (start:=800) rootSound rootSlice1x800Data (by decide +kernel)

private def rootSlice1x816Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x816 : Span (RootGoal 1) 816 832 :=
  checked (ok:=rootOK 1) (start:=816) rootSound rootSlice1x816Data (by decide +kernel)

private def rootSlice1x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x832 : Span (RootGoal 1) 832 848 :=
  checked (ok:=rootOK 1) (start:=832) rootSound rootSlice1x832Data (by decide +kernel)

private def rootSlice1x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x848 : Span (RootGoal 1) 848 864 :=
  checked (ok:=rootOK 1) (start:=848) rootSound rootSlice1x848Data (by decide +kernel)

private def rootSlice1x864Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice1x864 : Span (RootGoal 1) 864 880 :=
  checked (ok:=rootOK 1) (start:=864) rootSound rootSlice1x864Data (by decide +kernel)

private def rootSlice1x880Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice1x880 : Span (RootGoal 1) 880 896 :=
  checked (ok:=rootOK 1) (start:=880) rootSound rootSlice1x880Data (by decide +kernel)

private def rootSlice1x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x896 : Span (RootGoal 1) 896 912 :=
  checked (ok:=rootOK 1) (start:=896) rootSound rootSlice1x896Data (by decide +kernel)

private def rootSlice1x912Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x912 : Span (RootGoal 1) 912 928 :=
  checked (ok:=rootOK 1) (start:=912) rootSound rootSlice1x912Data (by decide +kernel)

private def rootSlice1x928Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x928 : Span (RootGoal 1) 928 944 :=
  checked (ok:=rootOK 1) (start:=928) rootSound rootSlice1x928Data (by decide +kernel)

private def rootSlice1x944Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x944 : Span (RootGoal 1) 944 960 :=
  checked (ok:=rootOK 1) (start:=944) rootSound rootSlice1x944Data (by decide +kernel)

private def rootSlice1x960Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice1x960 : Span (RootGoal 1) 960 976 :=
  checked (ok:=rootOK 1) (start:=960) rootSound rootSlice1x960Data (by decide +kernel)

private def rootSlice1x976Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice1x976 : Span (RootGoal 1) 976 992 :=
  checked (ok:=rootOK 1) (start:=976) rootSound rootSlice1x976Data (by decide +kernel)

private def rootSlice1x992Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice1x992 : Span (RootGoal 1) 992 1008 :=
  checked (ok:=rootOK 1) (start:=992) rootSound rootSlice1x992Data (by decide +kernel)

private def rootSlice1x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice1x1008 : Span (RootGoal 1) 1008 1024 :=
  checked (ok:=rootOK 1) (start:=1008) rootSound rootSlice1x1008Data (by decide +kernel)

private theorem rootRow1 : RootRow 1 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice1x0 rootSlice1x16) (splice 48 rootSlice1x32 rootSlice1x48)) (splice 96 (splice 80 rootSlice1x64 rootSlice1x80) (splice 112 rootSlice1x96 rootSlice1x112))) (splice 192 (splice 160 (splice 144 rootSlice1x128 rootSlice1x144) (splice 176 rootSlice1x160 rootSlice1x176)) (splice 224 (splice 208 rootSlice1x192 rootSlice1x208) (splice 240 rootSlice1x224 rootSlice1x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice1x256 rootSlice1x272) (splice 304 rootSlice1x288 rootSlice1x304)) (splice 352 (splice 336 rootSlice1x320 rootSlice1x336) (splice 368 rootSlice1x352 rootSlice1x368))) (splice 448 (splice 416 (splice 400 rootSlice1x384 rootSlice1x400) (splice 432 rootSlice1x416 rootSlice1x432)) (splice 480 (splice 464 rootSlice1x448 rootSlice1x464) (splice 496 rootSlice1x480 rootSlice1x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice1x512 rootSlice1x528) (splice 560 rootSlice1x544 rootSlice1x560)) (splice 608 (splice 592 rootSlice1x576 rootSlice1x592) (splice 624 rootSlice1x608 rootSlice1x624))) (splice 704 (splice 672 (splice 656 rootSlice1x640 rootSlice1x656) (splice 688 rootSlice1x672 rootSlice1x688)) (splice 736 (splice 720 rootSlice1x704 rootSlice1x720) (splice 752 rootSlice1x736 rootSlice1x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice1x768 rootSlice1x784) (splice 816 rootSlice1x800 rootSlice1x816)) (splice 864 (splice 848 rootSlice1x832 rootSlice1x848) (splice 880 rootSlice1x864 rootSlice1x880))) (splice 960 (splice 928 (splice 912 rootSlice1x896 rootSlice1x912) (splice 944 rootSlice1x928 rootSlice1x944)) (splice 992 (splice 976 rootSlice1x960 rootSlice1x976) (splice 1008 rootSlice1x992 rootSlice1x1008))))))

private def rootSlice2x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x0 : Span (RootGoal 2) 0 16 :=
  checked (ok:=rootOK 2) (start:=0) rootSound rootSlice2x0Data (by decide +kernel)

private def rootSlice2x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice2x16 : Span (RootGoal 2) 16 32 :=
  checked (ok:=rootOK 2) (start:=16) rootSound rootSlice2x16Data (by decide +kernel)

private def rootSlice2x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice2x32 : Span (RootGoal 2) 32 48 :=
  checked (ok:=rootOK 2) (start:=32) rootSound rootSlice2x32Data (by decide +kernel)

private def rootSlice2x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4]
private theorem rootSlice2x48 : Span (RootGoal 2) 48 64 :=
  checked (ok:=rootOK 2) (start:=48) rootSound rootSlice2x48Data (by decide +kernel)

private def rootSlice2x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice2x64 : Span (RootGoal 2) 64 80 :=
  checked (ok:=rootOK 2) (start:=64) rootSound rootSlice2x64Data (by decide +kernel)

private def rootSlice2x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3]
private theorem rootSlice2x80 : Span (RootGoal 2) 80 96 :=
  checked (ok:=rootOK 2) (start:=80) rootSound rootSlice2x80Data (by decide +kernel)

private def rootSlice2x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2]
private theorem rootSlice2x96 : Span (RootGoal 2) 96 112 :=
  checked (ok:=rootOK 2) (start:=96) rootSound rootSlice2x96Data (by decide +kernel)

private def rootSlice2x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [1,2,5],.cycle [0,1,2]]
private theorem rootSlice2x112 : Span (RootGoal 2) 112 128 :=
  checked (ok:=rootOK 2) (start:=112) rootSound rootSlice2x112Data (by decide +kernel)

private def rootSlice2x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x128 : Span (RootGoal 2) 128 144 :=
  checked (ok:=rootOK 2) (start:=128) rootSound rootSlice2x128Data (by decide +kernel)

private def rootSlice2x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4]
private theorem rootSlice2x144 : Span (RootGoal 2) 144 160 :=
  checked (ok:=rootOK 2) (start:=144) rootSound rootSlice2x144Data (by decide +kernel)

private def rootSlice2x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4]
private theorem rootSlice2x160 : Span (RootGoal 2) 160 176 :=
  checked (ok:=rootOK 2) (start:=160) rootSound rootSlice2x160Data (by decide +kernel)

private def rootSlice2x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4]
private theorem rootSlice2x176 : Span (RootGoal 2) 176 192 :=
  checked (ok:=rootOK 2) (start:=176) rootSound rootSlice2x176Data (by decide +kernel)

private def rootSlice2x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice2x192 : Span (RootGoal 2) 192 208 :=
  checked (ok:=rootOK 2) (start:=192) rootSound rootSlice2x192Data (by decide +kernel)

private def rootSlice2x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x208 : Span (RootGoal 2) 208 224 :=
  checked (ok:=rootOK 2) (start:=208) rootSound rootSlice2x208Data (by decide +kernel)

private def rootSlice2x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice2x224 : Span (RootGoal 2) 224 240 :=
  checked (ok:=rootOK 2) (start:=224) rootSound rootSlice2x224Data (by decide +kernel)

private def rootSlice2x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x240 : Span (RootGoal 2) 240 256 :=
  checked (ok:=rootOK 2) (start:=240) rootSound rootSlice2x240Data (by decide +kernel)

private def rootSlice2x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x256 : Span (RootGoal 2) 256 272 :=
  checked (ok:=rootOK 2) (start:=256) rootSound rootSlice2x256Data (by decide +kernel)

private def rootSlice2x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3]
private theorem rootSlice2x272 : Span (RootGoal 2) 272 288 :=
  checked (ok:=rootOK 2) (start:=272) rootSound rootSlice2x272Data (by decide +kernel)

private def rootSlice2x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice2x288 : Span (RootGoal 2) 288 304 :=
  checked (ok:=rootOK 2) (start:=288) rootSound rootSlice2x288Data (by decide +kernel)

private def rootSlice2x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice2x304 : Span (RootGoal 2) 304 320 :=
  checked (ok:=rootOK 2) (start:=304) rootSound rootSlice2x304Data (by decide +kernel)

private def rootSlice2x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice2x320 : Span (RootGoal 2) 320 336 :=
  checked (ok:=rootOK 2) (start:=320) rootSound rootSlice2x320Data (by decide +kernel)

private def rootSlice2x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3]
private theorem rootSlice2x336 : Span (RootGoal 2) 336 352 :=
  checked (ok:=rootOK 2) (start:=336) rootSound rootSlice2x336Data (by decide +kernel)

private def rootSlice2x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice2x352 : Span (RootGoal 2) 352 368 :=
  checked (ok:=rootOK 2) (start:=352) rootSound rootSlice2x352Data (by decide +kernel)

private def rootSlice2x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice2x368 : Span (RootGoal 2) 368 384 :=
  checked (ok:=rootOK 2) (start:=368) rootSound rootSlice2x368Data (by decide +kernel)

private def rootSlice2x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x384 : Span (RootGoal 2) 384 400 :=
  checked (ok:=rootOK 2) (start:=384) rootSound rootSlice2x384Data (by decide +kernel)

private def rootSlice2x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice2x400 : Span (RootGoal 2) 400 416 :=
  checked (ok:=rootOK 2) (start:=400) rootSound rootSlice2x400Data (by decide +kernel)

private def rootSlice2x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,2,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice2x416 : Span (RootGoal 2) 416 432 :=
  checked (ok:=rootOK 2) (start:=416) rootSound rootSlice2x416Data (by decide +kernel)

private def rootSlice2x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x432 : Span (RootGoal 2) 432 448 :=
  checked (ok:=rootOK 2) (start:=432) rootSound rootSlice2x432Data (by decide +kernel)

private def rootSlice2x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,2,3],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice2x448 : Span (RootGoal 2) 448 464 :=
  checked (ok:=rootOK 2) (start:=448) rootSound rootSlice2x448Data (by decide +kernel)

private def rootSlice2x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x464 : Span (RootGoal 2) 464 480 :=
  checked (ok:=rootOK 2) (start:=464) rootSound rootSlice2x464Data (by decide +kernel)

private def rootSlice2x480Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice2x480 : Span (RootGoal 2) 480 496 :=
  checked (ok:=rootOK 2) (start:=480) rootSound rootSlice2x480Data (by decide +kernel)

private def rootSlice2x496Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x496 : Span (RootGoal 2) 496 512 :=
  checked (ok:=rootOK 2) (start:=496) rootSound rootSlice2x496Data (by decide +kernel)

private def rootSlice2x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x512 : Span (RootGoal 2) 512 528 :=
  checked (ok:=rootOK 2) (start:=512) rootSound rootSlice2x512Data (by decide +kernel)

private def rootSlice2x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice2x528 : Span (RootGoal 2) 528 544 :=
  checked (ok:=rootOK 2) (start:=528) rootSound rootSlice2x528Data (by decide +kernel)

private def rootSlice2x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice2x544 : Span (RootGoal 2) 544 560 :=
  checked (ok:=rootOK 2) (start:=544) rootSound rootSlice2x544Data (by decide +kernel)

private def rootSlice2x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice2x560 : Span (RootGoal 2) 560 576 :=
  checked (ok:=rootOK 2) (start:=560) rootSound rootSlice2x560Data (by decide +kernel)

private def rootSlice2x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice2x576 : Span (RootGoal 2) 576 592 :=
  checked (ok:=rootOK 2) (start:=576) rootSound rootSlice2x576Data (by decide +kernel)

private def rootSlice2x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice2x592 : Span (RootGoal 2) 592 608 :=
  checked (ok:=rootOK 2) (start:=592) rootSound rootSlice2x592Data (by decide +kernel)

private def rootSlice2x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2]
private theorem rootSlice2x608 : Span (RootGoal 2) 608 624 :=
  checked (ok:=rootOK 2) (start:=608) rootSound rootSlice2x608Data (by decide +kernel)

private def rootSlice2x624Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice2x624 : Span (RootGoal 2) 624 640 :=
  checked (ok:=rootOK 2) (start:=624) rootSound rootSlice2x624Data (by decide +kernel)

private def rootSlice2x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x640 : Span (RootGoal 2) 640 656 :=
  checked (ok:=rootOK 2) (start:=640) rootSound rootSlice2x640Data (by decide +kernel)

private def rootSlice2x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice2x656 : Span (RootGoal 2) 656 672 :=
  checked (ok:=rootOK 2) (start:=656) rootSound rootSlice2x656Data (by decide +kernel)

private def rootSlice2x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [1,3,5],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice2x672 : Span (RootGoal 2) 672 688 :=
  checked (ok:=rootOK 2) (start:=672) rootSound rootSlice2x672Data (by decide +kernel)

private def rootSlice2x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x688 : Span (RootGoal 2) 688 704 :=
  checked (ok:=rootOK 2) (start:=688) rootSound rootSlice2x688Data (by decide +kernel)

private def rootSlice2x704Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,2,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice2x704 : Span (RootGoal 2) 704 720 :=
  checked (ok:=rootOK 2) (start:=704) rootSound rootSlice2x704Data (by decide +kernel)

private def rootSlice2x720Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x720 : Span (RootGoal 2) 720 736 :=
  checked (ok:=rootOK 2) (start:=720) rootSound rootSlice2x720Data (by decide +kernel)

private def rootSlice2x736Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice2x736 : Span (RootGoal 2) 736 752 :=
  checked (ok:=rootOK 2) (start:=736) rootSound rootSlice2x736Data (by decide +kernel)

private def rootSlice2x752Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x752 : Span (RootGoal 2) 752 768 :=
  checked (ok:=rootOK 2) (start:=752) rootSound rootSlice2x752Data (by decide +kernel)

private def rootSlice2x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x768 : Span (RootGoal 2) 768 784 :=
  checked (ok:=rootOK 2) (start:=768) rootSound rootSlice2x768Data (by decide +kernel)

private def rootSlice2x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice2x784 : Span (RootGoal 2) 784 800 :=
  checked (ok:=rootOK 2) (start:=784) rootSound rootSlice2x784Data (by decide +kernel)

private def rootSlice2x800Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,2,4],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice2x800 : Span (RootGoal 2) 800 816 :=
  checked (ok:=rootOK 2) (start:=800) rootSound rootSlice2x800Data (by decide +kernel)

private def rootSlice2x816Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice2x816 : Span (RootGoal 2) 816 832 :=
  checked (ok:=rootOK 2) (start:=816) rootSound rootSlice2x816Data (by decide +kernel)

private def rootSlice2x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [1,4,5],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice2x832 : Span (RootGoal 2) 832 848 :=
  checked (ok:=rootOK 2) (start:=832) rootSound rootSlice2x832Data (by decide +kernel)

private def rootSlice2x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice2x848 : Span (RootGoal 2) 848 864 :=
  checked (ok:=rootOK 2) (start:=848) rootSound rootSlice2x848Data (by decide +kernel)

private def rootSlice2x864Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice2x864 : Span (RootGoal 2) 864 880 :=
  checked (ok:=rootOK 2) (start:=864) rootSound rootSlice2x864Data (by decide +kernel)

private def rootSlice2x880Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice2x880 : Span (RootGoal 2) 880 896 :=
  checked (ok:=rootOK 2) (start:=880) rootSound rootSlice2x880Data (by decide +kernel)

private def rootSlice2x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice2x896 : Span (RootGoal 2) 896 912 :=
  checked (ok:=rootOK 2) (start:=896) rootSound rootSlice2x896Data (by decide +kernel)

private def rootSlice2x912Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice2x912 : Span (RootGoal 2) 912 928 :=
  checked (ok:=rootOK 2) (start:=912) rootSound rootSlice2x912Data (by decide +kernel)

private def rootSlice2x928Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,2,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice2x928 : Span (RootGoal 2) 928 944 :=
  checked (ok:=rootOK 2) (start:=928) rootSound rootSlice2x928Data (by decide +kernel)

private def rootSlice2x944Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x944 : Span (RootGoal 2) 944 960 :=
  checked (ok:=rootOK 2) (start:=944) rootSound rootSlice2x944Data (by decide +kernel)

private def rootSlice2x960Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,2,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice2x960 : Span (RootGoal 2) 960 976 :=
  checked (ok:=rootOK 2) (start:=960) rootSound rootSlice2x960Data (by decide +kernel)

private def rootSlice2x976Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x976 : Span (RootGoal 2) 976 992 :=
  checked (ok:=rootOK 2) (start:=976) rootSound rootSlice2x976Data (by decide +kernel)

private def rootSlice2x992Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice2x992 : Span (RootGoal 2) 992 1008 :=
  checked (ok:=rootOK 2) (start:=992) rootSound rootSlice2x992Data (by decide +kernel)

private def rootSlice2x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice2x1008 : Span (RootGoal 2) 1008 1024 :=
  checked (ok:=rootOK 2) (start:=1008) rootSound rootSlice2x1008Data (by decide +kernel)

private theorem rootRow2 : RootRow 2 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice2x0 rootSlice2x16) (splice 48 rootSlice2x32 rootSlice2x48)) (splice 96 (splice 80 rootSlice2x64 rootSlice2x80) (splice 112 rootSlice2x96 rootSlice2x112))) (splice 192 (splice 160 (splice 144 rootSlice2x128 rootSlice2x144) (splice 176 rootSlice2x160 rootSlice2x176)) (splice 224 (splice 208 rootSlice2x192 rootSlice2x208) (splice 240 rootSlice2x224 rootSlice2x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice2x256 rootSlice2x272) (splice 304 rootSlice2x288 rootSlice2x304)) (splice 352 (splice 336 rootSlice2x320 rootSlice2x336) (splice 368 rootSlice2x352 rootSlice2x368))) (splice 448 (splice 416 (splice 400 rootSlice2x384 rootSlice2x400) (splice 432 rootSlice2x416 rootSlice2x432)) (splice 480 (splice 464 rootSlice2x448 rootSlice2x464) (splice 496 rootSlice2x480 rootSlice2x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice2x512 rootSlice2x528) (splice 560 rootSlice2x544 rootSlice2x560)) (splice 608 (splice 592 rootSlice2x576 rootSlice2x592) (splice 624 rootSlice2x608 rootSlice2x624))) (splice 704 (splice 672 (splice 656 rootSlice2x640 rootSlice2x656) (splice 688 rootSlice2x672 rootSlice2x688)) (splice 736 (splice 720 rootSlice2x704 rootSlice2x720) (splice 752 rootSlice2x736 rootSlice2x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice2x768 rootSlice2x784) (splice 816 rootSlice2x800 rootSlice2x816)) (splice 864 (splice 848 rootSlice2x832 rootSlice2x848) (splice 880 rootSlice2x864 rootSlice2x880))) (splice 960 (splice 928 (splice 912 rootSlice2x896 rootSlice2x912) (splice 944 rootSlice2x928 rootSlice2x944)) (splice 992 (splice 976 rootSlice2x960 rootSlice2x976) (splice 1008 rootSlice2x992 rootSlice2x1008))))))

theorem rootGroup0 : Span RootRow 0 3 :=
  (splice 1 (rowUnit 0 rootRow0) (splice 2 (rowUnit 1 rootRow1) (rowUnit 2 rootRow2)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
