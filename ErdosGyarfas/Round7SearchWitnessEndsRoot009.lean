import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice9x0Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x0 : Span (RootGoal 9) 0 16 :=
  checked (ok:=rootOK 9) (start:=0) rootSound rootSlice9x0Data (by decide +kernel)

private def rootSlice9x16Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice9x16 : Span (RootGoal 9) 16 32 :=
  checked (ok:=rootOK 9) (start:=16) rootSound rootSlice9x16Data (by decide +kernel)

private def rootSlice9x32Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice9x32 : Span (RootGoal 9) 32 48 :=
  checked (ok:=rootOK 9) (start:=32) rootSound rootSlice9x32Data (by decide +kernel)

private def rootSlice9x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice9x48 : Span (RootGoal 9) 48 64 :=
  checked (ok:=rootOK 9) (start:=48) rootSound rootSlice9x48Data (by decide +kernel)

private def rootSlice9x64Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice9x64 : Span (RootGoal 9) 64 80 :=
  checked (ok:=rootOK 9) (start:=64) rootSound rootSlice9x64Data (by decide +kernel)

private def rootSlice9x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice9x80 : Span (RootGoal 9) 80 96 :=
  checked (ok:=rootOK 9) (start:=80) rootSound rootSlice9x80Data (by decide +kernel)

private def rootSlice9x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice9x96 : Span (RootGoal 9) 96 112 :=
  checked (ok:=rootOK 9) (start:=96) rootSound rootSlice9x96Data (by decide +kernel)

private def rootSlice9x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice9x112 : Span (RootGoal 9) 112 128 :=
  checked (ok:=rootOK 9) (start:=112) rootSound rootSlice9x112Data (by decide +kernel)

private def rootSlice9x128Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x128 : Span (RootGoal 9) 128 144 :=
  checked (ok:=rootOK 9) (start:=128) rootSound rootSlice9x128Data (by decide +kernel)

private def rootSlice9x144Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice9x144 : Span (RootGoal 9) 144 160 :=
  checked (ok:=rootOK 9) (start:=144) rootSound rootSlice9x144Data (by decide +kernel)

private def rootSlice9x160Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice9x160 : Span (RootGoal 9) 160 176 :=
  checked (ok:=rootOK 9) (start:=160) rootSound rootSlice9x160Data (by decide +kernel)

private def rootSlice9x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice9x176 : Span (RootGoal 9) 176 192 :=
  checked (ok:=rootOK 9) (start:=176) rootSound rootSlice9x176Data (by decide +kernel)

private def rootSlice9x192Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice9x192 : Span (RootGoal 9) 192 208 :=
  checked (ok:=rootOK 9) (start:=192) rootSound rootSlice9x192Data (by decide +kernel)

private def rootSlice9x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x208 : Span (RootGoal 9) 208 224 :=
  checked (ok:=rootOK 9) (start:=208) rootSound rootSlice9x208Data (by decide +kernel)

private def rootSlice9x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice9x224 : Span (RootGoal 9) 224 240 :=
  checked (ok:=rootOK 9) (start:=224) rootSound rootSlice9x224Data (by decide +kernel)

private def rootSlice9x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x240 : Span (RootGoal 9) 240 256 :=
  checked (ok:=rootOK 9) (start:=240) rootSound rootSlice9x240Data (by decide +kernel)

private def rootSlice9x256Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x256 : Span (RootGoal 9) 256 272 :=
  checked (ok:=rootOK 9) (start:=256) rootSound rootSlice9x256Data (by decide +kernel)

private def rootSlice9x272Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice9x272 : Span (RootGoal 9) 272 288 :=
  checked (ok:=rootOK 9) (start:=272) rootSound rootSlice9x272Data (by decide +kernel)

private def rootSlice9x288Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice9x288 : Span (RootGoal 9) 288 304 :=
  checked (ok:=rootOK 9) (start:=288) rootSound rootSlice9x288Data (by decide +kernel)

private def rootSlice9x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,7],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice9x304 : Span (RootGoal 9) 304 320 :=
  checked (ok:=rootOK 9) (start:=304) rootSound rootSlice9x304Data (by decide +kernel)

private def rootSlice9x320Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice9x320 : Span (RootGoal 9) 320 336 :=
  checked (ok:=rootOK 9) (start:=320) rootSound rootSlice9x320Data (by decide +kernel)

private def rootSlice9x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice9x336 : Span (RootGoal 9) 336 352 :=
  checked (ok:=rootOK 9) (start:=336) rootSound rootSlice9x336Data (by decide +kernel)

private def rootSlice9x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice9x352 : Span (RootGoal 9) 352 368 :=
  checked (ok:=rootOK 9) (start:=352) rootSound rootSlice9x352Data (by decide +kernel)

private def rootSlice9x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice9x368 : Span (RootGoal 9) 368 384 :=
  checked (ok:=rootOK 9) (start:=368) rootSound rootSlice9x368Data (by decide +kernel)

private def rootSlice9x384Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x384 : Span (RootGoal 9) 384 400 :=
  checked (ok:=rootOK 9) (start:=384) rootSound rootSlice9x384Data (by decide +kernel)

private def rootSlice9x400Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2]]
private theorem rootSlice9x400 : Span (RootGoal 9) 400 416 :=
  checked (ok:=rootOK 9) (start:=400) rootSound rootSlice9x400Data (by decide +kernel)

private def rootSlice9x416Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice9x416 : Span (RootGoal 9) 416 432 :=
  checked (ok:=rootOK 9) (start:=416) rootSound rootSlice9x416Data (by decide +kernel)

private def rootSlice9x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x432 : Span (RootGoal 9) 432 448 :=
  checked (ok:=rootOK 9) (start:=432) rootSound rootSlice9x432Data (by decide +kernel)

private def rootSlice9x448Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice9x448 : Span (RootGoal 9) 448 464 :=
  checked (ok:=rootOK 9) (start:=448) rootSound rootSlice9x448Data (by decide +kernel)

private def rootSlice9x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x464 : Span (RootGoal 9) 464 480 :=
  checked (ok:=rootOK 9) (start:=464) rootSound rootSlice9x464Data (by decide +kernel)

private def rootSlice9x480Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [0,3,1,7],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,7],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice9x480 : Span (RootGoal 9) 480 496 :=
  checked (ok:=rootOK 9) (start:=480) rootSound rootSlice9x480Data (by decide +kernel)

private def rootSlice9x496Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x496 : Span (RootGoal 9) 496 512 :=
  checked (ok:=rootOK 9) (start:=496) rootSound rootSlice9x496Data (by decide +kernel)

private def rootSlice9x512Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x512 : Span (RootGoal 9) 512 528 :=
  checked (ok:=rootOK 9) (start:=512) rootSound rootSlice9x512Data (by decide +kernel)

private def rootSlice9x528Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice9x528 : Span (RootGoal 9) 528 544 :=
  checked (ok:=rootOK 9) (start:=528) rootSound rootSlice9x528Data (by decide +kernel)

private def rootSlice9x544Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice9x544 : Span (RootGoal 9) 544 560 :=
  checked (ok:=rootOK 9) (start:=544) rootSound rootSlice9x544Data (by decide +kernel)

private def rootSlice9x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice9x560 : Span (RootGoal 9) 560 576 :=
  checked (ok:=rootOK 9) (start:=560) rootSound rootSlice9x560Data (by decide +kernel)

private def rootSlice9x576Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice9x576 : Span (RootGoal 9) 576 592 :=
  checked (ok:=rootOK 9) (start:=576) rootSound rootSlice9x576Data (by decide +kernel)

private def rootSlice9x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice9x592 : Span (RootGoal 9) 592 608 :=
  checked (ok:=rootOK 9) (start:=592) rootSound rootSlice9x592Data (by decide +kernel)

private def rootSlice9x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice9x608 : Span (RootGoal 9) 608 624 :=
  checked (ok:=rootOK 9) (start:=608) rootSound rootSlice9x608Data (by decide +kernel)

private def rootSlice9x624Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice9x624 : Span (RootGoal 9) 624 640 :=
  checked (ok:=rootOK 9) (start:=624) rootSound rootSlice9x624Data (by decide +kernel)

private def rootSlice9x640Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x640 : Span (RootGoal 9) 640 656 :=
  checked (ok:=rootOK 9) (start:=640) rootSound rootSlice9x640Data (by decide +kernel)

private def rootSlice9x656Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2]]
private theorem rootSlice9x656 : Span (RootGoal 9) 656 672 :=
  checked (ok:=rootOK 9) (start:=656) rootSound rootSlice9x656Data (by decide +kernel)

private def rootSlice9x672Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice9x672 : Span (RootGoal 9) 672 688 :=
  checked (ok:=rootOK 9) (start:=672) rootSound rootSlice9x672Data (by decide +kernel)

private def rootSlice9x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x688 : Span (RootGoal 9) 688 704 :=
  checked (ok:=rootOK 9) (start:=688) rootSound rootSlice9x688Data (by decide +kernel)

private def rootSlice9x704Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice9x704 : Span (RootGoal 9) 704 720 :=
  checked (ok:=rootOK 9) (start:=704) rootSound rootSlice9x704Data (by decide +kernel)

private def rootSlice9x720Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,2,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,7],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x720 : Span (RootGoal 9) 720 736 :=
  checked (ok:=rootOK 9) (start:=720) rootSound rootSlice9x720Data (by decide +kernel)

private def rootSlice9x736Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice9x736 : Span (RootGoal 9) 736 752 :=
  checked (ok:=rootOK 9) (start:=736) rootSound rootSlice9x736Data (by decide +kernel)

private def rootSlice9x752Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x752 : Span (RootGoal 9) 752 768 :=
  checked (ok:=rootOK 9) (start:=752) rootSound rootSlice9x752Data (by decide +kernel)

private def rootSlice9x768Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x768 : Span (RootGoal 9) 768 784 :=
  checked (ok:=rootOK 9) (start:=768) rootSound rootSlice9x768Data (by decide +kernel)

private def rootSlice9x784Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2]]
private theorem rootSlice9x784 : Span (RootGoal 9) 784 800 :=
  checked (ok:=rootOK 9) (start:=784) rootSound rootSlice9x784Data (by decide +kernel)

private def rootSlice9x800Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.cycle [0,1,3],.low 1,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice9x800 : Span (RootGoal 9) 800 816 :=
  checked (ok:=rootOK 9) (start:=800) rootSound rootSlice9x800Data (by decide +kernel)

private def rootSlice9x816Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,1,7],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,4,2,8],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice9x816 : Span (RootGoal 9) 816 832 :=
  checked (ok:=rootOK 9) (start:=816) rootSound rootSlice9x816Data (by decide +kernel)

private def rootSlice9x832Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice9x832 : Span (RootGoal 9) 832 848 :=
  checked (ok:=rootOK 9) (start:=832) rootSound rootSlice9x832Data (by decide +kernel)

private def rootSlice9x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice9x848 : Span (RootGoal 9) 848 864 :=
  checked (ok:=rootOK 9) (start:=848) rootSound rootSlice9x848Data (by decide +kernel)

private def rootSlice9x864Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice9x864 : Span (RootGoal 9) 864 880 :=
  checked (ok:=rootOK 9) (start:=864) rootSound rootSlice9x864Data (by decide +kernel)

private def rootSlice9x880Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice9x880 : Span (RootGoal 9) 880 896 :=
  checked (ok:=rootOK 9) (start:=880) rootSound rootSlice9x880Data (by decide +kernel)

private def rootSlice9x896Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice9x896 : Span (RootGoal 9) 896 912 :=
  checked (ok:=rootOK 9) (start:=896) rootSound rootSlice9x896Data (by decide +kernel)

private def rootSlice9x912Data : List RootWitness := [.low 0,.cycle [0,1,7],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,2]]
private theorem rootSlice9x912 : Span (RootGoal 9) 912 928 :=
  checked (ok:=rootOK 9) (start:=912) rootSound rootSlice9x912Data (by decide +kernel)

private def rootSlice9x928Data : List RootWitness := [.low 0,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice9x928 : Span (RootGoal 9) 928 944 :=
  checked (ok:=rootOK 9) (start:=928) rootSound rootSlice9x928Data (by decide +kernel)

private def rootSlice9x944Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x944 : Span (RootGoal 9) 944 960 :=
  checked (ok:=rootOK 9) (start:=944) rootSound rootSlice9x944Data (by decide +kernel)

private def rootSlice9x960Data : List RootWitness := [.low 0,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice9x960 : Span (RootGoal 9) 960 976 :=
  checked (ok:=rootOK 9) (start:=960) rootSound rootSlice9x960Data (by decide +kernel)

private def rootSlice9x976Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x976 : Span (RootGoal 9) 976 992 :=
  checked (ok:=rootOK 9) (start:=976) rootSound rootSlice9x976Data (by decide +kernel)

private def rootSlice9x992Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice9x992 : Span (RootGoal 9) 992 1008 :=
  checked (ok:=rootOK 9) (start:=992) rootSound rootSlice9x992Data (by decide +kernel)

private def rootSlice9x1008Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice9x1008 : Span (RootGoal 9) 1008 1024 :=
  checked (ok:=rootOK 9) (start:=1008) rootSound rootSlice9x1008Data (by decide +kernel)

private theorem rootRow9 : RootRow 9 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice9x0 rootSlice9x16) (splice 48 rootSlice9x32 rootSlice9x48)) (splice 96 (splice 80 rootSlice9x64 rootSlice9x80) (splice 112 rootSlice9x96 rootSlice9x112))) (splice 192 (splice 160 (splice 144 rootSlice9x128 rootSlice9x144) (splice 176 rootSlice9x160 rootSlice9x176)) (splice 224 (splice 208 rootSlice9x192 rootSlice9x208) (splice 240 rootSlice9x224 rootSlice9x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice9x256 rootSlice9x272) (splice 304 rootSlice9x288 rootSlice9x304)) (splice 352 (splice 336 rootSlice9x320 rootSlice9x336) (splice 368 rootSlice9x352 rootSlice9x368))) (splice 448 (splice 416 (splice 400 rootSlice9x384 rootSlice9x400) (splice 432 rootSlice9x416 rootSlice9x432)) (splice 480 (splice 464 rootSlice9x448 rootSlice9x464) (splice 496 rootSlice9x480 rootSlice9x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice9x512 rootSlice9x528) (splice 560 rootSlice9x544 rootSlice9x560)) (splice 608 (splice 592 rootSlice9x576 rootSlice9x592) (splice 624 rootSlice9x608 rootSlice9x624))) (splice 704 (splice 672 (splice 656 rootSlice9x640 rootSlice9x656) (splice 688 rootSlice9x672 rootSlice9x688)) (splice 736 (splice 720 rootSlice9x704 rootSlice9x720) (splice 752 rootSlice9x736 rootSlice9x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice9x768 rootSlice9x784) (splice 816 rootSlice9x800 rootSlice9x816)) (splice 864 (splice 848 rootSlice9x832 rootSlice9x848) (splice 880 rootSlice9x864 rootSlice9x880))) (splice 960 (splice 928 (splice 912 rootSlice9x896 rootSlice9x912) (splice 944 rootSlice9x928 rootSlice9x944)) (splice 992 (splice 976 rootSlice9x960 rootSlice9x976) (splice 1008 rootSlice9x992 rootSlice9x1008))))))

private def rootSlice10x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice10x0 : Span (RootGoal 10) 0 16 :=
  checked (ok:=rootOK 10) (start:=0) rootSound rootSlice10x0Data (by decide +kernel)

private def rootSlice10x16Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice10x16 : Span (RootGoal 10) 16 32 :=
  checked (ok:=rootOK 10) (start:=16) rootSound rootSlice10x16Data (by decide +kernel)

private def rootSlice10x32Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice10x32 : Span (RootGoal 10) 32 48 :=
  checked (ok:=rootOK 10) (start:=32) rootSound rootSlice10x32Data (by decide +kernel)

private def rootSlice10x48Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice10x48 : Span (RootGoal 10) 48 64 :=
  checked (ok:=rootOK 10) (start:=48) rootSound rootSlice10x48Data (by decide +kernel)

private def rootSlice10x64Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice10x64 : Span (RootGoal 10) 64 80 :=
  checked (ok:=rootOK 10) (start:=64) rootSound rootSlice10x64Data (by decide +kernel)

private def rootSlice10x80Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice10x80 : Span (RootGoal 10) 80 96 :=
  checked (ok:=rootOK 10) (start:=80) rootSound rootSlice10x80Data (by decide +kernel)

private def rootSlice10x96Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3]]
private theorem rootSlice10x96 : Span (RootGoal 10) 96 112 :=
  checked (ok:=rootOK 10) (start:=96) rootSound rootSlice10x96Data (by decide +kernel)

private def rootSlice10x112Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,8],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice10x112 : Span (RootGoal 10) 112 128 :=
  checked (ok:=rootOK 10) (start:=112) rootSound rootSlice10x112Data (by decide +kernel)

private def rootSlice10x128Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice10x128 : Span (RootGoal 10) 128 144 :=
  checked (ok:=rootOK 10) (start:=128) rootSound rootSlice10x128Data (by decide +kernel)

private def rootSlice10x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice10x144 : Span (RootGoal 10) 144 160 :=
  checked (ok:=rootOK 10) (start:=144) rootSound rootSlice10x144Data (by decide +kernel)

private def rootSlice10x160Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice10x160 : Span (RootGoal 10) 160 176 :=
  checked (ok:=rootOK 10) (start:=160) rootSound rootSlice10x160Data (by decide +kernel)

private def rootSlice10x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice10x176 : Span (RootGoal 10) 176 192 :=
  checked (ok:=rootOK 10) (start:=176) rootSound rootSlice10x176Data (by decide +kernel)

private def rootSlice10x192Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice10x192 : Span (RootGoal 10) 192 208 :=
  checked (ok:=rootOK 10) (start:=192) rootSound rootSlice10x192Data (by decide +kernel)

private def rootSlice10x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x208 : Span (RootGoal 10) 208 224 :=
  checked (ok:=rootOK 10) (start:=208) rootSound rootSlice10x208Data (by decide +kernel)

private def rootSlice10x224Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,6],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,4],.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice10x224 : Span (RootGoal 10) 224 240 :=
  checked (ok:=rootOK 10) (start:=224) rootSound rootSlice10x224Data (by decide +kernel)

private def rootSlice10x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x240 : Span (RootGoal 10) 240 256 :=
  checked (ok:=rootOK 10) (start:=240) rootSound rootSlice10x240Data (by decide +kernel)

private def rootSlice10x256Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice10x256 : Span (RootGoal 10) 256 272 :=
  checked (ok:=rootOK 10) (start:=256) rootSound rootSlice10x256Data (by decide +kernel)

private def rootSlice10x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice10x272 : Span (RootGoal 10) 272 288 :=
  checked (ok:=rootOK 10) (start:=272) rootSound rootSlice10x272Data (by decide +kernel)

private def rootSlice10x288Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice10x288 : Span (RootGoal 10) 288 304 :=
  checked (ok:=rootOK 10) (start:=288) rootSound rootSlice10x288Data (by decide +kernel)

private def rootSlice10x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice10x304 : Span (RootGoal 10) 304 320 :=
  checked (ok:=rootOK 10) (start:=304) rootSound rootSlice10x304Data (by decide +kernel)

private def rootSlice10x320Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice10x320 : Span (RootGoal 10) 320 336 :=
  checked (ok:=rootOK 10) (start:=320) rootSound rootSlice10x320Data (by decide +kernel)

private def rootSlice10x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice10x336 : Span (RootGoal 10) 336 352 :=
  checked (ok:=rootOK 10) (start:=336) rootSound rootSlice10x336Data (by decide +kernel)

private def rootSlice10x352Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,3],.low 3,.low 3,.low 3,.low 3,.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice10x352 : Span (RootGoal 10) 352 368 :=
  checked (ok:=rootOK 10) (start:=352) rootSound rootSlice10x352Data (by decide +kernel)

private def rootSlice10x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice10x368 : Span (RootGoal 10) 368 384 :=
  checked (ok:=rootOK 10) (start:=368) rootSound rootSlice10x368Data (by decide +kernel)

private def rootSlice10x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice10x384 : Span (RootGoal 10) 384 400 :=
  checked (ok:=rootOK 10) (start:=384) rootSound rootSlice10x384Data (by decide +kernel)

private def rootSlice10x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x400 : Span (RootGoal 10) 400 416 :=
  checked (ok:=rootOK 10) (start:=400) rootSound rootSlice10x400Data (by decide +kernel)

private def rootSlice10x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,6],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice10x416 : Span (RootGoal 10) 416 432 :=
  checked (ok:=rootOK 10) (start:=416) rootSound rootSlice10x416Data (by decide +kernel)

private def rootSlice10x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x432 : Span (RootGoal 10) 432 448 :=
  checked (ok:=rootOK 10) (start:=432) rootSound rootSlice10x432Data (by decide +kernel)

private def rootSlice10x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [2,4,7],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.low 3,.low 3,.low 3,.low 3,.cycle [2,4,7],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice10x448 : Span (RootGoal 10) 448 464 :=
  checked (ok:=rootOK 10) (start:=448) rootSound rootSlice10x448Data (by decide +kernel)

private def rootSlice10x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x464 : Span (RootGoal 10) 464 480 :=
  checked (ok:=rootOK 10) (start:=464) rootSound rootSlice10x464Data (by decide +kernel)

private def rootSlice10x480Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,6],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice10x480 : Span (RootGoal 10) 480 496 :=
  checked (ok:=rootOK 10) (start:=480) rootSound rootSlice10x480Data (by decide +kernel)

private def rootSlice10x496Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x496 : Span (RootGoal 10) 496 512 :=
  checked (ok:=rootOK 10) (start:=496) rootSound rootSlice10x496Data (by decide +kernel)

private def rootSlice10x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,8]]
private theorem rootSlice10x512 : Span (RootGoal 10) 512 528 :=
  checked (ok:=rootOK 10) (start:=512) rootSound rootSlice10x512Data (by decide +kernel)

private def rootSlice10x528Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice10x528 : Span (RootGoal 10) 528 544 :=
  checked (ok:=rootOK 10) (start:=528) rootSound rootSlice10x528Data (by decide +kernel)

private def rootSlice10x544Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3]]
private theorem rootSlice10x544 : Span (RootGoal 10) 544 560 :=
  checked (ok:=rootOK 10) (start:=544) rootSound rootSlice10x544Data (by decide +kernel)

private def rootSlice10x560Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice10x560 : Span (RootGoal 10) 560 576 :=
  checked (ok:=rootOK 10) (start:=560) rootSound rootSlice10x560Data (by decide +kernel)

private def rootSlice10x576Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,8],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4]]
private theorem rootSlice10x576 : Span (RootGoal 10) 576 592 :=
  checked (ok:=rootOK 10) (start:=576) rootSound rootSlice10x576Data (by decide +kernel)

private def rootSlice10x592Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice10x592 : Span (RootGoal 10) 592 608 :=
  checked (ok:=rootOK 10) (start:=592) rootSound rootSlice10x592Data (by decide +kernel)

private def rootSlice10x608Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3]]
private theorem rootSlice10x608 : Span (RootGoal 10) 608 624 :=
  checked (ok:=rootOK 10) (start:=608) rootSound rootSlice10x608Data (by decide +kernel)

private def rootSlice10x624Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice10x624 : Span (RootGoal 10) 624 640 :=
  checked (ok:=rootOK 10) (start:=624) rootSound rootSlice10x624Data (by decide +kernel)

private def rootSlice10x640Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice10x640 : Span (RootGoal 10) 640 656 :=
  checked (ok:=rootOK 10) (start:=640) rootSound rootSlice10x640Data (by decide +kernel)

private def rootSlice10x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x656 : Span (RootGoal 10) 656 672 :=
  checked (ok:=rootOK 10) (start:=656) rootSound rootSlice10x656Data (by decide +kernel)

private def rootSlice10x672Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,6],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice10x672 : Span (RootGoal 10) 672 688 :=
  checked (ok:=rootOK 10) (start:=672) rootSound rootSlice10x672Data (by decide +kernel)

private def rootSlice10x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x688 : Span (RootGoal 10) 688 704 :=
  checked (ok:=rootOK 10) (start:=688) rootSound rootSlice10x688Data (by decide +kernel)

private def rootSlice10x704Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,2,8],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.cycle [0,4,1,8],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice10x704 : Span (RootGoal 10) 704 720 :=
  checked (ok:=rootOK 10) (start:=704) rootSound rootSlice10x704Data (by decide +kernel)

private def rootSlice10x720Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x720 : Span (RootGoal 10) 720 736 :=
  checked (ok:=rootOK 10) (start:=720) rootSound rootSlice10x720Data (by decide +kernel)

private def rootSlice10x736Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice10x736 : Span (RootGoal 10) 736 752 :=
  checked (ok:=rootOK 10) (start:=736) rootSound rootSlice10x736Data (by decide +kernel)

private def rootSlice10x752Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x752 : Span (RootGoal 10) 752 768 :=
  checked (ok:=rootOK 10) (start:=752) rootSound rootSlice10x752Data (by decide +kernel)

private def rootSlice10x768Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice10x768 : Span (RootGoal 10) 768 784 :=
  checked (ok:=rootOK 10) (start:=768) rootSound rootSlice10x768Data (by decide +kernel)

private def rootSlice10x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice10x784 : Span (RootGoal 10) 784 800 :=
  checked (ok:=rootOK 10) (start:=784) rootSound rootSlice10x784Data (by decide +kernel)

private def rootSlice10x800Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,3],.cycle [1,3,6],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice10x800 : Span (RootGoal 10) 800 816 :=
  checked (ok:=rootOK 10) (start:=800) rootSound rootSlice10x800Data (by decide +kernel)

private def rootSlice10x816Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice10x816 : Span (RootGoal 10) 816 832 :=
  checked (ok:=rootOK 10) (start:=816) rootSound rootSlice10x816Data (by decide +kernel)

private def rootSlice10x832Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [2,4,7],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice10x832 : Span (RootGoal 10) 832 848 :=
  checked (ok:=rootOK 10) (start:=832) rootSound rootSlice10x832Data (by decide +kernel)

private def rootSlice10x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice10x848 : Span (RootGoal 10) 848 864 :=
  checked (ok:=rootOK 10) (start:=848) rootSound rootSlice10x848Data (by decide +kernel)

private def rootSlice10x864Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice10x864 : Span (RootGoal 10) 864 880 :=
  checked (ok:=rootOK 10) (start:=864) rootSound rootSlice10x864Data (by decide +kernel)

private def rootSlice10x880Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice10x880 : Span (RootGoal 10) 880 896 :=
  checked (ok:=rootOK 10) (start:=880) rootSound rootSlice10x880Data (by decide +kernel)

private def rootSlice10x896Data : List RootWitness := [.low 0,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice10x896 : Span (RootGoal 10) 896 912 :=
  checked (ok:=rootOK 10) (start:=896) rootSound rootSlice10x896Data (by decide +kernel)

private def rootSlice10x912Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x912 : Span (RootGoal 10) 912 928 :=
  checked (ok:=rootOK 10) (start:=912) rootSound rootSlice10x912Data (by decide +kernel)

private def rootSlice10x928Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [1,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,6],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice10x928 : Span (RootGoal 10) 928 944 :=
  checked (ok:=rootOK 10) (start:=928) rootSound rootSlice10x928Data (by decide +kernel)

private def rootSlice10x944Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x944 : Span (RootGoal 10) 944 960 :=
  checked (ok:=rootOK 10) (start:=944) rootSound rootSlice10x944Data (by decide +kernel)

private def rootSlice10x960Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice10x960 : Span (RootGoal 10) 960 976 :=
  checked (ok:=rootOK 10) (start:=960) rootSound rootSlice10x960Data (by decide +kernel)

private def rootSlice10x976Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x976 : Span (RootGoal 10) 976 992 :=
  checked (ok:=rootOK 10) (start:=976) rootSound rootSlice10x976Data (by decide +kernel)

private def rootSlice10x992Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice10x992 : Span (RootGoal 10) 992 1008 :=
  checked (ok:=rootOK 10) (start:=992) rootSound rootSlice10x992Data (by decide +kernel)

private def rootSlice10x1008Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice10x1008 : Span (RootGoal 10) 1008 1024 :=
  checked (ok:=rootOK 10) (start:=1008) rootSound rootSlice10x1008Data (by decide +kernel)

private theorem rootRow10 : RootRow 10 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice10x0 rootSlice10x16) (splice 48 rootSlice10x32 rootSlice10x48)) (splice 96 (splice 80 rootSlice10x64 rootSlice10x80) (splice 112 rootSlice10x96 rootSlice10x112))) (splice 192 (splice 160 (splice 144 rootSlice10x128 rootSlice10x144) (splice 176 rootSlice10x160 rootSlice10x176)) (splice 224 (splice 208 rootSlice10x192 rootSlice10x208) (splice 240 rootSlice10x224 rootSlice10x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice10x256 rootSlice10x272) (splice 304 rootSlice10x288 rootSlice10x304)) (splice 352 (splice 336 rootSlice10x320 rootSlice10x336) (splice 368 rootSlice10x352 rootSlice10x368))) (splice 448 (splice 416 (splice 400 rootSlice10x384 rootSlice10x400) (splice 432 rootSlice10x416 rootSlice10x432)) (splice 480 (splice 464 rootSlice10x448 rootSlice10x464) (splice 496 rootSlice10x480 rootSlice10x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice10x512 rootSlice10x528) (splice 560 rootSlice10x544 rootSlice10x560)) (splice 608 (splice 592 rootSlice10x576 rootSlice10x592) (splice 624 rootSlice10x608 rootSlice10x624))) (splice 704 (splice 672 (splice 656 rootSlice10x640 rootSlice10x656) (splice 688 rootSlice10x672 rootSlice10x688)) (splice 736 (splice 720 rootSlice10x704 rootSlice10x720) (splice 752 rootSlice10x736 rootSlice10x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice10x768 rootSlice10x784) (splice 816 rootSlice10x800 rootSlice10x816)) (splice 864 (splice 848 rootSlice10x832 rootSlice10x848) (splice 880 rootSlice10x864 rootSlice10x880))) (splice 960 (splice 928 (splice 912 rootSlice10x896 rootSlice10x912) (splice 944 rootSlice10x928 rootSlice10x944)) (splice 992 (splice 976 rootSlice10x960 rootSlice10x976) (splice 1008 rootSlice10x992 rootSlice10x1008))))))

private def rootSlice11x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice11x0 : Span (RootGoal 11) 0 16 :=
  checked (ok:=rootOK 11) (start:=0) rootSound rootSlice11x0Data (by decide +kernel)

private def rootSlice11x16Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice11x16 : Span (RootGoal 11) 16 32 :=
  checked (ok:=rootOK 11) (start:=16) rootSound rootSlice11x16Data (by decide +kernel)

private def rootSlice11x32Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice11x32 : Span (RootGoal 11) 32 48 :=
  checked (ok:=rootOK 11) (start:=32) rootSound rootSlice11x32Data (by decide +kernel)

private def rootSlice11x48Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice11x48 : Span (RootGoal 11) 48 64 :=
  checked (ok:=rootOK 11) (start:=48) rootSound rootSlice11x48Data (by decide +kernel)

private def rootSlice11x64Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice11x64 : Span (RootGoal 11) 64 80 :=
  checked (ok:=rootOK 11) (start:=64) rootSound rootSlice11x64Data (by decide +kernel)

private def rootSlice11x80Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice11x80 : Span (RootGoal 11) 80 96 :=
  checked (ok:=rootOK 11) (start:=80) rootSound rootSlice11x80Data (by decide +kernel)

private def rootSlice11x96Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3]]
private theorem rootSlice11x96 : Span (RootGoal 11) 96 112 :=
  checked (ok:=rootOK 11) (start:=96) rootSound rootSlice11x96Data (by decide +kernel)

private def rootSlice11x112Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice11x112 : Span (RootGoal 11) 112 128 :=
  checked (ok:=rootOK 11) (start:=112) rootSound rootSlice11x112Data (by decide +kernel)

private def rootSlice11x128Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice11x128 : Span (RootGoal 11) 128 144 :=
  checked (ok:=rootOK 11) (start:=128) rootSound rootSlice11x128Data (by decide +kernel)

private def rootSlice11x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice11x144 : Span (RootGoal 11) 144 160 :=
  checked (ok:=rootOK 11) (start:=144) rootSound rootSlice11x144Data (by decide +kernel)

private def rootSlice11x160Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice11x160 : Span (RootGoal 11) 160 176 :=
  checked (ok:=rootOK 11) (start:=160) rootSound rootSlice11x160Data (by decide +kernel)

private def rootSlice11x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice11x176 : Span (RootGoal 11) 176 192 :=
  checked (ok:=rootOK 11) (start:=176) rootSound rootSlice11x176Data (by decide +kernel)

private def rootSlice11x192Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice11x192 : Span (RootGoal 11) 192 208 :=
  checked (ok:=rootOK 11) (start:=192) rootSound rootSlice11x192Data (by decide +kernel)

private def rootSlice11x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x208 : Span (RootGoal 11) 208 224 :=
  checked (ok:=rootOK 11) (start:=208) rootSound rootSlice11x208Data (by decide +kernel)

private def rootSlice11x224Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,4],.cycle [1,4,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice11x224 : Span (RootGoal 11) 224 240 :=
  checked (ok:=rootOK 11) (start:=224) rootSound rootSlice11x224Data (by decide +kernel)

private def rootSlice11x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x240 : Span (RootGoal 11) 240 256 :=
  checked (ok:=rootOK 11) (start:=240) rootSound rootSlice11x240Data (by decide +kernel)

private def rootSlice11x256Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice11x256 : Span (RootGoal 11) 256 272 :=
  checked (ok:=rootOK 11) (start:=256) rootSound rootSlice11x256Data (by decide +kernel)

private def rootSlice11x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice11x272 : Span (RootGoal 11) 272 288 :=
  checked (ok:=rootOK 11) (start:=272) rootSound rootSlice11x272Data (by decide +kernel)

private def rootSlice11x288Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,7],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice11x288 : Span (RootGoal 11) 288 304 :=
  checked (ok:=rootOK 11) (start:=288) rootSound rootSlice11x288Data (by decide +kernel)

private def rootSlice11x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,7],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice11x304 : Span (RootGoal 11) 304 320 :=
  checked (ok:=rootOK 11) (start:=304) rootSound rootSlice11x304Data (by decide +kernel)

private def rootSlice11x320Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice11x320 : Span (RootGoal 11) 320 336 :=
  checked (ok:=rootOK 11) (start:=320) rootSound rootSlice11x320Data (by decide +kernel)

private def rootSlice11x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice11x336 : Span (RootGoal 11) 336 352 :=
  checked (ok:=rootOK 11) (start:=336) rootSound rootSlice11x336Data (by decide +kernel)

private def rootSlice11x352Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,3],.low 3,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice11x352 : Span (RootGoal 11) 352 368 :=
  checked (ok:=rootOK 11) (start:=352) rootSound rootSlice11x352Data (by decide +kernel)

private def rootSlice11x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice11x368 : Span (RootGoal 11) 368 384 :=
  checked (ok:=rootOK 11) (start:=368) rootSound rootSlice11x368Data (by decide +kernel)

private def rootSlice11x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice11x384 : Span (RootGoal 11) 384 400 :=
  checked (ok:=rootOK 11) (start:=384) rootSound rootSlice11x384Data (by decide +kernel)

private def rootSlice11x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [2,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x400 : Span (RootGoal 11) 400 416 :=
  checked (ok:=rootOK 11) (start:=400) rootSound rootSlice11x400Data (by decide +kernel)

private def rootSlice11x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [2,3,6],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [2,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice11x416 : Span (RootGoal 11) 416 432 :=
  checked (ok:=rootOK 11) (start:=416) rootSound rootSlice11x416Data (by decide +kernel)

private def rootSlice11x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x432 : Span (RootGoal 11) 432 448 :=
  checked (ok:=rootOK 11) (start:=432) rootSound rootSlice11x432Data (by decide +kernel)

private def rootSlice11x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.low 3,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice11x448 : Span (RootGoal 11) 448 464 :=
  checked (ok:=rootOK 11) (start:=448) rootSound rootSlice11x448Data (by decide +kernel)

private def rootSlice11x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x464 : Span (RootGoal 11) 464 480 :=
  checked (ok:=rootOK 11) (start:=464) rootSound rootSlice11x464Data (by decide +kernel)

private def rootSlice11x480Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [1,4,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [1,4,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice11x480 : Span (RootGoal 11) 480 496 :=
  checked (ok:=rootOK 11) (start:=480) rootSound rootSlice11x480Data (by decide +kernel)

private def rootSlice11x496Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x496 : Span (RootGoal 11) 496 512 :=
  checked (ok:=rootOK 11) (start:=496) rootSound rootSlice11x496Data (by decide +kernel)

private def rootSlice11x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,7]]
private theorem rootSlice11x512 : Span (RootGoal 11) 512 528 :=
  checked (ok:=rootOK 11) (start:=512) rootSound rootSlice11x512Data (by decide +kernel)

private def rootSlice11x528Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice11x528 : Span (RootGoal 11) 528 544 :=
  checked (ok:=rootOK 11) (start:=528) rootSound rootSlice11x528Data (by decide +kernel)

private def rootSlice11x544Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3]]
private theorem rootSlice11x544 : Span (RootGoal 11) 544 560 :=
  checked (ok:=rootOK 11) (start:=544) rootSound rootSlice11x544Data (by decide +kernel)

private def rootSlice11x560Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,5,8],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice11x560 : Span (RootGoal 11) 560 576 :=
  checked (ok:=rootOK 11) (start:=560) rootSound rootSlice11x560Data (by decide +kernel)

private def rootSlice11x576Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,7],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4]]
private theorem rootSlice11x576 : Span (RootGoal 11) 576 592 :=
  checked (ok:=rootOK 11) (start:=576) rootSound rootSlice11x576Data (by decide +kernel)

private def rootSlice11x592Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice11x592 : Span (RootGoal 11) 592 608 :=
  checked (ok:=rootOK 11) (start:=592) rootSound rootSlice11x592Data (by decide +kernel)

private def rootSlice11x608Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3]]
private theorem rootSlice11x608 : Span (RootGoal 11) 608 624 :=
  checked (ok:=rootOK 11) (start:=608) rootSound rootSlice11x608Data (by decide +kernel)

private def rootSlice11x624Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice11x624 : Span (RootGoal 11) 624 640 :=
  checked (ok:=rootOK 11) (start:=624) rootSound rootSlice11x624Data (by decide +kernel)

private def rootSlice11x640Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice11x640 : Span (RootGoal 11) 640 656 :=
  checked (ok:=rootOK 11) (start:=640) rootSound rootSlice11x640Data (by decide +kernel)

private def rootSlice11x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [2,3,6],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x656 : Span (RootGoal 11) 656 672 :=
  checked (ok:=rootOK 11) (start:=656) rootSound rootSlice11x656Data (by decide +kernel)

private def rootSlice11x672Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [2,3,6],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice11x672 : Span (RootGoal 11) 672 688 :=
  checked (ok:=rootOK 11) (start:=672) rootSound rootSlice11x672Data (by decide +kernel)

private def rootSlice11x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x688 : Span (RootGoal 11) 688 704 :=
  checked (ok:=rootOK 11) (start:=688) rootSound rootSlice11x688Data (by decide +kernel)

private def rootSlice11x704Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [1,4,5],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice11x704 : Span (RootGoal 11) 704 720 :=
  checked (ok:=rootOK 11) (start:=704) rootSound rootSlice11x704Data (by decide +kernel)

private def rootSlice11x720Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,4,5],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x720 : Span (RootGoal 11) 720 736 :=
  checked (ok:=rootOK 11) (start:=720) rootSound rootSlice11x720Data (by decide +kernel)

private def rootSlice11x736Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice11x736 : Span (RootGoal 11) 736 752 :=
  checked (ok:=rootOK 11) (start:=736) rootSound rootSlice11x736Data (by decide +kernel)

private def rootSlice11x752Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x752 : Span (RootGoal 11) 752 768 :=
  checked (ok:=rootOK 11) (start:=752) rootSound rootSlice11x752Data (by decide +kernel)

private def rootSlice11x768Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice11x768 : Span (RootGoal 11) 768 784 :=
  checked (ok:=rootOK 11) (start:=768) rootSound rootSlice11x768Data (by decide +kernel)

private def rootSlice11x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,6,7],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice11x784 : Span (RootGoal 11) 784 800 :=
  checked (ok:=rootOK 11) (start:=784) rootSound rootSlice11x784Data (by decide +kernel)

private def rootSlice11x800Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [0,3,1,7],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,3],.cycle [0,4,2,8],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice11x800 : Span (RootGoal 11) 800 816 :=
  checked (ok:=rootOK 11) (start:=800) rootSound rootSlice11x800Data (by decide +kernel)

private def rootSlice11x816Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,1,7],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,4,2,8],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice11x816 : Span (RootGoal 11) 816 832 :=
  checked (ok:=rootOK 11) (start:=816) rootSound rootSlice11x816Data (by decide +kernel)

private def rootSlice11x832Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,4,5],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice11x832 : Span (RootGoal 11) 832 848 :=
  checked (ok:=rootOK 11) (start:=832) rootSound rootSlice11x832Data (by decide +kernel)

private def rootSlice11x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice11x848 : Span (RootGoal 11) 848 864 :=
  checked (ok:=rootOK 11) (start:=848) rootSound rootSlice11x848Data (by decide +kernel)

private def rootSlice11x864Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice11x864 : Span (RootGoal 11) 864 880 :=
  checked (ok:=rootOK 11) (start:=864) rootSound rootSlice11x864Data (by decide +kernel)

private def rootSlice11x880Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice11x880 : Span (RootGoal 11) 880 896 :=
  checked (ok:=rootOK 11) (start:=880) rootSound rootSlice11x880Data (by decide +kernel)

private def rootSlice11x896Data : List RootWitness := [.low 0,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice11x896 : Span (RootGoal 11) 896 912 :=
  checked (ok:=rootOK 11) (start:=896) rootSound rootSlice11x896Data (by decide +kernel)

private def rootSlice11x912Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x912 : Span (RootGoal 11) 912 928 :=
  checked (ok:=rootOK 11) (start:=912) rootSound rootSlice11x912Data (by decide +kernel)

private def rootSlice11x928Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice11x928 : Span (RootGoal 11) 928 944 :=
  checked (ok:=rootOK 11) (start:=928) rootSound rootSlice11x928Data (by decide +kernel)

private def rootSlice11x944Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x944 : Span (RootGoal 11) 944 960 :=
  checked (ok:=rootOK 11) (start:=944) rootSound rootSlice11x944Data (by decide +kernel)

private def rootSlice11x960Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [1,4,5],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice11x960 : Span (RootGoal 11) 960 976 :=
  checked (ok:=rootOK 11) (start:=960) rootSound rootSlice11x960Data (by decide +kernel)

private def rootSlice11x976Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x976 : Span (RootGoal 11) 976 992 :=
  checked (ok:=rootOK 11) (start:=976) rootSound rootSlice11x976Data (by decide +kernel)

private def rootSlice11x992Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,7],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice11x992 : Span (RootGoal 11) 992 1008 :=
  checked (ok:=rootOK 11) (start:=992) rootSound rootSlice11x992Data (by decide +kernel)

private def rootSlice11x1008Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice11x1008 : Span (RootGoal 11) 1008 1024 :=
  checked (ok:=rootOK 11) (start:=1008) rootSound rootSlice11x1008Data (by decide +kernel)

private theorem rootRow11 : RootRow 11 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice11x0 rootSlice11x16) (splice 48 rootSlice11x32 rootSlice11x48)) (splice 96 (splice 80 rootSlice11x64 rootSlice11x80) (splice 112 rootSlice11x96 rootSlice11x112))) (splice 192 (splice 160 (splice 144 rootSlice11x128 rootSlice11x144) (splice 176 rootSlice11x160 rootSlice11x176)) (splice 224 (splice 208 rootSlice11x192 rootSlice11x208) (splice 240 rootSlice11x224 rootSlice11x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice11x256 rootSlice11x272) (splice 304 rootSlice11x288 rootSlice11x304)) (splice 352 (splice 336 rootSlice11x320 rootSlice11x336) (splice 368 rootSlice11x352 rootSlice11x368))) (splice 448 (splice 416 (splice 400 rootSlice11x384 rootSlice11x400) (splice 432 rootSlice11x416 rootSlice11x432)) (splice 480 (splice 464 rootSlice11x448 rootSlice11x464) (splice 496 rootSlice11x480 rootSlice11x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice11x512 rootSlice11x528) (splice 560 rootSlice11x544 rootSlice11x560)) (splice 608 (splice 592 rootSlice11x576 rootSlice11x592) (splice 624 rootSlice11x608 rootSlice11x624))) (splice 704 (splice 672 (splice 656 rootSlice11x640 rootSlice11x656) (splice 688 rootSlice11x672 rootSlice11x688)) (splice 736 (splice 720 rootSlice11x704 rootSlice11x720) (splice 752 rootSlice11x736 rootSlice11x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice11x768 rootSlice11x784) (splice 816 rootSlice11x800 rootSlice11x816)) (splice 864 (splice 848 rootSlice11x832 rootSlice11x848) (splice 880 rootSlice11x864 rootSlice11x880))) (splice 960 (splice 928 (splice 912 rootSlice11x896 rootSlice11x912) (splice 944 rootSlice11x928 rootSlice11x944)) (splice 992 (splice 976 rootSlice11x960 rootSlice11x976) (splice 1008 rootSlice11x992 rootSlice11x1008))))))

theorem rootGroup9 : Span RootRow 9 12 :=
  (splice 10 (rowUnit 9 rootRow9) (splice 11 (rowUnit 10 rootRow10) (rowUnit 11 rootRow11)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
