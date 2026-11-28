import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice30x0Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x0 : Span (RootGoal 30) 0 16 :=
  checked (ok:=rootOK 30) (start:=0) rootSound rootSlice30x0Data (by decide +kernel)

private def rootSlice30x16Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice30x16 : Span (RootGoal 30) 16 32 :=
  checked (ok:=rootOK 30) (start:=16) rootSound rootSlice30x16Data (by decide +kernel)

private def rootSlice30x32Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice30x32 : Span (RootGoal 30) 32 48 :=
  checked (ok:=rootOK 30) (start:=32) rootSound rootSlice30x32Data (by decide +kernel)

private def rootSlice30x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice30x48 : Span (RootGoal 30) 48 64 :=
  checked (ok:=rootOK 30) (start:=48) rootSound rootSlice30x48Data (by decide +kernel)

private def rootSlice30x64Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice30x64 : Span (RootGoal 30) 64 80 :=
  checked (ok:=rootOK 30) (start:=64) rootSound rootSlice30x64Data (by decide +kernel)

private def rootSlice30x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice30x80 : Span (RootGoal 30) 80 96 :=
  checked (ok:=rootOK 30) (start:=80) rootSound rootSlice30x80Data (by decide +kernel)

private def rootSlice30x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice30x96 : Span (RootGoal 30) 96 112 :=
  checked (ok:=rootOK 30) (start:=96) rootSound rootSlice30x96Data (by decide +kernel)

private def rootSlice30x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice30x112 : Span (RootGoal 30) 112 128 :=
  checked (ok:=rootOK 30) (start:=112) rootSound rootSlice30x112Data (by decide +kernel)

private def rootSlice30x128Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x128 : Span (RootGoal 30) 128 144 :=
  checked (ok:=rootOK 30) (start:=128) rootSound rootSlice30x128Data (by decide +kernel)

private def rootSlice30x144Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice30x144 : Span (RootGoal 30) 144 160 :=
  checked (ok:=rootOK 30) (start:=144) rootSound rootSlice30x144Data (by decide +kernel)

private def rootSlice30x160Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice30x160 : Span (RootGoal 30) 160 176 :=
  checked (ok:=rootOK 30) (start:=160) rootSound rootSlice30x160Data (by decide +kernel)

private def rootSlice30x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice30x176 : Span (RootGoal 30) 176 192 :=
  checked (ok:=rootOK 30) (start:=176) rootSound rootSlice30x176Data (by decide +kernel)

private def rootSlice30x192Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice30x192 : Span (RootGoal 30) 192 208 :=
  checked (ok:=rootOK 30) (start:=192) rootSound rootSlice30x192Data (by decide +kernel)

private def rootSlice30x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,4,5,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x208 : Span (RootGoal 30) 208 224 :=
  checked (ok:=rootOK 30) (start:=208) rootSound rootSlice30x208Data (by decide +kernel)

private def rootSlice30x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,9,7],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice30x224 : Span (RootGoal 30) 224 240 :=
  checked (ok:=rootOK 30) (start:=224) rootSound rootSlice30x224Data (by decide +kernel)

private def rootSlice30x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x240 : Span (RootGoal 30) 240 256 :=
  checked (ok:=rootOK 30) (start:=240) rootSound rootSlice30x240Data (by decide +kernel)

private def rootSlice30x256Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x256 : Span (RootGoal 30) 256 272 :=
  checked (ok:=rootOK 30) (start:=256) rootSound rootSlice30x256Data (by decide +kernel)

private def rootSlice30x272Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice30x272 : Span (RootGoal 30) 272 288 :=
  checked (ok:=rootOK 30) (start:=272) rootSound rootSlice30x272Data (by decide +kernel)

private def rootSlice30x288Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice30x288 : Span (RootGoal 30) 288 304 :=
  checked (ok:=rootOK 30) (start:=288) rootSound rootSlice30x288Data (by decide +kernel)

private def rootSlice30x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,4,5,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice30x304 : Span (RootGoal 30) 304 320 :=
  checked (ok:=rootOK 30) (start:=304) rootSound rootSlice30x304Data (by decide +kernel)

private def rootSlice30x320Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice30x320 : Span (RootGoal 30) 320 336 :=
  checked (ok:=rootOK 30) (start:=320) rootSound rootSlice30x320Data (by decide +kernel)

private def rootSlice30x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice30x336 : Span (RootGoal 30) 336 352 :=
  checked (ok:=rootOK 30) (start:=336) rootSound rootSlice30x336Data (by decide +kernel)

private def rootSlice30x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9,7],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice30x352 : Span (RootGoal 30) 352 368 :=
  checked (ok:=rootOK 30) (start:=352) rootSound rootSlice30x352Data (by decide +kernel)

private def rootSlice30x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice30x368 : Span (RootGoal 30) 368 384 :=
  checked (ok:=rootOK 30) (start:=368) rootSound rootSlice30x368Data (by decide +kernel)

private def rootSlice30x384Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x384 : Span (RootGoal 30) 384 400 :=
  checked (ok:=rootOK 30) (start:=384) rootSound rootSlice30x384Data (by decide +kernel)

private def rootSlice30x400Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,2,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice30x400 : Span (RootGoal 30) 400 416 :=
  checked (ok:=rootOK 30) (start:=400) rootSound rootSlice30x400Data (by decide +kernel)

private def rootSlice30x416Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,4,5,8],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice30x416 : Span (RootGoal 30) 416 432 :=
  checked (ok:=rootOK 30) (start:=416) rootSound rootSlice30x416Data (by decide +kernel)

private def rootSlice30x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x432 : Span (RootGoal 30) 432 448 :=
  checked (ok:=rootOK 30) (start:=432) rootSound rootSlice30x432Data (by decide +kernel)

private def rootSlice30x448Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [2,3,6,9],.low 1,.cycle [0,2,3],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice30x448 : Span (RootGoal 30) 448 464 :=
  checked (ok:=rootOK 30) (start:=448) rootSound rootSlice30x448Data (by decide +kernel)

private def rootSlice30x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x464 : Span (RootGoal 30) 464 480 :=
  checked (ok:=rootOK 30) (start:=464) rootSound rootSlice30x464Data (by decide +kernel)

private def rootSlice30x480Data : List RootWitness := [.low 0,.cycle [1,3,2,4],.cycle [0,2,9,7],.cycle [0,1,3,2],.cycle [1,3,2,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,5,8],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice30x480 : Span (RootGoal 30) 480 496 :=
  checked (ok:=rootOK 30) (start:=480) rootSound rootSlice30x480Data (by decide +kernel)

private def rootSlice30x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x496 : Span (RootGoal 30) 496 512 :=
  checked (ok:=rootOK 30) (start:=496) rootSound rootSlice30x496Data (by decide +kernel)

private def rootSlice30x512Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x512 : Span (RootGoal 30) 512 528 :=
  checked (ok:=rootOK 30) (start:=512) rootSound rootSlice30x512Data (by decide +kernel)

private def rootSlice30x528Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice30x528 : Span (RootGoal 30) 528 544 :=
  checked (ok:=rootOK 30) (start:=528) rootSound rootSlice30x528Data (by decide +kernel)

private def rootSlice30x544Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice30x544 : Span (RootGoal 30) 544 560 :=
  checked (ok:=rootOK 30) (start:=544) rootSound rootSlice30x544Data (by decide +kernel)

private def rootSlice30x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,9,7],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice30x560 : Span (RootGoal 30) 560 576 :=
  checked (ok:=rootOK 30) (start:=560) rootSound rootSlice30x560Data (by decide +kernel)

private def rootSlice30x576Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice30x576 : Span (RootGoal 30) 576 592 :=
  checked (ok:=rootOK 30) (start:=576) rootSound rootSlice30x576Data (by decide +kernel)

private def rootSlice30x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9,7],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice30x592 : Span (RootGoal 30) 592 608 :=
  checked (ok:=rootOK 30) (start:=592) rootSound rootSlice30x592Data (by decide +kernel)

private def rootSlice30x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice30x608 : Span (RootGoal 30) 608 624 :=
  checked (ok:=rootOK 30) (start:=608) rootSound rootSlice30x608Data (by decide +kernel)

private def rootSlice30x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice30x624 : Span (RootGoal 30) 624 640 :=
  checked (ok:=rootOK 30) (start:=624) rootSound rootSlice30x624Data (by decide +kernel)

private def rootSlice30x640Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x640 : Span (RootGoal 30) 640 656 :=
  checked (ok:=rootOK 30) (start:=640) rootSound rootSlice30x640Data (by decide +kernel)

private def rootSlice30x656Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,4,5,8],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice30x656 : Span (RootGoal 30) 656 672 :=
  checked (ok:=rootOK 30) (start:=656) rootSound rootSlice30x656Data (by decide +kernel)

private def rootSlice30x672Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,3,2],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice30x672 : Span (RootGoal 30) 672 688 :=
  checked (ok:=rootOK 30) (start:=672) rootSound rootSlice30x672Data (by decide +kernel)

private def rootSlice30x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x688 : Span (RootGoal 30) 688 704 :=
  checked (ok:=rootOK 30) (start:=688) rootSound rootSlice30x688Data (by decide +kernel)

private def rootSlice30x704Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,2,9,7],.low 1,.low 2,.low 1,.cycle [0,2,3],.low 1,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice30x704 : Span (RootGoal 30) 704 720 :=
  checked (ok:=rootOK 30) (start:=704) rootSound rootSlice30x704Data (by decide +kernel)

private def rootSlice30x720Data : List RootWitness := [.low 0,.cycle [1,2,3,4],.cycle [0,2,9,7],.cycle [0,1,2],.cycle [1,2,3,4],.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5,8],.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x720 : Span (RootGoal 30) 720 736 :=
  checked (ok:=rootOK 30) (start:=720) rootSound rootSlice30x720Data (by decide +kernel)

private def rootSlice30x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice30x736 : Span (RootGoal 30) 736 752 :=
  checked (ok:=rootOK 30) (start:=736) rootSound rootSlice30x736Data (by decide +kernel)

private def rootSlice30x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x752 : Span (RootGoal 30) 752 768 :=
  checked (ok:=rootOK 30) (start:=752) rootSound rootSlice30x752Data (by decide +kernel)

private def rootSlice30x768Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x768 : Span (RootGoal 30) 768 784 :=
  checked (ok:=rootOK 30) (start:=768) rootSound rootSlice30x768Data (by decide +kernel)

private def rootSlice30x784Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,2,4,3,6,9,7],.low 1,.cycle [0,1,2],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice30x784 : Span (RootGoal 30) 784 800 :=
  checked (ok:=rootOK 30) (start:=784) rootSound rootSlice30x784Data (by decide +kernel)

private def rootSlice30x800Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,2,9,7],.low 1,.low 2,.low 1,.cycle [0,1,3],.low 1,.low 2,.low 1,.cycle [0,2,4],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice30x800 : Span (RootGoal 30) 800 816 :=
  checked (ok:=rootOK 30) (start:=800) rootSound rootSlice30x800Data (by decide +kernel)

private def rootSlice30x816Data : List RootWitness := [.low 0,.cycle [1,2,4,3],.cycle [0,2,9,7],.cycle [0,1,2],.cycle [1,2,4,3],.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.cycle [0,4,5,8],.cycle [0,1,2,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice30x816 : Span (RootGoal 30) 816 832 :=
  checked (ok:=rootOK 30) (start:=816) rootSound rootSlice30x816Data (by decide +kernel)

private def rootSlice30x832Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4,2],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice30x832 : Span (RootGoal 30) 832 848 :=
  checked (ok:=rootOK 30) (start:=832) rootSound rootSlice30x832Data (by decide +kernel)

private def rootSlice30x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice30x848 : Span (RootGoal 30) 848 864 :=
  checked (ok:=rootOK 30) (start:=848) rootSound rootSlice30x848Data (by decide +kernel)

private def rootSlice30x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice30x864 : Span (RootGoal 30) 864 880 :=
  checked (ok:=rootOK 30) (start:=864) rootSound rootSlice30x864Data (by decide +kernel)

private def rootSlice30x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice30x880 : Span (RootGoal 30) 880 896 :=
  checked (ok:=rootOK 30) (start:=880) rootSound rootSlice30x880Data (by decide +kernel)

private def rootSlice30x896Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice30x896 : Span (RootGoal 30) 896 912 :=
  checked (ok:=rootOK 30) (start:=896) rootSound rootSlice30x896Data (by decide +kernel)

private def rootSlice30x912Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice30x912 : Span (RootGoal 30) 912 928 :=
  checked (ok:=rootOK 30) (start:=912) rootSound rootSlice30x912Data (by decide +kernel)

private def rootSlice30x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice30x928 : Span (RootGoal 30) 928 944 :=
  checked (ok:=rootOK 30) (start:=928) rootSound rootSlice30x928Data (by decide +kernel)

private def rootSlice30x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x944 : Span (RootGoal 30) 944 960 :=
  checked (ok:=rootOK 30) (start:=944) rootSound rootSlice30x944Data (by decide +kernel)

private def rootSlice30x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice30x960 : Span (RootGoal 30) 960 976 :=
  checked (ok:=rootOK 30) (start:=960) rootSound rootSlice30x960Data (by decide +kernel)

private def rootSlice30x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x976 : Span (RootGoal 30) 976 992 :=
  checked (ok:=rootOK 30) (start:=976) rootSound rootSlice30x976Data (by decide +kernel)

private def rootSlice30x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice30x992 : Span (RootGoal 30) 992 1008 :=
  checked (ok:=rootOK 30) (start:=992) rootSound rootSlice30x992Data (by decide +kernel)

private def rootSlice30x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice30x1008 : Span (RootGoal 30) 1008 1024 :=
  checked (ok:=rootOK 30) (start:=1008) rootSound rootSlice30x1008Data (by decide +kernel)

private theorem rootRow30 : RootRow 30 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice30x0 rootSlice30x16) (splice 48 rootSlice30x32 rootSlice30x48)) (splice 96 (splice 80 rootSlice30x64 rootSlice30x80) (splice 112 rootSlice30x96 rootSlice30x112))) (splice 192 (splice 160 (splice 144 rootSlice30x128 rootSlice30x144) (splice 176 rootSlice30x160 rootSlice30x176)) (splice 224 (splice 208 rootSlice30x192 rootSlice30x208) (splice 240 rootSlice30x224 rootSlice30x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice30x256 rootSlice30x272) (splice 304 rootSlice30x288 rootSlice30x304)) (splice 352 (splice 336 rootSlice30x320 rootSlice30x336) (splice 368 rootSlice30x352 rootSlice30x368))) (splice 448 (splice 416 (splice 400 rootSlice30x384 rootSlice30x400) (splice 432 rootSlice30x416 rootSlice30x432)) (splice 480 (splice 464 rootSlice30x448 rootSlice30x464) (splice 496 rootSlice30x480 rootSlice30x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice30x512 rootSlice30x528) (splice 560 rootSlice30x544 rootSlice30x560)) (splice 608 (splice 592 rootSlice30x576 rootSlice30x592) (splice 624 rootSlice30x608 rootSlice30x624))) (splice 704 (splice 672 (splice 656 rootSlice30x640 rootSlice30x656) (splice 688 rootSlice30x672 rootSlice30x688)) (splice 736 (splice 720 rootSlice30x704 rootSlice30x720) (splice 752 rootSlice30x736 rootSlice30x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice30x768 rootSlice30x784) (splice 816 rootSlice30x800 rootSlice30x816)) (splice 864 (splice 848 rootSlice30x832 rootSlice30x848) (splice 880 rootSlice30x864 rootSlice30x880))) (splice 960 (splice 928 (splice 912 rootSlice30x896 rootSlice30x912) (splice 944 rootSlice30x928 rootSlice30x944)) (splice 992 (splice 976 rootSlice30x960 rootSlice30x976) (splice 1008 rootSlice30x992 rootSlice30x1008))))))

private def rootSlice31x0Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x0 : Span (RootGoal 31) 0 16 :=
  checked (ok:=rootOK 31) (start:=0) rootSound rootSlice31x0Data (by decide +kernel)

private def rootSlice31x16Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice31x16 : Span (RootGoal 31) 16 32 :=
  checked (ok:=rootOK 31) (start:=16) rootSound rootSlice31x16Data (by decide +kernel)

private def rootSlice31x32Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice31x32 : Span (RootGoal 31) 32 48 :=
  checked (ok:=rootOK 31) (start:=32) rootSound rootSlice31x32Data (by decide +kernel)

private def rootSlice31x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice31x48 : Span (RootGoal 31) 48 64 :=
  checked (ok:=rootOK 31) (start:=48) rootSound rootSlice31x48Data (by decide +kernel)

private def rootSlice31x64Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice31x64 : Span (RootGoal 31) 64 80 :=
  checked (ok:=rootOK 31) (start:=64) rootSound rootSlice31x64Data (by decide +kernel)

private def rootSlice31x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice31x80 : Span (RootGoal 31) 80 96 :=
  checked (ok:=rootOK 31) (start:=80) rootSound rootSlice31x80Data (by decide +kernel)

private def rootSlice31x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice31x96 : Span (RootGoal 31) 96 112 :=
  checked (ok:=rootOK 31) (start:=96) rootSound rootSlice31x96Data (by decide +kernel)

private def rootSlice31x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice31x112 : Span (RootGoal 31) 112 128 :=
  checked (ok:=rootOK 31) (start:=112) rootSound rootSlice31x112Data (by decide +kernel)

private def rootSlice31x128Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x128 : Span (RootGoal 31) 128 144 :=
  checked (ok:=rootOK 31) (start:=128) rootSound rootSlice31x128Data (by decide +kernel)

private def rootSlice31x144Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice31x144 : Span (RootGoal 31) 144 160 :=
  checked (ok:=rootOK 31) (start:=144) rootSound rootSlice31x144Data (by decide +kernel)

private def rootSlice31x160Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice31x160 : Span (RootGoal 31) 160 176 :=
  checked (ok:=rootOK 31) (start:=160) rootSound rootSlice31x160Data (by decide +kernel)

private def rootSlice31x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice31x176 : Span (RootGoal 31) 176 192 :=
  checked (ok:=rootOK 31) (start:=176) rootSound rootSlice31x176Data (by decide +kernel)

private def rootSlice31x192Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice31x192 : Span (RootGoal 31) 192 208 :=
  checked (ok:=rootOK 31) (start:=192) rootSound rootSlice31x192Data (by decide +kernel)

private def rootSlice31x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x208 : Span (RootGoal 31) 208 224 :=
  checked (ok:=rootOK 31) (start:=208) rootSound rootSlice31x208Data (by decide +kernel)

private def rootSlice31x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,4,5,10],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice31x224 : Span (RootGoal 31) 224 240 :=
  checked (ok:=rootOK 31) (start:=224) rootSound rootSlice31x224Data (by decide +kernel)

private def rootSlice31x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x240 : Span (RootGoal 31) 240 256 :=
  checked (ok:=rootOK 31) (start:=240) rootSound rootSlice31x240Data (by decide +kernel)

private def rootSlice31x256Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x256 : Span (RootGoal 31) 256 272 :=
  checked (ok:=rootOK 31) (start:=256) rootSound rootSlice31x256Data (by decide +kernel)

private def rootSlice31x272Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice31x272 : Span (RootGoal 31) 272 288 :=
  checked (ok:=rootOK 31) (start:=272) rootSound rootSlice31x272Data (by decide +kernel)

private def rootSlice31x288Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice31x288 : Span (RootGoal 31) 288 304 :=
  checked (ok:=rootOK 31) (start:=288) rootSound rootSlice31x288Data (by decide +kernel)

private def rootSlice31x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice31x304 : Span (RootGoal 31) 304 320 :=
  checked (ok:=rootOK 31) (start:=304) rootSound rootSlice31x304Data (by decide +kernel)

private def rootSlice31x320Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice31x320 : Span (RootGoal 31) 320 336 :=
  checked (ok:=rootOK 31) (start:=320) rootSound rootSlice31x320Data (by decide +kernel)

private def rootSlice31x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice31x336 : Span (RootGoal 31) 336 352 :=
  checked (ok:=rootOK 31) (start:=336) rootSound rootSlice31x336Data (by decide +kernel)

private def rootSlice31x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,6,9],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice31x352 : Span (RootGoal 31) 352 368 :=
  checked (ok:=rootOK 31) (start:=352) rootSound rootSlice31x352Data (by decide +kernel)

private def rootSlice31x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice31x368 : Span (RootGoal 31) 368 384 :=
  checked (ok:=rootOK 31) (start:=368) rootSound rootSlice31x368Data (by decide +kernel)

private def rootSlice31x384Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x384 : Span (RootGoal 31) 384 400 :=
  checked (ok:=rootOK 31) (start:=384) rootSound rootSlice31x384Data (by decide +kernel)

private def rootSlice31x400Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,2,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice31x400 : Span (RootGoal 31) 400 416 :=
  checked (ok:=rootOK 31) (start:=400) rootSound rootSlice31x400Data (by decide +kernel)

private def rootSlice31x416Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,4,5,10],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice31x416 : Span (RootGoal 31) 416 432 :=
  checked (ok:=rootOK 31) (start:=416) rootSound rootSlice31x416Data (by decide +kernel)

private def rootSlice31x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x432 : Span (RootGoal 31) 432 448 :=
  checked (ok:=rootOK 31) (start:=432) rootSound rootSlice31x432Data (by decide +kernel)

private def rootSlice31x448Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,6,9],.low 1,.cycle [0,2,3],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice31x448 : Span (RootGoal 31) 448 464 :=
  checked (ok:=rootOK 31) (start:=448) rootSound rootSlice31x448Data (by decide +kernel)

private def rootSlice31x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x464 : Span (RootGoal 31) 464 480 :=
  checked (ok:=rootOK 31) (start:=464) rootSound rootSlice31x464Data (by decide +kernel)

private def rootSlice31x480Data : List RootWitness := [.low 0,.cycle [1,3,2,4],.cycle [1,3,2,4],.cycle [0,1,3,2],.cycle [0,3,6,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,5,10],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice31x480 : Span (RootGoal 31) 480 496 :=
  checked (ok:=rootOK 31) (start:=480) rootSound rootSlice31x480Data (by decide +kernel)

private def rootSlice31x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x496 : Span (RootGoal 31) 496 512 :=
  checked (ok:=rootOK 31) (start:=496) rootSound rootSlice31x496Data (by decide +kernel)

private def rootSlice31x512Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x512 : Span (RootGoal 31) 512 528 :=
  checked (ok:=rootOK 31) (start:=512) rootSound rootSlice31x512Data (by decide +kernel)

private def rootSlice31x528Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice31x528 : Span (RootGoal 31) 528 544 :=
  checked (ok:=rootOK 31) (start:=528) rootSound rootSlice31x528Data (by decide +kernel)

private def rootSlice31x544Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice31x544 : Span (RootGoal 31) 544 560 :=
  checked (ok:=rootOK 31) (start:=544) rootSound rootSlice31x544Data (by decide +kernel)

private def rootSlice31x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,4,5,10],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice31x560 : Span (RootGoal 31) 560 576 :=
  checked (ok:=rootOK 31) (start:=560) rootSound rootSlice31x560Data (by decide +kernel)

private def rootSlice31x576Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice31x576 : Span (RootGoal 31) 576 592 :=
  checked (ok:=rootOK 31) (start:=576) rootSound rootSlice31x576Data (by decide +kernel)

private def rootSlice31x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,6,9],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice31x592 : Span (RootGoal 31) 592 608 :=
  checked (ok:=rootOK 31) (start:=592) rootSound rootSlice31x592Data (by decide +kernel)

private def rootSlice31x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice31x608 : Span (RootGoal 31) 608 624 :=
  checked (ok:=rootOK 31) (start:=608) rootSound rootSlice31x608Data (by decide +kernel)

private def rootSlice31x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice31x624 : Span (RootGoal 31) 624 640 :=
  checked (ok:=rootOK 31) (start:=624) rootSound rootSlice31x624Data (by decide +kernel)

private def rootSlice31x640Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x640 : Span (RootGoal 31) 640 656 :=
  checked (ok:=rootOK 31) (start:=640) rootSound rootSlice31x640Data (by decide +kernel)

private def rootSlice31x656Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,4,5,10],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice31x656 : Span (RootGoal 31) 656 672 :=
  checked (ok:=rootOK 31) (start:=656) rootSound rootSlice31x656Data (by decide +kernel)

private def rootSlice31x672Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,3,2],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice31x672 : Span (RootGoal 31) 672 688 :=
  checked (ok:=rootOK 31) (start:=672) rootSound rootSlice31x672Data (by decide +kernel)

private def rootSlice31x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x688 : Span (RootGoal 31) 688 704 :=
  checked (ok:=rootOK 31) (start:=688) rootSound rootSlice31x688Data (by decide +kernel)

private def rootSlice31x704Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,4,3,2,8,12,10],.low 1,.low 2,.low 1,.cycle [0,2,3],.low 1,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice31x704 : Span (RootGoal 31) 704 720 :=
  checked (ok:=rootOK 31) (start:=704) rootSound rootSlice31x704Data (by decide +kernel)

private def rootSlice31x720Data : List RootWitness := [.low 0,.cycle [1,2,3,4],.cycle [1,2,3,4],.cycle [0,1,2],.cycle [0,3,6,9],.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5,10],.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x720 : Span (RootGoal 31) 720 736 :=
  checked (ok:=rootOK 31) (start:=720) rootSound rootSlice31x720Data (by decide +kernel)

private def rootSlice31x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice31x736 : Span (RootGoal 31) 736 752 :=
  checked (ok:=rootOK 31) (start:=736) rootSound rootSlice31x736Data (by decide +kernel)

private def rootSlice31x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x752 : Span (RootGoal 31) 752 768 :=
  checked (ok:=rootOK 31) (start:=752) rootSound rootSlice31x752Data (by decide +kernel)

private def rootSlice31x768Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x768 : Span (RootGoal 31) 768 784 :=
  checked (ok:=rootOK 31) (start:=768) rootSound rootSlice31x768Data (by decide +kernel)

private def rootSlice31x784Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,6,9],.low 1,.cycle [0,1,2],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice31x784 : Span (RootGoal 31) 784 800 :=
  checked (ok:=rootOK 31) (start:=784) rootSound rootSlice31x784Data (by decide +kernel)

private def rootSlice31x800Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,3,4,2,8,12,10],.low 1,.low 2,.low 1,.cycle [0,1,3],.low 1,.low 2,.low 1,.cycle [0,2,4],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice31x800 : Span (RootGoal 31) 800 816 :=
  checked (ok:=rootOK 31) (start:=800) rootSound rootSlice31x800Data (by decide +kernel)

private def rootSlice31x816Data : List RootWitness := [.low 0,.cycle [1,2,4,3],.cycle [1,2,4,3],.cycle [0,1,2],.cycle [0,3,6,9],.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.cycle [0,4,5,10],.cycle [0,1,2,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice31x816 : Span (RootGoal 31) 816 832 :=
  checked (ok:=rootOK 31) (start:=816) rootSound rootSlice31x816Data (by decide +kernel)

private def rootSlice31x832Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4,2],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice31x832 : Span (RootGoal 31) 832 848 :=
  checked (ok:=rootOK 31) (start:=832) rootSound rootSlice31x832Data (by decide +kernel)

private def rootSlice31x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice31x848 : Span (RootGoal 31) 848 864 :=
  checked (ok:=rootOK 31) (start:=848) rootSound rootSlice31x848Data (by decide +kernel)

private def rootSlice31x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice31x864 : Span (RootGoal 31) 864 880 :=
  checked (ok:=rootOK 31) (start:=864) rootSound rootSlice31x864Data (by decide +kernel)

private def rootSlice31x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice31x880 : Span (RootGoal 31) 880 896 :=
  checked (ok:=rootOK 31) (start:=880) rootSound rootSlice31x880Data (by decide +kernel)

private def rootSlice31x896Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice31x896 : Span (RootGoal 31) 896 912 :=
  checked (ok:=rootOK 31) (start:=896) rootSound rootSlice31x896Data (by decide +kernel)

private def rootSlice31x912Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice31x912 : Span (RootGoal 31) 912 928 :=
  checked (ok:=rootOK 31) (start:=912) rootSound rootSlice31x912Data (by decide +kernel)

private def rootSlice31x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice31x928 : Span (RootGoal 31) 928 944 :=
  checked (ok:=rootOK 31) (start:=928) rootSound rootSlice31x928Data (by decide +kernel)

private def rootSlice31x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x944 : Span (RootGoal 31) 944 960 :=
  checked (ok:=rootOK 31) (start:=944) rootSound rootSlice31x944Data (by decide +kernel)

private def rootSlice31x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice31x960 : Span (RootGoal 31) 960 976 :=
  checked (ok:=rootOK 31) (start:=960) rootSound rootSlice31x960Data (by decide +kernel)

private def rootSlice31x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x976 : Span (RootGoal 31) 976 992 :=
  checked (ok:=rootOK 31) (start:=976) rootSound rootSlice31x976Data (by decide +kernel)

private def rootSlice31x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice31x992 : Span (RootGoal 31) 992 1008 :=
  checked (ok:=rootOK 31) (start:=992) rootSound rootSlice31x992Data (by decide +kernel)

private def rootSlice31x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice31x1008 : Span (RootGoal 31) 1008 1024 :=
  checked (ok:=rootOK 31) (start:=1008) rootSound rootSlice31x1008Data (by decide +kernel)

private theorem rootRow31 : RootRow 31 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice31x0 rootSlice31x16) (splice 48 rootSlice31x32 rootSlice31x48)) (splice 96 (splice 80 rootSlice31x64 rootSlice31x80) (splice 112 rootSlice31x96 rootSlice31x112))) (splice 192 (splice 160 (splice 144 rootSlice31x128 rootSlice31x144) (splice 176 rootSlice31x160 rootSlice31x176)) (splice 224 (splice 208 rootSlice31x192 rootSlice31x208) (splice 240 rootSlice31x224 rootSlice31x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice31x256 rootSlice31x272) (splice 304 rootSlice31x288 rootSlice31x304)) (splice 352 (splice 336 rootSlice31x320 rootSlice31x336) (splice 368 rootSlice31x352 rootSlice31x368))) (splice 448 (splice 416 (splice 400 rootSlice31x384 rootSlice31x400) (splice 432 rootSlice31x416 rootSlice31x432)) (splice 480 (splice 464 rootSlice31x448 rootSlice31x464) (splice 496 rootSlice31x480 rootSlice31x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice31x512 rootSlice31x528) (splice 560 rootSlice31x544 rootSlice31x560)) (splice 608 (splice 592 rootSlice31x576 rootSlice31x592) (splice 624 rootSlice31x608 rootSlice31x624))) (splice 704 (splice 672 (splice 656 rootSlice31x640 rootSlice31x656) (splice 688 rootSlice31x672 rootSlice31x688)) (splice 736 (splice 720 rootSlice31x704 rootSlice31x720) (splice 752 rootSlice31x736 rootSlice31x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice31x768 rootSlice31x784) (splice 816 rootSlice31x800 rootSlice31x816)) (splice 864 (splice 848 rootSlice31x832 rootSlice31x848) (splice 880 rootSlice31x864 rootSlice31x880))) (splice 960 (splice 928 (splice 912 rootSlice31x896 rootSlice31x912) (splice 944 rootSlice31x928 rootSlice31x944)) (splice 992 (splice 976 rootSlice31x960 rootSlice31x976) (splice 1008 rootSlice31x992 rootSlice31x1008))))))

private def rootSlice32x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x0 : Span (RootGoal 32) 0 16 :=
  checked (ok:=rootOK 32) (start:=0) rootSound rootSlice32x0Data (by decide +kernel)

private def rootSlice32x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice32x16 : Span (RootGoal 32) 16 32 :=
  checked (ok:=rootOK 32) (start:=16) rootSound rootSlice32x16Data (by decide +kernel)

private def rootSlice32x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice32x32 : Span (RootGoal 32) 32 48 :=
  checked (ok:=rootOK 32) (start:=32) rootSound rootSlice32x32Data (by decide +kernel)

private def rootSlice32x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice32x48 : Span (RootGoal 32) 48 64 :=
  checked (ok:=rootOK 32) (start:=48) rootSound rootSlice32x48Data (by decide +kernel)

private def rootSlice32x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice32x64 : Span (RootGoal 32) 64 80 :=
  checked (ok:=rootOK 32) (start:=64) rootSound rootSlice32x64Data (by decide +kernel)

private def rootSlice32x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice32x80 : Span (RootGoal 32) 80 96 :=
  checked (ok:=rootOK 32) (start:=80) rootSound rootSlice32x80Data (by decide +kernel)

private def rootSlice32x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice32x96 : Span (RootGoal 32) 96 112 :=
  checked (ok:=rootOK 32) (start:=96) rootSound rootSlice32x96Data (by decide +kernel)

private def rootSlice32x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice32x112 : Span (RootGoal 32) 112 128 :=
  checked (ok:=rootOK 32) (start:=112) rootSound rootSlice32x112Data (by decide +kernel)

private def rootSlice32x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x128 : Span (RootGoal 32) 128 144 :=
  checked (ok:=rootOK 32) (start:=128) rootSound rootSlice32x128Data (by decide +kernel)

private def rootSlice32x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice32x144 : Span (RootGoal 32) 144 160 :=
  checked (ok:=rootOK 32) (start:=144) rootSound rootSlice32x144Data (by decide +kernel)

private def rootSlice32x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice32x160 : Span (RootGoal 32) 160 176 :=
  checked (ok:=rootOK 32) (start:=160) rootSound rootSlice32x160Data (by decide +kernel)

private def rootSlice32x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice32x176 : Span (RootGoal 32) 176 192 :=
  checked (ok:=rootOK 32) (start:=176) rootSound rootSlice32x176Data (by decide +kernel)

private def rootSlice32x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice32x192 : Span (RootGoal 32) 192 208 :=
  checked (ok:=rootOK 32) (start:=192) rootSound rootSlice32x192Data (by decide +kernel)

private def rootSlice32x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [0,3,2,1,5,11,9,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x208 : Span (RootGoal 32) 208 224 :=
  checked (ok:=rootOK 32) (start:=208) rootSound rootSlice32x208Data (by decide +kernel)

private def rootSlice32x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,3,1,5,11,9,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice32x224 : Span (RootGoal 32) 224 240 :=
  checked (ok:=rootOK 32) (start:=224) rootSound rootSlice32x224Data (by decide +kernel)

private def rootSlice32x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x240 : Span (RootGoal 32) 240 256 :=
  checked (ok:=rootOK 32) (start:=240) rootSound rootSlice32x240Data (by decide +kernel)

private def rootSlice32x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x256 : Span (RootGoal 32) 256 272 :=
  checked (ok:=rootOK 32) (start:=256) rootSound rootSlice32x256Data (by decide +kernel)

private def rootSlice32x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3,.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice32x272 : Span (RootGoal 32) 272 288 :=
  checked (ok:=rootOK 32) (start:=272) rootSound rootSlice32x272Data (by decide +kernel)

private def rootSlice32x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice32x288 : Span (RootGoal 32) 288 304 :=
  checked (ok:=rootOK 32) (start:=288) rootSound rootSlice32x288Data (by decide +kernel)

private def rootSlice32x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [0,3,1,2,7,12,9,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice32x304 : Span (RootGoal 32) 304 320 :=
  checked (ok:=rootOK 32) (start:=304) rootSound rootSlice32x304Data (by decide +kernel)

private def rootSlice32x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice32x320 : Span (RootGoal 32) 320 336 :=
  checked (ok:=rootOK 32) (start:=320) rootSound rootSlice32x320Data (by decide +kernel)

private def rootSlice32x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3,.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice32x336 : Span (RootGoal 32) 336 352 :=
  checked (ok:=rootOK 32) (start:=336) rootSound rootSlice32x336Data (by decide +kernel)

private def rootSlice32x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,4,1,3,8,10,6],.cycle [0,1,3],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice32x352 : Span (RootGoal 32) 352 368 :=
  checked (ok:=rootOK 32) (start:=352) rootSound rootSlice32x352Data (by decide +kernel)

private def rootSlice32x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice32x368 : Span (RootGoal 32) 368 384 :=
  checked (ok:=rootOK 32) (start:=368) rootSound rootSlice32x368Data (by decide +kernel)

private def rootSlice32x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x384 : Span (RootGoal 32) 384 400 :=
  checked (ok:=rootOK 32) (start:=384) rootSound rootSlice32x384Data (by decide +kernel)

private def rootSlice32x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,2,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice32x400 : Span (RootGoal 32) 400 416 :=
  checked (ok:=rootOK 32) (start:=400) rootSound rootSlice32x400Data (by decide +kernel)

private def rootSlice32x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,5,6],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice32x416 : Span (RootGoal 32) 416 432 :=
  checked (ok:=rootOK 32) (start:=416) rootSound rootSlice32x416Data (by decide +kernel)

private def rootSlice32x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x432 : Span (RootGoal 32) 432 448 :=
  checked (ok:=rootOK 32) (start:=432) rootSound rootSlice32x432Data (by decide +kernel)

private def rootSlice32x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5,6],.low 1,.cycle [0,2,3],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice32x448 : Span (RootGoal 32) 448 464 :=
  checked (ok:=rootOK 32) (start:=448) rootSound rootSlice32x448Data (by decide +kernel)

private def rootSlice32x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x464 : Span (RootGoal 32) 464 480 :=
  checked (ok:=rootOK 32) (start:=464) rootSound rootSlice32x464Data (by decide +kernel)

private def rootSlice32x480Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,3,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice32x480 : Span (RootGoal 32) 480 496 :=
  checked (ok:=rootOK 32) (start:=480) rootSound rootSlice32x480Data (by decide +kernel)

private def rootSlice32x496Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x496 : Span (RootGoal 32) 496 512 :=
  checked (ok:=rootOK 32) (start:=496) rootSound rootSlice32x496Data (by decide +kernel)

private def rootSlice32x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x512 : Span (RootGoal 32) 512 528 :=
  checked (ok:=rootOK 32) (start:=512) rootSound rootSlice32x512Data (by decide +kernel)

private def rootSlice32x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice32x528 : Span (RootGoal 32) 528 544 :=
  checked (ok:=rootOK 32) (start:=528) rootSound rootSlice32x528Data (by decide +kernel)

private def rootSlice32x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice32x544 : Span (RootGoal 32) 544 560 :=
  checked (ok:=rootOK 32) (start:=544) rootSound rootSlice32x544Data (by decide +kernel)

private def rootSlice32x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,7,12,9,11,5,6],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice32x560 : Span (RootGoal 32) 560 576 :=
  checked (ok:=rootOK 32) (start:=560) rootSound rootSlice32x560Data (by decide +kernel)

private def rootSlice32x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice32x576 : Span (RootGoal 32) 576 592 :=
  checked (ok:=rootOK 32) (start:=576) rootSound rootSlice32x576Data (by decide +kernel)

private def rootSlice32x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,1,4,3,8,10,6],.cycle [0,1,2],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice32x592 : Span (RootGoal 32) 592 608 :=
  checked (ok:=rootOK 32) (start:=592) rootSound rootSlice32x592Data (by decide +kernel)

private def rootSlice32x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice32x608 : Span (RootGoal 32) 608 624 :=
  checked (ok:=rootOK 32) (start:=608) rootSound rootSlice32x608Data (by decide +kernel)

private def rootSlice32x624Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice32x624 : Span (RootGoal 32) 624 640 :=
  checked (ok:=rootOK 32) (start:=624) rootSound rootSlice32x624Data (by decide +kernel)

private def rootSlice32x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x640 : Span (RootGoal 32) 640 656 :=
  checked (ok:=rootOK 32) (start:=640) rootSound rootSlice32x640Data (by decide +kernel)

private def rootSlice32x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,5,6],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice32x656 : Span (RootGoal 32) 656 672 :=
  checked (ok:=rootOK 32) (start:=656) rootSound rootSlice32x656Data (by decide +kernel)

private def rootSlice32x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.cycle [0,1,3,2],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice32x672 : Span (RootGoal 32) 672 688 :=
  checked (ok:=rootOK 32) (start:=672) rootSound rootSlice32x672Data (by decide +kernel)

private def rootSlice32x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x688 : Span (RootGoal 32) 688 704 :=
  checked (ok:=rootOK 32) (start:=688) rootSound rootSlice32x688Data (by decide +kernel)

private def rootSlice32x704Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5,6],.low 0,.low 2,.low 1,.cycle [0,2,3],.low 0,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice32x704 : Span (RootGoal 32) 704 720 :=
  checked (ok:=rootOK 32) (start:=704) rootSound rootSlice32x704Data (by decide +kernel)

private def rootSlice32x720Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x720 : Span (RootGoal 32) 720 736 :=
  checked (ok:=rootOK 32) (start:=720) rootSound rootSlice32x720Data (by decide +kernel)

private def rootSlice32x736Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice32x736 : Span (RootGoal 32) 736 752 :=
  checked (ok:=rootOK 32) (start:=736) rootSound rootSlice32x736Data (by decide +kernel)

private def rootSlice32x752Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x752 : Span (RootGoal 32) 752 768 :=
  checked (ok:=rootOK 32) (start:=752) rootSound rootSlice32x752Data (by decide +kernel)

private def rootSlice32x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x768 : Span (RootGoal 32) 768 784 :=
  checked (ok:=rootOK 32) (start:=768) rootSound rootSlice32x768Data (by decide +kernel)

private def rootSlice32x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5,6],.low 1,.cycle [0,1,2],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice32x784 : Span (RootGoal 32) 784 800 :=
  checked (ok:=rootOK 32) (start:=784) rootSound rootSlice32x784Data (by decide +kernel)

private def rootSlice32x800Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5,6],.low 0,.low 2,.low 1,.cycle [0,1,3],.low 0,.low 2,.low 1,.cycle [0,2,4],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice32x800 : Span (RootGoal 32) 800 816 :=
  checked (ok:=rootOK 32) (start:=800) rootSound rootSlice32x800Data (by decide +kernel)

private def rootSlice32x816Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.low 0,.cycle [0,1,2,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice32x816 : Span (RootGoal 32) 816 832 :=
  checked (ok:=rootOK 32) (start:=816) rootSound rootSlice32x816Data (by decide +kernel)

private def rootSlice32x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,4,2],.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice32x832 : Span (RootGoal 32) 832 848 :=
  checked (ok:=rootOK 32) (start:=832) rootSound rootSlice32x832Data (by decide +kernel)

private def rootSlice32x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice32x848 : Span (RootGoal 32) 848 864 :=
  checked (ok:=rootOK 32) (start:=848) rootSound rootSlice32x848Data (by decide +kernel)

private def rootSlice32x864Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice32x864 : Span (RootGoal 32) 864 880 :=
  checked (ok:=rootOK 32) (start:=864) rootSound rootSlice32x864Data (by decide +kernel)

private def rootSlice32x880Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice32x880 : Span (RootGoal 32) 880 896 :=
  checked (ok:=rootOK 32) (start:=880) rootSound rootSlice32x880Data (by decide +kernel)

private def rootSlice32x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice32x896 : Span (RootGoal 32) 896 912 :=
  checked (ok:=rootOK 32) (start:=896) rootSound rootSlice32x896Data (by decide +kernel)

private def rootSlice32x912Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice32x912 : Span (RootGoal 32) 912 928 :=
  checked (ok:=rootOK 32) (start:=912) rootSound rootSlice32x912Data (by decide +kernel)

private def rootSlice32x928Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice32x928 : Span (RootGoal 32) 928 944 :=
  checked (ok:=rootOK 32) (start:=928) rootSound rootSlice32x928Data (by decide +kernel)

private def rootSlice32x944Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x944 : Span (RootGoal 32) 944 960 :=
  checked (ok:=rootOK 32) (start:=944) rootSound rootSlice32x944Data (by decide +kernel)

private def rootSlice32x960Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice32x960 : Span (RootGoal 32) 960 976 :=
  checked (ok:=rootOK 32) (start:=960) rootSound rootSlice32x960Data (by decide +kernel)

private def rootSlice32x976Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x976 : Span (RootGoal 32) 976 992 :=
  checked (ok:=rootOK 32) (start:=976) rootSound rootSlice32x976Data (by decide +kernel)

private def rootSlice32x992Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice32x992 : Span (RootGoal 32) 992 1008 :=
  checked (ok:=rootOK 32) (start:=992) rootSound rootSlice32x992Data (by decide +kernel)

private def rootSlice32x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice32x1008 : Span (RootGoal 32) 1008 1024 :=
  checked (ok:=rootOK 32) (start:=1008) rootSound rootSlice32x1008Data (by decide +kernel)

private theorem rootRow32 : RootRow 32 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice32x0 rootSlice32x16) (splice 48 rootSlice32x32 rootSlice32x48)) (splice 96 (splice 80 rootSlice32x64 rootSlice32x80) (splice 112 rootSlice32x96 rootSlice32x112))) (splice 192 (splice 160 (splice 144 rootSlice32x128 rootSlice32x144) (splice 176 rootSlice32x160 rootSlice32x176)) (splice 224 (splice 208 rootSlice32x192 rootSlice32x208) (splice 240 rootSlice32x224 rootSlice32x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice32x256 rootSlice32x272) (splice 304 rootSlice32x288 rootSlice32x304)) (splice 352 (splice 336 rootSlice32x320 rootSlice32x336) (splice 368 rootSlice32x352 rootSlice32x368))) (splice 448 (splice 416 (splice 400 rootSlice32x384 rootSlice32x400) (splice 432 rootSlice32x416 rootSlice32x432)) (splice 480 (splice 464 rootSlice32x448 rootSlice32x464) (splice 496 rootSlice32x480 rootSlice32x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice32x512 rootSlice32x528) (splice 560 rootSlice32x544 rootSlice32x560)) (splice 608 (splice 592 rootSlice32x576 rootSlice32x592) (splice 624 rootSlice32x608 rootSlice32x624))) (splice 704 (splice 672 (splice 656 rootSlice32x640 rootSlice32x656) (splice 688 rootSlice32x672 rootSlice32x688)) (splice 736 (splice 720 rootSlice32x704 rootSlice32x720) (splice 752 rootSlice32x736 rootSlice32x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice32x768 rootSlice32x784) (splice 816 rootSlice32x800 rootSlice32x816)) (splice 864 (splice 848 rootSlice32x832 rootSlice32x848) (splice 880 rootSlice32x864 rootSlice32x880))) (splice 960 (splice 928 (splice 912 rootSlice32x896 rootSlice32x912) (splice 944 rootSlice32x928 rootSlice32x944)) (splice 992 (splice 976 rootSlice32x960 rootSlice32x976) (splice 1008 rootSlice32x992 rootSlice32x1008))))))

theorem rootGroup30 : Span RootRow 30 33 :=
  (splice 31 (rowUnit 30 rootRow30) (splice 32 (rowUnit 31 rootRow31) (rowUnit 32 rootRow32)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
