import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice15x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice15x0 : Span (RootGoal 15) 0 16 :=
  checked (ok:=rootOK 15) (start:=0) rootSound rootSlice15x0Data (by decide +kernel)

private def rootSlice15x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice15x16 : Span (RootGoal 15) 16 32 :=
  checked (ok:=rootOK 15) (start:=16) rootSound rootSlice15x16Data (by decide +kernel)

private def rootSlice15x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice15x32 : Span (RootGoal 15) 32 48 :=
  checked (ok:=rootOK 15) (start:=32) rootSound rootSlice15x32Data (by decide +kernel)

private def rootSlice15x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice15x48 : Span (RootGoal 15) 48 64 :=
  checked (ok:=rootOK 15) (start:=48) rootSound rootSlice15x48Data (by decide +kernel)

private def rootSlice15x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice15x64 : Span (RootGoal 15) 64 80 :=
  checked (ok:=rootOK 15) (start:=64) rootSound rootSlice15x64Data (by decide +kernel)

private def rootSlice15x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice15x80 : Span (RootGoal 15) 80 96 :=
  checked (ok:=rootOK 15) (start:=80) rootSound rootSlice15x80Data (by decide +kernel)

private def rootSlice15x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice15x96 : Span (RootGoal 15) 96 112 :=
  checked (ok:=rootOK 15) (start:=96) rootSound rootSlice15x96Data (by decide +kernel)

private def rootSlice15x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,2]]
private theorem rootSlice15x112 : Span (RootGoal 15) 112 128 :=
  checked (ok:=rootOK 15) (start:=112) rootSound rootSlice15x112Data (by decide +kernel)

private def rootSlice15x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice15x128 : Span (RootGoal 15) 128 144 :=
  checked (ok:=rootOK 15) (start:=128) rootSound rootSlice15x128Data (by decide +kernel)

private def rootSlice15x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice15x144 : Span (RootGoal 15) 144 160 :=
  checked (ok:=rootOK 15) (start:=144) rootSound rootSlice15x144Data (by decide +kernel)

private def rootSlice15x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice15x160 : Span (RootGoal 15) 160 176 :=
  checked (ok:=rootOK 15) (start:=160) rootSound rootSlice15x160Data (by decide +kernel)

private def rootSlice15x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice15x176 : Span (RootGoal 15) 176 192 :=
  checked (ok:=rootOK 15) (start:=176) rootSound rootSlice15x176Data (by decide +kernel)

private def rootSlice15x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice15x192 : Span (RootGoal 15) 192 208 :=
  checked (ok:=rootOK 15) (start:=192) rootSound rootSlice15x192Data (by decide +kernel)

private def rootSlice15x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x208 : Span (RootGoal 15) 208 224 :=
  checked (ok:=rootOK 15) (start:=208) rootSound rootSlice15x208Data (by decide +kernel)

private def rootSlice15x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,3,9],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice15x224 : Span (RootGoal 15) 224 240 :=
  checked (ok:=rootOK 15) (start:=224) rootSound rootSlice15x224Data (by decide +kernel)

private def rootSlice15x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x240 : Span (RootGoal 15) 240 256 :=
  checked (ok:=rootOK 15) (start:=240) rootSound rootSlice15x240Data (by decide +kernel)

private def rootSlice15x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice15x256 : Span (RootGoal 15) 256 272 :=
  checked (ok:=rootOK 15) (start:=256) rootSound rootSlice15x256Data (by decide +kernel)

private def rootSlice15x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice15x272 : Span (RootGoal 15) 272 288 :=
  checked (ok:=rootOK 15) (start:=272) rootSound rootSlice15x272Data (by decide +kernel)

private def rootSlice15x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice15x288 : Span (RootGoal 15) 288 304 :=
  checked (ok:=rootOK 15) (start:=288) rootSound rootSlice15x288Data (by decide +kernel)

private def rootSlice15x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice15x304 : Span (RootGoal 15) 304 320 :=
  checked (ok:=rootOK 15) (start:=304) rootSound rootSlice15x304Data (by decide +kernel)

private def rootSlice15x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice15x320 : Span (RootGoal 15) 320 336 :=
  checked (ok:=rootOK 15) (start:=320) rootSound rootSlice15x320Data (by decide +kernel)

private def rootSlice15x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice15x336 : Span (RootGoal 15) 336 352 :=
  checked (ok:=rootOK 15) (start:=336) rootSound rootSlice15x336Data (by decide +kernel)

private def rootSlice15x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice15x352 : Span (RootGoal 15) 352 368 :=
  checked (ok:=rootOK 15) (start:=352) rootSound rootSlice15x352Data (by decide +kernel)

private def rootSlice15x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice15x368 : Span (RootGoal 15) 368 384 :=
  checked (ok:=rootOK 15) (start:=368) rootSound rootSlice15x368Data (by decide +kernel)

private def rootSlice15x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,9],.low 1,.cycle [0,2,3]]
private theorem rootSlice15x384 : Span (RootGoal 15) 384 400 :=
  checked (ok:=rootOK 15) (start:=384) rootSound rootSlice15x384Data (by decide +kernel)

private def rootSlice15x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x400 : Span (RootGoal 15) 400 416 :=
  checked (ok:=rootOK 15) (start:=400) rootSound rootSlice15x400Data (by decide +kernel)

private def rootSlice15x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,7,5],.cycle [0,1,3,9],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice15x416 : Span (RootGoal 15) 416 432 :=
  checked (ok:=rootOK 15) (start:=416) rootSound rootSlice15x416Data (by decide +kernel)

private def rootSlice15x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x432 : Span (RootGoal 15) 432 448 :=
  checked (ok:=rootOK 15) (start:=432) rootSound rootSlice15x432Data (by decide +kernel)

private def rootSlice15x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,2,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice15x448 : Span (RootGoal 15) 448 464 :=
  checked (ok:=rootOK 15) (start:=448) rootSound rootSlice15x448Data (by decide +kernel)

private def rootSlice15x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x464 : Span (RootGoal 15) 464 480 :=
  checked (ok:=rootOK 15) (start:=464) rootSound rootSlice15x464Data (by decide +kernel)

private def rootSlice15x480Data : List RootWitness := [.low 0,.cycle [0,1,3,9],.cycle [0,2,3,9],.cycle [0,1,3,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,7,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice15x480 : Span (RootGoal 15) 480 496 :=
  checked (ok:=rootOK 15) (start:=480) rootSound rootSlice15x480Data (by decide +kernel)

private def rootSlice15x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x496 : Span (RootGoal 15) 496 512 :=
  checked (ok:=rootOK 15) (start:=496) rootSound rootSlice15x496Data (by decide +kernel)

private def rootSlice15x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice15x512 : Span (RootGoal 15) 512 528 :=
  checked (ok:=rootOK 15) (start:=512) rootSound rootSlice15x512Data (by decide +kernel)

private def rootSlice15x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice15x528 : Span (RootGoal 15) 528 544 :=
  checked (ok:=rootOK 15) (start:=528) rootSound rootSlice15x528Data (by decide +kernel)

private def rootSlice15x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice15x544 : Span (RootGoal 15) 544 560 :=
  checked (ok:=rootOK 15) (start:=544) rootSound rootSlice15x544Data (by decide +kernel)

private def rootSlice15x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [1,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice15x560 : Span (RootGoal 15) 560 576 :=
  checked (ok:=rootOK 15) (start:=560) rootSound rootSlice15x560Data (by decide +kernel)

private def rootSlice15x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice15x576 : Span (RootGoal 15) 576 592 :=
  checked (ok:=rootOK 15) (start:=576) rootSound rootSlice15x576Data (by decide +kernel)

private def rootSlice15x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice15x592 : Span (RootGoal 15) 592 608 :=
  checked (ok:=rootOK 15) (start:=592) rootSound rootSlice15x592Data (by decide +kernel)

private def rootSlice15x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice15x608 : Span (RootGoal 15) 608 624 :=
  checked (ok:=rootOK 15) (start:=608) rootSound rootSlice15x608Data (by decide +kernel)

private def rootSlice15x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,2],.low 2,.low 2,.cycle [1,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice15x624 : Span (RootGoal 15) 624 640 :=
  checked (ok:=rootOK 15) (start:=624) rootSound rootSlice15x624Data (by decide +kernel)

private def rootSlice15x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,6,9],.low 1,.low 2,.low 1,.cycle [0,2,3]]
private theorem rootSlice15x640 : Span (RootGoal 15) 640 656 :=
  checked (ok:=rootOK 15) (start:=640) rootSound rootSlice15x640Data (by decide +kernel)

private def rootSlice15x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x656 : Span (RootGoal 15) 656 672 :=
  checked (ok:=rootOK 15) (start:=656) rootSound rootSlice15x656Data (by decide +kernel)

private def rootSlice15x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,3,2],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice15x672 : Span (RootGoal 15) 672 688 :=
  checked (ok:=rootOK 15) (start:=672) rootSound rootSlice15x672Data (by decide +kernel)

private def rootSlice15x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x688 : Span (RootGoal 15) 688 704 :=
  checked (ok:=rootOK 15) (start:=688) rootSound rootSlice15x688Data (by decide +kernel)

private def rootSlice15x704Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,3,9],.cycle [0,1,6,9],.low 2,.low 2,.cycle [0,2,3],.cycle [0,2,3],.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice15x704 : Span (RootGoal 15) 704 720 :=
  checked (ok:=rootOK 15) (start:=704) rootSound rootSlice15x704Data (by decide +kernel)

private def rootSlice15x720Data : List RootWitness := [.low 0,.cycle [1,2,8],.cycle [1,2,8],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,8],.cycle [0,1,4],.cycle [1,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x720 : Span (RootGoal 15) 720 736 :=
  checked (ok:=rootOK 15) (start:=720) rootSound rootSlice15x720Data (by decide +kernel)

private def rootSlice15x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice15x736 : Span (RootGoal 15) 736 752 :=
  checked (ok:=rootOK 15) (start:=736) rootSound rootSlice15x736Data (by decide +kernel)

private def rootSlice15x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x752 : Span (RootGoal 15) 752 768 :=
  checked (ok:=rootOK 15) (start:=752) rootSound rootSlice15x752Data (by decide +kernel)

private def rootSlice15x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,3,9],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,2,4]]
private theorem rootSlice15x768 : Span (RootGoal 15) 768 784 :=
  checked (ok:=rootOK 15) (start:=768) rootSound rootSlice15x768Data (by decide +kernel)

private def rootSlice15x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice15x784 : Span (RootGoal 15) 784 800 :=
  checked (ok:=rootOK 15) (start:=784) rootSound rootSlice15x784Data (by decide +kernel)

private def rootSlice15x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8,5],.cycle [0,1,3,9],.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,2,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice15x800 : Span (RootGoal 15) 800 816 :=
  checked (ok:=rootOK 15) (start:=800) rootSound rootSlice15x800Data (by decide +kernel)

private def rootSlice15x816Data : List RootWitness := [.low 0,.cycle [1,2,8],.cycle [1,2,8],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,8],.cycle [1,2,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice15x816 : Span (RootGoal 15) 816 832 :=
  checked (ok:=rootOK 15) (start:=816) rootSound rootSlice15x816Data (by decide +kernel)

private def rootSlice15x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,3,9],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice15x832 : Span (RootGoal 15) 832 848 :=
  checked (ok:=rootOK 15) (start:=832) rootSound rootSlice15x832Data (by decide +kernel)

private def rootSlice15x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice15x848 : Span (RootGoal 15) 848 864 :=
  checked (ok:=rootOK 15) (start:=848) rootSound rootSlice15x848Data (by decide +kernel)

private def rootSlice15x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice15x864 : Span (RootGoal 15) 864 880 :=
  checked (ok:=rootOK 15) (start:=864) rootSound rootSlice15x864Data (by decide +kernel)

private def rootSlice15x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice15x880 : Span (RootGoal 15) 880 896 :=
  checked (ok:=rootOK 15) (start:=880) rootSound rootSlice15x880Data (by decide +kernel)

private def rootSlice15x896Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,3,9],.low 1,.cycle [0,2,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice15x896 : Span (RootGoal 15) 896 912 :=
  checked (ok:=rootOK 15) (start:=896) rootSound rootSlice15x896Data (by decide +kernel)

private def rootSlice15x912Data : List RootWitness := [.low 0,.cycle [1,2,8],.cycle [1,2,8],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,8],.cycle [1,2,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x912 : Span (RootGoal 15) 912 928 :=
  checked (ok:=rootOK 15) (start:=912) rootSound rootSlice15x912Data (by decide +kernel)

private def rootSlice15x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice15x928 : Span (RootGoal 15) 928 944 :=
  checked (ok:=rootOK 15) (start:=928) rootSound rootSlice15x928Data (by decide +kernel)

private def rootSlice15x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x944 : Span (RootGoal 15) 944 960 :=
  checked (ok:=rootOK 15) (start:=944) rootSound rootSlice15x944Data (by decide +kernel)

private def rootSlice15x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,2,3],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice15x960 : Span (RootGoal 15) 960 976 :=
  checked (ok:=rootOK 15) (start:=960) rootSound rootSlice15x960Data (by decide +kernel)

private def rootSlice15x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x976 : Span (RootGoal 15) 976 992 :=
  checked (ok:=rootOK 15) (start:=976) rootSound rootSlice15x976Data (by decide +kernel)

private def rootSlice15x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice15x992 : Span (RootGoal 15) 992 1008 :=
  checked (ok:=rootOK 15) (start:=992) rootSound rootSlice15x992Data (by decide +kernel)

private def rootSlice15x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice15x1008 : Span (RootGoal 15) 1008 1024 :=
  checked (ok:=rootOK 15) (start:=1008) rootSound rootSlice15x1008Data (by decide +kernel)

private theorem rootRow15 : RootRow 15 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice15x0 rootSlice15x16) (splice 48 rootSlice15x32 rootSlice15x48)) (splice 96 (splice 80 rootSlice15x64 rootSlice15x80) (splice 112 rootSlice15x96 rootSlice15x112))) (splice 192 (splice 160 (splice 144 rootSlice15x128 rootSlice15x144) (splice 176 rootSlice15x160 rootSlice15x176)) (splice 224 (splice 208 rootSlice15x192 rootSlice15x208) (splice 240 rootSlice15x224 rootSlice15x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice15x256 rootSlice15x272) (splice 304 rootSlice15x288 rootSlice15x304)) (splice 352 (splice 336 rootSlice15x320 rootSlice15x336) (splice 368 rootSlice15x352 rootSlice15x368))) (splice 448 (splice 416 (splice 400 rootSlice15x384 rootSlice15x400) (splice 432 rootSlice15x416 rootSlice15x432)) (splice 480 (splice 464 rootSlice15x448 rootSlice15x464) (splice 496 rootSlice15x480 rootSlice15x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice15x512 rootSlice15x528) (splice 560 rootSlice15x544 rootSlice15x560)) (splice 608 (splice 592 rootSlice15x576 rootSlice15x592) (splice 624 rootSlice15x608 rootSlice15x624))) (splice 704 (splice 672 (splice 656 rootSlice15x640 rootSlice15x656) (splice 688 rootSlice15x672 rootSlice15x688)) (splice 736 (splice 720 rootSlice15x704 rootSlice15x720) (splice 752 rootSlice15x736 rootSlice15x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice15x768 rootSlice15x784) (splice 816 rootSlice15x800 rootSlice15x816)) (splice 864 (splice 848 rootSlice15x832 rootSlice15x848) (splice 880 rootSlice15x864 rootSlice15x880))) (splice 960 (splice 928 (splice 912 rootSlice15x896 rootSlice15x912) (splice 944 rootSlice15x928 rootSlice15x944)) (splice 992 (splice 976 rootSlice15x960 rootSlice15x976) (splice 1008 rootSlice15x992 rootSlice15x1008))))))

private def rootSlice16x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x0 : Span (RootGoal 16) 0 16 :=
  checked (ok:=rootOK 16) (start:=0) rootSound rootSlice16x0Data (by decide +kernel)

private def rootSlice16x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice16x16 : Span (RootGoal 16) 16 32 :=
  checked (ok:=rootOK 16) (start:=16) rootSound rootSlice16x16Data (by decide +kernel)

private def rootSlice16x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice16x32 : Span (RootGoal 16) 32 48 :=
  checked (ok:=rootOK 16) (start:=32) rootSound rootSlice16x32Data (by decide +kernel)

private def rootSlice16x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice16x48 : Span (RootGoal 16) 48 64 :=
  checked (ok:=rootOK 16) (start:=48) rootSound rootSlice16x48Data (by decide +kernel)

private def rootSlice16x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice16x64 : Span (RootGoal 16) 64 80 :=
  checked (ok:=rootOK 16) (start:=64) rootSound rootSlice16x64Data (by decide +kernel)

private def rootSlice16x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice16x80 : Span (RootGoal 16) 80 96 :=
  checked (ok:=rootOK 16) (start:=80) rootSound rootSlice16x80Data (by decide +kernel)

private def rootSlice16x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice16x96 : Span (RootGoal 16) 96 112 :=
  checked (ok:=rootOK 16) (start:=96) rootSound rootSlice16x96Data (by decide +kernel)

private def rootSlice16x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice16x112 : Span (RootGoal 16) 112 128 :=
  checked (ok:=rootOK 16) (start:=112) rootSound rootSlice16x112Data (by decide +kernel)

private def rootSlice16x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x128 : Span (RootGoal 16) 128 144 :=
  checked (ok:=rootOK 16) (start:=128) rootSound rootSlice16x128Data (by decide +kernel)

private def rootSlice16x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice16x144 : Span (RootGoal 16) 144 160 :=
  checked (ok:=rootOK 16) (start:=144) rootSound rootSlice16x144Data (by decide +kernel)

private def rootSlice16x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice16x160 : Span (RootGoal 16) 160 176 :=
  checked (ok:=rootOK 16) (start:=160) rootSound rootSlice16x160Data (by decide +kernel)

private def rootSlice16x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice16x176 : Span (RootGoal 16) 176 192 :=
  checked (ok:=rootOK 16) (start:=176) rootSound rootSlice16x176Data (by decide +kernel)

private def rootSlice16x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice16x192 : Span (RootGoal 16) 192 208 :=
  checked (ok:=rootOK 16) (start:=192) rootSound rootSlice16x192Data (by decide +kernel)

private def rootSlice16x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [1,4,9,6],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x208 : Span (RootGoal 16) 208 224 :=
  checked (ok:=rootOK 16) (start:=208) rootSound rootSlice16x208Data (by decide +kernel)

private def rootSlice16x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,7,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice16x224 : Span (RootGoal 16) 224 240 :=
  checked (ok:=rootOK 16) (start:=224) rootSound rootSlice16x224Data (by decide +kernel)

private def rootSlice16x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x240 : Span (RootGoal 16) 240 256 :=
  checked (ok:=rootOK 16) (start:=240) rootSound rootSlice16x240Data (by decide +kernel)

private def rootSlice16x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x256 : Span (RootGoal 16) 256 272 :=
  checked (ok:=rootOK 16) (start:=256) rootSound rootSlice16x256Data (by decide +kernel)

private def rootSlice16x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3,.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice16x272 : Span (RootGoal 16) 272 288 :=
  checked (ok:=rootOK 16) (start:=272) rootSound rootSlice16x272Data (by decide +kernel)

private def rootSlice16x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice16x288 : Span (RootGoal 16) 288 304 :=
  checked (ok:=rootOK 16) (start:=288) rootSound rootSlice16x288Data (by decide +kernel)

private def rootSlice16x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [0,3,1,2,4,9,6,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice16x304 : Span (RootGoal 16) 304 320 :=
  checked (ok:=rootOK 16) (start:=304) rootSound rootSlice16x304Data (by decide +kernel)

private def rootSlice16x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice16x320 : Span (RootGoal 16) 320 336 :=
  checked (ok:=rootOK 16) (start:=320) rootSound rootSlice16x320Data (by decide +kernel)

private def rootSlice16x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3,.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice16x336 : Span (RootGoal 16) 336 352 :=
  checked (ok:=rootOK 16) (start:=336) rootSound rootSlice16x336Data (by decide +kernel)

private def rootSlice16x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,7,5],.cycle [0,1,3],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice16x352 : Span (RootGoal 16) 352 368 :=
  checked (ok:=rootOK 16) (start:=352) rootSound rootSlice16x352Data (by decide +kernel)

private def rootSlice16x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice16x368 : Span (RootGoal 16) 368 384 :=
  checked (ok:=rootOK 16) (start:=368) rootSound rootSlice16x368Data (by decide +kernel)

private def rootSlice16x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x384 : Span (RootGoal 16) 384 400 :=
  checked (ok:=rootOK 16) (start:=384) rootSound rootSlice16x384Data (by decide +kernel)

private def rootSlice16x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,2,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice16x400 : Span (RootGoal 16) 400 416 :=
  checked (ok:=rootOK 16) (start:=400) rootSound rootSlice16x400Data (by decide +kernel)

private def rootSlice16x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,6,5],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice16x416 : Span (RootGoal 16) 416 432 :=
  checked (ok:=rootOK 16) (start:=416) rootSound rootSlice16x416Data (by decide +kernel)

private def rootSlice16x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x432 : Span (RootGoal 16) 432 448 :=
  checked (ok:=rootOK 16) (start:=432) rootSound rootSlice16x432Data (by decide +kernel)

private def rootSlice16x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,6,5],.low 1,.cycle [0,2,3],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice16x448 : Span (RootGoal 16) 448 464 :=
  checked (ok:=rootOK 16) (start:=448) rootSound rootSlice16x448Data (by decide +kernel)

private def rootSlice16x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x464 : Span (RootGoal 16) 464 480 :=
  checked (ok:=rootOK 16) (start:=464) rootSound rootSlice16x464Data (by decide +kernel)

private def rootSlice16x480Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,3,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice16x480 : Span (RootGoal 16) 480 496 :=
  checked (ok:=rootOK 16) (start:=480) rootSound rootSlice16x480Data (by decide +kernel)

private def rootSlice16x496Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x496 : Span (RootGoal 16) 496 512 :=
  checked (ok:=rootOK 16) (start:=496) rootSound rootSlice16x496Data (by decide +kernel)

private def rootSlice16x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x512 : Span (RootGoal 16) 512 528 :=
  checked (ok:=rootOK 16) (start:=512) rootSound rootSlice16x512Data (by decide +kernel)

private def rootSlice16x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice16x528 : Span (RootGoal 16) 528 544 :=
  checked (ok:=rootOK 16) (start:=528) rootSound rootSlice16x528Data (by decide +kernel)

private def rootSlice16x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice16x544 : Span (RootGoal 16) 544 560 :=
  checked (ok:=rootOK 16) (start:=544) rootSound rootSlice16x544Data (by decide +kernel)

private def rootSlice16x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,7,5],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice16x560 : Span (RootGoal 16) 560 576 :=
  checked (ok:=rootOK 16) (start:=560) rootSound rootSlice16x560Data (by decide +kernel)

private def rootSlice16x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice16x576 : Span (RootGoal 16) 576 592 :=
  checked (ok:=rootOK 16) (start:=576) rootSound rootSlice16x576Data (by decide +kernel)

private def rootSlice16x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,7,5],.cycle [0,1,2],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice16x592 : Span (RootGoal 16) 592 608 :=
  checked (ok:=rootOK 16) (start:=592) rootSound rootSlice16x592Data (by decide +kernel)

private def rootSlice16x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice16x608 : Span (RootGoal 16) 608 624 :=
  checked (ok:=rootOK 16) (start:=608) rootSound rootSlice16x608Data (by decide +kernel)

private def rootSlice16x624Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice16x624 : Span (RootGoal 16) 624 640 :=
  checked (ok:=rootOK 16) (start:=624) rootSound rootSlice16x624Data (by decide +kernel)

private def rootSlice16x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x640 : Span (RootGoal 16) 640 656 :=
  checked (ok:=rootOK 16) (start:=640) rootSound rootSlice16x640Data (by decide +kernel)

private def rootSlice16x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,6,5],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice16x656 : Span (RootGoal 16) 656 672 :=
  checked (ok:=rootOK 16) (start:=656) rootSound rootSlice16x656Data (by decide +kernel)

private def rootSlice16x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.cycle [0,1,3,2],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice16x672 : Span (RootGoal 16) 672 688 :=
  checked (ok:=rootOK 16) (start:=672) rootSound rootSlice16x672Data (by decide +kernel)

private def rootSlice16x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x688 : Span (RootGoal 16) 688 704 :=
  checked (ok:=rootOK 16) (start:=688) rootSound rootSlice16x688Data (by decide +kernel)

private def rootSlice16x704Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,6,5],.low 0,.low 2,.low 1,.cycle [0,2,3],.low 0,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice16x704 : Span (RootGoal 16) 704 720 :=
  checked (ok:=rootOK 16) (start:=704) rootSound rootSlice16x704Data (by decide +kernel)

private def rootSlice16x720Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x720 : Span (RootGoal 16) 720 736 :=
  checked (ok:=rootOK 16) (start:=720) rootSound rootSlice16x720Data (by decide +kernel)

private def rootSlice16x736Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice16x736 : Span (RootGoal 16) 736 752 :=
  checked (ok:=rootOK 16) (start:=736) rootSound rootSlice16x736Data (by decide +kernel)

private def rootSlice16x752Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x752 : Span (RootGoal 16) 752 768 :=
  checked (ok:=rootOK 16) (start:=752) rootSound rootSlice16x752Data (by decide +kernel)

private def rootSlice16x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x768 : Span (RootGoal 16) 768 784 :=
  checked (ok:=rootOK 16) (start:=768) rootSound rootSlice16x768Data (by decide +kernel)

private def rootSlice16x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,6,5],.low 1,.cycle [0,1,2],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice16x784 : Span (RootGoal 16) 784 800 :=
  checked (ok:=rootOK 16) (start:=784) rootSound rootSlice16x784Data (by decide +kernel)

private def rootSlice16x800Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,6,5],.low 0,.low 2,.low 1,.cycle [0,1,3],.low 0,.low 2,.low 1,.cycle [0,2,4],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice16x800 : Span (RootGoal 16) 800 816 :=
  checked (ok:=rootOK 16) (start:=800) rootSound rootSlice16x800Data (by decide +kernel)

private def rootSlice16x816Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.low 0,.cycle [0,1,2,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice16x816 : Span (RootGoal 16) 816 832 :=
  checked (ok:=rootOK 16) (start:=816) rootSound rootSlice16x816Data (by decide +kernel)

private def rootSlice16x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,4,2],.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice16x832 : Span (RootGoal 16) 832 848 :=
  checked (ok:=rootOK 16) (start:=832) rootSound rootSlice16x832Data (by decide +kernel)

private def rootSlice16x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice16x848 : Span (RootGoal 16) 848 864 :=
  checked (ok:=rootOK 16) (start:=848) rootSound rootSlice16x848Data (by decide +kernel)

private def rootSlice16x864Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice16x864 : Span (RootGoal 16) 864 880 :=
  checked (ok:=rootOK 16) (start:=864) rootSound rootSlice16x864Data (by decide +kernel)

private def rootSlice16x880Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice16x880 : Span (RootGoal 16) 880 896 :=
  checked (ok:=rootOK 16) (start:=880) rootSound rootSlice16x880Data (by decide +kernel)

private def rootSlice16x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice16x896 : Span (RootGoal 16) 896 912 :=
  checked (ok:=rootOK 16) (start:=896) rootSound rootSlice16x896Data (by decide +kernel)

private def rootSlice16x912Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice16x912 : Span (RootGoal 16) 912 928 :=
  checked (ok:=rootOK 16) (start:=912) rootSound rootSlice16x912Data (by decide +kernel)

private def rootSlice16x928Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice16x928 : Span (RootGoal 16) 928 944 :=
  checked (ok:=rootOK 16) (start:=928) rootSound rootSlice16x928Data (by decide +kernel)

private def rootSlice16x944Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x944 : Span (RootGoal 16) 944 960 :=
  checked (ok:=rootOK 16) (start:=944) rootSound rootSlice16x944Data (by decide +kernel)

private def rootSlice16x960Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice16x960 : Span (RootGoal 16) 960 976 :=
  checked (ok:=rootOK 16) (start:=960) rootSound rootSlice16x960Data (by decide +kernel)

private def rootSlice16x976Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x976 : Span (RootGoal 16) 976 992 :=
  checked (ok:=rootOK 16) (start:=976) rootSound rootSlice16x976Data (by decide +kernel)

private def rootSlice16x992Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice16x992 : Span (RootGoal 16) 992 1008 :=
  checked (ok:=rootOK 16) (start:=992) rootSound rootSlice16x992Data (by decide +kernel)

private def rootSlice16x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice16x1008 : Span (RootGoal 16) 1008 1024 :=
  checked (ok:=rootOK 16) (start:=1008) rootSound rootSlice16x1008Data (by decide +kernel)

private theorem rootRow16 : RootRow 16 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice16x0 rootSlice16x16) (splice 48 rootSlice16x32 rootSlice16x48)) (splice 96 (splice 80 rootSlice16x64 rootSlice16x80) (splice 112 rootSlice16x96 rootSlice16x112))) (splice 192 (splice 160 (splice 144 rootSlice16x128 rootSlice16x144) (splice 176 rootSlice16x160 rootSlice16x176)) (splice 224 (splice 208 rootSlice16x192 rootSlice16x208) (splice 240 rootSlice16x224 rootSlice16x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice16x256 rootSlice16x272) (splice 304 rootSlice16x288 rootSlice16x304)) (splice 352 (splice 336 rootSlice16x320 rootSlice16x336) (splice 368 rootSlice16x352 rootSlice16x368))) (splice 448 (splice 416 (splice 400 rootSlice16x384 rootSlice16x400) (splice 432 rootSlice16x416 rootSlice16x432)) (splice 480 (splice 464 rootSlice16x448 rootSlice16x464) (splice 496 rootSlice16x480 rootSlice16x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice16x512 rootSlice16x528) (splice 560 rootSlice16x544 rootSlice16x560)) (splice 608 (splice 592 rootSlice16x576 rootSlice16x592) (splice 624 rootSlice16x608 rootSlice16x624))) (splice 704 (splice 672 (splice 656 rootSlice16x640 rootSlice16x656) (splice 688 rootSlice16x672 rootSlice16x688)) (splice 736 (splice 720 rootSlice16x704 rootSlice16x720) (splice 752 rootSlice16x736 rootSlice16x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice16x768 rootSlice16x784) (splice 816 rootSlice16x800 rootSlice16x816)) (splice 864 (splice 848 rootSlice16x832 rootSlice16x848) (splice 880 rootSlice16x864 rootSlice16x880))) (splice 960 (splice 928 (splice 912 rootSlice16x896 rootSlice16x912) (splice 944 rootSlice16x928 rootSlice16x944)) (splice 992 (splice 976 rootSlice16x960 rootSlice16x976) (splice 1008 rootSlice16x992 rootSlice16x1008))))))

private def rootSlice17x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice17x0 : Span (RootGoal 17) 0 16 :=
  checked (ok:=rootOK 17) (start:=0) rootSound rootSlice17x0Data (by decide +kernel)

private def rootSlice17x16Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice17x16 : Span (RootGoal 17) 16 32 :=
  checked (ok:=rootOK 17) (start:=16) rootSound rootSlice17x16Data (by decide +kernel)

private def rootSlice17x32Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice17x32 : Span (RootGoal 17) 32 48 :=
  checked (ok:=rootOK 17) (start:=32) rootSound rootSlice17x32Data (by decide +kernel)

private def rootSlice17x48Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice17x48 : Span (RootGoal 17) 48 64 :=
  checked (ok:=rootOK 17) (start:=48) rootSound rootSlice17x48Data (by decide +kernel)

private def rootSlice17x64Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice17x64 : Span (RootGoal 17) 64 80 :=
  checked (ok:=rootOK 17) (start:=64) rootSound rootSlice17x64Data (by decide +kernel)

private def rootSlice17x80Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice17x80 : Span (RootGoal 17) 80 96 :=
  checked (ok:=rootOK 17) (start:=80) rootSound rootSlice17x80Data (by decide +kernel)

private def rootSlice17x96Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,3]]
private theorem rootSlice17x96 : Span (RootGoal 17) 96 112 :=
  checked (ok:=rootOK 17) (start:=96) rootSound rootSlice17x96Data (by decide +kernel)

private def rootSlice17x112Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2]]
private theorem rootSlice17x112 : Span (RootGoal 17) 112 128 :=
  checked (ok:=rootOK 17) (start:=112) rootSound rootSlice17x112Data (by decide +kernel)

private def rootSlice17x128Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice17x128 : Span (RootGoal 17) 128 144 :=
  checked (ok:=rootOK 17) (start:=128) rootSound rootSlice17x128Data (by decide +kernel)

private def rootSlice17x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice17x144 : Span (RootGoal 17) 144 160 :=
  checked (ok:=rootOK 17) (start:=144) rootSound rootSlice17x144Data (by decide +kernel)

private def rootSlice17x160Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice17x160 : Span (RootGoal 17) 160 176 :=
  checked (ok:=rootOK 17) (start:=160) rootSound rootSlice17x160Data (by decide +kernel)

private def rootSlice17x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice17x176 : Span (RootGoal 17) 176 192 :=
  checked (ok:=rootOK 17) (start:=176) rootSound rootSlice17x176Data (by decide +kernel)

private def rootSlice17x192Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice17x192 : Span (RootGoal 17) 192 208 :=
  checked (ok:=rootOK 17) (start:=192) rootSound rootSlice17x192Data (by decide +kernel)

private def rootSlice17x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x208 : Span (RootGoal 17) 208 224 :=
  checked (ok:=rootOK 17) (start:=208) rootSound rootSlice17x208Data (by decide +kernel)

private def rootSlice17x224Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,1,8],.cycle [0,1,4],.cycle [0,2,3,9],.cycle [0,1,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice17x224 : Span (RootGoal 17) 224 240 :=
  checked (ok:=rootOK 17) (start:=224) rootSound rootSlice17x224Data (by decide +kernel)

private def rootSlice17x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x240 : Span (RootGoal 17) 240 256 :=
  checked (ok:=rootOK 17) (start:=240) rootSound rootSlice17x240Data (by decide +kernel)

private def rootSlice17x256Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice17x256 : Span (RootGoal 17) 256 272 :=
  checked (ok:=rootOK 17) (start:=256) rootSound rootSlice17x256Data (by decide +kernel)

private def rootSlice17x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice17x272 : Span (RootGoal 17) 272 288 :=
  checked (ok:=rootOK 17) (start:=272) rootSound rootSlice17x272Data (by decide +kernel)

private def rootSlice17x288Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice17x288 : Span (RootGoal 17) 288 304 :=
  checked (ok:=rootOK 17) (start:=288) rootSound rootSlice17x288Data (by decide +kernel)

private def rootSlice17x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice17x304 : Span (RootGoal 17) 304 320 :=
  checked (ok:=rootOK 17) (start:=304) rootSound rootSlice17x304Data (by decide +kernel)

private def rootSlice17x320Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice17x320 : Span (RootGoal 17) 320 336 :=
  checked (ok:=rootOK 17) (start:=320) rootSound rootSlice17x320Data (by decide +kernel)

private def rootSlice17x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice17x336 : Span (RootGoal 17) 336 352 :=
  checked (ok:=rootOK 17) (start:=336) rootSound rootSlice17x336Data (by decide +kernel)

private def rootSlice17x352Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice17x352 : Span (RootGoal 17) 352 368 :=
  checked (ok:=rootOK 17) (start:=352) rootSound rootSlice17x352Data (by decide +kernel)

private def rootSlice17x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice17x368 : Span (RootGoal 17) 368 384 :=
  checked (ok:=rootOK 17) (start:=368) rootSound rootSlice17x368Data (by decide +kernel)

private def rootSlice17x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice17x384 : Span (RootGoal 17) 384 400 :=
  checked (ok:=rootOK 17) (start:=384) rootSound rootSlice17x384Data (by decide +kernel)

private def rootSlice17x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x400 : Span (RootGoal 17) 400 416 :=
  checked (ok:=rootOK 17) (start:=400) rootSound rootSlice17x400Data (by decide +kernel)

private def rootSlice17x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,2,7],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice17x416 : Span (RootGoal 17) 416 432 :=
  checked (ok:=rootOK 17) (start:=416) rootSound rootSlice17x416Data (by decide +kernel)

private def rootSlice17x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x432 : Span (RootGoal 17) 432 448 :=
  checked (ok:=rootOK 17) (start:=432) rootSound rootSlice17x432Data (by decide +kernel)

private def rootSlice17x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice17x448 : Span (RootGoal 17) 448 464 :=
  checked (ok:=rootOK 17) (start:=448) rootSound rootSlice17x448Data (by decide +kernel)

private def rootSlice17x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x464 : Span (RootGoal 17) 464 480 :=
  checked (ok:=rootOK 17) (start:=464) rootSound rootSlice17x464Data (by decide +kernel)

private def rootSlice17x480Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,3,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,8],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice17x480 : Span (RootGoal 17) 480 496 :=
  checked (ok:=rootOK 17) (start:=480) rootSound rootSlice17x480Data (by decide +kernel)

private def rootSlice17x496Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x496 : Span (RootGoal 17) 496 512 :=
  checked (ok:=rootOK 17) (start:=496) rootSound rootSlice17x496Data (by decide +kernel)

private def rootSlice17x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,8]]
private theorem rootSlice17x512 : Span (RootGoal 17) 512 528 :=
  checked (ok:=rootOK 17) (start:=512) rootSound rootSlice17x512Data (by decide +kernel)

private def rootSlice17x528Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice17x528 : Span (RootGoal 17) 528 544 :=
  checked (ok:=rootOK 17) (start:=528) rootSound rootSlice17x528Data (by decide +kernel)

private def rootSlice17x544Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,5,8],.cycle [0,1,8],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice17x544 : Span (RootGoal 17) 544 560 :=
  checked (ok:=rootOK 17) (start:=544) rootSound rootSlice17x544Data (by decide +kernel)

private def rootSlice17x560Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,7],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice17x560 : Span (RootGoal 17) 560 576 :=
  checked (ok:=rootOK 17) (start:=560) rootSound rootSlice17x560Data (by decide +kernel)

private def rootSlice17x576Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,8],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,4]]
private theorem rootSlice17x576 : Span (RootGoal 17) 576 592 :=
  checked (ok:=rootOK 17) (start:=576) rootSound rootSlice17x576Data (by decide +kernel)

private def rootSlice17x592Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice17x592 : Span (RootGoal 17) 592 608 :=
  checked (ok:=rootOK 17) (start:=592) rootSound rootSlice17x592Data (by decide +kernel)

private def rootSlice17x608Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,8],.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice17x608 : Span (RootGoal 17) 608 624 :=
  checked (ok:=rootOK 17) (start:=608) rootSound rootSlice17x608Data (by decide +kernel)

private def rootSlice17x624Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,7],.cycle [0,1,4],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice17x624 : Span (RootGoal 17) 624 640 :=
  checked (ok:=rootOK 17) (start:=624) rootSound rootSlice17x624Data (by decide +kernel)

private def rootSlice17x640Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice17x640 : Span (RootGoal 17) 640 656 :=
  checked (ok:=rootOK 17) (start:=640) rootSound rootSlice17x640Data (by decide +kernel)

private def rootSlice17x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,7],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x656 : Span (RootGoal 17) 656 672 :=
  checked (ok:=rootOK 17) (start:=656) rootSound rootSlice17x656Data (by decide +kernel)

private def rootSlice17x672Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,3,9],.cycle [0,1,8],.cycle [0,2,3,4],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice17x672 : Span (RootGoal 17) 672 688 :=
  checked (ok:=rootOK 17) (start:=672) rootSound rootSlice17x672Data (by decide +kernel)

private def rootSlice17x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,8],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x688 : Span (RootGoal 17) 688 704 :=
  checked (ok:=rootOK 17) (start:=688) rootSound rootSlice17x688Data (by decide +kernel)

private def rootSlice17x704Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,3,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.cycle [0,4,1,8],.cycle [0,1,4],.cycle [0,2,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice17x704 : Span (RootGoal 17) 704 720 :=
  checked (ok:=rootOK 17) (start:=704) rootSound rootSlice17x704Data (by decide +kernel)

private def rootSlice17x720Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,7],.cycle [0,1,4],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x720 : Span (RootGoal 17) 720 736 :=
  checked (ok:=rootOK 17) (start:=720) rootSound rootSlice17x720Data (by decide +kernel)

private def rootSlice17x736Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,3,4],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice17x736 : Span (RootGoal 17) 736 752 :=
  checked (ok:=rootOK 17) (start:=736) rootSound rootSlice17x736Data (by decide +kernel)

private def rootSlice17x752Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x752 : Span (RootGoal 17) 752 768 :=
  checked (ok:=rootOK 17) (start:=752) rootSound rootSlice17x752Data (by decide +kernel)

private def rootSlice17x768Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice17x768 : Span (RootGoal 17) 768 784 :=
  checked (ok:=rootOK 17) (start:=768) rootSound rootSlice17x768Data (by decide +kernel)

private def rootSlice17x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice17x784 : Span (RootGoal 17) 784 800 :=
  checked (ok:=rootOK 17) (start:=784) rootSound rootSlice17x784Data (by decide +kernel)

private def rootSlice17x800Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,5,8],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,4,3,9],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice17x800 : Span (RootGoal 17) 800 816 :=
  checked (ok:=rootOK 17) (start:=800) rootSound rootSlice17x800Data (by decide +kernel)

private def rootSlice17x816Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,7],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice17x816 : Span (RootGoal 17) 816 832 :=
  checked (ok:=rootOK 17) (start:=816) rootSound rootSlice17x816Data (by decide +kernel)

private def rootSlice17x832Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,8],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice17x832 : Span (RootGoal 17) 832 848 :=
  checked (ok:=rootOK 17) (start:=832) rootSound rootSlice17x832Data (by decide +kernel)

private def rootSlice17x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice17x848 : Span (RootGoal 17) 848 864 :=
  checked (ok:=rootOK 17) (start:=848) rootSound rootSlice17x848Data (by decide +kernel)

private def rootSlice17x864Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,3,4],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice17x864 : Span (RootGoal 17) 864 880 :=
  checked (ok:=rootOK 17) (start:=864) rootSound rootSlice17x864Data (by decide +kernel)

private def rootSlice17x880Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice17x880 : Span (RootGoal 17) 880 896 :=
  checked (ok:=rootOK 17) (start:=880) rootSound rootSlice17x880Data (by decide +kernel)

private def rootSlice17x896Data : List RootWitness := [.low 0,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice17x896 : Span (RootGoal 17) 896 912 :=
  checked (ok:=rootOK 17) (start:=896) rootSound rootSlice17x896Data (by decide +kernel)

private def rootSlice17x912Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,7],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x912 : Span (RootGoal 17) 912 928 :=
  checked (ok:=rootOK 17) (start:=912) rootSound rootSlice17x912Data (by decide +kernel)

private def rootSlice17x928Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice17x928 : Span (RootGoal 17) 928 944 :=
  checked (ok:=rootOK 17) (start:=928) rootSound rootSlice17x928Data (by decide +kernel)

private def rootSlice17x944Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x944 : Span (RootGoal 17) 944 960 :=
  checked (ok:=rootOK 17) (start:=944) rootSound rootSlice17x944Data (by decide +kernel)

private def rootSlice17x960Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice17x960 : Span (RootGoal 17) 960 976 :=
  checked (ok:=rootOK 17) (start:=960) rootSound rootSlice17x960Data (by decide +kernel)

private def rootSlice17x976Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x976 : Span (RootGoal 17) 976 992 :=
  checked (ok:=rootOK 17) (start:=976) rootSound rootSlice17x976Data (by decide +kernel)

private def rootSlice17x992Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,3,4],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice17x992 : Span (RootGoal 17) 992 1008 :=
  checked (ok:=rootOK 17) (start:=992) rootSound rootSlice17x992Data (by decide +kernel)

private def rootSlice17x1008Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice17x1008 : Span (RootGoal 17) 1008 1024 :=
  checked (ok:=rootOK 17) (start:=1008) rootSound rootSlice17x1008Data (by decide +kernel)

private theorem rootRow17 : RootRow 17 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice17x0 rootSlice17x16) (splice 48 rootSlice17x32 rootSlice17x48)) (splice 96 (splice 80 rootSlice17x64 rootSlice17x80) (splice 112 rootSlice17x96 rootSlice17x112))) (splice 192 (splice 160 (splice 144 rootSlice17x128 rootSlice17x144) (splice 176 rootSlice17x160 rootSlice17x176)) (splice 224 (splice 208 rootSlice17x192 rootSlice17x208) (splice 240 rootSlice17x224 rootSlice17x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice17x256 rootSlice17x272) (splice 304 rootSlice17x288 rootSlice17x304)) (splice 352 (splice 336 rootSlice17x320 rootSlice17x336) (splice 368 rootSlice17x352 rootSlice17x368))) (splice 448 (splice 416 (splice 400 rootSlice17x384 rootSlice17x400) (splice 432 rootSlice17x416 rootSlice17x432)) (splice 480 (splice 464 rootSlice17x448 rootSlice17x464) (splice 496 rootSlice17x480 rootSlice17x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice17x512 rootSlice17x528) (splice 560 rootSlice17x544 rootSlice17x560)) (splice 608 (splice 592 rootSlice17x576 rootSlice17x592) (splice 624 rootSlice17x608 rootSlice17x624))) (splice 704 (splice 672 (splice 656 rootSlice17x640 rootSlice17x656) (splice 688 rootSlice17x672 rootSlice17x688)) (splice 736 (splice 720 rootSlice17x704 rootSlice17x720) (splice 752 rootSlice17x736 rootSlice17x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice17x768 rootSlice17x784) (splice 816 rootSlice17x800 rootSlice17x816)) (splice 864 (splice 848 rootSlice17x832 rootSlice17x848) (splice 880 rootSlice17x864 rootSlice17x880))) (splice 960 (splice 928 (splice 912 rootSlice17x896 rootSlice17x912) (splice 944 rootSlice17x928 rootSlice17x944)) (splice 992 (splice 976 rootSlice17x960 rootSlice17x976) (splice 1008 rootSlice17x992 rootSlice17x1008))))))

theorem rootGroup15 : Span RootRow 15 18 :=
  (splice 16 (rowUnit 15 rootRow15) (splice 17 (rowUnit 16 rootRow16) (rowUnit 17 rootRow17)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
