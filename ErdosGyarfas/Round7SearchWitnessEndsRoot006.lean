import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice6x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x0 : Span (RootGoal 6) 0 16 :=
  checked (ok:=rootOK 6) (start:=0) rootSound rootSlice6x0Data (by decide +kernel)

private def rootSlice6x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice6x16 : Span (RootGoal 6) 16 32 :=
  checked (ok:=rootOK 6) (start:=16) rootSound rootSlice6x16Data (by decide +kernel)

private def rootSlice6x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice6x32 : Span (RootGoal 6) 32 48 :=
  checked (ok:=rootOK 6) (start:=32) rootSound rootSlice6x32Data (by decide +kernel)

private def rootSlice6x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice6x48 : Span (RootGoal 6) 48 64 :=
  checked (ok:=rootOK 6) (start:=48) rootSound rootSlice6x48Data (by decide +kernel)

private def rootSlice6x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice6x64 : Span (RootGoal 6) 64 80 :=
  checked (ok:=rootOK 6) (start:=64) rootSound rootSlice6x64Data (by decide +kernel)

private def rootSlice6x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice6x80 : Span (RootGoal 6) 80 96 :=
  checked (ok:=rootOK 6) (start:=80) rootSound rootSlice6x80Data (by decide +kernel)

private def rootSlice6x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice6x96 : Span (RootGoal 6) 96 112 :=
  checked (ok:=rootOK 6) (start:=96) rootSound rootSlice6x96Data (by decide +kernel)

private def rootSlice6x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice6x112 : Span (RootGoal 6) 112 128 :=
  checked (ok:=rootOK 6) (start:=112) rootSound rootSlice6x112Data (by decide +kernel)

private def rootSlice6x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x128 : Span (RootGoal 6) 128 144 :=
  checked (ok:=rootOK 6) (start:=128) rootSound rootSlice6x128Data (by decide +kernel)

private def rootSlice6x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice6x144 : Span (RootGoal 6) 144 160 :=
  checked (ok:=rootOK 6) (start:=144) rootSound rootSlice6x144Data (by decide +kernel)

private def rootSlice6x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice6x160 : Span (RootGoal 6) 160 176 :=
  checked (ok:=rootOK 6) (start:=160) rootSound rootSlice6x160Data (by decide +kernel)

private def rootSlice6x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice6x176 : Span (RootGoal 6) 176 192 :=
  checked (ok:=rootOK 6) (start:=176) rootSound rootSlice6x176Data (by decide +kernel)

private def rootSlice6x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice6x192 : Span (RootGoal 6) 192 208 :=
  checked (ok:=rootOK 6) (start:=192) rootSound rootSlice6x192Data (by decide +kernel)

private def rootSlice6x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [1,2,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x208 : Span (RootGoal 6) 208 224 :=
  checked (ok:=rootOK 6) (start:=208) rootSound rootSlice6x208Data (by decide +kernel)

private def rootSlice6x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice6x224 : Span (RootGoal 6) 224 240 :=
  checked (ok:=rootOK 6) (start:=224) rootSound rootSlice6x224Data (by decide +kernel)

private def rootSlice6x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,4],.cycle [0,2,5],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x240 : Span (RootGoal 6) 240 256 :=
  checked (ok:=rootOK 6) (start:=240) rootSound rootSlice6x240Data (by decide +kernel)

private def rootSlice6x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x256 : Span (RootGoal 6) 256 272 :=
  checked (ok:=rootOK 6) (start:=256) rootSound rootSlice6x256Data (by decide +kernel)

private def rootSlice6x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3,.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice6x272 : Span (RootGoal 6) 272 288 :=
  checked (ok:=rootOK 6) (start:=272) rootSound rootSlice6x272Data (by decide +kernel)

private def rootSlice6x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice6x288 : Span (RootGoal 6) 288 304 :=
  checked (ok:=rootOK 6) (start:=288) rootSound rootSlice6x288Data (by decide +kernel)

private def rootSlice6x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [1,2,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice6x304 : Span (RootGoal 6) 304 320 :=
  checked (ok:=rootOK 6) (start:=304) rootSound rootSlice6x304Data (by decide +kernel)

private def rootSlice6x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice6x320 : Span (RootGoal 6) 320 336 :=
  checked (ok:=rootOK 6) (start:=320) rootSound rootSlice6x320Data (by decide +kernel)

private def rootSlice6x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3,.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice6x336 : Span (RootGoal 6) 336 352 :=
  checked (ok:=rootOK 6) (start:=336) rootSound rootSlice6x336Data (by decide +kernel)

private def rootSlice6x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,3],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice6x352 : Span (RootGoal 6) 352 368 :=
  checked (ok:=rootOK 6) (start:=352) rootSound rootSlice6x352Data (by decide +kernel)

private def rootSlice6x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice6x368 : Span (RootGoal 6) 368 384 :=
  checked (ok:=rootOK 6) (start:=368) rootSound rootSlice6x368Data (by decide +kernel)

private def rootSlice6x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x384 : Span (RootGoal 6) 384 400 :=
  checked (ok:=rootOK 6) (start:=384) rootSound rootSlice6x384Data (by decide +kernel)

private def rootSlice6x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice6x400 : Span (RootGoal 6) 400 416 :=
  checked (ok:=rootOK 6) (start:=400) rootSound rootSlice6x400Data (by decide +kernel)

private def rootSlice6x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice6x416 : Span (RootGoal 6) 416 432 :=
  checked (ok:=rootOK 6) (start:=416) rootSound rootSlice6x416Data (by decide +kernel)

private def rootSlice6x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,5],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x432 : Span (RootGoal 6) 432 448 :=
  checked (ok:=rootOK 6) (start:=432) rootSound rootSlice6x432Data (by decide +kernel)

private def rootSlice6x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice6x448 : Span (RootGoal 6) 448 464 :=
  checked (ok:=rootOK 6) (start:=448) rootSound rootSlice6x448Data (by decide +kernel)

private def rootSlice6x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.cycle [0,2,3],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x464 : Span (RootGoal 6) 464 480 :=
  checked (ok:=rootOK 6) (start:=464) rootSound rootSlice6x464Data (by decide +kernel)

private def rootSlice6x480Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice6x480 : Span (RootGoal 6) 480 496 :=
  checked (ok:=rootOK 6) (start:=480) rootSound rootSlice6x480Data (by decide +kernel)

private def rootSlice6x496Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x496 : Span (RootGoal 6) 496 512 :=
  checked (ok:=rootOK 6) (start:=496) rootSound rootSlice6x496Data (by decide +kernel)

private def rootSlice6x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x512 : Span (RootGoal 6) 512 528 :=
  checked (ok:=rootOK 6) (start:=512) rootSound rootSlice6x512Data (by decide +kernel)

private def rootSlice6x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice6x528 : Span (RootGoal 6) 528 544 :=
  checked (ok:=rootOK 6) (start:=528) rootSound rootSlice6x528Data (by decide +kernel)

private def rootSlice6x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice6x544 : Span (RootGoal 6) 544 560 :=
  checked (ok:=rootOK 6) (start:=544) rootSound rootSlice6x544Data (by decide +kernel)

private def rootSlice6x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice6x560 : Span (RootGoal 6) 560 576 :=
  checked (ok:=rootOK 6) (start:=560) rootSound rootSlice6x560Data (by decide +kernel)

private def rootSlice6x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice6x576 : Span (RootGoal 6) 576 592 :=
  checked (ok:=rootOK 6) (start:=576) rootSound rootSlice6x576Data (by decide +kernel)

private def rootSlice6x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice6x592 : Span (RootGoal 6) 592 608 :=
  checked (ok:=rootOK 6) (start:=592) rootSound rootSlice6x592Data (by decide +kernel)

private def rootSlice6x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice6x608 : Span (RootGoal 6) 608 624 :=
  checked (ok:=rootOK 6) (start:=608) rootSound rootSlice6x608Data (by decide +kernel)

private def rootSlice6x624Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice6x624 : Span (RootGoal 6) 624 640 :=
  checked (ok:=rootOK 6) (start:=624) rootSound rootSlice6x624Data (by decide +kernel)

private def rootSlice6x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x640 : Span (RootGoal 6) 640 656 :=
  checked (ok:=rootOK 6) (start:=640) rootSound rootSlice6x640Data (by decide +kernel)

private def rootSlice6x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice6x656 : Span (RootGoal 6) 656 672 :=
  checked (ok:=rootOK 6) (start:=656) rootSound rootSlice6x656Data (by decide +kernel)

private def rootSlice6x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.cycle [0,1,5],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice6x672 : Span (RootGoal 6) 672 688 :=
  checked (ok:=rootOK 6) (start:=672) rootSound rootSlice6x672Data (by decide +kernel)

private def rootSlice6x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,5],.cycle [0,2,5],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x688 : Span (RootGoal 6) 688 704 :=
  checked (ok:=rootOK 6) (start:=688) rootSound rootSlice6x688Data (by decide +kernel)

private def rootSlice6x704Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.low 1,.cycle [0,1,5],.low 0,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice6x704 : Span (RootGoal 6) 704 720 :=
  checked (ok:=rootOK 6) (start:=704) rootSound rootSlice6x704Data (by decide +kernel)

private def rootSlice6x720Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,5],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x720 : Span (RootGoal 6) 720 736 :=
  checked (ok:=rootOK 6) (start:=720) rootSound rootSlice6x720Data (by decide +kernel)

private def rootSlice6x736Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice6x736 : Span (RootGoal 6) 736 752 :=
  checked (ok:=rootOK 6) (start:=736) rootSound rootSlice6x736Data (by decide +kernel)

private def rootSlice6x752Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,5],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x752 : Span (RootGoal 6) 752 768 :=
  checked (ok:=rootOK 6) (start:=752) rootSound rootSlice6x752Data (by decide +kernel)

private def rootSlice6x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x768 : Span (RootGoal 6) 768 784 :=
  checked (ok:=rootOK 6) (start:=768) rootSound rootSlice6x768Data (by decide +kernel)

private def rootSlice6x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice6x784 : Span (RootGoal 6) 784 800 :=
  checked (ok:=rootOK 6) (start:=784) rootSound rootSlice6x784Data (by decide +kernel)

private def rootSlice6x800Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.low 1,.cycle [0,1,3],.low 0,.low 2,.low 1,.cycle [0,1,5],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice6x800 : Span (RootGoal 6) 800 816 :=
  checked (ok:=rootOK 6) (start:=800) rootSound rootSlice6x800Data (by decide +kernel)

private def rootSlice6x816Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,5],.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice6x816 : Span (RootGoal 6) 816 832 :=
  checked (ok:=rootOK 6) (start:=816) rootSound rootSlice6x816Data (by decide +kernel)

private def rootSlice6x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,5],.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice6x832 : Span (RootGoal 6) 832 848 :=
  checked (ok:=rootOK 6) (start:=832) rootSound rootSlice6x832Data (by decide +kernel)

private def rootSlice6x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice6x848 : Span (RootGoal 6) 848 864 :=
  checked (ok:=rootOK 6) (start:=848) rootSound rootSlice6x848Data (by decide +kernel)

private def rootSlice6x864Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice6x864 : Span (RootGoal 6) 864 880 :=
  checked (ok:=rootOK 6) (start:=864) rootSound rootSlice6x864Data (by decide +kernel)

private def rootSlice6x880Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,5],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice6x880 : Span (RootGoal 6) 880 896 :=
  checked (ok:=rootOK 6) (start:=880) rootSound rootSlice6x880Data (by decide +kernel)

private def rootSlice6x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice6x896 : Span (RootGoal 6) 896 912 :=
  checked (ok:=rootOK 6) (start:=896) rootSound rootSlice6x896Data (by decide +kernel)

private def rootSlice6x912Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice6x912 : Span (RootGoal 6) 912 928 :=
  checked (ok:=rootOK 6) (start:=912) rootSound rootSlice6x912Data (by decide +kernel)

private def rootSlice6x928Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice6x928 : Span (RootGoal 6) 928 944 :=
  checked (ok:=rootOK 6) (start:=928) rootSound rootSlice6x928Data (by decide +kernel)

private def rootSlice6x944Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x944 : Span (RootGoal 6) 944 960 :=
  checked (ok:=rootOK 6) (start:=944) rootSound rootSlice6x944Data (by decide +kernel)

private def rootSlice6x960Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice6x960 : Span (RootGoal 6) 960 976 :=
  checked (ok:=rootOK 6) (start:=960) rootSound rootSlice6x960Data (by decide +kernel)

private def rootSlice6x976Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x976 : Span (RootGoal 6) 976 992 :=
  checked (ok:=rootOK 6) (start:=976) rootSound rootSlice6x976Data (by decide +kernel)

private def rootSlice6x992Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice6x992 : Span (RootGoal 6) 992 1008 :=
  checked (ok:=rootOK 6) (start:=992) rootSound rootSlice6x992Data (by decide +kernel)

private def rootSlice6x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice6x1008 : Span (RootGoal 6) 1008 1024 :=
  checked (ok:=rootOK 6) (start:=1008) rootSound rootSlice6x1008Data (by decide +kernel)

private theorem rootRow6 : RootRow 6 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice6x0 rootSlice6x16) (splice 48 rootSlice6x32 rootSlice6x48)) (splice 96 (splice 80 rootSlice6x64 rootSlice6x80) (splice 112 rootSlice6x96 rootSlice6x112))) (splice 192 (splice 160 (splice 144 rootSlice6x128 rootSlice6x144) (splice 176 rootSlice6x160 rootSlice6x176)) (splice 224 (splice 208 rootSlice6x192 rootSlice6x208) (splice 240 rootSlice6x224 rootSlice6x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice6x256 rootSlice6x272) (splice 304 rootSlice6x288 rootSlice6x304)) (splice 352 (splice 336 rootSlice6x320 rootSlice6x336) (splice 368 rootSlice6x352 rootSlice6x368))) (splice 448 (splice 416 (splice 400 rootSlice6x384 rootSlice6x400) (splice 432 rootSlice6x416 rootSlice6x432)) (splice 480 (splice 464 rootSlice6x448 rootSlice6x464) (splice 496 rootSlice6x480 rootSlice6x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice6x512 rootSlice6x528) (splice 560 rootSlice6x544 rootSlice6x560)) (splice 608 (splice 592 rootSlice6x576 rootSlice6x592) (splice 624 rootSlice6x608 rootSlice6x624))) (splice 704 (splice 672 (splice 656 rootSlice6x640 rootSlice6x656) (splice 688 rootSlice6x672 rootSlice6x688)) (splice 736 (splice 720 rootSlice6x704 rootSlice6x720) (splice 752 rootSlice6x736 rootSlice6x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice6x768 rootSlice6x784) (splice 816 rootSlice6x800 rootSlice6x816)) (splice 864 (splice 848 rootSlice6x832 rootSlice6x848) (splice 880 rootSlice6x864 rootSlice6x880))) (splice 960 (splice 928 (splice 912 rootSlice6x896 rootSlice6x912) (splice 944 rootSlice6x928 rootSlice6x944)) (splice 992 (splice 976 rootSlice6x960 rootSlice6x976) (splice 1008 rootSlice6x992 rootSlice6x1008))))))

private def rootSlice7x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x0 : Span (RootGoal 7) 0 16 :=
  checked (ok:=rootOK 7) (start:=0) rootSound rootSlice7x0Data (by decide +kernel)

private def rootSlice7x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice7x16 : Span (RootGoal 7) 16 32 :=
  checked (ok:=rootOK 7) (start:=16) rootSound rootSlice7x16Data (by decide +kernel)

private def rootSlice7x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice7x32 : Span (RootGoal 7) 32 48 :=
  checked (ok:=rootOK 7) (start:=32) rootSound rootSlice7x32Data (by decide +kernel)

private def rootSlice7x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice7x48 : Span (RootGoal 7) 48 64 :=
  checked (ok:=rootOK 7) (start:=48) rootSound rootSlice7x48Data (by decide +kernel)

private def rootSlice7x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice7x64 : Span (RootGoal 7) 64 80 :=
  checked (ok:=rootOK 7) (start:=64) rootSound rootSlice7x64Data (by decide +kernel)

private def rootSlice7x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice7x80 : Span (RootGoal 7) 80 96 :=
  checked (ok:=rootOK 7) (start:=80) rootSound rootSlice7x80Data (by decide +kernel)

private def rootSlice7x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice7x96 : Span (RootGoal 7) 96 112 :=
  checked (ok:=rootOK 7) (start:=96) rootSound rootSlice7x96Data (by decide +kernel)

private def rootSlice7x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [1,2,6],.cycle [0,1,2]]
private theorem rootSlice7x112 : Span (RootGoal 7) 112 128 :=
  checked (ok:=rootOK 7) (start:=112) rootSound rootSlice7x112Data (by decide +kernel)

private def rootSlice7x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x128 : Span (RootGoal 7) 128 144 :=
  checked (ok:=rootOK 7) (start:=128) rootSound rootSlice7x128Data (by decide +kernel)

private def rootSlice7x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice7x144 : Span (RootGoal 7) 144 160 :=
  checked (ok:=rootOK 7) (start:=144) rootSound rootSlice7x144Data (by decide +kernel)

private def rootSlice7x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice7x160 : Span (RootGoal 7) 160 176 :=
  checked (ok:=rootOK 7) (start:=160) rootSound rootSlice7x160Data (by decide +kernel)

private def rootSlice7x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice7x176 : Span (RootGoal 7) 176 192 :=
  checked (ok:=rootOK 7) (start:=176) rootSound rootSlice7x176Data (by decide +kernel)

private def rootSlice7x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice7x192 : Span (RootGoal 7) 192 208 :=
  checked (ok:=rootOK 7) (start:=192) rootSound rootSlice7x192Data (by decide +kernel)

private def rootSlice7x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [1,2,6],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x208 : Span (RootGoal 7) 208 224 :=
  checked (ok:=rootOK 7) (start:=208) rootSound rootSlice7x208Data (by decide +kernel)

private def rootSlice7x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,6,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice7x224 : Span (RootGoal 7) 224 240 :=
  checked (ok:=rootOK 7) (start:=224) rootSound rootSlice7x224Data (by decide +kernel)

private def rootSlice7x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x240 : Span (RootGoal 7) 240 256 :=
  checked (ok:=rootOK 7) (start:=240) rootSound rootSlice7x240Data (by decide +kernel)

private def rootSlice7x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x256 : Span (RootGoal 7) 256 272 :=
  checked (ok:=rootOK 7) (start:=256) rootSound rootSlice7x256Data (by decide +kernel)

private def rootSlice7x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3,.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice7x272 : Span (RootGoal 7) 272 288 :=
  checked (ok:=rootOK 7) (start:=272) rootSound rootSlice7x272Data (by decide +kernel)

private def rootSlice7x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice7x288 : Span (RootGoal 7) 288 304 :=
  checked (ok:=rootOK 7) (start:=288) rootSound rootSlice7x288Data (by decide +kernel)

private def rootSlice7x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [1,2,6],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice7x304 : Span (RootGoal 7) 304 320 :=
  checked (ok:=rootOK 7) (start:=304) rootSound rootSlice7x304Data (by decide +kernel)

private def rootSlice7x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice7x320 : Span (RootGoal 7) 320 336 :=
  checked (ok:=rootOK 7) (start:=320) rootSound rootSlice7x320Data (by decide +kernel)

private def rootSlice7x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3,.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice7x336 : Span (RootGoal 7) 336 352 :=
  checked (ok:=rootOK 7) (start:=336) rootSound rootSlice7x336Data (by decide +kernel)

private def rootSlice7x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,6,5],.cycle [0,1,3],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice7x352 : Span (RootGoal 7) 352 368 :=
  checked (ok:=rootOK 7) (start:=352) rootSound rootSlice7x352Data (by decide +kernel)

private def rootSlice7x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice7x368 : Span (RootGoal 7) 368 384 :=
  checked (ok:=rootOK 7) (start:=368) rootSound rootSlice7x368Data (by decide +kernel)

private def rootSlice7x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x384 : Span (RootGoal 7) 384 400 :=
  checked (ok:=rootOK 7) (start:=384) rootSound rootSlice7x384Data (by decide +kernel)

private def rootSlice7x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [1,2,6],.low 1,.cycle [0,1,2]]
private theorem rootSlice7x400 : Span (RootGoal 7) 400 416 :=
  checked (ok:=rootOK 7) (start:=400) rootSound rootSlice7x400Data (by decide +kernel)

private def rootSlice7x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,6,5],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice7x416 : Span (RootGoal 7) 416 432 :=
  checked (ok:=rootOK 7) (start:=416) rootSound rootSlice7x416Data (by decide +kernel)

private def rootSlice7x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x432 : Span (RootGoal 7) 432 448 :=
  checked (ok:=rootOK 7) (start:=432) rootSound rootSlice7x432Data (by decide +kernel)

private def rootSlice7x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,6,5],.low 1,.cycle [0,2,3],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice7x448 : Span (RootGoal 7) 448 464 :=
  checked (ok:=rootOK 7) (start:=448) rootSound rootSlice7x448Data (by decide +kernel)

private def rootSlice7x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x464 : Span (RootGoal 7) 464 480 :=
  checked (ok:=rootOK 7) (start:=464) rootSound rootSlice7x464Data (by decide +kernel)

private def rootSlice7x480Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,3,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice7x480 : Span (RootGoal 7) 480 496 :=
  checked (ok:=rootOK 7) (start:=480) rootSound rootSlice7x480Data (by decide +kernel)

private def rootSlice7x496Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x496 : Span (RootGoal 7) 496 512 :=
  checked (ok:=rootOK 7) (start:=496) rootSound rootSlice7x496Data (by decide +kernel)

private def rootSlice7x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x512 : Span (RootGoal 7) 512 528 :=
  checked (ok:=rootOK 7) (start:=512) rootSound rootSlice7x512Data (by decide +kernel)

private def rootSlice7x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice7x528 : Span (RootGoal 7) 528 544 :=
  checked (ok:=rootOK 7) (start:=528) rootSound rootSlice7x528Data (by decide +kernel)

private def rootSlice7x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice7x544 : Span (RootGoal 7) 544 560 :=
  checked (ok:=rootOK 7) (start:=544) rootSound rootSlice7x544Data (by decide +kernel)

private def rootSlice7x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [1,2,6],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice7x560 : Span (RootGoal 7) 560 576 :=
  checked (ok:=rootOK 7) (start:=560) rootSound rootSlice7x560Data (by decide +kernel)

private def rootSlice7x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice7x576 : Span (RootGoal 7) 576 592 :=
  checked (ok:=rootOK 7) (start:=576) rootSound rootSlice7x576Data (by decide +kernel)

private def rootSlice7x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [1,2,6],.cycle [0,1,2],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice7x592 : Span (RootGoal 7) 592 608 :=
  checked (ok:=rootOK 7) (start:=592) rootSound rootSlice7x592Data (by decide +kernel)

private def rootSlice7x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice7x608 : Span (RootGoal 7) 608 624 :=
  checked (ok:=rootOK 7) (start:=608) rootSound rootSlice7x608Data (by decide +kernel)

private def rootSlice7x624Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [1,2,6],.cycle [0,1,2],.low 0,.low 2,.cycle [1,2,6],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice7x624 : Span (RootGoal 7) 624 640 :=
  checked (ok:=rootOK 7) (start:=624) rootSound rootSlice7x624Data (by decide +kernel)

private def rootSlice7x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x640 : Span (RootGoal 7) 640 656 :=
  checked (ok:=rootOK 7) (start:=640) rootSound rootSlice7x640Data (by decide +kernel)

private def rootSlice7x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [1,2,6],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice7x656 : Span (RootGoal 7) 656 672 :=
  checked (ok:=rootOK 7) (start:=656) rootSound rootSlice7x656Data (by decide +kernel)

private def rootSlice7x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.cycle [3,4,7],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice7x672 : Span (RootGoal 7) 672 688 :=
  checked (ok:=rootOK 7) (start:=672) rootSound rootSlice7x672Data (by decide +kernel)

private def rootSlice7x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x688 : Span (RootGoal 7) 688 704 :=
  checked (ok:=rootOK 7) (start:=688) rootSound rootSlice7x688Data (by decide +kernel)

private def rootSlice7x704Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [3,4,7],.low 0,.low 2,.low 1,.cycle [0,2,3],.low 0,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice7x704 : Span (RootGoal 7) 704 720 :=
  checked (ok:=rootOK 7) (start:=704) rootSound rootSlice7x704Data (by decide +kernel)

private def rootSlice7x720Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [1,2,6],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [1,2,6],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x720 : Span (RootGoal 7) 720 736 :=
  checked (ok:=rootOK 7) (start:=720) rootSound rootSlice7x720Data (by decide +kernel)

private def rootSlice7x736Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice7x736 : Span (RootGoal 7) 736 752 :=
  checked (ok:=rootOK 7) (start:=736) rootSound rootSlice7x736Data (by decide +kernel)

private def rootSlice7x752Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x752 : Span (RootGoal 7) 752 768 :=
  checked (ok:=rootOK 7) (start:=752) rootSound rootSlice7x752Data (by decide +kernel)

private def rootSlice7x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x768 : Span (RootGoal 7) 768 784 :=
  checked (ok:=rootOK 7) (start:=768) rootSound rootSlice7x768Data (by decide +kernel)

private def rootSlice7x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,6],.low 1,.cycle [0,1,2],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice7x784 : Span (RootGoal 7) 784 800 :=
  checked (ok:=rootOK 7) (start:=784) rootSound rootSlice7x784Data (by decide +kernel)

private def rootSlice7x800Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [3,4,7],.low 0,.low 2,.low 1,.cycle [0,1,3],.low 0,.low 2,.low 1,.cycle [0,2,4],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice7x800 : Span (RootGoal 7) 800 816 :=
  checked (ok:=rootOK 7) (start:=800) rootSound rootSlice7x800Data (by decide +kernel)

private def rootSlice7x816Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [1,2,6],.cycle [0,1,2],.low 0,.cycle [1,2,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice7x816 : Span (RootGoal 7) 816 832 :=
  checked (ok:=rootOK 7) (start:=816) rootSound rootSlice7x816Data (by decide +kernel)

private def rootSlice7x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [3,4,7],.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice7x832 : Span (RootGoal 7) 832 848 :=
  checked (ok:=rootOK 7) (start:=832) rootSound rootSlice7x832Data (by decide +kernel)

private def rootSlice7x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice7x848 : Span (RootGoal 7) 848 864 :=
  checked (ok:=rootOK 7) (start:=848) rootSound rootSlice7x848Data (by decide +kernel)

private def rootSlice7x864Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice7x864 : Span (RootGoal 7) 864 880 :=
  checked (ok:=rootOK 7) (start:=864) rootSound rootSlice7x864Data (by decide +kernel)

private def rootSlice7x880Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice7x880 : Span (RootGoal 7) 880 896 :=
  checked (ok:=rootOK 7) (start:=880) rootSound rootSlice7x880Data (by decide +kernel)

private def rootSlice7x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice7x896 : Span (RootGoal 7) 896 912 :=
  checked (ok:=rootOK 7) (start:=896) rootSound rootSlice7x896Data (by decide +kernel)

private def rootSlice7x912Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [1,2,6],.low 1,.cycle [0,1,2],.low 0,.cycle [1,2,6],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice7x912 : Span (RootGoal 7) 912 928 :=
  checked (ok:=rootOK 7) (start:=912) rootSound rootSlice7x912Data (by decide +kernel)

private def rootSlice7x928Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice7x928 : Span (RootGoal 7) 928 944 :=
  checked (ok:=rootOK 7) (start:=928) rootSound rootSlice7x928Data (by decide +kernel)

private def rootSlice7x944Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x944 : Span (RootGoal 7) 944 960 :=
  checked (ok:=rootOK 7) (start:=944) rootSound rootSlice7x944Data (by decide +kernel)

private def rootSlice7x960Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice7x960 : Span (RootGoal 7) 960 976 :=
  checked (ok:=rootOK 7) (start:=960) rootSound rootSlice7x960Data (by decide +kernel)

private def rootSlice7x976Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x976 : Span (RootGoal 7) 976 992 :=
  checked (ok:=rootOK 7) (start:=976) rootSound rootSlice7x976Data (by decide +kernel)

private def rootSlice7x992Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice7x992 : Span (RootGoal 7) 992 1008 :=
  checked (ok:=rootOK 7) (start:=992) rootSound rootSlice7x992Data (by decide +kernel)

private def rootSlice7x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice7x1008 : Span (RootGoal 7) 1008 1024 :=
  checked (ok:=rootOK 7) (start:=1008) rootSound rootSlice7x1008Data (by decide +kernel)

private theorem rootRow7 : RootRow 7 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice7x0 rootSlice7x16) (splice 48 rootSlice7x32 rootSlice7x48)) (splice 96 (splice 80 rootSlice7x64 rootSlice7x80) (splice 112 rootSlice7x96 rootSlice7x112))) (splice 192 (splice 160 (splice 144 rootSlice7x128 rootSlice7x144) (splice 176 rootSlice7x160 rootSlice7x176)) (splice 224 (splice 208 rootSlice7x192 rootSlice7x208) (splice 240 rootSlice7x224 rootSlice7x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice7x256 rootSlice7x272) (splice 304 rootSlice7x288 rootSlice7x304)) (splice 352 (splice 336 rootSlice7x320 rootSlice7x336) (splice 368 rootSlice7x352 rootSlice7x368))) (splice 448 (splice 416 (splice 400 rootSlice7x384 rootSlice7x400) (splice 432 rootSlice7x416 rootSlice7x432)) (splice 480 (splice 464 rootSlice7x448 rootSlice7x464) (splice 496 rootSlice7x480 rootSlice7x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice7x512 rootSlice7x528) (splice 560 rootSlice7x544 rootSlice7x560)) (splice 608 (splice 592 rootSlice7x576 rootSlice7x592) (splice 624 rootSlice7x608 rootSlice7x624))) (splice 704 (splice 672 (splice 656 rootSlice7x640 rootSlice7x656) (splice 688 rootSlice7x672 rootSlice7x688)) (splice 736 (splice 720 rootSlice7x704 rootSlice7x720) (splice 752 rootSlice7x736 rootSlice7x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice7x768 rootSlice7x784) (splice 816 rootSlice7x800 rootSlice7x816)) (splice 864 (splice 848 rootSlice7x832 rootSlice7x848) (splice 880 rootSlice7x864 rootSlice7x880))) (splice 960 (splice 928 (splice 912 rootSlice7x896 rootSlice7x912) (splice 944 rootSlice7x928 rootSlice7x944)) (splice 992 (splice 976 rootSlice7x960 rootSlice7x976) (splice 1008 rootSlice7x992 rootSlice7x1008))))))

private def rootSlice8x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice8x0 : Span (RootGoal 8) 0 16 :=
  checked (ok:=rootOK 8) (start:=0) rootSound rootSlice8x0Data (by decide +kernel)

private def rootSlice8x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice8x16 : Span (RootGoal 8) 16 32 :=
  checked (ok:=rootOK 8) (start:=16) rootSound rootSlice8x16Data (by decide +kernel)

private def rootSlice8x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice8x32 : Span (RootGoal 8) 32 48 :=
  checked (ok:=rootOK 8) (start:=32) rootSound rootSlice8x32Data (by decide +kernel)

private def rootSlice8x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice8x48 : Span (RootGoal 8) 48 64 :=
  checked (ok:=rootOK 8) (start:=48) rootSound rootSlice8x48Data (by decide +kernel)

private def rootSlice8x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice8x64 : Span (RootGoal 8) 64 80 :=
  checked (ok:=rootOK 8) (start:=64) rootSound rootSlice8x64Data (by decide +kernel)

private def rootSlice8x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice8x80 : Span (RootGoal 8) 80 96 :=
  checked (ok:=rootOK 8) (start:=80) rootSound rootSlice8x80Data (by decide +kernel)

private def rootSlice8x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice8x96 : Span (RootGoal 8) 96 112 :=
  checked (ok:=rootOK 8) (start:=96) rootSound rootSlice8x96Data (by decide +kernel)

private def rootSlice8x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2]]
private theorem rootSlice8x112 : Span (RootGoal 8) 112 128 :=
  checked (ok:=rootOK 8) (start:=112) rootSound rootSlice8x112Data (by decide +kernel)

private def rootSlice8x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice8x128 : Span (RootGoal 8) 128 144 :=
  checked (ok:=rootOK 8) (start:=128) rootSound rootSlice8x128Data (by decide +kernel)

private def rootSlice8x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice8x144 : Span (RootGoal 8) 144 160 :=
  checked (ok:=rootOK 8) (start:=144) rootSound rootSlice8x144Data (by decide +kernel)

private def rootSlice8x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice8x160 : Span (RootGoal 8) 160 176 :=
  checked (ok:=rootOK 8) (start:=160) rootSound rootSlice8x160Data (by decide +kernel)

private def rootSlice8x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice8x176 : Span (RootGoal 8) 176 192 :=
  checked (ok:=rootOK 8) (start:=176) rootSound rootSlice8x176Data (by decide +kernel)

private def rootSlice8x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice8x192 : Span (RootGoal 8) 192 208 :=
  checked (ok:=rootOK 8) (start:=192) rootSound rootSlice8x192Data (by decide +kernel)

private def rootSlice8x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x208 : Span (RootGoal 8) 208 224 :=
  checked (ok:=rootOK 8) (start:=208) rootSound rootSlice8x208Data (by decide +kernel)

private def rootSlice8x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice8x224 : Span (RootGoal 8) 224 240 :=
  checked (ok:=rootOK 8) (start:=224) rootSound rootSlice8x224Data (by decide +kernel)

private def rootSlice8x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x240 : Span (RootGoal 8) 240 256 :=
  checked (ok:=rootOK 8) (start:=240) rootSound rootSlice8x240Data (by decide +kernel)

private def rootSlice8x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice8x256 : Span (RootGoal 8) 256 272 :=
  checked (ok:=rootOK 8) (start:=256) rootSound rootSlice8x256Data (by decide +kernel)

private def rootSlice8x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice8x272 : Span (RootGoal 8) 272 288 :=
  checked (ok:=rootOK 8) (start:=272) rootSound rootSlice8x272Data (by decide +kernel)

private def rootSlice8x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice8x288 : Span (RootGoal 8) 288 304 :=
  checked (ok:=rootOK 8) (start:=288) rootSound rootSlice8x288Data (by decide +kernel)

private def rootSlice8x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice8x304 : Span (RootGoal 8) 304 320 :=
  checked (ok:=rootOK 8) (start:=304) rootSound rootSlice8x304Data (by decide +kernel)

private def rootSlice8x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice8x320 : Span (RootGoal 8) 320 336 :=
  checked (ok:=rootOK 8) (start:=320) rootSound rootSlice8x320Data (by decide +kernel)

private def rootSlice8x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice8x336 : Span (RootGoal 8) 336 352 :=
  checked (ok:=rootOK 8) (start:=336) rootSound rootSlice8x336Data (by decide +kernel)

private def rootSlice8x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice8x352 : Span (RootGoal 8) 352 368 :=
  checked (ok:=rootOK 8) (start:=352) rootSound rootSlice8x352Data (by decide +kernel)

private def rootSlice8x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,7],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice8x368 : Span (RootGoal 8) 368 384 :=
  checked (ok:=rootOK 8) (start:=368) rootSound rootSlice8x368Data (by decide +kernel)

private def rootSlice8x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice8x384 : Span (RootGoal 8) 384 400 :=
  checked (ok:=rootOK 8) (start:=384) rootSound rootSlice8x384Data (by decide +kernel)

private def rootSlice8x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x400 : Span (RootGoal 8) 400 416 :=
  checked (ok:=rootOK 8) (start:=400) rootSound rootSlice8x400Data (by decide +kernel)

private def rootSlice8x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,2,7],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice8x416 : Span (RootGoal 8) 416 432 :=
  checked (ok:=rootOK 8) (start:=416) rootSound rootSlice8x416Data (by decide +kernel)

private def rootSlice8x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x432 : Span (RootGoal 8) 432 448 :=
  checked (ok:=rootOK 8) (start:=432) rootSound rootSlice8x432Data (by decide +kernel)

private def rootSlice8x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice8x448 : Span (RootGoal 8) 448 464 :=
  checked (ok:=rootOK 8) (start:=448) rootSound rootSlice8x448Data (by decide +kernel)

private def rootSlice8x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x464 : Span (RootGoal 8) 464 480 :=
  checked (ok:=rootOK 8) (start:=464) rootSound rootSlice8x464Data (by decide +kernel)

private def rootSlice8x480Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice8x480 : Span (RootGoal 8) 480 496 :=
  checked (ok:=rootOK 8) (start:=480) rootSound rootSlice8x480Data (by decide +kernel)

private def rootSlice8x496Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x496 : Span (RootGoal 8) 496 512 :=
  checked (ok:=rootOK 8) (start:=496) rootSound rootSlice8x496Data (by decide +kernel)

private def rootSlice8x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice8x512 : Span (RootGoal 8) 512 528 :=
  checked (ok:=rootOK 8) (start:=512) rootSound rootSlice8x512Data (by decide +kernel)

private def rootSlice8x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2]]
private theorem rootSlice8x528 : Span (RootGoal 8) 528 544 :=
  checked (ok:=rootOK 8) (start:=528) rootSound rootSlice8x528Data (by decide +kernel)

private def rootSlice8x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice8x544 : Span (RootGoal 8) 544 560 :=
  checked (ok:=rootOK 8) (start:=544) rootSound rootSlice8x544Data (by decide +kernel)

private def rootSlice8x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2]]
private theorem rootSlice8x560 : Span (RootGoal 8) 560 576 :=
  checked (ok:=rootOK 8) (start:=560) rootSound rootSlice8x560Data (by decide +kernel)

private def rootSlice8x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice8x576 : Span (RootGoal 8) 576 592 :=
  checked (ok:=rootOK 8) (start:=576) rootSound rootSlice8x576Data (by decide +kernel)

private def rootSlice8x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2]]
private theorem rootSlice8x592 : Span (RootGoal 8) 592 608 :=
  checked (ok:=rootOK 8) (start:=592) rootSound rootSlice8x592Data (by decide +kernel)

private def rootSlice8x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice8x608 : Span (RootGoal 8) 608 624 :=
  checked (ok:=rootOK 8) (start:=608) rootSound rootSlice8x608Data (by decide +kernel)

private def rootSlice8x624Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,7],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,2]]
private theorem rootSlice8x624 : Span (RootGoal 8) 624 640 :=
  checked (ok:=rootOK 8) (start:=624) rootSound rootSlice8x624Data (by decide +kernel)

private def rootSlice8x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.cycle [0,1,7]]
private theorem rootSlice8x640 : Span (RootGoal 8) 640 656 :=
  checked (ok:=rootOK 8) (start:=640) rootSound rootSlice8x640Data (by decide +kernel)

private def rootSlice8x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,7],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x656 : Span (RootGoal 8) 656 672 :=
  checked (ok:=rootOK 8) (start:=656) rootSound rootSlice8x656Data (by decide +kernel)

private def rootSlice8x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice8x672 : Span (RootGoal 8) 672 688 :=
  checked (ok:=rootOK 8) (start:=672) rootSound rootSlice8x672Data (by decide +kernel)

private def rootSlice8x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x688 : Span (RootGoal 8) 688 704 :=
  checked (ok:=rootOK 8) (start:=688) rootSound rootSlice8x688Data (by decide +kernel)

private def rootSlice8x704Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,7],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice8x704 : Span (RootGoal 8) 704 720 :=
  checked (ok:=rootOK 8) (start:=704) rootSound rootSlice8x704Data (by decide +kernel)

private def rootSlice8x720Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,7],.cycle [0,1,4],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x720 : Span (RootGoal 8) 720 736 :=
  checked (ok:=rootOK 8) (start:=720) rootSound rootSlice8x720Data (by decide +kernel)

private def rootSlice8x736Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,7],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice8x736 : Span (RootGoal 8) 736 752 :=
  checked (ok:=rootOK 8) (start:=736) rootSound rootSlice8x736Data (by decide +kernel)

private def rootSlice8x752Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x752 : Span (RootGoal 8) 752 768 :=
  checked (ok:=rootOK 8) (start:=752) rootSound rootSlice8x752Data (by decide +kernel)

private def rootSlice8x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,7]]
private theorem rootSlice8x768 : Span (RootGoal 8) 768 784 :=
  checked (ok:=rootOK 8) (start:=768) rootSound rootSlice8x768Data (by decide +kernel)

private def rootSlice8x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice8x784 : Span (RootGoal 8) 784 800 :=
  checked (ok:=rootOK 8) (start:=784) rootSound rootSlice8x784Data (by decide +kernel)

private def rootSlice8x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,7],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice8x800 : Span (RootGoal 8) 800 816 :=
  checked (ok:=rootOK 8) (start:=800) rootSound rootSlice8x800Data (by decide +kernel)

private def rootSlice8x816Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,7],.cycle [0,1,2],.cycle [1,2,7],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice8x816 : Span (RootGoal 8) 816 832 :=
  checked (ok:=rootOK 8) (start:=816) rootSound rootSlice8x816Data (by decide +kernel)

private def rootSlice8x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,7],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice8x832 : Span (RootGoal 8) 832 848 :=
  checked (ok:=rootOK 8) (start:=832) rootSound rootSlice8x832Data (by decide +kernel)

private def rootSlice8x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice8x848 : Span (RootGoal 8) 848 864 :=
  checked (ok:=rootOK 8) (start:=848) rootSound rootSlice8x848Data (by decide +kernel)

private def rootSlice8x864Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,7],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,7],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice8x864 : Span (RootGoal 8) 864 880 :=
  checked (ok:=rootOK 8) (start:=864) rootSound rootSlice8x864Data (by decide +kernel)

private def rootSlice8x880Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,7],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice8x880 : Span (RootGoal 8) 880 896 :=
  checked (ok:=rootOK 8) (start:=880) rootSound rootSlice8x880Data (by decide +kernel)

private def rootSlice8x896Data : List RootWitness := [.low 0,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice8x896 : Span (RootGoal 8) 896 912 :=
  checked (ok:=rootOK 8) (start:=896) rootSound rootSlice8x896Data (by decide +kernel)

private def rootSlice8x912Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,7],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x912 : Span (RootGoal 8) 912 928 :=
  checked (ok:=rootOK 8) (start:=912) rootSound rootSlice8x912Data (by decide +kernel)

private def rootSlice8x928Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice8x928 : Span (RootGoal 8) 928 944 :=
  checked (ok:=rootOK 8) (start:=928) rootSound rootSlice8x928Data (by decide +kernel)

private def rootSlice8x944Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x944 : Span (RootGoal 8) 944 960 :=
  checked (ok:=rootOK 8) (start:=944) rootSound rootSlice8x944Data (by decide +kernel)

private def rootSlice8x960Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.cycle [1,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice8x960 : Span (RootGoal 8) 960 976 :=
  checked (ok:=rootOK 8) (start:=960) rootSound rootSlice8x960Data (by decide +kernel)

private def rootSlice8x976Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x976 : Span (RootGoal 8) 976 992 :=
  checked (ok:=rootOK 8) (start:=976) rootSound rootSlice8x976Data (by decide +kernel)

private def rootSlice8x992Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice8x992 : Span (RootGoal 8) 992 1008 :=
  checked (ok:=rootOK 8) (start:=992) rootSound rootSlice8x992Data (by decide +kernel)

private def rootSlice8x1008Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,2],.cycle [0,3,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice8x1008 : Span (RootGoal 8) 1008 1024 :=
  checked (ok:=rootOK 8) (start:=1008) rootSound rootSlice8x1008Data (by decide +kernel)

private theorem rootRow8 : RootRow 8 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice8x0 rootSlice8x16) (splice 48 rootSlice8x32 rootSlice8x48)) (splice 96 (splice 80 rootSlice8x64 rootSlice8x80) (splice 112 rootSlice8x96 rootSlice8x112))) (splice 192 (splice 160 (splice 144 rootSlice8x128 rootSlice8x144) (splice 176 rootSlice8x160 rootSlice8x176)) (splice 224 (splice 208 rootSlice8x192 rootSlice8x208) (splice 240 rootSlice8x224 rootSlice8x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice8x256 rootSlice8x272) (splice 304 rootSlice8x288 rootSlice8x304)) (splice 352 (splice 336 rootSlice8x320 rootSlice8x336) (splice 368 rootSlice8x352 rootSlice8x368))) (splice 448 (splice 416 (splice 400 rootSlice8x384 rootSlice8x400) (splice 432 rootSlice8x416 rootSlice8x432)) (splice 480 (splice 464 rootSlice8x448 rootSlice8x464) (splice 496 rootSlice8x480 rootSlice8x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice8x512 rootSlice8x528) (splice 560 rootSlice8x544 rootSlice8x560)) (splice 608 (splice 592 rootSlice8x576 rootSlice8x592) (splice 624 rootSlice8x608 rootSlice8x624))) (splice 704 (splice 672 (splice 656 rootSlice8x640 rootSlice8x656) (splice 688 rootSlice8x672 rootSlice8x688)) (splice 736 (splice 720 rootSlice8x704 rootSlice8x720) (splice 752 rootSlice8x736 rootSlice8x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice8x768 rootSlice8x784) (splice 816 rootSlice8x800 rootSlice8x816)) (splice 864 (splice 848 rootSlice8x832 rootSlice8x848) (splice 880 rootSlice8x864 rootSlice8x880))) (splice 960 (splice 928 (splice 912 rootSlice8x896 rootSlice8x912) (splice 944 rootSlice8x928 rootSlice8x944)) (splice 992 (splice 976 rootSlice8x960 rootSlice8x976) (splice 1008 rootSlice8x992 rootSlice8x1008))))))

theorem rootGroup6 : Span RootRow 6 9 :=
  (splice 7 (rowUnit 6 rootRow6) (splice 8 (rowUnit 7 rootRow7) (rowUnit 8 rootRow8)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
