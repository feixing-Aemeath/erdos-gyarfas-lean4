import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice3x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x0 : Span (RootGoal 3) 0 16 :=
  checked (ok:=rootOK 3) (start:=0) rootSound rootSlice3x0Data (by decide +kernel)

private def rootSlice3x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice3x16 : Span (RootGoal 3) 16 32 :=
  checked (ok:=rootOK 3) (start:=16) rootSound rootSlice3x16Data (by decide +kernel)

private def rootSlice3x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice3x32 : Span (RootGoal 3) 32 48 :=
  checked (ok:=rootOK 3) (start:=32) rootSound rootSlice3x32Data (by decide +kernel)

private def rootSlice3x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice3x48 : Span (RootGoal 3) 48 64 :=
  checked (ok:=rootOK 3) (start:=48) rootSound rootSlice3x48Data (by decide +kernel)

private def rootSlice3x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice3x64 : Span (RootGoal 3) 64 80 :=
  checked (ok:=rootOK 3) (start:=64) rootSound rootSlice3x64Data (by decide +kernel)

private def rootSlice3x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice3x80 : Span (RootGoal 3) 80 96 :=
  checked (ok:=rootOK 3) (start:=80) rootSound rootSlice3x80Data (by decide +kernel)

private def rootSlice3x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice3x96 : Span (RootGoal 3) 96 112 :=
  checked (ok:=rootOK 3) (start:=96) rootSound rootSlice3x96Data (by decide +kernel)

private def rootSlice3x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice3x112 : Span (RootGoal 3) 112 128 :=
  checked (ok:=rootOK 3) (start:=112) rootSound rootSlice3x112Data (by decide +kernel)

private def rootSlice3x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x128 : Span (RootGoal 3) 128 144 :=
  checked (ok:=rootOK 3) (start:=128) rootSound rootSlice3x128Data (by decide +kernel)

private def rootSlice3x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice3x144 : Span (RootGoal 3) 144 160 :=
  checked (ok:=rootOK 3) (start:=144) rootSound rootSlice3x144Data (by decide +kernel)

private def rootSlice3x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice3x160 : Span (RootGoal 3) 160 176 :=
  checked (ok:=rootOK 3) (start:=160) rootSound rootSlice3x160Data (by decide +kernel)

private def rootSlice3x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice3x176 : Span (RootGoal 3) 176 192 :=
  checked (ok:=rootOK 3) (start:=176) rootSound rootSlice3x176Data (by decide +kernel)

private def rootSlice3x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice3x192 : Span (RootGoal 3) 192 208 :=
  checked (ok:=rootOK 3) (start:=192) rootSound rootSlice3x192Data (by decide +kernel)

private def rootSlice3x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x208 : Span (RootGoal 3) 208 224 :=
  checked (ok:=rootOK 3) (start:=208) rootSound rootSlice3x208Data (by decide +kernel)

private def rootSlice3x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice3x224 : Span (RootGoal 3) 224 240 :=
  checked (ok:=rootOK 3) (start:=224) rootSound rootSlice3x224Data (by decide +kernel)

private def rootSlice3x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,4],.cycle [0,2,5],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x240 : Span (RootGoal 3) 240 256 :=
  checked (ok:=rootOK 3) (start:=240) rootSound rootSlice3x240Data (by decide +kernel)

private def rootSlice3x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x256 : Span (RootGoal 3) 256 272 :=
  checked (ok:=rootOK 3) (start:=256) rootSound rootSlice3x256Data (by decide +kernel)

private def rootSlice3x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3,.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice3x272 : Span (RootGoal 3) 272 288 :=
  checked (ok:=rootOK 3) (start:=272) rootSound rootSlice3x272Data (by decide +kernel)

private def rootSlice3x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice3x288 : Span (RootGoal 3) 288 304 :=
  checked (ok:=rootOK 3) (start:=288) rootSound rootSlice3x288Data (by decide +kernel)

private def rootSlice3x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice3x304 : Span (RootGoal 3) 304 320 :=
  checked (ok:=rootOK 3) (start:=304) rootSound rootSlice3x304Data (by decide +kernel)

private def rootSlice3x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice3x320 : Span (RootGoal 3) 320 336 :=
  checked (ok:=rootOK 3) (start:=320) rootSound rootSlice3x320Data (by decide +kernel)

private def rootSlice3x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3,.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice3x336 : Span (RootGoal 3) 336 352 :=
  checked (ok:=rootOK 3) (start:=336) rootSound rootSlice3x336Data (by decide +kernel)

private def rootSlice3x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,3],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice3x352 : Span (RootGoal 3) 352 368 :=
  checked (ok:=rootOK 3) (start:=352) rootSound rootSlice3x352Data (by decide +kernel)

private def rootSlice3x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice3x368 : Span (RootGoal 3) 368 384 :=
  checked (ok:=rootOK 3) (start:=368) rootSound rootSlice3x368Data (by decide +kernel)

private def rootSlice3x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x384 : Span (RootGoal 3) 384 400 :=
  checked (ok:=rootOK 3) (start:=384) rootSound rootSlice3x384Data (by decide +kernel)

private def rootSlice3x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice3x400 : Span (RootGoal 3) 400 416 :=
  checked (ok:=rootOK 3) (start:=400) rootSound rootSlice3x400Data (by decide +kernel)

private def rootSlice3x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice3x416 : Span (RootGoal 3) 416 432 :=
  checked (ok:=rootOK 3) (start:=416) rootSound rootSlice3x416Data (by decide +kernel)

private def rootSlice3x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,5],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x432 : Span (RootGoal 3) 432 448 :=
  checked (ok:=rootOK 3) (start:=432) rootSound rootSlice3x432Data (by decide +kernel)

private def rootSlice3x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice3x448 : Span (RootGoal 3) 448 464 :=
  checked (ok:=rootOK 3) (start:=448) rootSound rootSlice3x448Data (by decide +kernel)

private def rootSlice3x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.cycle [0,2,3],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x464 : Span (RootGoal 3) 464 480 :=
  checked (ok:=rootOK 3) (start:=464) rootSound rootSlice3x464Data (by decide +kernel)

private def rootSlice3x480Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice3x480 : Span (RootGoal 3) 480 496 :=
  checked (ok:=rootOK 3) (start:=480) rootSound rootSlice3x480Data (by decide +kernel)

private def rootSlice3x496Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x496 : Span (RootGoal 3) 496 512 :=
  checked (ok:=rootOK 3) (start:=496) rootSound rootSlice3x496Data (by decide +kernel)

private def rootSlice3x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x512 : Span (RootGoal 3) 512 528 :=
  checked (ok:=rootOK 3) (start:=512) rootSound rootSlice3x512Data (by decide +kernel)

private def rootSlice3x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice3x528 : Span (RootGoal 3) 528 544 :=
  checked (ok:=rootOK 3) (start:=528) rootSound rootSlice3x528Data (by decide +kernel)

private def rootSlice3x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice3x544 : Span (RootGoal 3) 544 560 :=
  checked (ok:=rootOK 3) (start:=544) rootSound rootSlice3x544Data (by decide +kernel)

private def rootSlice3x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice3x560 : Span (RootGoal 3) 560 576 :=
  checked (ok:=rootOK 3) (start:=560) rootSound rootSlice3x560Data (by decide +kernel)

private def rootSlice3x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice3x576 : Span (RootGoal 3) 576 592 :=
  checked (ok:=rootOK 3) (start:=576) rootSound rootSlice3x576Data (by decide +kernel)

private def rootSlice3x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice3x592 : Span (RootGoal 3) 592 608 :=
  checked (ok:=rootOK 3) (start:=592) rootSound rootSlice3x592Data (by decide +kernel)

private def rootSlice3x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice3x608 : Span (RootGoal 3) 608 624 :=
  checked (ok:=rootOK 3) (start:=608) rootSound rootSlice3x608Data (by decide +kernel)

private def rootSlice3x624Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,5],.cycle [0,1,2]]
private theorem rootSlice3x624 : Span (RootGoal 3) 624 640 :=
  checked (ok:=rootOK 3) (start:=624) rootSound rootSlice3x624Data (by decide +kernel)

private def rootSlice3x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x640 : Span (RootGoal 3) 640 656 :=
  checked (ok:=rootOK 3) (start:=640) rootSound rootSlice3x640Data (by decide +kernel)

private def rootSlice3x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice3x656 : Span (RootGoal 3) 656 672 :=
  checked (ok:=rootOK 3) (start:=656) rootSound rootSlice3x656Data (by decide +kernel)

private def rootSlice3x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.cycle [0,1,5],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice3x672 : Span (RootGoal 3) 672 688 :=
  checked (ok:=rootOK 3) (start:=672) rootSound rootSlice3x672Data (by decide +kernel)

private def rootSlice3x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,5],.cycle [0,2,5],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x688 : Span (RootGoal 3) 688 704 :=
  checked (ok:=rootOK 3) (start:=688) rootSound rootSlice3x688Data (by decide +kernel)

private def rootSlice3x704Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.low 1,.cycle [0,1,5],.low 0,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice3x704 : Span (RootGoal 3) 704 720 :=
  checked (ok:=rootOK 3) (start:=704) rootSound rootSlice3x704Data (by decide +kernel)

private def rootSlice3x720Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,5],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x720 : Span (RootGoal 3) 720 736 :=
  checked (ok:=rootOK 3) (start:=720) rootSound rootSlice3x720Data (by decide +kernel)

private def rootSlice3x736Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice3x736 : Span (RootGoal 3) 736 752 :=
  checked (ok:=rootOK 3) (start:=736) rootSound rootSlice3x736Data (by decide +kernel)

private def rootSlice3x752Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,5],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x752 : Span (RootGoal 3) 752 768 :=
  checked (ok:=rootOK 3) (start:=752) rootSound rootSlice3x752Data (by decide +kernel)

private def rootSlice3x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x768 : Span (RootGoal 3) 768 784 :=
  checked (ok:=rootOK 3) (start:=768) rootSound rootSlice3x768Data (by decide +kernel)

private def rootSlice3x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice3x784 : Span (RootGoal 3) 784 800 :=
  checked (ok:=rootOK 3) (start:=784) rootSound rootSlice3x784Data (by decide +kernel)

private def rootSlice3x800Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.low 1,.cycle [0,1,3],.low 0,.low 2,.low 1,.cycle [0,1,5],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice3x800 : Span (RootGoal 3) 800 816 :=
  checked (ok:=rootOK 3) (start:=800) rootSound rootSlice3x800Data (by decide +kernel)

private def rootSlice3x816Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,5],.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice3x816 : Span (RootGoal 3) 816 832 :=
  checked (ok:=rootOK 3) (start:=816) rootSound rootSlice3x816Data (by decide +kernel)

private def rootSlice3x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,5],.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice3x832 : Span (RootGoal 3) 832 848 :=
  checked (ok:=rootOK 3) (start:=832) rootSound rootSlice3x832Data (by decide +kernel)

private def rootSlice3x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,5],.cycle [0,2,5],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice3x848 : Span (RootGoal 3) 848 864 :=
  checked (ok:=rootOK 3) (start:=848) rootSound rootSlice3x848Data (by decide +kernel)

private def rootSlice3x864Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.low 2,.cycle [0,2,5],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice3x864 : Span (RootGoal 3) 864 880 :=
  checked (ok:=rootOK 3) (start:=864) rootSound rootSlice3x864Data (by decide +kernel)

private def rootSlice3x880Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,5],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice3x880 : Span (RootGoal 3) 880 896 :=
  checked (ok:=rootOK 3) (start:=880) rootSound rootSlice3x880Data (by decide +kernel)

private def rootSlice3x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice3x896 : Span (RootGoal 3) 896 912 :=
  checked (ok:=rootOK 3) (start:=896) rootSound rootSlice3x896Data (by decide +kernel)

private def rootSlice3x912Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,2]]
private theorem rootSlice3x912 : Span (RootGoal 3) 912 928 :=
  checked (ok:=rootOK 3) (start:=912) rootSound rootSlice3x912Data (by decide +kernel)

private def rootSlice3x928Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice3x928 : Span (RootGoal 3) 928 944 :=
  checked (ok:=rootOK 3) (start:=928) rootSound rootSlice3x928Data (by decide +kernel)

private def rootSlice3x944Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x944 : Span (RootGoal 3) 944 960 :=
  checked (ok:=rootOK 3) (start:=944) rootSound rootSlice3x944Data (by decide +kernel)

private def rootSlice3x960Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,5],.low 1,.cycle [0,1,5],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice3x960 : Span (RootGoal 3) 960 976 :=
  checked (ok:=rootOK 3) (start:=960) rootSound rootSlice3x960Data (by decide +kernel)

private def rootSlice3x976Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,5],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x976 : Span (RootGoal 3) 976 992 :=
  checked (ok:=rootOK 3) (start:=976) rootSound rootSlice3x976Data (by decide +kernel)

private def rootSlice3x992Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,5],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice3x992 : Span (RootGoal 3) 992 1008 :=
  checked (ok:=rootOK 3) (start:=992) rootSound rootSlice3x992Data (by decide +kernel)

private def rootSlice3x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice3x1008 : Span (RootGoal 3) 1008 1024 :=
  checked (ok:=rootOK 3) (start:=1008) rootSound rootSlice3x1008Data (by decide +kernel)

private theorem rootRow3 : RootRow 3 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice3x0 rootSlice3x16) (splice 48 rootSlice3x32 rootSlice3x48)) (splice 96 (splice 80 rootSlice3x64 rootSlice3x80) (splice 112 rootSlice3x96 rootSlice3x112))) (splice 192 (splice 160 (splice 144 rootSlice3x128 rootSlice3x144) (splice 176 rootSlice3x160 rootSlice3x176)) (splice 224 (splice 208 rootSlice3x192 rootSlice3x208) (splice 240 rootSlice3x224 rootSlice3x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice3x256 rootSlice3x272) (splice 304 rootSlice3x288 rootSlice3x304)) (splice 352 (splice 336 rootSlice3x320 rootSlice3x336) (splice 368 rootSlice3x352 rootSlice3x368))) (splice 448 (splice 416 (splice 400 rootSlice3x384 rootSlice3x400) (splice 432 rootSlice3x416 rootSlice3x432)) (splice 480 (splice 464 rootSlice3x448 rootSlice3x464) (splice 496 rootSlice3x480 rootSlice3x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice3x512 rootSlice3x528) (splice 560 rootSlice3x544 rootSlice3x560)) (splice 608 (splice 592 rootSlice3x576 rootSlice3x592) (splice 624 rootSlice3x608 rootSlice3x624))) (splice 704 (splice 672 (splice 656 rootSlice3x640 rootSlice3x656) (splice 688 rootSlice3x672 rootSlice3x688)) (splice 736 (splice 720 rootSlice3x704 rootSlice3x720) (splice 752 rootSlice3x736 rootSlice3x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice3x768 rootSlice3x784) (splice 816 rootSlice3x800 rootSlice3x816)) (splice 864 (splice 848 rootSlice3x832 rootSlice3x848) (splice 880 rootSlice3x864 rootSlice3x880))) (splice 960 (splice 928 (splice 912 rootSlice3x896 rootSlice3x912) (splice 944 rootSlice3x928 rootSlice3x944)) (splice 992 (splice 976 rootSlice3x960 rootSlice3x976) (splice 1008 rootSlice3x992 rootSlice3x1008))))))

private def rootSlice4x0Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x0 : Span (RootGoal 4) 0 16 :=
  checked (ok:=rootOK 4) (start:=0) rootSound rootSlice4x0Data (by decide +kernel)

private def rootSlice4x16Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice4x16 : Span (RootGoal 4) 16 32 :=
  checked (ok:=rootOK 4) (start:=16) rootSound rootSlice4x16Data (by decide +kernel)

private def rootSlice4x32Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice4x32 : Span (RootGoal 4) 32 48 :=
  checked (ok:=rootOK 4) (start:=32) rootSound rootSlice4x32Data (by decide +kernel)

private def rootSlice4x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice4x48 : Span (RootGoal 4) 48 64 :=
  checked (ok:=rootOK 4) (start:=48) rootSound rootSlice4x48Data (by decide +kernel)

private def rootSlice4x64Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice4x64 : Span (RootGoal 4) 64 80 :=
  checked (ok:=rootOK 4) (start:=64) rootSound rootSlice4x64Data (by decide +kernel)

private def rootSlice4x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice4x80 : Span (RootGoal 4) 80 96 :=
  checked (ok:=rootOK 4) (start:=80) rootSound rootSlice4x80Data (by decide +kernel)

private def rootSlice4x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice4x96 : Span (RootGoal 4) 96 112 :=
  checked (ok:=rootOK 4) (start:=96) rootSound rootSlice4x96Data (by decide +kernel)

private def rootSlice4x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2]]
private theorem rootSlice4x112 : Span (RootGoal 4) 112 128 :=
  checked (ok:=rootOK 4) (start:=112) rootSound rootSlice4x112Data (by decide +kernel)

private def rootSlice4x128Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x128 : Span (RootGoal 4) 128 144 :=
  checked (ok:=rootOK 4) (start:=128) rootSound rootSlice4x128Data (by decide +kernel)

private def rootSlice4x144Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice4x144 : Span (RootGoal 4) 144 160 :=
  checked (ok:=rootOK 4) (start:=144) rootSound rootSlice4x144Data (by decide +kernel)

private def rootSlice4x160Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice4x160 : Span (RootGoal 4) 160 176 :=
  checked (ok:=rootOK 4) (start:=160) rootSound rootSlice4x160Data (by decide +kernel)

private def rootSlice4x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice4x176 : Span (RootGoal 4) 176 192 :=
  checked (ok:=rootOK 4) (start:=176) rootSound rootSlice4x176Data (by decide +kernel)

private def rootSlice4x192Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice4x192 : Span (RootGoal 4) 192 208 :=
  checked (ok:=rootOK 4) (start:=192) rootSound rootSlice4x192Data (by decide +kernel)

private def rootSlice4x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x208 : Span (RootGoal 4) 208 224 :=
  checked (ok:=rootOK 4) (start:=208) rootSound rootSlice4x208Data (by decide +kernel)

private def rootSlice4x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice4x224 : Span (RootGoal 4) 224 240 :=
  checked (ok:=rootOK 4) (start:=224) rootSound rootSlice4x224Data (by decide +kernel)

private def rootSlice4x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x240 : Span (RootGoal 4) 240 256 :=
  checked (ok:=rootOK 4) (start:=240) rootSound rootSlice4x240Data (by decide +kernel)

private def rootSlice4x256Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x256 : Span (RootGoal 4) 256 272 :=
  checked (ok:=rootOK 4) (start:=256) rootSound rootSlice4x256Data (by decide +kernel)

private def rootSlice4x272Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice4x272 : Span (RootGoal 4) 272 288 :=
  checked (ok:=rootOK 4) (start:=272) rootSound rootSlice4x272Data (by decide +kernel)

private def rootSlice4x288Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice4x288 : Span (RootGoal 4) 288 304 :=
  checked (ok:=rootOK 4) (start:=288) rootSound rootSlice4x288Data (by decide +kernel)

private def rootSlice4x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice4x304 : Span (RootGoal 4) 304 320 :=
  checked (ok:=rootOK 4) (start:=304) rootSound rootSlice4x304Data (by decide +kernel)

private def rootSlice4x320Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice4x320 : Span (RootGoal 4) 320 336 :=
  checked (ok:=rootOK 4) (start:=320) rootSound rootSlice4x320Data (by decide +kernel)

private def rootSlice4x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice4x336 : Span (RootGoal 4) 336 352 :=
  checked (ok:=rootOK 4) (start:=336) rootSound rootSlice4x336Data (by decide +kernel)

private def rootSlice4x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice4x352 : Span (RootGoal 4) 352 368 :=
  checked (ok:=rootOK 4) (start:=352) rootSound rootSlice4x352Data (by decide +kernel)

private def rootSlice4x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,6],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice4x368 : Span (RootGoal 4) 368 384 :=
  checked (ok:=rootOK 4) (start:=368) rootSound rootSlice4x368Data (by decide +kernel)

private def rootSlice4x384Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x384 : Span (RootGoal 4) 384 400 :=
  checked (ok:=rootOK 4) (start:=384) rootSound rootSlice4x384Data (by decide +kernel)

private def rootSlice4x400Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2]]
private theorem rootSlice4x400 : Span (RootGoal 4) 400 416 :=
  checked (ok:=rootOK 4) (start:=400) rootSound rootSlice4x400Data (by decide +kernel)

private def rootSlice4x416Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice4x416 : Span (RootGoal 4) 416 432 :=
  checked (ok:=rootOK 4) (start:=416) rootSound rootSlice4x416Data (by decide +kernel)

private def rootSlice4x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,5],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x432 : Span (RootGoal 4) 432 448 :=
  checked (ok:=rootOK 4) (start:=432) rootSound rootSlice4x432Data (by decide +kernel)

private def rootSlice4x448Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice4x448 : Span (RootGoal 4) 448 464 :=
  checked (ok:=rootOK 4) (start:=448) rootSound rootSlice4x448Data (by decide +kernel)

private def rootSlice4x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x464 : Span (RootGoal 4) 464 480 :=
  checked (ok:=rootOK 4) (start:=464) rootSound rootSlice4x464Data (by decide +kernel)

private def rootSlice4x480Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice4x480 : Span (RootGoal 4) 480 496 :=
  checked (ok:=rootOK 4) (start:=480) rootSound rootSlice4x480Data (by decide +kernel)

private def rootSlice4x496Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x496 : Span (RootGoal 4) 496 512 :=
  checked (ok:=rootOK 4) (start:=496) rootSound rootSlice4x496Data (by decide +kernel)

private def rootSlice4x512Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x512 : Span (RootGoal 4) 512 528 :=
  checked (ok:=rootOK 4) (start:=512) rootSound rootSlice4x512Data (by decide +kernel)

private def rootSlice4x528Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice4x528 : Span (RootGoal 4) 528 544 :=
  checked (ok:=rootOK 4) (start:=528) rootSound rootSlice4x528Data (by decide +kernel)

private def rootSlice4x544Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice4x544 : Span (RootGoal 4) 544 560 :=
  checked (ok:=rootOK 4) (start:=544) rootSound rootSlice4x544Data (by decide +kernel)

private def rootSlice4x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2]]
private theorem rootSlice4x560 : Span (RootGoal 4) 560 576 :=
  checked (ok:=rootOK 4) (start:=560) rootSound rootSlice4x560Data (by decide +kernel)

private def rootSlice4x576Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice4x576 : Span (RootGoal 4) 576 592 :=
  checked (ok:=rootOK 4) (start:=576) rootSound rootSlice4x576Data (by decide +kernel)

private def rootSlice4x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2]]
private theorem rootSlice4x592 : Span (RootGoal 4) 592 608 :=
  checked (ok:=rootOK 4) (start:=592) rootSound rootSlice4x592Data (by decide +kernel)

private def rootSlice4x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice4x608 : Span (RootGoal 4) 608 624 :=
  checked (ok:=rootOK 4) (start:=608) rootSound rootSlice4x608Data (by decide +kernel)

private def rootSlice4x624Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,6],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,2]]
private theorem rootSlice4x624 : Span (RootGoal 4) 624 640 :=
  checked (ok:=rootOK 4) (start:=624) rootSound rootSlice4x624Data (by decide +kernel)

private def rootSlice4x640Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x640 : Span (RootGoal 4) 640 656 :=
  checked (ok:=rootOK 4) (start:=640) rootSound rootSlice4x640Data (by decide +kernel)

private def rootSlice4x656Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2]]
private theorem rootSlice4x656 : Span (RootGoal 4) 656 672 :=
  checked (ok:=rootOK 4) (start:=656) rootSound rootSlice4x656Data (by decide +kernel)

private def rootSlice4x672Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice4x672 : Span (RootGoal 4) 672 688 :=
  checked (ok:=rootOK 4) (start:=672) rootSound rootSlice4x672Data (by decide +kernel)

private def rootSlice4x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,5],.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x688 : Span (RootGoal 4) 688 704 :=
  checked (ok:=rootOK 4) (start:=688) rootSound rootSlice4x688Data (by decide +kernel)

private def rootSlice4x704Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice4x704 : Span (RootGoal 4) 704 720 :=
  checked (ok:=rootOK 4) (start:=704) rootSound rootSlice4x704Data (by decide +kernel)

private def rootSlice4x720Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x720 : Span (RootGoal 4) 720 736 :=
  checked (ok:=rootOK 4) (start:=720) rootSound rootSlice4x720Data (by decide +kernel)

private def rootSlice4x736Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,6],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice4x736 : Span (RootGoal 4) 736 752 :=
  checked (ok:=rootOK 4) (start:=736) rootSound rootSlice4x736Data (by decide +kernel)

private def rootSlice4x752Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x752 : Span (RootGoal 4) 752 768 :=
  checked (ok:=rootOK 4) (start:=752) rootSound rootSlice4x752Data (by decide +kernel)

private def rootSlice4x768Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x768 : Span (RootGoal 4) 768 784 :=
  checked (ok:=rootOK 4) (start:=768) rootSound rootSlice4x768Data (by decide +kernel)

private def rootSlice4x784Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2]]
private theorem rootSlice4x784 : Span (RootGoal 4) 784 800 :=
  checked (ok:=rootOK 4) (start:=784) rootSound rootSlice4x784Data (by decide +kernel)

private def rootSlice4x800Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.cycle [0,1,3],.low 1,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice4x800 : Span (RootGoal 4) 800 816 :=
  checked (ok:=rootOK 4) (start:=800) rootSound rootSlice4x800Data (by decide +kernel)

private def rootSlice4x816Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice4x816 : Span (RootGoal 4) 816 832 :=
  checked (ok:=rootOK 4) (start:=816) rootSound rootSlice4x816Data (by decide +kernel)

private def rootSlice4x832Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice4x832 : Span (RootGoal 4) 832 848 :=
  checked (ok:=rootOK 4) (start:=832) rootSound rootSlice4x832Data (by decide +kernel)

private def rootSlice4x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5],.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice4x848 : Span (RootGoal 4) 848 864 :=
  checked (ok:=rootOK 4) (start:=848) rootSound rootSlice4x848Data (by decide +kernel)

private def rootSlice4x864Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,6],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,6],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice4x864 : Span (RootGoal 4) 864 880 :=
  checked (ok:=rootOK 4) (start:=864) rootSound rootSlice4x864Data (by decide +kernel)

private def rootSlice4x880Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice4x880 : Span (RootGoal 4) 880 896 :=
  checked (ok:=rootOK 4) (start:=880) rootSound rootSlice4x880Data (by decide +kernel)

private def rootSlice4x896Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice4x896 : Span (RootGoal 4) 896 912 :=
  checked (ok:=rootOK 4) (start:=896) rootSound rootSlice4x896Data (by decide +kernel)

private def rootSlice4x912Data : List RootWitness := [.low 0,.cycle [0,1,6],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,2]]
private theorem rootSlice4x912 : Span (RootGoal 4) 912 928 :=
  checked (ok:=rootOK 4) (start:=912) rootSound rootSlice4x912Data (by decide +kernel)

private def rootSlice4x928Data : List RootWitness := [.low 0,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice4x928 : Span (RootGoal 4) 928 944 :=
  checked (ok:=rootOK 4) (start:=928) rootSound rootSlice4x928Data (by decide +kernel)

private def rootSlice4x944Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x944 : Span (RootGoal 4) 944 960 :=
  checked (ok:=rootOK 4) (start:=944) rootSound rootSlice4x944Data (by decide +kernel)

private def rootSlice4x960Data : List RootWitness := [.low 0,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice4x960 : Span (RootGoal 4) 960 976 :=
  checked (ok:=rootOK 4) (start:=960) rootSound rootSlice4x960Data (by decide +kernel)

private def rootSlice4x976Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x976 : Span (RootGoal 4) 976 992 :=
  checked (ok:=rootOK 4) (start:=976) rootSound rootSlice4x976Data (by decide +kernel)

private def rootSlice4x992Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice4x992 : Span (RootGoal 4) 992 1008 :=
  checked (ok:=rootOK 4) (start:=992) rootSound rootSlice4x992Data (by decide +kernel)

private def rootSlice4x1008Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,2],.cycle [0,3,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice4x1008 : Span (RootGoal 4) 1008 1024 :=
  checked (ok:=rootOK 4) (start:=1008) rootSound rootSlice4x1008Data (by decide +kernel)

private theorem rootRow4 : RootRow 4 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice4x0 rootSlice4x16) (splice 48 rootSlice4x32 rootSlice4x48)) (splice 96 (splice 80 rootSlice4x64 rootSlice4x80) (splice 112 rootSlice4x96 rootSlice4x112))) (splice 192 (splice 160 (splice 144 rootSlice4x128 rootSlice4x144) (splice 176 rootSlice4x160 rootSlice4x176)) (splice 224 (splice 208 rootSlice4x192 rootSlice4x208) (splice 240 rootSlice4x224 rootSlice4x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice4x256 rootSlice4x272) (splice 304 rootSlice4x288 rootSlice4x304)) (splice 352 (splice 336 rootSlice4x320 rootSlice4x336) (splice 368 rootSlice4x352 rootSlice4x368))) (splice 448 (splice 416 (splice 400 rootSlice4x384 rootSlice4x400) (splice 432 rootSlice4x416 rootSlice4x432)) (splice 480 (splice 464 rootSlice4x448 rootSlice4x464) (splice 496 rootSlice4x480 rootSlice4x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice4x512 rootSlice4x528) (splice 560 rootSlice4x544 rootSlice4x560)) (splice 608 (splice 592 rootSlice4x576 rootSlice4x592) (splice 624 rootSlice4x608 rootSlice4x624))) (splice 704 (splice 672 (splice 656 rootSlice4x640 rootSlice4x656) (splice 688 rootSlice4x672 rootSlice4x688)) (splice 736 (splice 720 rootSlice4x704 rootSlice4x720) (splice 752 rootSlice4x736 rootSlice4x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice4x768 rootSlice4x784) (splice 816 rootSlice4x800 rootSlice4x816)) (splice 864 (splice 848 rootSlice4x832 rootSlice4x848) (splice 880 rootSlice4x864 rootSlice4x880))) (splice 960 (splice 928 (splice 912 rootSlice4x896 rootSlice4x912) (splice 944 rootSlice4x928 rootSlice4x944)) (splice 992 (splice 976 rootSlice4x960 rootSlice4x976) (splice 1008 rootSlice4x992 rootSlice4x1008))))))

private def rootSlice5x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x0 : Span (RootGoal 5) 0 16 :=
  checked (ok:=rootOK 5) (start:=0) rootSound rootSlice5x0Data (by decide +kernel)

private def rootSlice5x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice5x16 : Span (RootGoal 5) 16 32 :=
  checked (ok:=rootOK 5) (start:=16) rootSound rootSlice5x16Data (by decide +kernel)

private def rootSlice5x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice5x32 : Span (RootGoal 5) 32 48 :=
  checked (ok:=rootOK 5) (start:=32) rootSound rootSlice5x32Data (by decide +kernel)

private def rootSlice5x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4]
private theorem rootSlice5x48 : Span (RootGoal 5) 48 64 :=
  checked (ok:=rootOK 5) (start:=48) rootSound rootSlice5x48Data (by decide +kernel)

private def rootSlice5x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice5x64 : Span (RootGoal 5) 64 80 :=
  checked (ok:=rootOK 5) (start:=64) rootSound rootSlice5x64Data (by decide +kernel)

private def rootSlice5x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3]
private theorem rootSlice5x80 : Span (RootGoal 5) 80 96 :=
  checked (ok:=rootOK 5) (start:=80) rootSound rootSlice5x80Data (by decide +kernel)

private def rootSlice5x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2]
private theorem rootSlice5x96 : Span (RootGoal 5) 96 112 :=
  checked (ok:=rootOK 5) (start:=96) rootSound rootSlice5x96Data (by decide +kernel)

private def rootSlice5x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [1,2,6],.cycle [0,1,2]]
private theorem rootSlice5x112 : Span (RootGoal 5) 112 128 :=
  checked (ok:=rootOK 5) (start:=112) rootSound rootSlice5x112Data (by decide +kernel)

private def rootSlice5x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x128 : Span (RootGoal 5) 128 144 :=
  checked (ok:=rootOK 5) (start:=128) rootSound rootSlice5x128Data (by decide +kernel)

private def rootSlice5x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4]
private theorem rootSlice5x144 : Span (RootGoal 5) 144 160 :=
  checked (ok:=rootOK 5) (start:=144) rootSound rootSlice5x144Data (by decide +kernel)

private def rootSlice5x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4]
private theorem rootSlice5x160 : Span (RootGoal 5) 160 176 :=
  checked (ok:=rootOK 5) (start:=160) rootSound rootSlice5x160Data (by decide +kernel)

private def rootSlice5x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4]
private theorem rootSlice5x176 : Span (RootGoal 5) 176 192 :=
  checked (ok:=rootOK 5) (start:=176) rootSound rootSlice5x176Data (by decide +kernel)

private def rootSlice5x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice5x192 : Span (RootGoal 5) 192 208 :=
  checked (ok:=rootOK 5) (start:=192) rootSound rootSlice5x192Data (by decide +kernel)

private def rootSlice5x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x208 : Span (RootGoal 5) 208 224 :=
  checked (ok:=rootOK 5) (start:=208) rootSound rootSlice5x208Data (by decide +kernel)

private def rootSlice5x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice5x224 : Span (RootGoal 5) 224 240 :=
  checked (ok:=rootOK 5) (start:=224) rootSound rootSlice5x224Data (by decide +kernel)

private def rootSlice5x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x240 : Span (RootGoal 5) 240 256 :=
  checked (ok:=rootOK 5) (start:=240) rootSound rootSlice5x240Data (by decide +kernel)

private def rootSlice5x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x256 : Span (RootGoal 5) 256 272 :=
  checked (ok:=rootOK 5) (start:=256) rootSound rootSlice5x256Data (by decide +kernel)

private def rootSlice5x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3]
private theorem rootSlice5x272 : Span (RootGoal 5) 272 288 :=
  checked (ok:=rootOK 5) (start:=272) rootSound rootSlice5x272Data (by decide +kernel)

private def rootSlice5x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice5x288 : Span (RootGoal 5) 288 304 :=
  checked (ok:=rootOK 5) (start:=288) rootSound rootSlice5x288Data (by decide +kernel)

private def rootSlice5x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice5x304 : Span (RootGoal 5) 304 320 :=
  checked (ok:=rootOK 5) (start:=304) rootSound rootSlice5x304Data (by decide +kernel)

private def rootSlice5x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3]
private theorem rootSlice5x320 : Span (RootGoal 5) 320 336 :=
  checked (ok:=rootOK 5) (start:=320) rootSound rootSlice5x320Data (by decide +kernel)

private def rootSlice5x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 3,.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3]
private theorem rootSlice5x336 : Span (RootGoal 5) 336 352 :=
  checked (ok:=rootOK 5) (start:=336) rootSound rootSlice5x336Data (by decide +kernel)

private def rootSlice5x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice5x352 : Span (RootGoal 5) 352 368 :=
  checked (ok:=rootOK 5) (start:=352) rootSound rootSlice5x352Data (by decide +kernel)

private def rootSlice5x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice5x368 : Span (RootGoal 5) 368 384 :=
  checked (ok:=rootOK 5) (start:=368) rootSound rootSlice5x368Data (by decide +kernel)

private def rootSlice5x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x384 : Span (RootGoal 5) 384 400 :=
  checked (ok:=rootOK 5) (start:=384) rootSound rootSlice5x384Data (by decide +kernel)

private def rootSlice5x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,6],.low 1,.cycle [0,1,2]]
private theorem rootSlice5x400 : Span (RootGoal 5) 400 416 :=
  checked (ok:=rootOK 5) (start:=400) rootSound rootSlice5x400Data (by decide +kernel)

private def rootSlice5x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,2,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice5x416 : Span (RootGoal 5) 416 432 :=
  checked (ok:=rootOK 5) (start:=416) rootSound rootSlice5x416Data (by decide +kernel)

private def rootSlice5x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x432 : Span (RootGoal 5) 432 448 :=
  checked (ok:=rootOK 5) (start:=432) rootSound rootSlice5x432Data (by decide +kernel)

private def rootSlice5x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,2,3],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice5x448 : Span (RootGoal 5) 448 464 :=
  checked (ok:=rootOK 5) (start:=448) rootSound rootSlice5x448Data (by decide +kernel)

private def rootSlice5x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x464 : Span (RootGoal 5) 464 480 :=
  checked (ok:=rootOK 5) (start:=464) rootSound rootSlice5x464Data (by decide +kernel)

private def rootSlice5x480Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice5x480 : Span (RootGoal 5) 480 496 :=
  checked (ok:=rootOK 5) (start:=480) rootSound rootSlice5x480Data (by decide +kernel)

private def rootSlice5x496Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x496 : Span (RootGoal 5) 496 512 :=
  checked (ok:=rootOK 5) (start:=496) rootSound rootSlice5x496Data (by decide +kernel)

private def rootSlice5x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x512 : Span (RootGoal 5) 512 528 :=
  checked (ok:=rootOK 5) (start:=512) rootSound rootSlice5x512Data (by decide +kernel)

private def rootSlice5x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice5x528 : Span (RootGoal 5) 528 544 :=
  checked (ok:=rootOK 5) (start:=528) rootSound rootSlice5x528Data (by decide +kernel)

private def rootSlice5x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice5x544 : Span (RootGoal 5) 544 560 :=
  checked (ok:=rootOK 5) (start:=544) rootSound rootSlice5x544Data (by decide +kernel)

private def rootSlice5x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice5x560 : Span (RootGoal 5) 560 576 :=
  checked (ok:=rootOK 5) (start:=560) rootSound rootSlice5x560Data (by decide +kernel)

private def rootSlice5x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2]
private theorem rootSlice5x576 : Span (RootGoal 5) 576 592 :=
  checked (ok:=rootOK 5) (start:=576) rootSound rootSlice5x576Data (by decide +kernel)

private def rootSlice5x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice5x592 : Span (RootGoal 5) 592 608 :=
  checked (ok:=rootOK 5) (start:=592) rootSound rootSlice5x592Data (by decide +kernel)

private def rootSlice5x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2]
private theorem rootSlice5x608 : Span (RootGoal 5) 608 624 :=
  checked (ok:=rootOK 5) (start:=608) rootSound rootSlice5x608Data (by decide +kernel)

private def rootSlice5x624Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice5x624 : Span (RootGoal 5) 624 640 :=
  checked (ok:=rootOK 5) (start:=624) rootSound rootSlice5x624Data (by decide +kernel)

private def rootSlice5x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x640 : Span (RootGoal 5) 640 656 :=
  checked (ok:=rootOK 5) (start:=640) rootSound rootSlice5x640Data (by decide +kernel)

private def rootSlice5x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice5x656 : Span (RootGoal 5) 656 672 :=
  checked (ok:=rootOK 5) (start:=656) rootSound rootSlice5x656Data (by decide +kernel)

private def rootSlice5x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [3,4,5],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice5x672 : Span (RootGoal 5) 672 688 :=
  checked (ok:=rootOK 5) (start:=672) rootSound rootSlice5x672Data (by decide +kernel)

private def rootSlice5x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 4,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x688 : Span (RootGoal 5) 688 704 :=
  checked (ok:=rootOK 5) (start:=688) rootSound rootSlice5x688Data (by decide +kernel)

private def rootSlice5x704Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,2,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice5x704 : Span (RootGoal 5) 704 720 :=
  checked (ok:=rootOK 5) (start:=704) rootSound rootSlice5x704Data (by decide +kernel)

private def rootSlice5x720Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x720 : Span (RootGoal 5) 720 736 :=
  checked (ok:=rootOK 5) (start:=720) rootSound rootSlice5x720Data (by decide +kernel)

private def rootSlice5x736Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice5x736 : Span (RootGoal 5) 736 752 :=
  checked (ok:=rootOK 5) (start:=736) rootSound rootSlice5x736Data (by decide +kernel)

private def rootSlice5x752Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x752 : Span (RootGoal 5) 752 768 :=
  checked (ok:=rootOK 5) (start:=752) rootSound rootSlice5x752Data (by decide +kernel)

private def rootSlice5x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x768 : Span (RootGoal 5) 768 784 :=
  checked (ok:=rootOK 5) (start:=768) rootSound rootSlice5x768Data (by decide +kernel)

private def rootSlice5x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice5x784 : Span (RootGoal 5) 784 800 :=
  checked (ok:=rootOK 5) (start:=784) rootSound rootSlice5x784Data (by decide +kernel)

private def rootSlice5x800Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,2,4],.low 0,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice5x800 : Span (RootGoal 5) 800 816 :=
  checked (ok:=rootOK 5) (start:=800) rootSound rootSlice5x800Data (by decide +kernel)

private def rootSlice5x816Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice5x816 : Span (RootGoal 5) 816 832 :=
  checked (ok:=rootOK 5) (start:=816) rootSound rootSlice5x816Data (by decide +kernel)

private def rootSlice5x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [3,4,5],.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice5x832 : Span (RootGoal 5) 832 848 :=
  checked (ok:=rootOK 5) (start:=832) rootSound rootSlice5x832Data (by decide +kernel)

private def rootSlice5x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice5x848 : Span (RootGoal 5) 848 864 :=
  checked (ok:=rootOK 5) (start:=848) rootSound rootSlice5x848Data (by decide +kernel)

private def rootSlice5x864Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice5x864 : Span (RootGoal 5) 864 880 :=
  checked (ok:=rootOK 5) (start:=864) rootSound rootSlice5x864Data (by decide +kernel)

private def rootSlice5x880Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice5x880 : Span (RootGoal 5) 880 896 :=
  checked (ok:=rootOK 5) (start:=880) rootSound rootSlice5x880Data (by decide +kernel)

private def rootSlice5x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1]
private theorem rootSlice5x896 : Span (RootGoal 5) 896 912 :=
  checked (ok:=rootOK 5) (start:=896) rootSound rootSlice5x896Data (by decide +kernel)

private def rootSlice5x912Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice5x912 : Span (RootGoal 5) 912 928 :=
  checked (ok:=rootOK 5) (start:=912) rootSound rootSlice5x912Data (by decide +kernel)

private def rootSlice5x928Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,2,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice5x928 : Span (RootGoal 5) 928 944 :=
  checked (ok:=rootOK 5) (start:=928) rootSound rootSlice5x928Data (by decide +kernel)

private def rootSlice5x944Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x944 : Span (RootGoal 5) 944 960 :=
  checked (ok:=rootOK 5) (start:=944) rootSound rootSlice5x944Data (by decide +kernel)

private def rootSlice5x960Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,2,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice5x960 : Span (RootGoal 5) 960 976 :=
  checked (ok:=rootOK 5) (start:=960) rootSound rootSlice5x960Data (by decide +kernel)

private def rootSlice5x976Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x976 : Span (RootGoal 5) 976 992 :=
  checked (ok:=rootOK 5) (start:=976) rootSound rootSlice5x976Data (by decide +kernel)

private def rootSlice5x992Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,3],.low 0,.low 0,.low 0,.cycle [0,1,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice5x992 : Span (RootGoal 5) 992 1008 :=
  checked (ok:=rootOK 5) (start:=992) rootSound rootSlice5x992Data (by decide +kernel)

private def rootSlice5x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice5x1008 : Span (RootGoal 5) 1008 1024 :=
  checked (ok:=rootOK 5) (start:=1008) rootSound rootSlice5x1008Data (by decide +kernel)

private theorem rootRow5 : RootRow 5 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice5x0 rootSlice5x16) (splice 48 rootSlice5x32 rootSlice5x48)) (splice 96 (splice 80 rootSlice5x64 rootSlice5x80) (splice 112 rootSlice5x96 rootSlice5x112))) (splice 192 (splice 160 (splice 144 rootSlice5x128 rootSlice5x144) (splice 176 rootSlice5x160 rootSlice5x176)) (splice 224 (splice 208 rootSlice5x192 rootSlice5x208) (splice 240 rootSlice5x224 rootSlice5x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice5x256 rootSlice5x272) (splice 304 rootSlice5x288 rootSlice5x304)) (splice 352 (splice 336 rootSlice5x320 rootSlice5x336) (splice 368 rootSlice5x352 rootSlice5x368))) (splice 448 (splice 416 (splice 400 rootSlice5x384 rootSlice5x400) (splice 432 rootSlice5x416 rootSlice5x432)) (splice 480 (splice 464 rootSlice5x448 rootSlice5x464) (splice 496 rootSlice5x480 rootSlice5x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice5x512 rootSlice5x528) (splice 560 rootSlice5x544 rootSlice5x560)) (splice 608 (splice 592 rootSlice5x576 rootSlice5x592) (splice 624 rootSlice5x608 rootSlice5x624))) (splice 704 (splice 672 (splice 656 rootSlice5x640 rootSlice5x656) (splice 688 rootSlice5x672 rootSlice5x688)) (splice 736 (splice 720 rootSlice5x704 rootSlice5x720) (splice 752 rootSlice5x736 rootSlice5x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice5x768 rootSlice5x784) (splice 816 rootSlice5x800 rootSlice5x816)) (splice 864 (splice 848 rootSlice5x832 rootSlice5x848) (splice 880 rootSlice5x864 rootSlice5x880))) (splice 960 (splice 928 (splice 912 rootSlice5x896 rootSlice5x912) (splice 944 rootSlice5x928 rootSlice5x944)) (splice 992 (splice 976 rootSlice5x960 rootSlice5x976) (splice 1008 rootSlice5x992 rootSlice5x1008))))))

theorem rootGroup3 : Span RootRow 3 6 :=
  (splice 4 (rowUnit 3 rootRow3) (splice 5 (rowUnit 4 rootRow4) (rowUnit 5 rootRow5)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
