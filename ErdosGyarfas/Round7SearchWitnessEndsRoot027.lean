import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice27x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice27x0 : Span (RootGoal 27) 0 16 :=
  checked (ok:=rootOK 27) (start:=0) rootSound rootSlice27x0Data (by decide +kernel)

private def rootSlice27x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice27x16 : Span (RootGoal 27) 16 32 :=
  checked (ok:=rootOK 27) (start:=16) rootSound rootSlice27x16Data (by decide +kernel)

private def rootSlice27x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice27x32 : Span (RootGoal 27) 32 48 :=
  checked (ok:=rootOK 27) (start:=32) rootSound rootSlice27x32Data (by decide +kernel)

private def rootSlice27x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice27x48 : Span (RootGoal 27) 48 64 :=
  checked (ok:=rootOK 27) (start:=48) rootSound rootSlice27x48Data (by decide +kernel)

private def rootSlice27x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice27x64 : Span (RootGoal 27) 64 80 :=
  checked (ok:=rootOK 27) (start:=64) rootSound rootSlice27x64Data (by decide +kernel)

private def rootSlice27x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice27x80 : Span (RootGoal 27) 80 96 :=
  checked (ok:=rootOK 27) (start:=80) rootSound rootSlice27x80Data (by decide +kernel)

private def rootSlice27x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice27x96 : Span (RootGoal 27) 96 112 :=
  checked (ok:=rootOK 27) (start:=96) rootSound rootSlice27x96Data (by decide +kernel)

private def rootSlice27x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice27x112 : Span (RootGoal 27) 112 128 :=
  checked (ok:=rootOK 27) (start:=112) rootSound rootSlice27x112Data (by decide +kernel)

private def rootSlice27x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice27x128 : Span (RootGoal 27) 128 144 :=
  checked (ok:=rootOK 27) (start:=128) rootSound rootSlice27x128Data (by decide +kernel)

private def rootSlice27x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice27x144 : Span (RootGoal 27) 144 160 :=
  checked (ok:=rootOK 27) (start:=144) rootSound rootSlice27x144Data (by decide +kernel)

private def rootSlice27x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice27x160 : Span (RootGoal 27) 160 176 :=
  checked (ok:=rootOK 27) (start:=160) rootSound rootSlice27x160Data (by decide +kernel)

private def rootSlice27x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice27x176 : Span (RootGoal 27) 176 192 :=
  checked (ok:=rootOK 27) (start:=176) rootSound rootSlice27x176Data (by decide +kernel)

private def rootSlice27x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice27x192 : Span (RootGoal 27) 192 208 :=
  checked (ok:=rootOK 27) (start:=192) rootSound rootSlice27x192Data (by decide +kernel)

private def rootSlice27x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,10,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x208 : Span (RootGoal 27) 208 224 :=
  checked (ok:=rootOK 27) (start:=208) rootSound rootSlice27x208Data (by decide +kernel)

private def rootSlice27x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,4,11,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice27x224 : Span (RootGoal 27) 224 240 :=
  checked (ok:=rootOK 27) (start:=224) rootSound rootSlice27x224Data (by decide +kernel)

private def rootSlice27x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x240 : Span (RootGoal 27) 240 256 :=
  checked (ok:=rootOK 27) (start:=240) rootSound rootSlice27x240Data (by decide +kernel)

private def rootSlice27x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice27x256 : Span (RootGoal 27) 256 272 :=
  checked (ok:=rootOK 27) (start:=256) rootSound rootSlice27x256Data (by decide +kernel)

private def rootSlice27x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice27x272 : Span (RootGoal 27) 272 288 :=
  checked (ok:=rootOK 27) (start:=272) rootSound rootSlice27x272Data (by decide +kernel)

private def rootSlice27x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice27x288 : Span (RootGoal 27) 288 304 :=
  checked (ok:=rootOK 27) (start:=288) rootSound rootSlice27x288Data (by decide +kernel)

private def rootSlice27x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,10,5],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice27x304 : Span (RootGoal 27) 304 320 :=
  checked (ok:=rootOK 27) (start:=304) rootSound rootSlice27x304Data (by decide +kernel)

private def rootSlice27x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice27x320 : Span (RootGoal 27) 320 336 :=
  checked (ok:=rootOK 27) (start:=320) rootSound rootSlice27x320Data (by decide +kernel)

private def rootSlice27x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice27x336 : Span (RootGoal 27) 336 352 :=
  checked (ok:=rootOK 27) (start:=336) rootSound rootSlice27x336Data (by decide +kernel)

private def rootSlice27x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,10,5],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice27x352 : Span (RootGoal 27) 352 368 :=
  checked (ok:=rootOK 27) (start:=352) rootSound rootSlice27x352Data (by decide +kernel)

private def rootSlice27x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice27x368 : Span (RootGoal 27) 368 384 :=
  checked (ok:=rootOK 27) (start:=368) rootSound rootSlice27x368Data (by decide +kernel)

private def rootSlice27x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6,8],.low 1,.cycle [0,2,3]]
private theorem rootSlice27x384 : Span (RootGoal 27) 384 400 :=
  checked (ok:=rootOK 27) (start:=384) rootSound rootSlice27x384Data (by decide +kernel)

private def rootSlice27x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x400 : Span (RootGoal 27) 400 416 :=
  checked (ok:=rootOK 27) (start:=400) rootSound rootSlice27x400Data (by decide +kernel)

private def rootSlice27x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,11,8],.cycle [0,1,6,8],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,2,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice27x416 : Span (RootGoal 27) 416 432 :=
  checked (ok:=rootOK 27) (start:=416) rootSound rootSlice27x416Data (by decide +kernel)

private def rootSlice27x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x432 : Span (RootGoal 27) 432 448 :=
  checked (ok:=rootOK 27) (start:=432) rootSound rootSlice27x432Data (by decide +kernel)

private def rootSlice27x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,10,5],.cycle [0,1,6,8],.cycle [0,2,3],.cycle [0,2,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice27x448 : Span (RootGoal 27) 448 464 :=
  checked (ok:=rootOK 27) (start:=448) rootSound rootSlice27x448Data (by decide +kernel)

private def rootSlice27x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x464 : Span (RootGoal 27) 464 480 :=
  checked (ok:=rootOK 27) (start:=464) rootSound rootSlice27x464Data (by decide +kernel)

private def rootSlice27x480Data : List RootWitness := [.low 0,.cycle [0,1,6,8],.cycle [1,3,2,4],.cycle [0,1,3,2],.cycle [0,3,10,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,11,8],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice27x480 : Span (RootGoal 27) 480 496 :=
  checked (ok:=rootOK 27) (start:=480) rootSound rootSlice27x480Data (by decide +kernel)

private def rootSlice27x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x496 : Span (RootGoal 27) 496 512 :=
  checked (ok:=rootOK 27) (start:=496) rootSound rootSlice27x496Data (by decide +kernel)

private def rootSlice27x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice27x512 : Span (RootGoal 27) 512 528 :=
  checked (ok:=rootOK 27) (start:=512) rootSound rootSlice27x512Data (by decide +kernel)

private def rootSlice27x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice27x528 : Span (RootGoal 27) 528 544 :=
  checked (ok:=rootOK 27) (start:=528) rootSound rootSlice27x528Data (by decide +kernel)

private def rootSlice27x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice27x544 : Span (RootGoal 27) 544 560 :=
  checked (ok:=rootOK 27) (start:=544) rootSound rootSlice27x544Data (by decide +kernel)

private def rootSlice27x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,4,11,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice27x560 : Span (RootGoal 27) 560 576 :=
  checked (ok:=rootOK 27) (start:=560) rootSound rootSlice27x560Data (by decide +kernel)

private def rootSlice27x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice27x576 : Span (RootGoal 27) 576 592 :=
  checked (ok:=rootOK 27) (start:=576) rootSound rootSlice27x576Data (by decide +kernel)

private def rootSlice27x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,10,5],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice27x592 : Span (RootGoal 27) 592 608 :=
  checked (ok:=rootOK 27) (start:=592) rootSound rootSlice27x592Data (by decide +kernel)

private def rootSlice27x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice27x608 : Span (RootGoal 27) 608 624 :=
  checked (ok:=rootOK 27) (start:=608) rootSound rootSlice27x608Data (by decide +kernel)

private def rootSlice27x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice27x624 : Span (RootGoal 27) 624 640 :=
  checked (ok:=rootOK 27) (start:=624) rootSound rootSlice27x624Data (by decide +kernel)

private def rootSlice27x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,6,8],.low 1,.low 2,.low 1,.cycle [0,2,3]]
private theorem rootSlice27x640 : Span (RootGoal 27) 640 656 :=
  checked (ok:=rootOK 27) (start:=640) rootSound rootSlice27x640Data (by decide +kernel)

private def rootSlice27x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,11,8],.cycle [0,1,6,8],.cycle [0,2,3,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x656 : Span (RootGoal 27) 656 672 :=
  checked (ok:=rootOK 27) (start:=656) rootSound rootSlice27x656Data (by decide +kernel)

private def rootSlice27x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,3,2],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice27x672 : Span (RootGoal 27) 672 688 :=
  checked (ok:=rootOK 27) (start:=672) rootSound rootSlice27x672Data (by decide +kernel)

private def rootSlice27x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x688 : Span (RootGoal 27) 688 704 :=
  checked (ok:=rootOK 27) (start:=688) rootSound rootSlice27x688Data (by decide +kernel)

private def rootSlice27x704Data : List RootWitness := [.low 0,.low 2,.cycle [1,4,11,7],.cycle [0,1,6,8],.low 2,.low 2,.cycle [0,2,3],.cycle [0,2,3],.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice27x704 : Span (RootGoal 27) 704 720 :=
  checked (ok:=rootOK 27) (start:=704) rootSound rootSlice27x704Data (by decide +kernel)

private def rootSlice27x720Data : List RootWitness := [.low 0,.cycle [0,1,6,8],.cycle [1,2,3,4],.cycle [0,1,2],.cycle [0,3,10,5],.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,11,8],.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x720 : Span (RootGoal 27) 720 736 :=
  checked (ok:=rootOK 27) (start:=720) rootSound rootSlice27x720Data (by decide +kernel)

private def rootSlice27x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice27x736 : Span (RootGoal 27) 736 752 :=
  checked (ok:=rootOK 27) (start:=736) rootSound rootSlice27x736Data (by decide +kernel)

private def rootSlice27x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x752 : Span (RootGoal 27) 752 768 :=
  checked (ok:=rootOK 27) (start:=752) rootSound rootSlice27x752Data (by decide +kernel)

private def rootSlice27x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,6,8],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,2,4]]
private theorem rootSlice27x768 : Span (RootGoal 27) 768 784 :=
  checked (ok:=rootOK 27) (start:=768) rootSound rootSlice27x768Data (by decide +kernel)

private def rootSlice27x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,10,5],.cycle [0,1,6,8],.cycle [0,2,4,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice27x784 : Span (RootGoal 27) 784 800 :=
  checked (ok:=rootOK 27) (start:=784) rootSound rootSlice27x784Data (by decide +kernel)

private def rootSlice27x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,4,3,1,7,11,8],.cycle [0,1,6,8],.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,2,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice27x800 : Span (RootGoal 27) 800 816 :=
  checked (ok:=rootOK 27) (start:=800) rootSound rootSlice27x800Data (by decide +kernel)

private def rootSlice27x816Data : List RootWitness := [.low 0,.cycle [0,1,6,8],.cycle [1,2,4,3],.cycle [0,1,2],.cycle [0,3,10,5],.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.cycle [0,4,11,8],.cycle [0,1,2,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice27x816 : Span (RootGoal 27) 816 832 :=
  checked (ok:=rootOK 27) (start:=816) rootSound rootSlice27x816Data (by decide +kernel)

private def rootSlice27x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,4,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice27x832 : Span (RootGoal 27) 832 848 :=
  checked (ok:=rootOK 27) (start:=832) rootSound rootSlice27x832Data (by decide +kernel)

private def rootSlice27x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice27x848 : Span (RootGoal 27) 848 864 :=
  checked (ok:=rootOK 27) (start:=848) rootSound rootSlice27x848Data (by decide +kernel)

private def rootSlice27x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice27x864 : Span (RootGoal 27) 864 880 :=
  checked (ok:=rootOK 27) (start:=864) rootSound rootSlice27x864Data (by decide +kernel)

private def rootSlice27x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice27x880 : Span (RootGoal 27) 880 896 :=
  checked (ok:=rootOK 27) (start:=880) rootSound rootSlice27x880Data (by decide +kernel)

private def rootSlice27x896Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice27x896 : Span (RootGoal 27) 896 912 :=
  checked (ok:=rootOK 27) (start:=896) rootSound rootSlice27x896Data (by decide +kernel)

private def rootSlice27x912Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [0,1,2],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x912 : Span (RootGoal 27) 912 928 :=
  checked (ok:=rootOK 27) (start:=912) rootSound rootSlice27x912Data (by decide +kernel)

private def rootSlice27x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice27x928 : Span (RootGoal 27) 928 944 :=
  checked (ok:=rootOK 27) (start:=928) rootSound rootSlice27x928Data (by decide +kernel)

private def rootSlice27x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x944 : Span (RootGoal 27) 944 960 :=
  checked (ok:=rootOK 27) (start:=944) rootSound rootSlice27x944Data (by decide +kernel)

private def rootSlice27x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,3],.cycle [0,2,3],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice27x960 : Span (RootGoal 27) 960 976 :=
  checked (ok:=rootOK 27) (start:=960) rootSound rootSlice27x960Data (by decide +kernel)

private def rootSlice27x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x976 : Span (RootGoal 27) 976 992 :=
  checked (ok:=rootOK 27) (start:=976) rootSound rootSlice27x976Data (by decide +kernel)

private def rootSlice27x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice27x992 : Span (RootGoal 27) 992 1008 :=
  checked (ok:=rootOK 27) (start:=992) rootSound rootSlice27x992Data (by decide +kernel)

private def rootSlice27x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice27x1008 : Span (RootGoal 27) 1008 1024 :=
  checked (ok:=rootOK 27) (start:=1008) rootSound rootSlice27x1008Data (by decide +kernel)

private theorem rootRow27 : RootRow 27 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice27x0 rootSlice27x16) (splice 48 rootSlice27x32 rootSlice27x48)) (splice 96 (splice 80 rootSlice27x64 rootSlice27x80) (splice 112 rootSlice27x96 rootSlice27x112))) (splice 192 (splice 160 (splice 144 rootSlice27x128 rootSlice27x144) (splice 176 rootSlice27x160 rootSlice27x176)) (splice 224 (splice 208 rootSlice27x192 rootSlice27x208) (splice 240 rootSlice27x224 rootSlice27x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice27x256 rootSlice27x272) (splice 304 rootSlice27x288 rootSlice27x304)) (splice 352 (splice 336 rootSlice27x320 rootSlice27x336) (splice 368 rootSlice27x352 rootSlice27x368))) (splice 448 (splice 416 (splice 400 rootSlice27x384 rootSlice27x400) (splice 432 rootSlice27x416 rootSlice27x432)) (splice 480 (splice 464 rootSlice27x448 rootSlice27x464) (splice 496 rootSlice27x480 rootSlice27x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice27x512 rootSlice27x528) (splice 560 rootSlice27x544 rootSlice27x560)) (splice 608 (splice 592 rootSlice27x576 rootSlice27x592) (splice 624 rootSlice27x608 rootSlice27x624))) (splice 704 (splice 672 (splice 656 rootSlice27x640 rootSlice27x656) (splice 688 rootSlice27x672 rootSlice27x688)) (splice 736 (splice 720 rootSlice27x704 rootSlice27x720) (splice 752 rootSlice27x736 rootSlice27x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice27x768 rootSlice27x784) (splice 816 rootSlice27x800 rootSlice27x816)) (splice 864 (splice 848 rootSlice27x832 rootSlice27x848) (splice 880 rootSlice27x864 rootSlice27x880))) (splice 960 (splice 928 (splice 912 rootSlice27x896 rootSlice27x912) (splice 944 rootSlice27x928 rootSlice27x944)) (splice 992 (splice 976 rootSlice27x960 rootSlice27x976) (splice 1008 rootSlice27x992 rootSlice27x1008))))))

private def rootSlice28x0Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x0 : Span (RootGoal 28) 0 16 :=
  checked (ok:=rootOK 28) (start:=0) rootSound rootSlice28x0Data (by decide +kernel)

private def rootSlice28x16Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice28x16 : Span (RootGoal 28) 16 32 :=
  checked (ok:=rootOK 28) (start:=16) rootSound rootSlice28x16Data (by decide +kernel)

private def rootSlice28x32Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice28x32 : Span (RootGoal 28) 32 48 :=
  checked (ok:=rootOK 28) (start:=32) rootSound rootSlice28x32Data (by decide +kernel)

private def rootSlice28x48Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice28x48 : Span (RootGoal 28) 48 64 :=
  checked (ok:=rootOK 28) (start:=48) rootSound rootSlice28x48Data (by decide +kernel)

private def rootSlice28x64Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice28x64 : Span (RootGoal 28) 64 80 :=
  checked (ok:=rootOK 28) (start:=64) rootSound rootSlice28x64Data (by decide +kernel)

private def rootSlice28x80Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 3,.low 3,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice28x80 : Span (RootGoal 28) 80 96 :=
  checked (ok:=rootOK 28) (start:=80) rootSound rootSlice28x80Data (by decide +kernel)

private def rootSlice28x96Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice28x96 : Span (RootGoal 28) 96 112 :=
  checked (ok:=rootOK 28) (start:=96) rootSound rootSlice28x96Data (by decide +kernel)

private def rootSlice28x112Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice28x112 : Span (RootGoal 28) 112 128 :=
  checked (ok:=rootOK 28) (start:=112) rootSound rootSlice28x112Data (by decide +kernel)

private def rootSlice28x128Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x128 : Span (RootGoal 28) 128 144 :=
  checked (ok:=rootOK 28) (start:=128) rootSound rootSlice28x128Data (by decide +kernel)

private def rootSlice28x144Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice28x144 : Span (RootGoal 28) 144 160 :=
  checked (ok:=rootOK 28) (start:=144) rootSound rootSlice28x144Data (by decide +kernel)

private def rootSlice28x160Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice28x160 : Span (RootGoal 28) 160 176 :=
  checked (ok:=rootOK 28) (start:=160) rootSound rootSlice28x160Data (by decide +kernel)

private def rootSlice28x176Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice28x176 : Span (RootGoal 28) 176 192 :=
  checked (ok:=rootOK 28) (start:=176) rootSound rootSlice28x176Data (by decide +kernel)

private def rootSlice28x192Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice28x192 : Span (RootGoal 28) 192 208 :=
  checked (ok:=rootOK 28) (start:=192) rootSound rootSlice28x192Data (by decide +kernel)

private def rootSlice28x208Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x208 : Span (RootGoal 28) 208 224 :=
  checked (ok:=rootOK 28) (start:=208) rootSound rootSlice28x208Data (by decide +kernel)

private def rootSlice28x224Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [0,2,3,1,4,9,10,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice28x224 : Span (RootGoal 28) 224 240 :=
  checked (ok:=rootOK 28) (start:=224) rootSound rootSlice28x224Data (by decide +kernel)

private def rootSlice28x240Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x240 : Span (RootGoal 28) 240 256 :=
  checked (ok:=rootOK 28) (start:=240) rootSound rootSlice28x240Data (by decide +kernel)

private def rootSlice28x256Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x256 : Span (RootGoal 28) 256 272 :=
  checked (ok:=rootOK 28) (start:=256) rootSound rootSlice28x256Data (by decide +kernel)

private def rootSlice28x272Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 1,.low 3,.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice28x272 : Span (RootGoal 28) 272 288 :=
  checked (ok:=rootOK 28) (start:=272) rootSound rootSlice28x272Data (by decide +kernel)

private def rootSlice28x288Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice28x288 : Span (RootGoal 28) 288 304 :=
  checked (ok:=rootOK 28) (start:=288) rootSound rootSlice28x288Data (by decide +kernel)

private def rootSlice28x304Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 4,.low 4,.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice28x304 : Span (RootGoal 28) 304 320 :=
  checked (ok:=rootOK 28) (start:=304) rootSound rootSlice28x304Data (by decide +kernel)

private def rootSlice28x320Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 3,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice28x320 : Span (RootGoal 28) 320 336 :=
  checked (ok:=rootOK 28) (start:=320) rootSound rootSlice28x320Data (by decide +kernel)

private def rootSlice28x336Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 3,.low 3,.low 3,.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice28x336 : Span (RootGoal 28) 336 352 :=
  checked (ok:=rootOK 28) (start:=336) rootSound rootSlice28x336Data (by decide +kernel)

private def rootSlice28x352Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,3,5,8],.cycle [0,1,3],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice28x352 : Span (RootGoal 28) 352 368 :=
  checked (ok:=rootOK 28) (start:=352) rootSound rootSlice28x352Data (by decide +kernel)

private def rootSlice28x368Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice28x368 : Span (RootGoal 28) 368 384 :=
  checked (ok:=rootOK 28) (start:=368) rootSound rootSlice28x368Data (by decide +kernel)

private def rootSlice28x384Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x384 : Span (RootGoal 28) 384 400 :=
  checked (ok:=rootOK 28) (start:=384) rootSound rootSlice28x384Data (by decide +kernel)

private def rootSlice28x400Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 4,.low 1,.low 4,.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,2,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice28x400 : Span (RootGoal 28) 400 416 :=
  checked (ok:=rootOK 28) (start:=400) rootSound rootSlice28x400Data (by decide +kernel)

private def rootSlice28x416Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [0,1,3,2,4,9,10,8],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice28x416 : Span (RootGoal 28) 416 432 :=
  checked (ok:=rootOK 28) (start:=416) rootSound rootSlice28x416Data (by decide +kernel)

private def rootSlice28x432Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x432 : Span (RootGoal 28) 432 448 :=
  checked (ok:=rootOK 28) (start:=432) rootSound rootSlice28x432Data (by decide +kernel)

private def rootSlice28x448Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,3,5,8],.low 1,.cycle [0,2,3],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice28x448 : Span (RootGoal 28) 448 464 :=
  checked (ok:=rootOK 28) (start:=448) rootSound rootSlice28x448Data (by decide +kernel)

private def rootSlice28x464Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x464 : Span (RootGoal 28) 464 480 :=
  checked (ok:=rootOK 28) (start:=464) rootSound rootSlice28x464Data (by decide +kernel)

private def rootSlice28x480Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,3,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice28x480 : Span (RootGoal 28) 480 496 :=
  checked (ok:=rootOK 28) (start:=480) rootSound rootSlice28x480Data (by decide +kernel)

private def rootSlice28x496Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x496 : Span (RootGoal 28) 496 512 :=
  checked (ok:=rootOK 28) (start:=496) rootSound rootSlice28x496Data (by decide +kernel)

private def rootSlice28x512Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x512 : Span (RootGoal 28) 512 528 :=
  checked (ok:=rootOK 28) (start:=512) rootSound rootSlice28x512Data (by decide +kernel)

private def rootSlice28x528Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice28x528 : Span (RootGoal 28) 528 544 :=
  checked (ok:=rootOK 28) (start:=528) rootSound rootSlice28x528Data (by decide +kernel)

private def rootSlice28x544Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice28x544 : Span (RootGoal 28) 544 560 :=
  checked (ok:=rootOK 28) (start:=544) rootSound rootSlice28x544Data (by decide +kernel)

private def rootSlice28x560Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 4,.low 4,.low 0,.low 2,.cycle [1,2,6,7],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice28x560 : Span (RootGoal 28) 560 576 :=
  checked (ok:=rootOK 28) (start:=560) rootSound rootSlice28x560Data (by decide +kernel)

private def rootSlice28x576Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 1,.low 2,.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice28x576 : Span (RootGoal 28) 576 592 :=
  checked (ok:=rootOK 28) (start:=576) rootSound rootSlice28x576Data (by decide +kernel)

private def rootSlice28x592Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.cycle [0,3,5,8],.cycle [0,1,2],.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice28x592 : Span (RootGoal 28) 592 608 :=
  checked (ok:=rootOK 28) (start:=592) rootSound rootSlice28x592Data (by decide +kernel)

private def rootSlice28x608Data : List RootWitness := [.low 0,.low 0,.low 0,.low 2,.low 0,.low 2,.low 2,.low 2,.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice28x608 : Span (RootGoal 28) 608 624 :=
  checked (ok:=rootOK 28) (start:=608) rootSound rootSlice28x608Data (by decide +kernel)

private def rootSlice28x624Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice28x624 : Span (RootGoal 28) 624 640 :=
  checked (ok:=rootOK 28) (start:=624) rootSound rootSlice28x624Data (by decide +kernel)

private def rootSlice28x640Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x640 : Span (RootGoal 28) 640 656 :=
  checked (ok:=rootOK 28) (start:=640) rootSound rootSlice28x640Data (by decide +kernel)

private def rootSlice28x656Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 1,.low 4,.low 0,.cycle [1,2,6,7],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice28x656 : Span (RootGoal 28) 656 672 :=
  checked (ok:=rootOK 28) (start:=656) rootSound rootSlice28x656Data (by decide +kernel)

private def rootSlice28x672Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 2,.low 1,.low 4,.low 0,.low 2,.low 1,.cycle [0,1,3,2],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice28x672 : Span (RootGoal 28) 672 688 :=
  checked (ok:=rootOK 28) (start:=672) rootSound rootSlice28x672Data (by decide +kernel)

private def rootSlice28x688Data : List RootWitness := [.low 0,.low 0,.low 0,.low 4,.low 0,.low 4,.low 4,.low 4,.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x688 : Span (RootGoal 28) 688 704 :=
  checked (ok:=rootOK 28) (start:=688) rootSound rootSlice28x688Data (by decide +kernel)

private def rootSlice28x704Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,4,3,5,11,6,2],.low 0,.low 2,.low 1,.cycle [0,2,3],.low 0,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice28x704 : Span (RootGoal 28) 704 720 :=
  checked (ok:=rootOK 28) (start:=704) rootSound rootSlice28x704Data (by decide +kernel)

private def rootSlice28x720Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x720 : Span (RootGoal 28) 720 736 :=
  checked (ok:=rootOK 28) (start:=720) rootSound rootSlice28x720Data (by decide +kernel)

private def rootSlice28x736Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice28x736 : Span (RootGoal 28) 736 752 :=
  checked (ok:=rootOK 28) (start:=736) rootSound rootSlice28x736Data (by decide +kernel)

private def rootSlice28x752Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x752 : Span (RootGoal 28) 752 768 :=
  checked (ok:=rootOK 28) (start:=752) rootSound rootSlice28x752Data (by decide +kernel)

private def rootSlice28x768Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x768 : Span (RootGoal 28) 768 784 :=
  checked (ok:=rootOK 28) (start:=768) rootSound rootSlice28x768Data (by decide +kernel)

private def rootSlice28x784Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [0,3,5,8],.low 1,.cycle [0,1,2],.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice28x784 : Span (RootGoal 28) 784 800 :=
  checked (ok:=rootOK 28) (start:=784) rootSound rootSlice28x784Data (by decide +kernel)

private def rootSlice28x800Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,3,4,9,11,5,8],.low 0,.low 2,.low 1,.cycle [0,1,3],.low 0,.low 2,.low 1,.cycle [0,2,4],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice28x800 : Span (RootGoal 28) 800 816 :=
  checked (ok:=rootOK 28) (start:=800) rootSound rootSlice28x800Data (by decide +kernel)

private def rootSlice28x816Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.low 0,.cycle [0,1,2,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice28x816 : Span (RootGoal 28) 816 832 :=
  checked (ok:=rootOK 28) (start:=816) rootSound rootSlice28x816Data (by decide +kernel)

private def rootSlice28x832Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.low 2,.low 1,.cycle [0,1,4,2],.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice28x832 : Span (RootGoal 28) 832 848 :=
  checked (ok:=rootOK 28) (start:=832) rootSound rootSlice28x832Data (by decide +kernel)

private def rootSlice28x848Data : List RootWitness := [.low 0,.low 0,.low 0,.low 3,.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice28x848 : Span (RootGoal 28) 848 864 :=
  checked (ok:=rootOK 28) (start:=848) rootSound rootSlice28x848Data (by decide +kernel)

private def rootSlice28x864Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 0,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice28x864 : Span (RootGoal 28) 864 880 :=
  checked (ok:=rootOK 28) (start:=864) rootSound rootSlice28x864Data (by decide +kernel)

private def rootSlice28x880Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice28x880 : Span (RootGoal 28) 880 896 :=
  checked (ok:=rootOK 28) (start:=880) rootSound rootSlice28x880Data (by decide +kernel)

private def rootSlice28x896Data : List RootWitness := [.low 0,.low 0,.low 0,.low 1,.low 0,.low 1,.low 1,.low 1,.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice28x896 : Span (RootGoal 28) 896 912 :=
  checked (ok:=rootOK 28) (start:=896) rootSound rootSlice28x896Data (by decide +kernel)

private def rootSlice28x912Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice28x912 : Span (RootGoal 28) 912 928 :=
  checked (ok:=rootOK 28) (start:=912) rootSound rootSlice28x912Data (by decide +kernel)

private def rootSlice28x928Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice28x928 : Span (RootGoal 28) 928 944 :=
  checked (ok:=rootOK 28) (start:=928) rootSound rootSlice28x928Data (by decide +kernel)

private def rootSlice28x944Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x944 : Span (RootGoal 28) 944 960 :=
  checked (ok:=rootOK 28) (start:=944) rootSound rootSlice28x944Data (by decide +kernel)

private def rootSlice28x960Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [2,3,4],.low 0,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 0,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice28x960 : Span (RootGoal 28) 960 976 :=
  checked (ok:=rootOK 28) (start:=960) rootSound rootSlice28x960Data (by decide +kernel)

private def rootSlice28x976Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x976 : Span (RootGoal 28) 976 992 :=
  checked (ok:=rootOK 28) (start:=976) rootSound rootSlice28x976Data (by decide +kernel)

private def rootSlice28x992Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [1,3,4],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice28x992 : Span (RootGoal 28) 992 1008 :=
  checked (ok:=rootOK 28) (start:=992) rootSound rootSlice28x992Data (by decide +kernel)

private def rootSlice28x1008Data : List RootWitness := [.low 0,.low 0,.low 0,.cycle [0,1,2],.low 0,.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.low 0,.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice28x1008 : Span (RootGoal 28) 1008 1024 :=
  checked (ok:=rootOK 28) (start:=1008) rootSound rootSlice28x1008Data (by decide +kernel)

private theorem rootRow28 : RootRow 28 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice28x0 rootSlice28x16) (splice 48 rootSlice28x32 rootSlice28x48)) (splice 96 (splice 80 rootSlice28x64 rootSlice28x80) (splice 112 rootSlice28x96 rootSlice28x112))) (splice 192 (splice 160 (splice 144 rootSlice28x128 rootSlice28x144) (splice 176 rootSlice28x160 rootSlice28x176)) (splice 224 (splice 208 rootSlice28x192 rootSlice28x208) (splice 240 rootSlice28x224 rootSlice28x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice28x256 rootSlice28x272) (splice 304 rootSlice28x288 rootSlice28x304)) (splice 352 (splice 336 rootSlice28x320 rootSlice28x336) (splice 368 rootSlice28x352 rootSlice28x368))) (splice 448 (splice 416 (splice 400 rootSlice28x384 rootSlice28x400) (splice 432 rootSlice28x416 rootSlice28x432)) (splice 480 (splice 464 rootSlice28x448 rootSlice28x464) (splice 496 rootSlice28x480 rootSlice28x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice28x512 rootSlice28x528) (splice 560 rootSlice28x544 rootSlice28x560)) (splice 608 (splice 592 rootSlice28x576 rootSlice28x592) (splice 624 rootSlice28x608 rootSlice28x624))) (splice 704 (splice 672 (splice 656 rootSlice28x640 rootSlice28x656) (splice 688 rootSlice28x672 rootSlice28x688)) (splice 736 (splice 720 rootSlice28x704 rootSlice28x720) (splice 752 rootSlice28x736 rootSlice28x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice28x768 rootSlice28x784) (splice 816 rootSlice28x800 rootSlice28x816)) (splice 864 (splice 848 rootSlice28x832 rootSlice28x848) (splice 880 rootSlice28x864 rootSlice28x880))) (splice 960 (splice 928 (splice 912 rootSlice28x896 rootSlice28x912) (splice 944 rootSlice28x928 rootSlice28x944)) (splice 992 (splice 976 rootSlice28x960 rootSlice28x976) (splice 1008 rootSlice28x992 rootSlice28x1008))))))

private def rootSlice29x0Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x0 : Span (RootGoal 29) 0 16 :=
  checked (ok:=rootOK 29) (start:=0) rootSound rootSlice29x0Data (by decide +kernel)

private def rootSlice29x16Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice29x16 : Span (RootGoal 29) 16 32 :=
  checked (ok:=rootOK 29) (start:=16) rootSound rootSlice29x16Data (by decide +kernel)

private def rootSlice29x32Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice29x32 : Span (RootGoal 29) 32 48 :=
  checked (ok:=rootOK 29) (start:=32) rootSound rootSlice29x32Data (by decide +kernel)

private def rootSlice29x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice29x48 : Span (RootGoal 29) 48 64 :=
  checked (ok:=rootOK 29) (start:=48) rootSound rootSlice29x48Data (by decide +kernel)

private def rootSlice29x64Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice29x64 : Span (RootGoal 29) 64 80 :=
  checked (ok:=rootOK 29) (start:=64) rootSound rootSlice29x64Data (by decide +kernel)

private def rootSlice29x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice29x80 : Span (RootGoal 29) 80 96 :=
  checked (ok:=rootOK 29) (start:=80) rootSound rootSlice29x80Data (by decide +kernel)

private def rootSlice29x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice29x96 : Span (RootGoal 29) 96 112 :=
  checked (ok:=rootOK 29) (start:=96) rootSound rootSlice29x96Data (by decide +kernel)

private def rootSlice29x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice29x112 : Span (RootGoal 29) 112 128 :=
  checked (ok:=rootOK 29) (start:=112) rootSound rootSlice29x112Data (by decide +kernel)

private def rootSlice29x128Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x128 : Span (RootGoal 29) 128 144 :=
  checked (ok:=rootOK 29) (start:=128) rootSound rootSlice29x128Data (by decide +kernel)

private def rootSlice29x144Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice29x144 : Span (RootGoal 29) 144 160 :=
  checked (ok:=rootOK 29) (start:=144) rootSound rootSlice29x144Data (by decide +kernel)

private def rootSlice29x160Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice29x160 : Span (RootGoal 29) 160 176 :=
  checked (ok:=rootOK 29) (start:=160) rootSound rootSlice29x160Data (by decide +kernel)

private def rootSlice29x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice29x176 : Span (RootGoal 29) 176 192 :=
  checked (ok:=rootOK 29) (start:=176) rootSound rootSlice29x176Data (by decide +kernel)

private def rootSlice29x192Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice29x192 : Span (RootGoal 29) 192 208 :=
  checked (ok:=rootOK 29) (start:=192) rootSound rootSlice29x192Data (by decide +kernel)

private def rootSlice29x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x208 : Span (RootGoal 29) 208 224 :=
  checked (ok:=rootOK 29) (start:=208) rootSound rootSlice29x208Data (by decide +kernel)

private def rootSlice29x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,4,1,9],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice29x224 : Span (RootGoal 29) 224 240 :=
  checked (ok:=rootOK 29) (start:=224) rootSound rootSlice29x224Data (by decide +kernel)

private def rootSlice29x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x240 : Span (RootGoal 29) 240 256 :=
  checked (ok:=rootOK 29) (start:=240) rootSound rootSlice29x240Data (by decide +kernel)

private def rootSlice29x256Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x256 : Span (RootGoal 29) 256 272 :=
  checked (ok:=rootOK 29) (start:=256) rootSound rootSlice29x256Data (by decide +kernel)

private def rootSlice29x272Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice29x272 : Span (RootGoal 29) 272 288 :=
  checked (ok:=rootOK 29) (start:=272) rootSound rootSlice29x272Data (by decide +kernel)

private def rootSlice29x288Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice29x288 : Span (RootGoal 29) 288 304 :=
  checked (ok:=rootOK 29) (start:=288) rootSound rootSlice29x288Data (by decide +kernel)

private def rootSlice29x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice29x304 : Span (RootGoal 29) 304 320 :=
  checked (ok:=rootOK 29) (start:=304) rootSound rootSlice29x304Data (by decide +kernel)

private def rootSlice29x320Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice29x320 : Span (RootGoal 29) 320 336 :=
  checked (ok:=rootOK 29) (start:=320) rootSound rootSlice29x320Data (by decide +kernel)

private def rootSlice29x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice29x336 : Span (RootGoal 29) 336 352 :=
  checked (ok:=rootOK 29) (start:=336) rootSound rootSlice29x336Data (by decide +kernel)

private def rootSlice29x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,1,9],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice29x352 : Span (RootGoal 29) 352 368 :=
  checked (ok:=rootOK 29) (start:=352) rootSound rootSlice29x352Data (by decide +kernel)

private def rootSlice29x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice29x368 : Span (RootGoal 29) 368 384 :=
  checked (ok:=rootOK 29) (start:=368) rootSound rootSlice29x368Data (by decide +kernel)

private def rootSlice29x384Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x384 : Span (RootGoal 29) 384 400 :=
  checked (ok:=rootOK 29) (start:=384) rootSound rootSlice29x384Data (by decide +kernel)

private def rootSlice29x400Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice29x400 : Span (RootGoal 29) 400 416 :=
  checked (ok:=rootOK 29) (start:=400) rootSound rootSlice29x400Data (by decide +kernel)

private def rootSlice29x416Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice29x416 : Span (RootGoal 29) 416 432 :=
  checked (ok:=rootOK 29) (start:=416) rootSound rootSlice29x416Data (by decide +kernel)

private def rootSlice29x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x432 : Span (RootGoal 29) 432 448 :=
  checked (ok:=rootOK 29) (start:=432) rootSound rootSlice29x432Data (by decide +kernel)

private def rootSlice29x448Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice29x448 : Span (RootGoal 29) 448 464 :=
  checked (ok:=rootOK 29) (start:=448) rootSound rootSlice29x448Data (by decide +kernel)

private def rootSlice29x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x464 : Span (RootGoal 29) 464 480 :=
  checked (ok:=rootOK 29) (start:=464) rootSound rootSlice29x464Data (by decide +kernel)

private def rootSlice29x480Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,3,2,4],.cycle [0,1,9],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice29x480 : Span (RootGoal 29) 480 496 :=
  checked (ok:=rootOK 29) (start:=480) rootSound rootSlice29x480Data (by decide +kernel)

private def rootSlice29x496Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x496 : Span (RootGoal 29) 496 512 :=
  checked (ok:=rootOK 29) (start:=496) rootSound rootSlice29x496Data (by decide +kernel)

private def rootSlice29x512Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x512 : Span (RootGoal 29) 512 528 :=
  checked (ok:=rootOK 29) (start:=512) rootSound rootSlice29x512Data (by decide +kernel)

private def rootSlice29x528Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice29x528 : Span (RootGoal 29) 528 544 :=
  checked (ok:=rootOK 29) (start:=528) rootSound rootSlice29x528Data (by decide +kernel)

private def rootSlice29x544Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice29x544 : Span (RootGoal 29) 544 560 :=
  checked (ok:=rootOK 29) (start:=544) rootSound rootSlice29x544Data (by decide +kernel)

private def rootSlice29x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,1,9],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice29x560 : Span (RootGoal 29) 560 576 :=
  checked (ok:=rootOK 29) (start:=560) rootSound rootSlice29x560Data (by decide +kernel)

private def rootSlice29x576Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice29x576 : Span (RootGoal 29) 576 592 :=
  checked (ok:=rootOK 29) (start:=576) rootSound rootSlice29x576Data (by decide +kernel)

private def rootSlice29x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,9],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice29x592 : Span (RootGoal 29) 592 608 :=
  checked (ok:=rootOK 29) (start:=592) rootSound rootSlice29x592Data (by decide +kernel)

private def rootSlice29x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice29x608 : Span (RootGoal 29) 608 624 :=
  checked (ok:=rootOK 29) (start:=608) rootSound rootSlice29x608Data (by decide +kernel)

private def rootSlice29x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice29x624 : Span (RootGoal 29) 624 640 :=
  checked (ok:=rootOK 29) (start:=624) rootSound rootSlice29x624Data (by decide +kernel)

private def rootSlice29x640Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x640 : Span (RootGoal 29) 640 656 :=
  checked (ok:=rootOK 29) (start:=640) rootSound rootSlice29x640Data (by decide +kernel)

private def rootSlice29x656Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice29x656 : Span (RootGoal 29) 656 672 :=
  checked (ok:=rootOK 29) (start:=656) rootSound rootSlice29x656Data (by decide +kernel)

private def rootSlice29x672Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice29x672 : Span (RootGoal 29) 672 688 :=
  checked (ok:=rootOK 29) (start:=672) rootSound rootSlice29x672Data (by decide +kernel)

private def rootSlice29x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x688 : Span (RootGoal 29) 688 704 :=
  checked (ok:=rootOK 29) (start:=688) rootSound rootSlice29x688Data (by decide +kernel)

private def rootSlice29x704Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice29x704 : Span (RootGoal 29) 704 720 :=
  checked (ok:=rootOK 29) (start:=704) rootSound rootSlice29x704Data (by decide +kernel)

private def rootSlice29x720Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,1,9],.cycle [0,1,2],.cycle [1,2,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x720 : Span (RootGoal 29) 720 736 :=
  checked (ok:=rootOK 29) (start:=720) rootSound rootSlice29x720Data (by decide +kernel)

private def rootSlice29x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice29x736 : Span (RootGoal 29) 736 752 :=
  checked (ok:=rootOK 29) (start:=736) rootSound rootSlice29x736Data (by decide +kernel)

private def rootSlice29x752Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x752 : Span (RootGoal 29) 752 768 :=
  checked (ok:=rootOK 29) (start:=752) rootSound rootSlice29x752Data (by decide +kernel)

private def rootSlice29x768Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x768 : Span (RootGoal 29) 768 784 :=
  checked (ok:=rootOK 29) (start:=768) rootSound rootSlice29x768Data (by decide +kernel)

private def rootSlice29x784Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice29x784 : Span (RootGoal 29) 784 800 :=
  checked (ok:=rootOK 29) (start:=784) rootSound rootSlice29x784Data (by decide +kernel)

private def rootSlice29x800Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,3],.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice29x800 : Span (RootGoal 29) 800 816 :=
  checked (ok:=rootOK 29) (start:=800) rootSound rootSlice29x800Data (by decide +kernel)

private def rootSlice29x816Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,1,9],.cycle [0,1,2],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.cycle [0,4,7,8],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice29x816 : Span (RootGoal 29) 816 832 :=
  checked (ok:=rootOK 29) (start:=816) rootSound rootSlice29x816Data (by decide +kernel)

private def rootSlice29x832Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice29x832 : Span (RootGoal 29) 832 848 :=
  checked (ok:=rootOK 29) (start:=832) rootSound rootSlice29x832Data (by decide +kernel)

private def rootSlice29x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice29x848 : Span (RootGoal 29) 848 864 :=
  checked (ok:=rootOK 29) (start:=848) rootSound rootSlice29x848Data (by decide +kernel)

private def rootSlice29x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,9],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice29x864 : Span (RootGoal 29) 864 880 :=
  checked (ok:=rootOK 29) (start:=864) rootSound rootSlice29x864Data (by decide +kernel)

private def rootSlice29x880Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice29x880 : Span (RootGoal 29) 880 896 :=
  checked (ok:=rootOK 29) (start:=880) rootSound rootSlice29x880Data (by decide +kernel)

private def rootSlice29x896Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice29x896 : Span (RootGoal 29) 896 912 :=
  checked (ok:=rootOK 29) (start:=896) rootSound rootSlice29x896Data (by decide +kernel)

private def rootSlice29x912Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice29x912 : Span (RootGoal 29) 912 928 :=
  checked (ok:=rootOK 29) (start:=912) rootSound rootSlice29x912Data (by decide +kernel)

private def rootSlice29x928Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice29x928 : Span (RootGoal 29) 928 944 :=
  checked (ok:=rootOK 29) (start:=928) rootSound rootSlice29x928Data (by decide +kernel)

private def rootSlice29x944Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x944 : Span (RootGoal 29) 944 960 :=
  checked (ok:=rootOK 29) (start:=944) rootSound rootSlice29x944Data (by decide +kernel)

private def rootSlice29x960Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice29x960 : Span (RootGoal 29) 960 976 :=
  checked (ok:=rootOK 29) (start:=960) rootSound rootSlice29x960Data (by decide +kernel)

private def rootSlice29x976Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x976 : Span (RootGoal 29) 976 992 :=
  checked (ok:=rootOK 29) (start:=976) rootSound rootSlice29x976Data (by decide +kernel)

private def rootSlice29x992Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice29x992 : Span (RootGoal 29) 992 1008 :=
  checked (ok:=rootOK 29) (start:=992) rootSound rootSlice29x992Data (by decide +kernel)

private def rootSlice29x1008Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice29x1008 : Span (RootGoal 29) 1008 1024 :=
  checked (ok:=rootOK 29) (start:=1008) rootSound rootSlice29x1008Data (by decide +kernel)

private theorem rootRow29 : RootRow 29 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice29x0 rootSlice29x16) (splice 48 rootSlice29x32 rootSlice29x48)) (splice 96 (splice 80 rootSlice29x64 rootSlice29x80) (splice 112 rootSlice29x96 rootSlice29x112))) (splice 192 (splice 160 (splice 144 rootSlice29x128 rootSlice29x144) (splice 176 rootSlice29x160 rootSlice29x176)) (splice 224 (splice 208 rootSlice29x192 rootSlice29x208) (splice 240 rootSlice29x224 rootSlice29x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice29x256 rootSlice29x272) (splice 304 rootSlice29x288 rootSlice29x304)) (splice 352 (splice 336 rootSlice29x320 rootSlice29x336) (splice 368 rootSlice29x352 rootSlice29x368))) (splice 448 (splice 416 (splice 400 rootSlice29x384 rootSlice29x400) (splice 432 rootSlice29x416 rootSlice29x432)) (splice 480 (splice 464 rootSlice29x448 rootSlice29x464) (splice 496 rootSlice29x480 rootSlice29x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice29x512 rootSlice29x528) (splice 560 rootSlice29x544 rootSlice29x560)) (splice 608 (splice 592 rootSlice29x576 rootSlice29x592) (splice 624 rootSlice29x608 rootSlice29x624))) (splice 704 (splice 672 (splice 656 rootSlice29x640 rootSlice29x656) (splice 688 rootSlice29x672 rootSlice29x688)) (splice 736 (splice 720 rootSlice29x704 rootSlice29x720) (splice 752 rootSlice29x736 rootSlice29x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice29x768 rootSlice29x784) (splice 816 rootSlice29x800 rootSlice29x816)) (splice 864 (splice 848 rootSlice29x832 rootSlice29x848) (splice 880 rootSlice29x864 rootSlice29x880))) (splice 960 (splice 928 (splice 912 rootSlice29x896 rootSlice29x912) (splice 944 rootSlice29x928 rootSlice29x944)) (splice 992 (splice 976 rootSlice29x960 rootSlice29x976) (splice 1008 rootSlice29x992 rootSlice29x1008))))))

theorem rootGroup27 : Span RootRow 27 30 :=
  (splice 28 (rowUnit 27 rootRow27) (splice 29 (rowUnit 28 rootRow28) (rowUnit 29 rootRow29)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
