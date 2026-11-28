import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice18x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice18x0 : Span (RootGoal 18) 0 16 :=
  checked (ok:=rootOK 18) (start:=0) rootSound rootSlice18x0Data (by decide +kernel)

private def rootSlice18x16Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice18x16 : Span (RootGoal 18) 16 32 :=
  checked (ok:=rootOK 18) (start:=16) rootSound rootSlice18x16Data (by decide +kernel)

private def rootSlice18x32Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice18x32 : Span (RootGoal 18) 32 48 :=
  checked (ok:=rootOK 18) (start:=32) rootSound rootSlice18x32Data (by decide +kernel)

private def rootSlice18x48Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice18x48 : Span (RootGoal 18) 48 64 :=
  checked (ok:=rootOK 18) (start:=48) rootSound rootSlice18x48Data (by decide +kernel)

private def rootSlice18x64Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice18x64 : Span (RootGoal 18) 64 80 :=
  checked (ok:=rootOK 18) (start:=64) rootSound rootSlice18x64Data (by decide +kernel)

private def rootSlice18x80Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice18x80 : Span (RootGoal 18) 80 96 :=
  checked (ok:=rootOK 18) (start:=80) rootSound rootSlice18x80Data (by decide +kernel)

private def rootSlice18x96Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,3]]
private theorem rootSlice18x96 : Span (RootGoal 18) 96 112 :=
  checked (ok:=rootOK 18) (start:=96) rootSound rootSlice18x96Data (by decide +kernel)

private def rootSlice18x112Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2]]
private theorem rootSlice18x112 : Span (RootGoal 18) 112 128 :=
  checked (ok:=rootOK 18) (start:=112) rootSound rootSlice18x112Data (by decide +kernel)

private def rootSlice18x128Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice18x128 : Span (RootGoal 18) 128 144 :=
  checked (ok:=rootOK 18) (start:=128) rootSound rootSlice18x128Data (by decide +kernel)

private def rootSlice18x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice18x144 : Span (RootGoal 18) 144 160 :=
  checked (ok:=rootOK 18) (start:=144) rootSound rootSlice18x144Data (by decide +kernel)

private def rootSlice18x160Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice18x160 : Span (RootGoal 18) 160 176 :=
  checked (ok:=rootOK 18) (start:=160) rootSound rootSlice18x160Data (by decide +kernel)

private def rootSlice18x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice18x176 : Span (RootGoal 18) 176 192 :=
  checked (ok:=rootOK 18) (start:=176) rootSound rootSlice18x176Data (by decide +kernel)

private def rootSlice18x192Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice18x192 : Span (RootGoal 18) 192 208 :=
  checked (ok:=rootOK 18) (start:=192) rootSound rootSlice18x192Data (by decide +kernel)

private def rootSlice18x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x208 : Span (RootGoal 18) 208 224 :=
  checked (ok:=rootOK 18) (start:=208) rootSound rootSlice18x208Data (by decide +kernel)

private def rootSlice18x224Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,8,6],.cycle [0,1,4],.cycle [0,2,3,9],.cycle [0,1,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice18x224 : Span (RootGoal 18) 224 240 :=
  checked (ok:=rootOK 18) (start:=224) rootSound rootSlice18x224Data (by decide +kernel)

private def rootSlice18x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x240 : Span (RootGoal 18) 240 256 :=
  checked (ok:=rootOK 18) (start:=240) rootSound rootSlice18x240Data (by decide +kernel)

private def rootSlice18x256Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice18x256 : Span (RootGoal 18) 256 272 :=
  checked (ok:=rootOK 18) (start:=256) rootSound rootSlice18x256Data (by decide +kernel)

private def rootSlice18x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice18x272 : Span (RootGoal 18) 272 288 :=
  checked (ok:=rootOK 18) (start:=272) rootSound rootSlice18x272Data (by decide +kernel)

private def rootSlice18x288Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice18x288 : Span (RootGoal 18) 288 304 :=
  checked (ok:=rootOK 18) (start:=288) rootSound rootSlice18x288Data (by decide +kernel)

private def rootSlice18x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice18x304 : Span (RootGoal 18) 304 320 :=
  checked (ok:=rootOK 18) (start:=304) rootSound rootSlice18x304Data (by decide +kernel)

private def rootSlice18x320Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice18x320 : Span (RootGoal 18) 320 336 :=
  checked (ok:=rootOK 18) (start:=320) rootSound rootSlice18x320Data (by decide +kernel)

private def rootSlice18x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice18x336 : Span (RootGoal 18) 336 352 :=
  checked (ok:=rootOK 18) (start:=336) rootSound rootSlice18x336Data (by decide +kernel)

private def rootSlice18x352Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice18x352 : Span (RootGoal 18) 352 368 :=
  checked (ok:=rootOK 18) (start:=352) rootSound rootSlice18x352Data (by decide +kernel)

private def rootSlice18x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice18x368 : Span (RootGoal 18) 368 384 :=
  checked (ok:=rootOK 18) (start:=368) rootSound rootSlice18x368Data (by decide +kernel)

private def rootSlice18x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,9],.low 1,.cycle [0,2,3]]
private theorem rootSlice18x384 : Span (RootGoal 18) 384 400 :=
  checked (ok:=rootOK 18) (start:=384) rootSound rootSlice18x384Data (by decide +kernel)

private def rootSlice18x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x400 : Span (RootGoal 18) 400 416 :=
  checked (ok:=rootOK 18) (start:=400) rootSound rootSlice18x400Data (by decide +kernel)

private def rootSlice18x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,8,6],.cycle [0,1,3,9],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice18x416 : Span (RootGoal 18) 416 432 :=
  checked (ok:=rootOK 18) (start:=416) rootSound rootSlice18x416Data (by decide +kernel)

private def rootSlice18x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x432 : Span (RootGoal 18) 432 448 :=
  checked (ok:=rootOK 18) (start:=432) rootSound rootSlice18x432Data (by decide +kernel)

private def rootSlice18x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,2,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice18x448 : Span (RootGoal 18) 448 464 :=
  checked (ok:=rootOK 18) (start:=448) rootSound rootSlice18x448Data (by decide +kernel)

private def rootSlice18x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x464 : Span (RootGoal 18) 464 480 :=
  checked (ok:=rootOK 18) (start:=464) rootSound rootSlice18x464Data (by decide +kernel)

private def rootSlice18x480Data : List RootWitness := [.low 0,.cycle [0,1,3,9],.cycle [0,2,3,9],.cycle [0,1,3,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,8,6],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice18x480 : Span (RootGoal 18) 480 496 :=
  checked (ok:=rootOK 18) (start:=480) rootSound rootSlice18x480Data (by decide +kernel)

private def rootSlice18x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x496 : Span (RootGoal 18) 496 512 :=
  checked (ok:=rootOK 18) (start:=496) rootSound rootSlice18x496Data (by decide +kernel)

private def rootSlice18x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,3,4]]
private theorem rootSlice18x512 : Span (RootGoal 18) 512 528 :=
  checked (ok:=rootOK 18) (start:=512) rootSound rootSlice18x512Data (by decide +kernel)

private def rootSlice18x528Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice18x528 : Span (RootGoal 18) 528 544 :=
  checked (ok:=rootOK 18) (start:=528) rootSound rootSlice18x528Data (by decide +kernel)

private def rootSlice18x544Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,7,9],.cycle [0,1,3,4],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice18x544 : Span (RootGoal 18) 544 560 :=
  checked (ok:=rootOK 18) (start:=544) rootSound rootSlice18x544Data (by decide +kernel)

private def rootSlice18x560Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice18x560 : Span (RootGoal 18) 560 576 :=
  checked (ok:=rootOK 18) (start:=560) rootSound rootSlice18x560Data (by decide +kernel)

private def rootSlice18x576Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,9],.cycle [0,3,9],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,4]]
private theorem rootSlice18x576 : Span (RootGoal 18) 576 592 :=
  checked (ok:=rootOK 18) (start:=576) rootSound rootSlice18x576Data (by decide +kernel)

private def rootSlice18x592Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice18x592 : Span (RootGoal 18) 592 608 :=
  checked (ok:=rootOK 18) (start:=592) rootSound rootSlice18x592Data (by decide +kernel)

private def rootSlice18x608Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,3,9],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice18x608 : Span (RootGoal 18) 608 624 :=
  checked (ok:=rootOK 18) (start:=608) rootSound rootSlice18x608Data (by decide +kernel)

private def rootSlice18x624Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,4],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice18x624 : Span (RootGoal 18) 624 640 :=
  checked (ok:=rootOK 18) (start:=624) rootSound rootSlice18x624Data (by decide +kernel)

private def rootSlice18x640Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,10,6],.low 1,.cycle [0,1,10,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice18x640 : Span (RootGoal 18) 640 656 :=
  checked (ok:=rootOK 18) (start:=640) rootSound rootSlice18x640Data (by decide +kernel)

private def rootSlice18x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x656 : Span (RootGoal 18) 656 672 :=
  checked (ok:=rootOK 18) (start:=656) rootSound rootSlice18x656Data (by decide +kernel)

private def rootSlice18x672Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,3,9],.cycle [0,1,3,4],.cycle [0,2,3,4],.cycle [0,1,3,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice18x672 : Span (RootGoal 18) 672 688 :=
  checked (ok:=rootOK 18) (start:=672) rootSound rootSlice18x672Data (by decide +kernel)

private def rootSlice18x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x688 : Span (RootGoal 18) 688 704 :=
  checked (ok:=rootOK 18) (start:=688) rootSound rootSlice18x688Data (by decide +kernel)

private def rootSlice18x704Data : List RootWitness := [.low 0,.cycle [0,1,10,6],.cycle [0,2,3,9],.cycle [0,1,10,2],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,2,3],.cycle [0,4,3,9],.cycle [0,1,4],.cycle [0,2,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice18x704 : Span (RootGoal 18) 704 720 :=
  checked (ok:=rootOK 18) (start:=704) rootSound rootSlice18x704Data (by decide +kernel)

private def rootSlice18x720Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,4],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x720 : Span (RootGoal 18) 720 736 :=
  checked (ok:=rootOK 18) (start:=720) rootSound rootSlice18x720Data (by decide +kernel)

private def rootSlice18x736Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice18x736 : Span (RootGoal 18) 736 752 :=
  checked (ok:=rootOK 18) (start:=736) rootSound rootSlice18x736Data (by decide +kernel)

private def rootSlice18x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x752 : Span (RootGoal 18) 752 768 :=
  checked (ok:=rootOK 18) (start:=752) rootSound rootSlice18x752Data (by decide +kernel)

private def rootSlice18x768Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,9],.low 1,.cycle [0,3,9],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,4]]
private theorem rootSlice18x768 : Span (RootGoal 18) 768 784 :=
  checked (ok:=rootOK 18) (start:=768) rootSound rootSlice18x768Data (by decide +kernel)

private def rootSlice18x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice18x784 : Span (RootGoal 18) 784 800 :=
  checked (ok:=rootOK 18) (start:=784) rootSound rootSlice18x784Data (by decide +kernel)

private def rootSlice18x800Data : List RootWitness := [.low 0,.cycle [0,1,3,9],.cycle [0,2,7,9],.cycle [0,1,3,9],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,4,3,9],.cycle [0,1,3,4],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice18x800 : Span (RootGoal 18) 800 816 :=
  checked (ok:=rootOK 18) (start:=800) rootSound rootSlice18x800Data (by decide +kernel)

private def rootSlice18x816Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice18x816 : Span (RootGoal 18) 816 832 :=
  checked (ok:=rootOK 18) (start:=816) rootSound rootSlice18x816Data (by decide +kernel)

private def rootSlice18x832Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,3,9],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice18x832 : Span (RootGoal 18) 832 848 :=
  checked (ok:=rootOK 18) (start:=832) rootSound rootSlice18x832Data (by decide +kernel)

private def rootSlice18x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice18x848 : Span (RootGoal 18) 848 864 :=
  checked (ok:=rootOK 18) (start:=848) rootSound rootSlice18x848Data (by decide +kernel)

private def rootSlice18x864Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice18x864 : Span (RootGoal 18) 864 880 :=
  checked (ok:=rootOK 18) (start:=864) rootSound rootSlice18x864Data (by decide +kernel)

private def rootSlice18x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,3,9],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice18x880 : Span (RootGoal 18) 880 896 :=
  checked (ok:=rootOK 18) (start:=880) rootSound rootSlice18x880Data (by decide +kernel)

private def rootSlice18x896Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,3,9],.low 1,.cycle [0,2,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice18x896 : Span (RootGoal 18) 896 912 :=
  checked (ok:=rootOK 18) (start:=896) rootSound rootSlice18x896Data (by decide +kernel)

private def rootSlice18x912Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x912 : Span (RootGoal 18) 912 928 :=
  checked (ok:=rootOK 18) (start:=912) rootSound rootSlice18x912Data (by decide +kernel)

private def rootSlice18x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice18x928 : Span (RootGoal 18) 928 944 :=
  checked (ok:=rootOK 18) (start:=928) rootSound rootSlice18x928Data (by decide +kernel)

private def rootSlice18x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x944 : Span (RootGoal 18) 944 960 :=
  checked (ok:=rootOK 18) (start:=944) rootSound rootSlice18x944Data (by decide +kernel)

private def rootSlice18x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,2,3],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice18x960 : Span (RootGoal 18) 960 976 :=
  checked (ok:=rootOK 18) (start:=960) rootSound rootSlice18x960Data (by decide +kernel)

private def rootSlice18x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,3,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x976 : Span (RootGoal 18) 976 992 :=
  checked (ok:=rootOK 18) (start:=976) rootSound rootSlice18x976Data (by decide +kernel)

private def rootSlice18x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice18x992 : Span (RootGoal 18) 992 1008 :=
  checked (ok:=rootOK 18) (start:=992) rootSound rootSlice18x992Data (by decide +kernel)

private def rootSlice18x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice18x1008 : Span (RootGoal 18) 1008 1024 :=
  checked (ok:=rootOK 18) (start:=1008) rootSound rootSlice18x1008Data (by decide +kernel)

private theorem rootRow18 : RootRow 18 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice18x0 rootSlice18x16) (splice 48 rootSlice18x32 rootSlice18x48)) (splice 96 (splice 80 rootSlice18x64 rootSlice18x80) (splice 112 rootSlice18x96 rootSlice18x112))) (splice 192 (splice 160 (splice 144 rootSlice18x128 rootSlice18x144) (splice 176 rootSlice18x160 rootSlice18x176)) (splice 224 (splice 208 rootSlice18x192 rootSlice18x208) (splice 240 rootSlice18x224 rootSlice18x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice18x256 rootSlice18x272) (splice 304 rootSlice18x288 rootSlice18x304)) (splice 352 (splice 336 rootSlice18x320 rootSlice18x336) (splice 368 rootSlice18x352 rootSlice18x368))) (splice 448 (splice 416 (splice 400 rootSlice18x384 rootSlice18x400) (splice 432 rootSlice18x416 rootSlice18x432)) (splice 480 (splice 464 rootSlice18x448 rootSlice18x464) (splice 496 rootSlice18x480 rootSlice18x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice18x512 rootSlice18x528) (splice 560 rootSlice18x544 rootSlice18x560)) (splice 608 (splice 592 rootSlice18x576 rootSlice18x592) (splice 624 rootSlice18x608 rootSlice18x624))) (splice 704 (splice 672 (splice 656 rootSlice18x640 rootSlice18x656) (splice 688 rootSlice18x672 rootSlice18x688)) (splice 736 (splice 720 rootSlice18x704 rootSlice18x720) (splice 752 rootSlice18x736 rootSlice18x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice18x768 rootSlice18x784) (splice 816 rootSlice18x800 rootSlice18x816)) (splice 864 (splice 848 rootSlice18x832 rootSlice18x848) (splice 880 rootSlice18x864 rootSlice18x880))) (splice 960 (splice 928 (splice 912 rootSlice18x896 rootSlice18x912) (splice 944 rootSlice18x928 rootSlice18x944)) (splice 992 (splice 976 rootSlice18x960 rootSlice18x976) (splice 1008 rootSlice18x992 rootSlice18x1008))))))

private def rootSlice19x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice19x0 : Span (RootGoal 19) 0 16 :=
  checked (ok:=rootOK 19) (start:=0) rootSound rootSlice19x0Data (by decide +kernel)

private def rootSlice19x16Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice19x16 : Span (RootGoal 19) 16 32 :=
  checked (ok:=rootOK 19) (start:=16) rootSound rootSlice19x16Data (by decide +kernel)

private def rootSlice19x32Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice19x32 : Span (RootGoal 19) 32 48 :=
  checked (ok:=rootOK 19) (start:=32) rootSound rootSlice19x32Data (by decide +kernel)

private def rootSlice19x48Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice19x48 : Span (RootGoal 19) 48 64 :=
  checked (ok:=rootOK 19) (start:=48) rootSound rootSlice19x48Data (by decide +kernel)

private def rootSlice19x64Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice19x64 : Span (RootGoal 19) 64 80 :=
  checked (ok:=rootOK 19) (start:=64) rootSound rootSlice19x64Data (by decide +kernel)

private def rootSlice19x80Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice19x80 : Span (RootGoal 19) 80 96 :=
  checked (ok:=rootOK 19) (start:=80) rootSound rootSlice19x80Data (by decide +kernel)

private def rootSlice19x96Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [1,3,9],.cycle [0,1,3]]
private theorem rootSlice19x96 : Span (RootGoal 19) 96 112 :=
  checked (ok:=rootOK 19) (start:=96) rootSound rootSlice19x96Data (by decide +kernel)

private def rootSlice19x112Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [0,1,3],.cycle [1,2,10],.cycle [0,1,2]]
private theorem rootSlice19x112 : Span (RootGoal 19) 112 128 :=
  checked (ok:=rootOK 19) (start:=112) rootSound rootSlice19x112Data (by decide +kernel)

private def rootSlice19x128Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice19x128 : Span (RootGoal 19) 128 144 :=
  checked (ok:=rootOK 19) (start:=128) rootSound rootSlice19x128Data (by decide +kernel)

private def rootSlice19x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice19x144 : Span (RootGoal 19) 144 160 :=
  checked (ok:=rootOK 19) (start:=144) rootSound rootSlice19x144Data (by decide +kernel)

private def rootSlice19x160Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice19x160 : Span (RootGoal 19) 160 176 :=
  checked (ok:=rootOK 19) (start:=160) rootSound rootSlice19x160Data (by decide +kernel)

private def rootSlice19x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice19x176 : Span (RootGoal 19) 176 192 :=
  checked (ok:=rootOK 19) (start:=176) rootSound rootSlice19x176Data (by decide +kernel)

private def rootSlice19x192Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,9,6],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice19x192 : Span (RootGoal 19) 192 208 :=
  checked (ok:=rootOK 19) (start:=192) rootSound rootSlice19x192Data (by decide +kernel)

private def rootSlice19x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x208 : Span (RootGoal 19) 208 224 :=
  checked (ok:=rootOK 19) (start:=208) rootSound rootSlice19x208Data (by decide +kernel)

private def rootSlice19x224Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,9],.cycle [0,1,4],.cycle [1,3,9],.cycle [0,1,4],.cycle [1,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice19x224 : Span (RootGoal 19) 224 240 :=
  checked (ok:=rootOK 19) (start:=224) rootSound rootSlice19x224Data (by decide +kernel)

private def rootSlice19x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x240 : Span (RootGoal 19) 240 256 :=
  checked (ok:=rootOK 19) (start:=240) rootSound rootSlice19x240Data (by decide +kernel)

private def rootSlice19x256Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice19x256 : Span (RootGoal 19) 256 272 :=
  checked (ok:=rootOK 19) (start:=256) rootSound rootSlice19x256Data (by decide +kernel)

private def rootSlice19x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice19x272 : Span (RootGoal 19) 272 288 :=
  checked (ok:=rootOK 19) (start:=272) rootSound rootSlice19x272Data (by decide +kernel)

private def rootSlice19x288Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice19x288 : Span (RootGoal 19) 288 304 :=
  checked (ok:=rootOK 19) (start:=288) rootSound rootSlice19x288Data (by decide +kernel)

private def rootSlice19x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice19x304 : Span (RootGoal 19) 304 320 :=
  checked (ok:=rootOK 19) (start:=304) rootSound rootSlice19x304Data (by decide +kernel)

private def rootSlice19x320Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice19x320 : Span (RootGoal 19) 320 336 :=
  checked (ok:=rootOK 19) (start:=320) rootSound rootSlice19x320Data (by decide +kernel)

private def rootSlice19x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice19x336 : Span (RootGoal 19) 336 352 :=
  checked (ok:=rootOK 19) (start:=336) rootSound rootSlice19x336Data (by decide +kernel)

private def rootSlice19x352Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,3,9],.cycle [0,1,3],.cycle [1,3,9],.cycle [0,1,3],.low 3,.low 3,.low 3,.low 3,.cycle [1,3,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice19x352 : Span (RootGoal 19) 352 368 :=
  checked (ok:=rootOK 19) (start:=352) rootSound rootSlice19x352Data (by decide +kernel)

private def rootSlice19x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice19x368 : Span (RootGoal 19) 368 384 :=
  checked (ok:=rootOK 19) (start:=368) rootSound rootSlice19x368Data (by decide +kernel)

private def rootSlice19x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9,3],.low 1,.cycle [0,2,3]]
private theorem rootSlice19x384 : Span (RootGoal 19) 384 400 :=
  checked (ok:=rootOK 19) (start:=384) rootSound rootSlice19x384Data (by decide +kernel)

private def rootSlice19x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x400 : Span (RootGoal 19) 400 416 :=
  checked (ok:=rootOK 19) (start:=400) rootSound rootSlice19x400Data (by decide +kernel)

private def rootSlice19x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,9],.cycle [1,3,9],.cycle [0,2,4],.cycle [0,2,4],.cycle [1,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice19x416 : Span (RootGoal 19) 416 432 :=
  checked (ok:=rootOK 19) (start:=416) rootSound rootSlice19x416Data (by decide +kernel)

private def rootSlice19x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x432 : Span (RootGoal 19) 432 448 :=
  checked (ok:=rootOK 19) (start:=432) rootSound rootSlice19x432Data (by decide +kernel)

private def rootSlice19x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9,6],.cycle [0,1,9,3],.cycle [0,2,3],.cycle [0,2,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice19x448 : Span (RootGoal 19) 448 464 :=
  checked (ok:=rootOK 19) (start:=448) rootSound rootSlice19x448Data (by decide +kernel)

private def rootSlice19x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x464 : Span (RootGoal 19) 464 480 :=
  checked (ok:=rootOK 19) (start:=464) rootSound rootSlice19x464Data (by decide +kernel)

private def rootSlice19x480Data : List RootWitness := [.low 0,.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,9],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [1,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice19x480 : Span (RootGoal 19) 480 496 :=
  checked (ok:=rootOK 19) (start:=480) rootSound rootSlice19x480Data (by decide +kernel)

private def rootSlice19x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x496 : Span (RootGoal 19) 496 512 :=
  checked (ok:=rootOK 19) (start:=496) rootSound rootSlice19x496Data (by decide +kernel)

private def rootSlice19x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,3,4]]
private theorem rootSlice19x512 : Span (RootGoal 19) 512 528 :=
  checked (ok:=rootOK 19) (start:=512) rootSound rootSlice19x512Data (by decide +kernel)

private def rootSlice19x528Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice19x528 : Span (RootGoal 19) 528 544 :=
  checked (ok:=rootOK 19) (start:=528) rootSound rootSlice19x528Data (by decide +kernel)

private def rootSlice19x544Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [1,3,9],.cycle [1,3,9],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice19x544 : Span (RootGoal 19) 544 560 :=
  checked (ok:=rootOK 19) (start:=544) rootSound rootSlice19x544Data (by decide +kernel)

private def rootSlice19x560Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice19x560 : Span (RootGoal 19) 560 576 :=
  checked (ok:=rootOK 19) (start:=560) rootSound rootSlice19x560Data (by decide +kernel)

private def rootSlice19x576Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,5,6],.cycle [0,1,4,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,4]]
private theorem rootSlice19x576 : Span (RootGoal 19) 576 592 :=
  checked (ok:=rootOK 19) (start:=576) rootSound rootSlice19x576Data (by decide +kernel)

private def rootSlice19x592Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice19x592 : Span (RootGoal 19) 592 608 :=
  checked (ok:=rootOK 19) (start:=592) rootSound rootSlice19x592Data (by decide +kernel)

private def rootSlice19x608Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice19x608 : Span (RootGoal 19) 608 624 :=
  checked (ok:=rootOK 19) (start:=608) rootSound rootSlice19x608Data (by decide +kernel)

private def rootSlice19x624Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,3],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,4],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice19x624 : Span (RootGoal 19) 624 640 :=
  checked (ok:=rootOK 19) (start:=624) rootSound rootSlice19x624Data (by decide +kernel)

private def rootSlice19x640Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9,6],.low 1,.cycle [0,1,9,6],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice19x640 : Span (RootGoal 19) 640 656 :=
  checked (ok:=rootOK 19) (start:=640) rootSound rootSlice19x640Data (by decide +kernel)

private def rootSlice19x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x656 : Span (RootGoal 19) 656 672 :=
  checked (ok:=rootOK 19) (start:=656) rootSound rootSlice19x656Data (by decide +kernel)

private def rootSlice19x672Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice19x672 : Span (RootGoal 19) 672 688 :=
  checked (ok:=rootOK 19) (start:=672) rootSound rootSlice19x672Data (by decide +kernel)

private def rootSlice19x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x688 : Span (RootGoal 19) 688 704 :=
  checked (ok:=rootOK 19) (start:=688) rootSound rootSlice19x688Data (by decide +kernel)

private def rootSlice19x704Data : List RootWitness := [.low 0,.cycle [0,1,9,6],.cycle [0,2,5,6],.cycle [0,1,9,6],.cycle [0,3,9,6],.cycle [0,1,4,3],.cycle [0,2,3],.cycle [0,2,3],.cycle [0,4,8,7],.cycle [0,1,4],.cycle [0,2,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice19x704 : Span (RootGoal 19) 704 720 :=
  checked (ok:=rootOK 19) (start:=704) rootSound rootSlice19x704Data (by decide +kernel)

private def rootSlice19x720Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,4],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x720 : Span (RootGoal 19) 720 736 :=
  checked (ok:=rootOK 19) (start:=720) rootSound rootSlice19x720Data (by decide +kernel)

private def rootSlice19x736Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice19x736 : Span (RootGoal 19) 736 752 :=
  checked (ok:=rootOK 19) (start:=736) rootSound rootSlice19x736Data (by decide +kernel)

private def rootSlice19x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x752 : Span (RootGoal 19) 752 768 :=
  checked (ok:=rootOK 19) (start:=752) rootSound rootSlice19x752Data (by decide +kernel)

private def rootSlice19x768Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9,3],.low 1,.cycle [0,1,9,3],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,4]]
private theorem rootSlice19x768 : Span (RootGoal 19) 768 784 :=
  checked (ok:=rootOK 19) (start:=768) rootSound rootSlice19x768Data (by decide +kernel)

private def rootSlice19x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice19x784 : Span (RootGoal 19) 784 800 :=
  checked (ok:=rootOK 19) (start:=784) rootSound rootSlice19x784Data (by decide +kernel)

private def rootSlice19x800Data : List RootWitness := [.low 0,.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,1,3],.cycle [1,3,9],.cycle [0,1,3],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice19x800 : Span (RootGoal 19) 800 816 :=
  checked (ok:=rootOK 19) (start:=800) rootSound rootSlice19x800Data (by decide +kernel)

private def rootSlice19x816Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,3],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice19x816 : Span (RootGoal 19) 816 832 :=
  checked (ok:=rootOK 19) (start:=816) rootSound rootSlice19x816Data (by decide +kernel)

private def rootSlice19x832Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,9,6],.cycle [0,1,4,3],.cycle [0,2,4,3],.cycle [0,1,4,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice19x832 : Span (RootGoal 19) 832 848 :=
  checked (ok:=rootOK 19) (start:=832) rootSound rootSlice19x832Data (by decide +kernel)

private def rootSlice19x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice19x848 : Span (RootGoal 19) 848 864 :=
  checked (ok:=rootOK 19) (start:=848) rootSound rootSlice19x848Data (by decide +kernel)

private def rootSlice19x864Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice19x864 : Span (RootGoal 19) 864 880 :=
  checked (ok:=rootOK 19) (start:=864) rootSound rootSlice19x864Data (by decide +kernel)

private def rootSlice19x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice19x880 : Span (RootGoal 19) 880 896 :=
  checked (ok:=rootOK 19) (start:=880) rootSound rootSlice19x880Data (by decide +kernel)

private def rootSlice19x896Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice19x896 : Span (RootGoal 19) 896 912 :=
  checked (ok:=rootOK 19) (start:=896) rootSound rootSlice19x896Data (by decide +kernel)

private def rootSlice19x912Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x912 : Span (RootGoal 19) 912 928 :=
  checked (ok:=rootOK 19) (start:=912) rootSound rootSlice19x912Data (by decide +kernel)

private def rootSlice19x928Data : List RootWitness := [.low 0,.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice19x928 : Span (RootGoal 19) 928 944 :=
  checked (ok:=rootOK 19) (start:=928) rootSound rootSlice19x928Data (by decide +kernel)

private def rootSlice19x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x944 : Span (RootGoal 19) 944 960 :=
  checked (ok:=rootOK 19) (start:=944) rootSound rootSlice19x944Data (by decide +kernel)

private def rootSlice19x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,3],.cycle [0,2,3],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice19x960 : Span (RootGoal 19) 960 976 :=
  checked (ok:=rootOK 19) (start:=960) rootSound rootSlice19x960Data (by decide +kernel)

private def rootSlice19x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x976 : Span (RootGoal 19) 976 992 :=
  checked (ok:=rootOK 19) (start:=976) rootSound rootSlice19x976Data (by decide +kernel)

private def rootSlice19x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice19x992 : Span (RootGoal 19) 992 1008 :=
  checked (ok:=rootOK 19) (start:=992) rootSound rootSlice19x992Data (by decide +kernel)

private def rootSlice19x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice19x1008 : Span (RootGoal 19) 1008 1024 :=
  checked (ok:=rootOK 19) (start:=1008) rootSound rootSlice19x1008Data (by decide +kernel)

private theorem rootRow19 : RootRow 19 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice19x0 rootSlice19x16) (splice 48 rootSlice19x32 rootSlice19x48)) (splice 96 (splice 80 rootSlice19x64 rootSlice19x80) (splice 112 rootSlice19x96 rootSlice19x112))) (splice 192 (splice 160 (splice 144 rootSlice19x128 rootSlice19x144) (splice 176 rootSlice19x160 rootSlice19x176)) (splice 224 (splice 208 rootSlice19x192 rootSlice19x208) (splice 240 rootSlice19x224 rootSlice19x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice19x256 rootSlice19x272) (splice 304 rootSlice19x288 rootSlice19x304)) (splice 352 (splice 336 rootSlice19x320 rootSlice19x336) (splice 368 rootSlice19x352 rootSlice19x368))) (splice 448 (splice 416 (splice 400 rootSlice19x384 rootSlice19x400) (splice 432 rootSlice19x416 rootSlice19x432)) (splice 480 (splice 464 rootSlice19x448 rootSlice19x464) (splice 496 rootSlice19x480 rootSlice19x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice19x512 rootSlice19x528) (splice 560 rootSlice19x544 rootSlice19x560)) (splice 608 (splice 592 rootSlice19x576 rootSlice19x592) (splice 624 rootSlice19x608 rootSlice19x624))) (splice 704 (splice 672 (splice 656 rootSlice19x640 rootSlice19x656) (splice 688 rootSlice19x672 rootSlice19x688)) (splice 736 (splice 720 rootSlice19x704 rootSlice19x720) (splice 752 rootSlice19x736 rootSlice19x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice19x768 rootSlice19x784) (splice 816 rootSlice19x800 rootSlice19x816)) (splice 864 (splice 848 rootSlice19x832 rootSlice19x848) (splice 880 rootSlice19x864 rootSlice19x880))) (splice 960 (splice 928 (splice 912 rootSlice19x896 rootSlice19x912) (splice 944 rootSlice19x928 rootSlice19x944)) (splice 992 (splice 976 rootSlice19x960 rootSlice19x976) (splice 1008 rootSlice19x992 rootSlice19x1008))))))

private def rootSlice20x0Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x0 : Span (RootGoal 20) 0 16 :=
  checked (ok:=rootOK 20) (start:=0) rootSound rootSlice20x0Data (by decide +kernel)

private def rootSlice20x16Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice20x16 : Span (RootGoal 20) 16 32 :=
  checked (ok:=rootOK 20) (start:=16) rootSound rootSlice20x16Data (by decide +kernel)

private def rootSlice20x32Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice20x32 : Span (RootGoal 20) 32 48 :=
  checked (ok:=rootOK 20) (start:=32) rootSound rootSlice20x32Data (by decide +kernel)

private def rootSlice20x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice20x48 : Span (RootGoal 20) 48 64 :=
  checked (ok:=rootOK 20) (start:=48) rootSound rootSlice20x48Data (by decide +kernel)

private def rootSlice20x64Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice20x64 : Span (RootGoal 20) 64 80 :=
  checked (ok:=rootOK 20) (start:=64) rootSound rootSlice20x64Data (by decide +kernel)

private def rootSlice20x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice20x80 : Span (RootGoal 20) 80 96 :=
  checked (ok:=rootOK 20) (start:=80) rootSound rootSlice20x80Data (by decide +kernel)

private def rootSlice20x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice20x96 : Span (RootGoal 20) 96 112 :=
  checked (ok:=rootOK 20) (start:=96) rootSound rootSlice20x96Data (by decide +kernel)

private def rootSlice20x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice20x112 : Span (RootGoal 20) 112 128 :=
  checked (ok:=rootOK 20) (start:=112) rootSound rootSlice20x112Data (by decide +kernel)

private def rootSlice20x128Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x128 : Span (RootGoal 20) 128 144 :=
  checked (ok:=rootOK 20) (start:=128) rootSound rootSlice20x128Data (by decide +kernel)

private def rootSlice20x144Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice20x144 : Span (RootGoal 20) 144 160 :=
  checked (ok:=rootOK 20) (start:=144) rootSound rootSlice20x144Data (by decide +kernel)

private def rootSlice20x160Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice20x160 : Span (RootGoal 20) 160 176 :=
  checked (ok:=rootOK 20) (start:=160) rootSound rootSlice20x160Data (by decide +kernel)

private def rootSlice20x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice20x176 : Span (RootGoal 20) 176 192 :=
  checked (ok:=rootOK 20) (start:=176) rootSound rootSlice20x176Data (by decide +kernel)

private def rootSlice20x192Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice20x192 : Span (RootGoal 20) 192 208 :=
  checked (ok:=rootOK 20) (start:=192) rootSound rootSlice20x192Data (by decide +kernel)

private def rootSlice20x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,6,5],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x208 : Span (RootGoal 20) 208 224 :=
  checked (ok:=rootOK 20) (start:=208) rootSound rootSlice20x208Data (by decide +kernel)

private def rootSlice20x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice20x224 : Span (RootGoal 20) 224 240 :=
  checked (ok:=rootOK 20) (start:=224) rootSound rootSlice20x224Data (by decide +kernel)

private def rootSlice20x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x240 : Span (RootGoal 20) 240 256 :=
  checked (ok:=rootOK 20) (start:=240) rootSound rootSlice20x240Data (by decide +kernel)

private def rootSlice20x256Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x256 : Span (RootGoal 20) 256 272 :=
  checked (ok:=rootOK 20) (start:=256) rootSound rootSlice20x256Data (by decide +kernel)

private def rootSlice20x272Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice20x272 : Span (RootGoal 20) 272 288 :=
  checked (ok:=rootOK 20) (start:=272) rootSound rootSlice20x272Data (by decide +kernel)

private def rootSlice20x288Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice20x288 : Span (RootGoal 20) 288 304 :=
  checked (ok:=rootOK 20) (start:=288) rootSound rootSlice20x288Data (by decide +kernel)

private def rootSlice20x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice20x304 : Span (RootGoal 20) 304 320 :=
  checked (ok:=rootOK 20) (start:=304) rootSound rootSlice20x304Data (by decide +kernel)

private def rootSlice20x320Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice20x320 : Span (RootGoal 20) 320 336 :=
  checked (ok:=rootOK 20) (start:=320) rootSound rootSlice20x320Data (by decide +kernel)

private def rootSlice20x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice20x336 : Span (RootGoal 20) 336 352 :=
  checked (ok:=rootOK 20) (start:=336) rootSound rootSlice20x336Data (by decide +kernel)

private def rootSlice20x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8,5],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice20x352 : Span (RootGoal 20) 352 368 :=
  checked (ok:=rootOK 20) (start:=352) rootSound rootSlice20x352Data (by decide +kernel)

private def rootSlice20x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice20x368 : Span (RootGoal 20) 368 384 :=
  checked (ok:=rootOK 20) (start:=368) rootSound rootSlice20x368Data (by decide +kernel)

private def rootSlice20x384Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x384 : Span (RootGoal 20) 384 400 :=
  checked (ok:=rootOK 20) (start:=384) rootSound rootSlice20x384Data (by decide +kernel)

private def rootSlice20x400Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice20x400 : Span (RootGoal 20) 400 416 :=
  checked (ok:=rootOK 20) (start:=400) rootSound rootSlice20x400Data (by decide +kernel)

private def rootSlice20x416Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice20x416 : Span (RootGoal 20) 416 432 :=
  checked (ok:=rootOK 20) (start:=416) rootSound rootSlice20x416Data (by decide +kernel)

private def rootSlice20x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x432 : Span (RootGoal 20) 432 448 :=
  checked (ok:=rootOK 20) (start:=432) rootSound rootSlice20x432Data (by decide +kernel)

private def rootSlice20x448Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice20x448 : Span (RootGoal 20) 448 464 :=
  checked (ok:=rootOK 20) (start:=448) rootSound rootSlice20x448Data (by decide +kernel)

private def rootSlice20x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x464 : Span (RootGoal 20) 464 480 :=
  checked (ok:=rootOK 20) (start:=464) rootSound rootSlice20x464Data (by decide +kernel)

private def rootSlice20x480Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8,5],.cycle [0,1,9],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice20x480 : Span (RootGoal 20) 480 496 :=
  checked (ok:=rootOK 20) (start:=480) rootSound rootSlice20x480Data (by decide +kernel)

private def rootSlice20x496Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x496 : Span (RootGoal 20) 496 512 :=
  checked (ok:=rootOK 20) (start:=496) rootSound rootSlice20x496Data (by decide +kernel)

private def rootSlice20x512Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x512 : Span (RootGoal 20) 512 528 :=
  checked (ok:=rootOK 20) (start:=512) rootSound rootSlice20x512Data (by decide +kernel)

private def rootSlice20x528Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice20x528 : Span (RootGoal 20) 528 544 :=
  checked (ok:=rootOK 20) (start:=528) rootSound rootSlice20x528Data (by decide +kernel)

private def rootSlice20x544Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice20x544 : Span (RootGoal 20) 544 560 :=
  checked (ok:=rootOK 20) (start:=544) rootSound rootSlice20x544Data (by decide +kernel)

private def rootSlice20x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,1,9],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice20x560 : Span (RootGoal 20) 560 576 :=
  checked (ok:=rootOK 20) (start:=560) rootSound rootSlice20x560Data (by decide +kernel)

private def rootSlice20x576Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice20x576 : Span (RootGoal 20) 576 592 :=
  checked (ok:=rootOK 20) (start:=576) rootSound rootSlice20x576Data (by decide +kernel)

private def rootSlice20x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,9],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice20x592 : Span (RootGoal 20) 592 608 :=
  checked (ok:=rootOK 20) (start:=592) rootSound rootSlice20x592Data (by decide +kernel)

private def rootSlice20x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice20x608 : Span (RootGoal 20) 608 624 :=
  checked (ok:=rootOK 20) (start:=608) rootSound rootSlice20x608Data (by decide +kernel)

private def rootSlice20x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice20x624 : Span (RootGoal 20) 624 640 :=
  checked (ok:=rootOK 20) (start:=624) rootSound rootSlice20x624Data (by decide +kernel)

private def rootSlice20x640Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x640 : Span (RootGoal 20) 640 656 :=
  checked (ok:=rootOK 20) (start:=640) rootSound rootSlice20x640Data (by decide +kernel)

private def rootSlice20x656Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice20x656 : Span (RootGoal 20) 656 672 :=
  checked (ok:=rootOK 20) (start:=656) rootSound rootSlice20x656Data (by decide +kernel)

private def rootSlice20x672Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice20x672 : Span (RootGoal 20) 672 688 :=
  checked (ok:=rootOK 20) (start:=672) rootSound rootSlice20x672Data (by decide +kernel)

private def rootSlice20x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x688 : Span (RootGoal 20) 688 704 :=
  checked (ok:=rootOK 20) (start:=688) rootSound rootSlice20x688Data (by decide +kernel)

private def rootSlice20x704Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice20x704 : Span (RootGoal 20) 704 720 :=
  checked (ok:=rootOK 20) (start:=704) rootSound rootSlice20x704Data (by decide +kernel)

private def rootSlice20x720Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,1,9],.cycle [0,1,2],.cycle [0,3,6,5],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x720 : Span (RootGoal 20) 720 736 :=
  checked (ok:=rootOK 20) (start:=720) rootSound rootSlice20x720Data (by decide +kernel)

private def rootSlice20x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice20x736 : Span (RootGoal 20) 736 752 :=
  checked (ok:=rootOK 20) (start:=736) rootSound rootSlice20x736Data (by decide +kernel)

private def rootSlice20x752Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x752 : Span (RootGoal 20) 752 768 :=
  checked (ok:=rootOK 20) (start:=752) rootSound rootSlice20x752Data (by decide +kernel)

private def rootSlice20x768Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x768 : Span (RootGoal 20) 768 784 :=
  checked (ok:=rootOK 20) (start:=768) rootSound rootSlice20x768Data (by decide +kernel)

private def rootSlice20x784Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice20x784 : Span (RootGoal 20) 784 800 :=
  checked (ok:=rootOK 20) (start:=784) rootSound rootSlice20x784Data (by decide +kernel)

private def rootSlice20x800Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,3],.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice20x800 : Span (RootGoal 20) 800 816 :=
  checked (ok:=rootOK 20) (start:=800) rootSound rootSlice20x800Data (by decide +kernel)

private def rootSlice20x816Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,1,9],.cycle [0,1,2],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.cycle [1,2,4,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice20x816 : Span (RootGoal 20) 816 832 :=
  checked (ok:=rootOK 20) (start:=816) rootSound rootSlice20x816Data (by decide +kernel)

private def rootSlice20x832Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice20x832 : Span (RootGoal 20) 832 848 :=
  checked (ok:=rootOK 20) (start:=832) rootSound rootSlice20x832Data (by decide +kernel)

private def rootSlice20x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice20x848 : Span (RootGoal 20) 848 864 :=
  checked (ok:=rootOK 20) (start:=848) rootSound rootSlice20x848Data (by decide +kernel)

private def rootSlice20x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,9],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice20x864 : Span (RootGoal 20) 864 880 :=
  checked (ok:=rootOK 20) (start:=864) rootSound rootSlice20x864Data (by decide +kernel)

private def rootSlice20x880Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice20x880 : Span (RootGoal 20) 880 896 :=
  checked (ok:=rootOK 20) (start:=880) rootSound rootSlice20x880Data (by decide +kernel)

private def rootSlice20x896Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice20x896 : Span (RootGoal 20) 896 912 :=
  checked (ok:=rootOK 20) (start:=896) rootSound rootSlice20x896Data (by decide +kernel)

private def rootSlice20x912Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,2]]
private theorem rootSlice20x912 : Span (RootGoal 20) 912 928 :=
  checked (ok:=rootOK 20) (start:=912) rootSound rootSlice20x912Data (by decide +kernel)

private def rootSlice20x928Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice20x928 : Span (RootGoal 20) 928 944 :=
  checked (ok:=rootOK 20) (start:=928) rootSound rootSlice20x928Data (by decide +kernel)

private def rootSlice20x944Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x944 : Span (RootGoal 20) 944 960 :=
  checked (ok:=rootOK 20) (start:=944) rootSound rootSlice20x944Data (by decide +kernel)

private def rootSlice20x960Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice20x960 : Span (RootGoal 20) 960 976 :=
  checked (ok:=rootOK 20) (start:=960) rootSound rootSlice20x960Data (by decide +kernel)

private def rootSlice20x976Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x976 : Span (RootGoal 20) 976 992 :=
  checked (ok:=rootOK 20) (start:=976) rootSound rootSlice20x976Data (by decide +kernel)

private def rootSlice20x992Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice20x992 : Span (RootGoal 20) 992 1008 :=
  checked (ok:=rootOK 20) (start:=992) rootSound rootSlice20x992Data (by decide +kernel)

private def rootSlice20x1008Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice20x1008 : Span (RootGoal 20) 1008 1024 :=
  checked (ok:=rootOK 20) (start:=1008) rootSound rootSlice20x1008Data (by decide +kernel)

private theorem rootRow20 : RootRow 20 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice20x0 rootSlice20x16) (splice 48 rootSlice20x32 rootSlice20x48)) (splice 96 (splice 80 rootSlice20x64 rootSlice20x80) (splice 112 rootSlice20x96 rootSlice20x112))) (splice 192 (splice 160 (splice 144 rootSlice20x128 rootSlice20x144) (splice 176 rootSlice20x160 rootSlice20x176)) (splice 224 (splice 208 rootSlice20x192 rootSlice20x208) (splice 240 rootSlice20x224 rootSlice20x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice20x256 rootSlice20x272) (splice 304 rootSlice20x288 rootSlice20x304)) (splice 352 (splice 336 rootSlice20x320 rootSlice20x336) (splice 368 rootSlice20x352 rootSlice20x368))) (splice 448 (splice 416 (splice 400 rootSlice20x384 rootSlice20x400) (splice 432 rootSlice20x416 rootSlice20x432)) (splice 480 (splice 464 rootSlice20x448 rootSlice20x464) (splice 496 rootSlice20x480 rootSlice20x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice20x512 rootSlice20x528) (splice 560 rootSlice20x544 rootSlice20x560)) (splice 608 (splice 592 rootSlice20x576 rootSlice20x592) (splice 624 rootSlice20x608 rootSlice20x624))) (splice 704 (splice 672 (splice 656 rootSlice20x640 rootSlice20x656) (splice 688 rootSlice20x672 rootSlice20x688)) (splice 736 (splice 720 rootSlice20x704 rootSlice20x720) (splice 752 rootSlice20x736 rootSlice20x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice20x768 rootSlice20x784) (splice 816 rootSlice20x800 rootSlice20x816)) (splice 864 (splice 848 rootSlice20x832 rootSlice20x848) (splice 880 rootSlice20x864 rootSlice20x880))) (splice 960 (splice 928 (splice 912 rootSlice20x896 rootSlice20x912) (splice 944 rootSlice20x928 rootSlice20x944)) (splice 992 (splice 976 rootSlice20x960 rootSlice20x976) (splice 1008 rootSlice20x992 rootSlice20x1008))))))

theorem rootGroup18 : Span RootRow 18 21 :=
  (splice 19 (rowUnit 18 rootRow18) (splice 20 (rowUnit 19 rootRow19) (rowUnit 20 rootRow20)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
