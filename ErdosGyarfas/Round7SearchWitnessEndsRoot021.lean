import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice21x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice21x0 : Span (RootGoal 21) 0 16 :=
  checked (ok:=rootOK 21) (start:=0) rootSound rootSlice21x0Data (by decide +kernel)

private def rootSlice21x16Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice21x16 : Span (RootGoal 21) 16 32 :=
  checked (ok:=rootOK 21) (start:=16) rootSound rootSlice21x16Data (by decide +kernel)

private def rootSlice21x32Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice21x32 : Span (RootGoal 21) 32 48 :=
  checked (ok:=rootOK 21) (start:=32) rootSound rootSlice21x32Data (by decide +kernel)

private def rootSlice21x48Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice21x48 : Span (RootGoal 21) 48 64 :=
  checked (ok:=rootOK 21) (start:=48) rootSound rootSlice21x48Data (by decide +kernel)

private def rootSlice21x64Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice21x64 : Span (RootGoal 21) 64 80 :=
  checked (ok:=rootOK 21) (start:=64) rootSound rootSlice21x64Data (by decide +kernel)

private def rootSlice21x80Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice21x80 : Span (RootGoal 21) 80 96 :=
  checked (ok:=rootOK 21) (start:=80) rootSound rootSlice21x80Data (by decide +kernel)

private def rootSlice21x96Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,3]]
private theorem rootSlice21x96 : Span (RootGoal 21) 96 112 :=
  checked (ok:=rootOK 21) (start:=96) rootSound rootSlice21x96Data (by decide +kernel)

private def rootSlice21x112Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,2]]
private theorem rootSlice21x112 : Span (RootGoal 21) 112 128 :=
  checked (ok:=rootOK 21) (start:=112) rootSound rootSlice21x112Data (by decide +kernel)

private def rootSlice21x128Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice21x128 : Span (RootGoal 21) 128 144 :=
  checked (ok:=rootOK 21) (start:=128) rootSound rootSlice21x128Data (by decide +kernel)

private def rootSlice21x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice21x144 : Span (RootGoal 21) 144 160 :=
  checked (ok:=rootOK 21) (start:=144) rootSound rootSlice21x144Data (by decide +kernel)

private def rootSlice21x160Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice21x160 : Span (RootGoal 21) 160 176 :=
  checked (ok:=rootOK 21) (start:=160) rootSound rootSlice21x160Data (by decide +kernel)

private def rootSlice21x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice21x176 : Span (RootGoal 21) 176 192 :=
  checked (ok:=rootOK 21) (start:=176) rootSound rootSlice21x176Data (by decide +kernel)

private def rootSlice21x192Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,10],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice21x192 : Span (RootGoal 21) 192 208 :=
  checked (ok:=rootOK 21) (start:=192) rootSound rootSlice21x192Data (by decide +kernel)

private def rootSlice21x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,10],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x208 : Span (RootGoal 21) 208 224 :=
  checked (ok:=rootOK 21) (start:=208) rootSound rootSlice21x208Data (by decide +kernel)

private def rootSlice21x224Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice21x224 : Span (RootGoal 21) 224 240 :=
  checked (ok:=rootOK 21) (start:=224) rootSound rootSlice21x224Data (by decide +kernel)

private def rootSlice21x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x240 : Span (RootGoal 21) 240 256 :=
  checked (ok:=rootOK 21) (start:=240) rootSound rootSlice21x240Data (by decide +kernel)

private def rootSlice21x256Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice21x256 : Span (RootGoal 21) 256 272 :=
  checked (ok:=rootOK 21) (start:=256) rootSound rootSlice21x256Data (by decide +kernel)

private def rootSlice21x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice21x272 : Span (RootGoal 21) 272 288 :=
  checked (ok:=rootOK 21) (start:=272) rootSound rootSlice21x272Data (by decide +kernel)

private def rootSlice21x288Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice21x288 : Span (RootGoal 21) 288 304 :=
  checked (ok:=rootOK 21) (start:=288) rootSound rootSlice21x288Data (by decide +kernel)

private def rootSlice21x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice21x304 : Span (RootGoal 21) 304 320 :=
  checked (ok:=rootOK 21) (start:=304) rootSound rootSlice21x304Data (by decide +kernel)

private def rootSlice21x320Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice21x320 : Span (RootGoal 21) 320 336 :=
  checked (ok:=rootOK 21) (start:=320) rootSound rootSlice21x320Data (by decide +kernel)

private def rootSlice21x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice21x336 : Span (RootGoal 21) 336 352 :=
  checked (ok:=rootOK 21) (start:=336) rootSound rootSlice21x336Data (by decide +kernel)

private def rootSlice21x352Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice21x352 : Span (RootGoal 21) 352 368 :=
  checked (ok:=rootOK 21) (start:=352) rootSound rootSlice21x352Data (by decide +kernel)

private def rootSlice21x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice21x368 : Span (RootGoal 21) 368 384 :=
  checked (ok:=rootOK 21) (start:=368) rootSound rootSlice21x368Data (by decide +kernel)

private def rootSlice21x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9]]
private theorem rootSlice21x384 : Span (RootGoal 21) 384 400 :=
  checked (ok:=rootOK 21) (start:=384) rootSound rootSlice21x384Data (by decide +kernel)

private def rootSlice21x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x400 : Span (RootGoal 21) 400 416 :=
  checked (ok:=rootOK 21) (start:=400) rootSound rootSlice21x400Data (by decide +kernel)

private def rootSlice21x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,2,10],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,9],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice21x416 : Span (RootGoal 21) 416 432 :=
  checked (ok:=rootOK 21) (start:=416) rootSound rootSlice21x416Data (by decide +kernel)

private def rootSlice21x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x432 : Span (RootGoal 21) 432 448 :=
  checked (ok:=rootOK 21) (start:=432) rootSound rootSlice21x432Data (by decide +kernel)

private def rootSlice21x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,2,10],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,9],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice21x448 : Span (RootGoal 21) 448 464 :=
  checked (ok:=rootOK 21) (start:=448) rootSound rootSlice21x448Data (by decide +kernel)

private def rootSlice21x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x464 : Span (RootGoal 21) 464 480 :=
  checked (ok:=rootOK 21) (start:=464) rootSound rootSlice21x464Data (by decide +kernel)

private def rootSlice21x480Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice21x480 : Span (RootGoal 21) 480 496 :=
  checked (ok:=rootOK 21) (start:=480) rootSound rootSlice21x480Data (by decide +kernel)

private def rootSlice21x496Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x496 : Span (RootGoal 21) 496 512 :=
  checked (ok:=rootOK 21) (start:=496) rootSound rootSlice21x496Data (by decide +kernel)

private def rootSlice21x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,9]]
private theorem rootSlice21x512 : Span (RootGoal 21) 512 528 :=
  checked (ok:=rootOK 21) (start:=512) rootSound rootSlice21x512Data (by decide +kernel)

private def rootSlice21x528Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2]]
private theorem rootSlice21x528 : Span (RootGoal 21) 528 544 :=
  checked (ok:=rootOK 21) (start:=528) rootSound rootSlice21x528Data (by decide +kernel)

private def rootSlice21x544Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,3]]
private theorem rootSlice21x544 : Span (RootGoal 21) 544 560 :=
  checked (ok:=rootOK 21) (start:=544) rootSound rootSlice21x544Data (by decide +kernel)

private def rootSlice21x560Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,6,9],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,2]]
private theorem rootSlice21x560 : Span (RootGoal 21) 560 576 :=
  checked (ok:=rootOK 21) (start:=560) rootSound rootSlice21x560Data (by decide +kernel)

private def rootSlice21x576Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,9],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,4]]
private theorem rootSlice21x576 : Span (RootGoal 21) 576 592 :=
  checked (ok:=rootOK 21) (start:=576) rootSound rootSlice21x576Data (by decide +kernel)

private def rootSlice21x592Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,6,9],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,2]]
private theorem rootSlice21x592 : Span (RootGoal 21) 592 608 :=
  checked (ok:=rootOK 21) (start:=592) rootSound rootSlice21x592Data (by decide +kernel)

private def rootSlice21x608Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,10],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,10],.cycle [0,1,3]]
private theorem rootSlice21x608 : Span (RootGoal 21) 608 624 :=
  checked (ok:=rootOK 21) (start:=608) rootSound rootSlice21x608Data (by decide +kernel)

private def rootSlice21x624Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,2]]
private theorem rootSlice21x624 : Span (RootGoal 21) 624 640 :=
  checked (ok:=rootOK 21) (start:=624) rootSound rootSlice21x624Data (by decide +kernel)

private def rootSlice21x640Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9]]
private theorem rootSlice21x640 : Span (RootGoal 21) 640 656 :=
  checked (ok:=rootOK 21) (start:=640) rootSound rootSlice21x640Data (by decide +kernel)

private def rootSlice21x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,6,9],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x656 : Span (RootGoal 21) 656 672 :=
  checked (ok:=rootOK 21) (start:=656) rootSound rootSlice21x656Data (by decide +kernel)

private def rootSlice21x672Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,8,5],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice21x672 : Span (RootGoal 21) 672 688 :=
  checked (ok:=rootOK 21) (start:=672) rootSound rootSlice21x672Data (by decide +kernel)

private def rootSlice21x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x688 : Span (RootGoal 21) 688 704 :=
  checked (ok:=rootOK 21) (start:=688) rootSound rootSlice21x688Data (by decide +kernel)

private def rootSlice21x704Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [0,3,2,10],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,9],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice21x704 : Span (RootGoal 21) 704 720 :=
  checked (ok:=rootOK 21) (start:=704) rootSound rootSlice21x704Data (by decide +kernel)

private def rootSlice21x720Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,2,10],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x720 : Span (RootGoal 21) 720 736 :=
  checked (ok:=rootOK 21) (start:=720) rootSound rootSlice21x720Data (by decide +kernel)

private def rootSlice21x736Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice21x736 : Span (RootGoal 21) 736 752 :=
  checked (ok:=rootOK 21) (start:=736) rootSound rootSlice21x736Data (by decide +kernel)

private def rootSlice21x752Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x752 : Span (RootGoal 21) 752 768 :=
  checked (ok:=rootOK 21) (start:=752) rootSound rootSlice21x752Data (by decide +kernel)

private def rootSlice21x768Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9]]
private theorem rootSlice21x768 : Span (RootGoal 21) 768 784 :=
  checked (ok:=rootOK 21) (start:=768) rootSound rootSlice21x768Data (by decide +kernel)

private def rootSlice21x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,6,9],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice21x784 : Span (RootGoal 21) 784 800 :=
  checked (ok:=rootOK 21) (start:=784) rootSound rootSlice21x784Data (by decide +kernel)

private def rootSlice21x800Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,3],.cycle [0,4,2,10],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,9],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice21x800 : Span (RootGoal 21) 800 816 :=
  checked (ok:=rootOK 21) (start:=800) rootSound rootSlice21x800Data (by decide +kernel)

private def rootSlice21x816Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,2],.cycle [0,4,2,10],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice21x816 : Span (RootGoal 21) 816 832 :=
  checked (ok:=rootOK 21) (start:=816) rootSound rootSlice21x816Data (by decide +kernel)

private def rootSlice21x832Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [2,4,7,6],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice21x832 : Span (RootGoal 21) 832 848 :=
  checked (ok:=rootOK 21) (start:=832) rootSound rootSlice21x832Data (by decide +kernel)

private def rootSlice21x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice21x848 : Span (RootGoal 21) 848 864 :=
  checked (ok:=rootOK 21) (start:=848) rootSound rootSlice21x848Data (by decide +kernel)

private def rootSlice21x864Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice21x864 : Span (RootGoal 21) 864 880 :=
  checked (ok:=rootOK 21) (start:=864) rootSound rootSlice21x864Data (by decide +kernel)

private def rootSlice21x880Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice21x880 : Span (RootGoal 21) 880 896 :=
  checked (ok:=rootOK 21) (start:=880) rootSound rootSlice21x880Data (by decide +kernel)

private def rootSlice21x896Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9]]
private theorem rootSlice21x896 : Span (RootGoal 21) 896 912 :=
  checked (ok:=rootOK 21) (start:=896) rootSound rootSlice21x896Data (by decide +kernel)

private def rootSlice21x912Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x912 : Span (RootGoal 21) 912 928 :=
  checked (ok:=rootOK 21) (start:=912) rootSound rootSlice21x912Data (by decide +kernel)

private def rootSlice21x928Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,9],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice21x928 : Span (RootGoal 21) 928 944 :=
  checked (ok:=rootOK 21) (start:=928) rootSound rootSlice21x928Data (by decide +kernel)

private def rootSlice21x944Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x944 : Span (RootGoal 21) 944 960 :=
  checked (ok:=rootOK 21) (start:=944) rootSound rootSlice21x944Data (by decide +kernel)

private def rootSlice21x960Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,9],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice21x960 : Span (RootGoal 21) 960 976 :=
  checked (ok:=rootOK 21) (start:=960) rootSound rootSlice21x960Data (by decide +kernel)

private def rootSlice21x976Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x976 : Span (RootGoal 21) 976 992 :=
  checked (ok:=rootOK 21) (start:=976) rootSound rootSlice21x976Data (by decide +kernel)

private def rootSlice21x992Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice21x992 : Span (RootGoal 21) 992 1008 :=
  checked (ok:=rootOK 21) (start:=992) rootSound rootSlice21x992Data (by decide +kernel)

private def rootSlice21x1008Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,10],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice21x1008 : Span (RootGoal 21) 1008 1024 :=
  checked (ok:=rootOK 21) (start:=1008) rootSound rootSlice21x1008Data (by decide +kernel)

private theorem rootRow21 : RootRow 21 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice21x0 rootSlice21x16) (splice 48 rootSlice21x32 rootSlice21x48)) (splice 96 (splice 80 rootSlice21x64 rootSlice21x80) (splice 112 rootSlice21x96 rootSlice21x112))) (splice 192 (splice 160 (splice 144 rootSlice21x128 rootSlice21x144) (splice 176 rootSlice21x160 rootSlice21x176)) (splice 224 (splice 208 rootSlice21x192 rootSlice21x208) (splice 240 rootSlice21x224 rootSlice21x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice21x256 rootSlice21x272) (splice 304 rootSlice21x288 rootSlice21x304)) (splice 352 (splice 336 rootSlice21x320 rootSlice21x336) (splice 368 rootSlice21x352 rootSlice21x368))) (splice 448 (splice 416 (splice 400 rootSlice21x384 rootSlice21x400) (splice 432 rootSlice21x416 rootSlice21x432)) (splice 480 (splice 464 rootSlice21x448 rootSlice21x464) (splice 496 rootSlice21x480 rootSlice21x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice21x512 rootSlice21x528) (splice 560 rootSlice21x544 rootSlice21x560)) (splice 608 (splice 592 rootSlice21x576 rootSlice21x592) (splice 624 rootSlice21x608 rootSlice21x624))) (splice 704 (splice 672 (splice 656 rootSlice21x640 rootSlice21x656) (splice 688 rootSlice21x672 rootSlice21x688)) (splice 736 (splice 720 rootSlice21x704 rootSlice21x720) (splice 752 rootSlice21x736 rootSlice21x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice21x768 rootSlice21x784) (splice 816 rootSlice21x800 rootSlice21x816)) (splice 864 (splice 848 rootSlice21x832 rootSlice21x848) (splice 880 rootSlice21x864 rootSlice21x880))) (splice 960 (splice 928 (splice 912 rootSlice21x896 rootSlice21x912) (splice 944 rootSlice21x928 rootSlice21x944)) (splice 992 (splice 976 rootSlice21x960 rootSlice21x976) (splice 1008 rootSlice21x992 rootSlice21x1008))))))

private def rootSlice22x0Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x0 : Span (RootGoal 22) 0 16 :=
  checked (ok:=rootOK 22) (start:=0) rootSound rootSlice22x0Data (by decide +kernel)

private def rootSlice22x16Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice22x16 : Span (RootGoal 22) 16 32 :=
  checked (ok:=rootOK 22) (start:=16) rootSound rootSlice22x16Data (by decide +kernel)

private def rootSlice22x32Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice22x32 : Span (RootGoal 22) 32 48 :=
  checked (ok:=rootOK 22) (start:=32) rootSound rootSlice22x32Data (by decide +kernel)

private def rootSlice22x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice22x48 : Span (RootGoal 22) 48 64 :=
  checked (ok:=rootOK 22) (start:=48) rootSound rootSlice22x48Data (by decide +kernel)

private def rootSlice22x64Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice22x64 : Span (RootGoal 22) 64 80 :=
  checked (ok:=rootOK 22) (start:=64) rootSound rootSlice22x64Data (by decide +kernel)

private def rootSlice22x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice22x80 : Span (RootGoal 22) 80 96 :=
  checked (ok:=rootOK 22) (start:=80) rootSound rootSlice22x80Data (by decide +kernel)

private def rootSlice22x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice22x96 : Span (RootGoal 22) 96 112 :=
  checked (ok:=rootOK 22) (start:=96) rootSound rootSlice22x96Data (by decide +kernel)

private def rootSlice22x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice22x112 : Span (RootGoal 22) 112 128 :=
  checked (ok:=rootOK 22) (start:=112) rootSound rootSlice22x112Data (by decide +kernel)

private def rootSlice22x128Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x128 : Span (RootGoal 22) 128 144 :=
  checked (ok:=rootOK 22) (start:=128) rootSound rootSlice22x128Data (by decide +kernel)

private def rootSlice22x144Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice22x144 : Span (RootGoal 22) 144 160 :=
  checked (ok:=rootOK 22) (start:=144) rootSound rootSlice22x144Data (by decide +kernel)

private def rootSlice22x160Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice22x160 : Span (RootGoal 22) 160 176 :=
  checked (ok:=rootOK 22) (start:=160) rootSound rootSlice22x160Data (by decide +kernel)

private def rootSlice22x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice22x176 : Span (RootGoal 22) 176 192 :=
  checked (ok:=rootOK 22) (start:=176) rootSound rootSlice22x176Data (by decide +kernel)

private def rootSlice22x192Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice22x192 : Span (RootGoal 22) 192 208 :=
  checked (ok:=rootOK 22) (start:=192) rootSound rootSlice22x192Data (by decide +kernel)

private def rootSlice22x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,8,6],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x208 : Span (RootGoal 22) 208 224 :=
  checked (ok:=rootOK 22) (start:=208) rootSound rootSlice22x208Data (by decide +kernel)

private def rootSlice22x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,10,5],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice22x224 : Span (RootGoal 22) 224 240 :=
  checked (ok:=rootOK 22) (start:=224) rootSound rootSlice22x224Data (by decide +kernel)

private def rootSlice22x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x240 : Span (RootGoal 22) 240 256 :=
  checked (ok:=rootOK 22) (start:=240) rootSound rootSlice22x240Data (by decide +kernel)

private def rootSlice22x256Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x256 : Span (RootGoal 22) 256 272 :=
  checked (ok:=rootOK 22) (start:=256) rootSound rootSlice22x256Data (by decide +kernel)

private def rootSlice22x272Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3,.low 1,.low 3]
private theorem rootSlice22x272 : Span (RootGoal 22) 272 288 :=
  checked (ok:=rootOK 22) (start:=272) rootSound rootSlice22x272Data (by decide +kernel)

private def rootSlice22x288Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice22x288 : Span (RootGoal 22) 288 304 :=
  checked (ok:=rootOK 22) (start:=288) rootSound rootSlice22x288Data (by decide +kernel)

private def rootSlice22x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,8,6],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice22x304 : Span (RootGoal 22) 304 320 :=
  checked (ok:=rootOK 22) (start:=304) rootSound rootSlice22x304Data (by decide +kernel)

private def rootSlice22x320Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice22x320 : Span (RootGoal 22) 320 336 :=
  checked (ok:=rootOK 22) (start:=320) rootSound rootSlice22x320Data (by decide +kernel)

private def rootSlice22x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice22x336 : Span (RootGoal 22) 336 352 :=
  checked (ok:=rootOK 22) (start:=336) rootSound rootSlice22x336Data (by decide +kernel)

private def rootSlice22x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,10,5],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice22x352 : Span (RootGoal 22) 352 368 :=
  checked (ok:=rootOK 22) (start:=352) rootSound rootSlice22x352Data (by decide +kernel)

private def rootSlice22x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice22x368 : Span (RootGoal 22) 368 384 :=
  checked (ok:=rootOK 22) (start:=368) rootSound rootSlice22x368Data (by decide +kernel)

private def rootSlice22x384Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x384 : Span (RootGoal 22) 384 400 :=
  checked (ok:=rootOK 22) (start:=384) rootSound rootSlice22x384Data (by decide +kernel)

private def rootSlice22x400Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,2,3],.low 1,.cycle [0,1,2]]
private theorem rootSlice22x400 : Span (RootGoal 22) 400 416 :=
  checked (ok:=rootOK 22) (start:=400) rootSound rootSlice22x400Data (by decide +kernel)

private def rootSlice22x416Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9,5],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice22x416 : Span (RootGoal 22) 416 432 :=
  checked (ok:=rootOK 22) (start:=416) rootSound rootSlice22x416Data (by decide +kernel)

private def rootSlice22x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x432 : Span (RootGoal 22) 432 448 :=
  checked (ok:=rootOK 22) (start:=432) rootSound rootSlice22x432Data (by decide +kernel)

private def rootSlice22x448Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9,5],.low 1,.cycle [0,2,3],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice22x448 : Span (RootGoal 22) 448 464 :=
  checked (ok:=rootOK 22) (start:=448) rootSound rootSlice22x448Data (by decide +kernel)

private def rootSlice22x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x464 : Span (RootGoal 22) 464 480 :=
  checked (ok:=rootOK 22) (start:=464) rootSound rootSlice22x464Data (by decide +kernel)

private def rootSlice22x480Data : List RootWitness := [.low 0,.cycle [0,1,9,5],.cycle [0,2,10,5],.cycle [0,1,3,2],.cycle [0,3,8,6],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,7,6],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice22x480 : Span (RootGoal 22) 480 496 :=
  checked (ok:=rootOK 22) (start:=480) rootSound rootSlice22x480Data (by decide +kernel)

private def rootSlice22x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x496 : Span (RootGoal 22) 496 512 :=
  checked (ok:=rootOK 22) (start:=496) rootSound rootSlice22x496Data (by decide +kernel)

private def rootSlice22x512Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x512 : Span (RootGoal 22) 512 528 :=
  checked (ok:=rootOK 22) (start:=512) rootSound rootSlice22x512Data (by decide +kernel)

private def rootSlice22x528Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,2]]
private theorem rootSlice22x528 : Span (RootGoal 22) 528 544 :=
  checked (ok:=rootOK 22) (start:=528) rootSound rootSlice22x528Data (by decide +kernel)

private def rootSlice22x544Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice22x544 : Span (RootGoal 22) 544 560 :=
  checked (ok:=rootOK 22) (start:=544) rootSound rootSlice22x544Data (by decide +kernel)

private def rootSlice22x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,10,5],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice22x560 : Span (RootGoal 22) 560 576 :=
  checked (ok:=rootOK 22) (start:=560) rootSound rootSlice22x560Data (by decide +kernel)

private def rootSlice22x576Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice22x576 : Span (RootGoal 22) 576 592 :=
  checked (ok:=rootOK 22) (start:=576) rootSound rootSlice22x576Data (by decide +kernel)

private def rootSlice22x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,10,5],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice22x592 : Span (RootGoal 22) 592 608 :=
  checked (ok:=rootOK 22) (start:=592) rootSound rootSlice22x592Data (by decide +kernel)

private def rootSlice22x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice22x608 : Span (RootGoal 22) 608 624 :=
  checked (ok:=rootOK 22) (start:=608) rootSound rootSlice22x608Data (by decide +kernel)

private def rootSlice22x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice22x624 : Span (RootGoal 22) 624 640 :=
  checked (ok:=rootOK 22) (start:=624) rootSound rootSlice22x624Data (by decide +kernel)

private def rootSlice22x640Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x640 : Span (RootGoal 22) 640 656 :=
  checked (ok:=rootOK 22) (start:=640) rootSound rootSlice22x640Data (by decide +kernel)

private def rootSlice22x656Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,9,5],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice22x656 : Span (RootGoal 22) 656 672 :=
  checked (ok:=rootOK 22) (start:=656) rootSound rootSlice22x656Data (by decide +kernel)

private def rootSlice22x672Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,3,2],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice22x672 : Span (RootGoal 22) 672 688 :=
  checked (ok:=rootOK 22) (start:=672) rootSound rootSlice22x672Data (by decide +kernel)

private def rootSlice22x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x688 : Span (RootGoal 22) 688 704 :=
  checked (ok:=rootOK 22) (start:=688) rootSound rootSlice22x688Data (by decide +kernel)

private def rootSlice22x704Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,9,5],.low 1,.low 2,.low 1,.cycle [0,2,3],.low 1,.low 2,.low 1,.cycle [0,1,4],.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice22x704 : Span (RootGoal 22) 704 720 :=
  checked (ok:=rootOK 22) (start:=704) rootSound rootSlice22x704Data (by decide +kernel)

private def rootSlice22x720Data : List RootWitness := [.low 0,.cycle [0,1,9,5],.cycle [0,2,10,5],.cycle [0,1,2],.cycle [0,3,8,6],.cycle [0,1,2,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,7,6],.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x720 : Span (RootGoal 22) 720 736 :=
  checked (ok:=rootOK 22) (start:=720) rootSound rootSlice22x720Data (by decide +kernel)

private def rootSlice22x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice22x736 : Span (RootGoal 22) 736 752 :=
  checked (ok:=rootOK 22) (start:=736) rootSound rootSlice22x736Data (by decide +kernel)

private def rootSlice22x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x752 : Span (RootGoal 22) 752 768 :=
  checked (ok:=rootOK 22) (start:=752) rootSound rootSlice22x752Data (by decide +kernel)

private def rootSlice22x768Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x768 : Span (RootGoal 22) 768 784 :=
  checked (ok:=rootOK 22) (start:=768) rootSound rootSlice22x768Data (by decide +kernel)

private def rootSlice22x784Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9,5],.low 1,.cycle [0,1,2],.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice22x784 : Span (RootGoal 22) 784 800 :=
  checked (ok:=rootOK 22) (start:=784) rootSound rootSlice22x784Data (by decide +kernel)

private def rootSlice22x800Data : List RootWitness := [.low 0,.low 2,.low 1,.cycle [0,1,9,5],.low 1,.low 2,.low 1,.cycle [0,1,3],.low 1,.low 2,.low 1,.cycle [0,2,4],.low 1,.low 2,.low 1,.cycle [0,1,3]]
private theorem rootSlice22x800 : Span (RootGoal 22) 800 816 :=
  checked (ok:=rootOK 22) (start:=800) rootSound rootSlice22x800Data (by decide +kernel)

private def rootSlice22x816Data : List RootWitness := [.low 0,.cycle [0,1,9,5],.cycle [0,2,10,5],.cycle [0,1,2],.cycle [0,3,8,6],.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.cycle [0,4,7,6],.cycle [0,1,2,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice22x816 : Span (RootGoal 22) 816 832 :=
  checked (ok:=rootOK 22) (start:=816) rootSound rootSlice22x816Data (by decide +kernel)

private def rootSlice22x832Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4,2],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,4]]
private theorem rootSlice22x832 : Span (RootGoal 22) 832 848 :=
  checked (ok:=rootOK 22) (start:=832) rootSound rootSlice22x832Data (by decide +kernel)

private def rootSlice22x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice22x848 : Span (RootGoal 22) 848 864 :=
  checked (ok:=rootOK 22) (start:=848) rootSound rootSlice22x848Data (by decide +kernel)

private def rootSlice22x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice22x864 : Span (RootGoal 22) 864 880 :=
  checked (ok:=rootOK 22) (start:=864) rootSound rootSlice22x864Data (by decide +kernel)

private def rootSlice22x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice22x880 : Span (RootGoal 22) 880 896 :=
  checked (ok:=rootOK 22) (start:=880) rootSound rootSlice22x880Data (by decide +kernel)

private def rootSlice22x896Data : List RootWitness := [.low 0,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1,.low 1]
private theorem rootSlice22x896 : Span (RootGoal 22) 896 912 :=
  checked (ok:=rootOK 22) (start:=896) rootSound rootSlice22x896Data (by decide +kernel)

private def rootSlice22x912Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,2],.low 1,.cycle [0,3,4],.low 1,.cycle [0,1,2]]
private theorem rootSlice22x912 : Span (RootGoal 22) 912 928 :=
  checked (ok:=rootOK 22) (start:=912) rootSound rootSlice22x912Data (by decide +kernel)

private def rootSlice22x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,1,3],.low 1,.cycle [0,1,3]]
private theorem rootSlice22x928 : Span (RootGoal 22) 928 944 :=
  checked (ok:=rootOK 22) (start:=928) rootSound rootSlice22x928Data (by decide +kernel)

private def rootSlice22x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x944 : Span (RootGoal 22) 944 960 :=
  checked (ok:=rootOK 22) (start:=944) rootSound rootSlice22x944Data (by decide +kernel)

private def rootSlice22x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4],.low 1,.cycle [0,1,4]]
private theorem rootSlice22x960 : Span (RootGoal 22) 960 976 :=
  checked (ok:=rootOK 22) (start:=960) rootSound rootSlice22x960Data (by decide +kernel)

private def rootSlice22x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x976 : Span (RootGoal 22) 976 992 :=
  checked (ok:=rootOK 22) (start:=976) rootSound rootSlice22x976Data (by decide +kernel)

private def rootSlice22x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice22x992 : Span (RootGoal 22) 992 1008 :=
  checked (ok:=rootOK 22) (start:=992) rootSound rootSlice22x992Data (by decide +kernel)

private def rootSlice22x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice22x1008 : Span (RootGoal 22) 1008 1024 :=
  checked (ok:=rootOK 22) (start:=1008) rootSound rootSlice22x1008Data (by decide +kernel)

private theorem rootRow22 : RootRow 22 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice22x0 rootSlice22x16) (splice 48 rootSlice22x32 rootSlice22x48)) (splice 96 (splice 80 rootSlice22x64 rootSlice22x80) (splice 112 rootSlice22x96 rootSlice22x112))) (splice 192 (splice 160 (splice 144 rootSlice22x128 rootSlice22x144) (splice 176 rootSlice22x160 rootSlice22x176)) (splice 224 (splice 208 rootSlice22x192 rootSlice22x208) (splice 240 rootSlice22x224 rootSlice22x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice22x256 rootSlice22x272) (splice 304 rootSlice22x288 rootSlice22x304)) (splice 352 (splice 336 rootSlice22x320 rootSlice22x336) (splice 368 rootSlice22x352 rootSlice22x368))) (splice 448 (splice 416 (splice 400 rootSlice22x384 rootSlice22x400) (splice 432 rootSlice22x416 rootSlice22x432)) (splice 480 (splice 464 rootSlice22x448 rootSlice22x464) (splice 496 rootSlice22x480 rootSlice22x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice22x512 rootSlice22x528) (splice 560 rootSlice22x544 rootSlice22x560)) (splice 608 (splice 592 rootSlice22x576 rootSlice22x592) (splice 624 rootSlice22x608 rootSlice22x624))) (splice 704 (splice 672 (splice 656 rootSlice22x640 rootSlice22x656) (splice 688 rootSlice22x672 rootSlice22x688)) (splice 736 (splice 720 rootSlice22x704 rootSlice22x720) (splice 752 rootSlice22x736 rootSlice22x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice22x768 rootSlice22x784) (splice 816 rootSlice22x800 rootSlice22x816)) (splice 864 (splice 848 rootSlice22x832 rootSlice22x848) (splice 880 rootSlice22x864 rootSlice22x880))) (splice 960 (splice 928 (splice 912 rootSlice22x896 rootSlice22x912) (splice 944 rootSlice22x928 rootSlice22x944)) (splice 992 (splice 976 rootSlice22x960 rootSlice22x976) (splice 1008 rootSlice22x992 rootSlice22x1008))))))

private def rootSlice23x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice23x0 : Span (RootGoal 23) 0 16 :=
  checked (ok:=rootOK 23) (start:=0) rootSound rootSlice23x0Data (by decide +kernel)

private def rootSlice23x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice23x16 : Span (RootGoal 23) 16 32 :=
  checked (ok:=rootOK 23) (start:=16) rootSound rootSlice23x16Data (by decide +kernel)

private def rootSlice23x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice23x32 : Span (RootGoal 23) 32 48 :=
  checked (ok:=rootOK 23) (start:=32) rootSound rootSlice23x32Data (by decide +kernel)

private def rootSlice23x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice23x48 : Span (RootGoal 23) 48 64 :=
  checked (ok:=rootOK 23) (start:=48) rootSound rootSlice23x48Data (by decide +kernel)

private def rootSlice23x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice23x64 : Span (RootGoal 23) 64 80 :=
  checked (ok:=rootOK 23) (start:=64) rootSound rootSlice23x64Data (by decide +kernel)

private def rootSlice23x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice23x80 : Span (RootGoal 23) 80 96 :=
  checked (ok:=rootOK 23) (start:=80) rootSound rootSlice23x80Data (by decide +kernel)

private def rootSlice23x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice23x96 : Span (RootGoal 23) 96 112 :=
  checked (ok:=rootOK 23) (start:=96) rootSound rootSlice23x96Data (by decide +kernel)

private def rootSlice23x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2]]
private theorem rootSlice23x112 : Span (RootGoal 23) 112 128 :=
  checked (ok:=rootOK 23) (start:=112) rootSound rootSlice23x112Data (by decide +kernel)

private def rootSlice23x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice23x128 : Span (RootGoal 23) 128 144 :=
  checked (ok:=rootOK 23) (start:=128) rootSound rootSlice23x128Data (by decide +kernel)

private def rootSlice23x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice23x144 : Span (RootGoal 23) 144 160 :=
  checked (ok:=rootOK 23) (start:=144) rootSound rootSlice23x144Data (by decide +kernel)

private def rootSlice23x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice23x160 : Span (RootGoal 23) 160 176 :=
  checked (ok:=rootOK 23) (start:=160) rootSound rootSlice23x160Data (by decide +kernel)

private def rootSlice23x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice23x176 : Span (RootGoal 23) 176 192 :=
  checked (ok:=rootOK 23) (start:=176) rootSound rootSlice23x176Data (by decide +kernel)

private def rootSlice23x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice23x192 : Span (RootGoal 23) 192 208 :=
  checked (ok:=rootOK 23) (start:=192) rootSound rootSlice23x192Data (by decide +kernel)

private def rootSlice23x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x208 : Span (RootGoal 23) 208 224 :=
  checked (ok:=rootOK 23) (start:=208) rootSound rootSlice23x208Data (by decide +kernel)

private def rootSlice23x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,10,7],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice23x224 : Span (RootGoal 23) 224 240 :=
  checked (ok:=rootOK 23) (start:=224) rootSound rootSlice23x224Data (by decide +kernel)

private def rootSlice23x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x240 : Span (RootGoal 23) 240 256 :=
  checked (ok:=rootOK 23) (start:=240) rootSound rootSlice23x240Data (by decide +kernel)

private def rootSlice23x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice23x256 : Span (RootGoal 23) 256 272 :=
  checked (ok:=rootOK 23) (start:=256) rootSound rootSlice23x256Data (by decide +kernel)

private def rootSlice23x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice23x272 : Span (RootGoal 23) 272 288 :=
  checked (ok:=rootOK 23) (start:=272) rootSound rootSlice23x272Data (by decide +kernel)

private def rootSlice23x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice23x288 : Span (RootGoal 23) 288 304 :=
  checked (ok:=rootOK 23) (start:=288) rootSound rootSlice23x288Data (by decide +kernel)

private def rootSlice23x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice23x304 : Span (RootGoal 23) 304 320 :=
  checked (ok:=rootOK 23) (start:=304) rootSound rootSlice23x304Data (by decide +kernel)

private def rootSlice23x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice23x320 : Span (RootGoal 23) 320 336 :=
  checked (ok:=rootOK 23) (start:=320) rootSound rootSlice23x320Data (by decide +kernel)

private def rootSlice23x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice23x336 : Span (RootGoal 23) 336 352 :=
  checked (ok:=rootOK 23) (start:=336) rootSound rootSlice23x336Data (by decide +kernel)

private def rootSlice23x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,10,7],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice23x352 : Span (RootGoal 23) 352 368 :=
  checked (ok:=rootOK 23) (start:=352) rootSound rootSlice23x352Data (by decide +kernel)

private def rootSlice23x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice23x368 : Span (RootGoal 23) 368 384 :=
  checked (ok:=rootOK 23) (start:=368) rootSound rootSlice23x368Data (by decide +kernel)

private def rootSlice23x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6,5],.low 1,.cycle [0,2,3]]
private theorem rootSlice23x384 : Span (RootGoal 23) 384 400 :=
  checked (ok:=rootOK 23) (start:=384) rootSound rootSlice23x384Data (by decide +kernel)

private def rootSlice23x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x400 : Span (RootGoal 23) 400 416 :=
  checked (ok:=rootOK 23) (start:=400) rootSound rootSlice23x400Data (by decide +kernel)

private def rootSlice23x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,9,5],.cycle [0,1,6,5],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,2,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice23x416 : Span (RootGoal 23) 416 432 :=
  checked (ok:=rootOK 23) (start:=416) rootSound rootSlice23x416Data (by decide +kernel)

private def rootSlice23x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x432 : Span (RootGoal 23) 432 448 :=
  checked (ok:=rootOK 23) (start:=432) rootSound rootSlice23x432Data (by decide +kernel)

private def rootSlice23x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,4,2,10],.cycle [0,1,6,5],.cycle [0,2,3],.cycle [0,2,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice23x448 : Span (RootGoal 23) 448 464 :=
  checked (ok:=rootOK 23) (start:=448) rootSound rootSlice23x448Data (by decide +kernel)

private def rootSlice23x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x464 : Span (RootGoal 23) 464 480 :=
  checked (ok:=rootOK 23) (start:=464) rootSound rootSlice23x464Data (by decide +kernel)

private def rootSlice23x480Data : List RootWitness := [.low 0,.cycle [0,1,6,5],.cycle [0,2,10,7],.cycle [0,1,3,2],.cycle [1,3,2,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,9,5],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice23x480 : Span (RootGoal 23) 480 496 :=
  checked (ok:=rootOK 23) (start:=480) rootSound rootSlice23x480Data (by decide +kernel)

private def rootSlice23x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x496 : Span (RootGoal 23) 496 512 :=
  checked (ok:=rootOK 23) (start:=496) rootSound rootSlice23x496Data (by decide +kernel)

private def rootSlice23x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice23x512 : Span (RootGoal 23) 512 528 :=
  checked (ok:=rootOK 23) (start:=512) rootSound rootSlice23x512Data (by decide +kernel)

private def rootSlice23x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice23x528 : Span (RootGoal 23) 528 544 :=
  checked (ok:=rootOK 23) (start:=528) rootSound rootSlice23x528Data (by decide +kernel)

private def rootSlice23x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice23x544 : Span (RootGoal 23) 544 560 :=
  checked (ok:=rootOK 23) (start:=544) rootSound rootSlice23x544Data (by decide +kernel)

private def rootSlice23x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice23x560 : Span (RootGoal 23) 560 576 :=
  checked (ok:=rootOK 23) (start:=560) rootSound rootSlice23x560Data (by decide +kernel)

private def rootSlice23x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice23x576 : Span (RootGoal 23) 576 592 :=
  checked (ok:=rootOK 23) (start:=576) rootSound rootSlice23x576Data (by decide +kernel)

private def rootSlice23x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice23x592 : Span (RootGoal 23) 592 608 :=
  checked (ok:=rootOK 23) (start:=592) rootSound rootSlice23x592Data (by decide +kernel)

private def rootSlice23x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice23x608 : Span (RootGoal 23) 608 624 :=
  checked (ok:=rootOK 23) (start:=608) rootSound rootSlice23x608Data (by decide +kernel)

private def rootSlice23x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice23x624 : Span (RootGoal 23) 624 640 :=
  checked (ok:=rootOK 23) (start:=624) rootSound rootSlice23x624Data (by decide +kernel)

private def rootSlice23x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,6,5],.low 1,.low 2,.low 1,.cycle [0,2,3]]
private theorem rootSlice23x640 : Span (RootGoal 23) 640 656 :=
  checked (ok:=rootOK 23) (start:=640) rootSound rootSlice23x640Data (by decide +kernel)

private def rootSlice23x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x656 : Span (RootGoal 23) 656 672 :=
  checked (ok:=rootOK 23) (start:=656) rootSound rootSlice23x656Data (by decide +kernel)

private def rootSlice23x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,3,2],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice23x672 : Span (RootGoal 23) 672 688 :=
  checked (ok:=rootOK 23) (start:=672) rootSound rootSlice23x672Data (by decide +kernel)

private def rootSlice23x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x688 : Span (RootGoal 23) 688 704 :=
  checked (ok:=rootOK 23) (start:=688) rootSound rootSlice23x688Data (by decide +kernel)

private def rootSlice23x704Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,10,7],.cycle [0,1,6,5],.low 2,.low 2,.cycle [0,2,3],.cycle [0,2,3],.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice23x704 : Span (RootGoal 23) 704 720 :=
  checked (ok:=rootOK 23) (start:=704) rootSound rootSlice23x704Data (by decide +kernel)

private def rootSlice23x720Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,4],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x720 : Span (RootGoal 23) 720 736 :=
  checked (ok:=rootOK 23) (start:=720) rootSound rootSlice23x720Data (by decide +kernel)

private def rootSlice23x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice23x736 : Span (RootGoal 23) 736 752 :=
  checked (ok:=rootOK 23) (start:=736) rootSound rootSlice23x736Data (by decide +kernel)

private def rootSlice23x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x752 : Span (RootGoal 23) 752 768 :=
  checked (ok:=rootOK 23) (start:=752) rootSound rootSlice23x752Data (by decide +kernel)

private def rootSlice23x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,6,5],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,2,4]]
private theorem rootSlice23x768 : Span (RootGoal 23) 768 784 :=
  checked (ok:=rootOK 23) (start:=768) rootSound rootSlice23x768Data (by decide +kernel)

private def rootSlice23x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice23x784 : Span (RootGoal 23) 784 800 :=
  checked (ok:=rootOK 23) (start:=784) rootSound rootSlice23x784Data (by decide +kernel)

private def rootSlice23x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,10,7],.cycle [0,1,6,5],.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,2,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice23x800 : Span (RootGoal 23) 800 816 :=
  checked (ok:=rootOK 23) (start:=800) rootSound rootSlice23x800Data (by decide +kernel)

private def rootSlice23x816Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,3],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice23x816 : Span (RootGoal 23) 816 832 :=
  checked (ok:=rootOK 23) (start:=816) rootSound rootSlice23x816Data (by decide +kernel)

private def rootSlice23x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,4,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice23x832 : Span (RootGoal 23) 832 848 :=
  checked (ok:=rootOK 23) (start:=832) rootSound rootSlice23x832Data (by decide +kernel)

private def rootSlice23x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice23x848 : Span (RootGoal 23) 848 864 :=
  checked (ok:=rootOK 23) (start:=848) rootSound rootSlice23x848Data (by decide +kernel)

private def rootSlice23x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice23x864 : Span (RootGoal 23) 864 880 :=
  checked (ok:=rootOK 23) (start:=864) rootSound rootSlice23x864Data (by decide +kernel)

private def rootSlice23x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice23x880 : Span (RootGoal 23) 880 896 :=
  checked (ok:=rootOK 23) (start:=880) rootSound rootSlice23x880Data (by decide +kernel)

private def rootSlice23x896Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice23x896 : Span (RootGoal 23) 896 912 :=
  checked (ok:=rootOK 23) (start:=896) rootSound rootSlice23x896Data (by decide +kernel)

private def rootSlice23x912Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x912 : Span (RootGoal 23) 912 928 :=
  checked (ok:=rootOK 23) (start:=912) rootSound rootSlice23x912Data (by decide +kernel)

private def rootSlice23x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice23x928 : Span (RootGoal 23) 928 944 :=
  checked (ok:=rootOK 23) (start:=928) rootSound rootSlice23x928Data (by decide +kernel)

private def rootSlice23x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x944 : Span (RootGoal 23) 944 960 :=
  checked (ok:=rootOK 23) (start:=944) rootSound rootSlice23x944Data (by decide +kernel)

private def rootSlice23x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,3],.cycle [0,2,3],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice23x960 : Span (RootGoal 23) 960 976 :=
  checked (ok:=rootOK 23) (start:=960) rootSound rootSlice23x960Data (by decide +kernel)

private def rootSlice23x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x976 : Span (RootGoal 23) 976 992 :=
  checked (ok:=rootOK 23) (start:=976) rootSound rootSlice23x976Data (by decide +kernel)

private def rootSlice23x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice23x992 : Span (RootGoal 23) 992 1008 :=
  checked (ok:=rootOK 23) (start:=992) rootSound rootSlice23x992Data (by decide +kernel)

private def rootSlice23x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice23x1008 : Span (RootGoal 23) 1008 1024 :=
  checked (ok:=rootOK 23) (start:=1008) rootSound rootSlice23x1008Data (by decide +kernel)

private theorem rootRow23 : RootRow 23 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice23x0 rootSlice23x16) (splice 48 rootSlice23x32 rootSlice23x48)) (splice 96 (splice 80 rootSlice23x64 rootSlice23x80) (splice 112 rootSlice23x96 rootSlice23x112))) (splice 192 (splice 160 (splice 144 rootSlice23x128 rootSlice23x144) (splice 176 rootSlice23x160 rootSlice23x176)) (splice 224 (splice 208 rootSlice23x192 rootSlice23x208) (splice 240 rootSlice23x224 rootSlice23x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice23x256 rootSlice23x272) (splice 304 rootSlice23x288 rootSlice23x304)) (splice 352 (splice 336 rootSlice23x320 rootSlice23x336) (splice 368 rootSlice23x352 rootSlice23x368))) (splice 448 (splice 416 (splice 400 rootSlice23x384 rootSlice23x400) (splice 432 rootSlice23x416 rootSlice23x432)) (splice 480 (splice 464 rootSlice23x448 rootSlice23x464) (splice 496 rootSlice23x480 rootSlice23x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice23x512 rootSlice23x528) (splice 560 rootSlice23x544 rootSlice23x560)) (splice 608 (splice 592 rootSlice23x576 rootSlice23x592) (splice 624 rootSlice23x608 rootSlice23x624))) (splice 704 (splice 672 (splice 656 rootSlice23x640 rootSlice23x656) (splice 688 rootSlice23x672 rootSlice23x688)) (splice 736 (splice 720 rootSlice23x704 rootSlice23x720) (splice 752 rootSlice23x736 rootSlice23x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice23x768 rootSlice23x784) (splice 816 rootSlice23x800 rootSlice23x816)) (splice 864 (splice 848 rootSlice23x832 rootSlice23x848) (splice 880 rootSlice23x864 rootSlice23x880))) (splice 960 (splice 928 (splice 912 rootSlice23x896 rootSlice23x912) (splice 944 rootSlice23x928 rootSlice23x944)) (splice 992 (splice 976 rootSlice23x960 rootSlice23x976) (splice 1008 rootSlice23x992 rootSlice23x1008))))))

theorem rootGroup21 : Span RootRow 21 24 :=
  (splice 22 (rowUnit 21 rootRow21) (splice 23 (rowUnit 22 rootRow22) (rowUnit 23 rootRow23)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
