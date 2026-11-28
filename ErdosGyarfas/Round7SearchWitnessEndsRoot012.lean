import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice12x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice12x0 : Span (RootGoal 12) 0 16 :=
  checked (ok:=rootOK 12) (start:=0) rootSound rootSlice12x0Data (by decide +kernel)

private def rootSlice12x16Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice12x16 : Span (RootGoal 12) 16 32 :=
  checked (ok:=rootOK 12) (start:=16) rootSound rootSlice12x16Data (by decide +kernel)

private def rootSlice12x32Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice12x32 : Span (RootGoal 12) 32 48 :=
  checked (ok:=rootOK 12) (start:=32) rootSound rootSlice12x32Data (by decide +kernel)

private def rootSlice12x48Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice12x48 : Span (RootGoal 12) 48 64 :=
  checked (ok:=rootOK 12) (start:=48) rootSound rootSlice12x48Data (by decide +kernel)

private def rootSlice12x64Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,8],.cycle [0,1,4]]
private theorem rootSlice12x64 : Span (RootGoal 12) 64 80 :=
  checked (ok:=rootOK 12) (start:=64) rootSound rootSlice12x64Data (by decide +kernel)

private def rootSlice12x80Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,8],.cycle [0,1,4],.cycle [0,3,8],.cycle [0,1,2]]
private theorem rootSlice12x80 : Span (RootGoal 12) 80 96 :=
  checked (ok:=rootOK 12) (start:=80) rootSound rootSlice12x80Data (by decide +kernel)

private def rootSlice12x96Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,6,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,3,8],.cycle [0,1,3]]
private theorem rootSlice12x96 : Span (RootGoal 12) 96 112 :=
  checked (ok:=rootOK 12) (start:=96) rootSound rootSlice12x96Data (by decide +kernel)

private def rootSlice12x112Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,9],.cycle [0,1,4],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,2]]
private theorem rootSlice12x112 : Span (RootGoal 12) 112 128 :=
  checked (ok:=rootOK 12) (start:=112) rootSound rootSlice12x112Data (by decide +kernel)

private def rootSlice12x128Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4]
private theorem rootSlice12x128 : Span (RootGoal 12) 128 144 :=
  checked (ok:=rootOK 12) (start:=128) rootSound rootSlice12x128Data (by decide +kernel)

private def rootSlice12x144Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice12x144 : Span (RootGoal 12) 144 160 :=
  checked (ok:=rootOK 12) (start:=144) rootSound rootSlice12x144Data (by decide +kernel)

private def rootSlice12x160Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice12x160 : Span (RootGoal 12) 160 176 :=
  checked (ok:=rootOK 12) (start:=160) rootSound rootSlice12x160Data (by decide +kernel)

private def rootSlice12x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice12x176 : Span (RootGoal 12) 176 192 :=
  checked (ok:=rootOK 12) (start:=176) rootSound rootSlice12x176Data (by decide +kernel)

private def rootSlice12x192Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,1,7],.cycle [0,1,4],.cycle [0,2,3,8],.cycle [0,1,4],.cycle [0,3,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice12x192 : Span (RootGoal 12) 192 208 :=
  checked (ok:=rootOK 12) (start:=192) rootSound rootSlice12x192Data (by decide +kernel)

private def rootSlice12x208Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,9],.cycle [0,1,4],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x208 : Span (RootGoal 12) 208 224 :=
  checked (ok:=rootOK 12) (start:=208) rootSound rootSlice12x208Data (by decide +kernel)

private def rootSlice12x224Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,1,7],.cycle [0,1,4],.cycle [0,2,3,8],.cycle [0,1,4],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice12x224 : Span (RootGoal 12) 224 240 :=
  checked (ok:=rootOK 12) (start:=224) rootSound rootSlice12x224Data (by decide +kernel)

private def rootSlice12x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x240 : Span (RootGoal 12) 240 256 :=
  checked (ok:=rootOK 12) (start:=240) rootSound rootSlice12x240Data (by decide +kernel)

private def rootSlice12x256Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice12x256 : Span (RootGoal 12) 256 272 :=
  checked (ok:=rootOK 12) (start:=256) rootSound rootSlice12x256Data (by decide +kernel)

private def rootSlice12x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x272 : Span (RootGoal 12) 272 288 :=
  checked (ok:=rootOK 12) (start:=272) rootSound rootSlice12x272Data (by decide +kernel)

private def rootSlice12x288Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [2,4,6],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice12x288 : Span (RootGoal 12) 288 304 :=
  checked (ok:=rootOK 12) (start:=288) rootSound rootSlice12x288Data (by decide +kernel)

private def rootSlice12x304Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,9],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x304 : Span (RootGoal 12) 304 320 :=
  checked (ok:=rootOK 12) (start:=304) rootSound rootSlice12x304Data (by decide +kernel)

private def rootSlice12x320Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,8],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice12x320 : Span (RootGoal 12) 320 336 :=
  checked (ok:=rootOK 12) (start:=320) rootSound rootSlice12x320Data (by decide +kernel)

private def rootSlice12x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,8],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x336 : Span (RootGoal 12) 336 352 :=
  checked (ok:=rootOK 12) (start:=336) rootSound rootSlice12x336Data (by decide +kernel)

private def rootSlice12x352Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [2,4,6],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,3],.cycle [2,4,6],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice12x352 : Span (RootGoal 12) 352 368 :=
  checked (ok:=rootOK 12) (start:=352) rootSound rootSlice12x352Data (by decide +kernel)

private def rootSlice12x368Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x368 : Span (RootGoal 12) 368 384 :=
  checked (ok:=rootOK 12) (start:=368) rootSound rootSlice12x368Data (by decide +kernel)

private def rootSlice12x384Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice12x384 : Span (RootGoal 12) 384 400 :=
  checked (ok:=rootOK 12) (start:=384) rootSound rootSlice12x384Data (by decide +kernel)

private def rootSlice12x400Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,9],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x400 : Span (RootGoal 12) 400 416 :=
  checked (ok:=rootOK 12) (start:=400) rootSound rootSlice12x400Data (by decide +kernel)

private def rootSlice12x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [2,4,6],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice12x416 : Span (RootGoal 12) 416 432 :=
  checked (ok:=rootOK 12) (start:=416) rootSound rootSlice12x416Data (by decide +kernel)

private def rootSlice12x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x432 : Span (RootGoal 12) 432 448 :=
  checked (ok:=rootOK 12) (start:=432) rootSound rootSlice12x432Data (by decide +kernel)

private def rootSlice12x448Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [2,4,6],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.cycle [2,4,6],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice12x448 : Span (RootGoal 12) 448 464 :=
  checked (ok:=rootOK 12) (start:=448) rootSound rootSlice12x448Data (by decide +kernel)

private def rootSlice12x464Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x464 : Span (RootGoal 12) 464 480 :=
  checked (ok:=rootOK 12) (start:=464) rootSound rootSlice12x464Data (by decide +kernel)

private def rootSlice12x480Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [2,4,6],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,4,6],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice12x480 : Span (RootGoal 12) 480 496 :=
  checked (ok:=rootOK 12) (start:=480) rootSound rootSlice12x480Data (by decide +kernel)

private def rootSlice12x496Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x496 : Span (RootGoal 12) 496 512 :=
  checked (ok:=rootOK 12) (start:=496) rootSound rootSlice12x496Data (by decide +kernel)

private def rootSlice12x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,7],.low 1,.low 2,.low 1,.cycle [0,1,7]]
private theorem rootSlice12x512 : Span (RootGoal 12) 512 528 :=
  checked (ok:=rootOK 12) (start:=512) rootSound rootSlice12x512Data (by decide +kernel)

private def rootSlice12x528Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,9],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice12x528 : Span (RootGoal 12) 528 544 :=
  checked (ok:=rootOK 12) (start:=528) rootSound rootSlice12x528Data (by decide +kernel)

private def rootSlice12x544Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,6,4],.cycle [0,1,7],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice12x544 : Span (RootGoal 12) 544 560 :=
  checked (ok:=rootOK 12) (start:=544) rootSound rootSlice12x544Data (by decide +kernel)

private def rootSlice12x560Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,9],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice12x560 : Span (RootGoal 12) 560 576 :=
  checked (ok:=rootOK 12) (start:=560) rootSound rootSlice12x560Data (by decide +kernel)

private def rootSlice12x576Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,9,8],.cycle [0,1,7],.low 2,.low 2,.cycle [0,3,8],.cycle [0,1,7],.low 2,.low 2,.cycle [0,2,6,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,4]]
private theorem rootSlice12x576 : Span (RootGoal 12) 576 592 :=
  checked (ok:=rootOK 12) (start:=576) rootSound rootSlice12x576Data (by decide +kernel)

private def rootSlice12x592Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,2],.cycle [1,2,9],.cycle [0,1,4],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice12x592 : Span (RootGoal 12) 592 608 :=
  checked (ok:=rootOK 12) (start:=592) rootSound rootSlice12x592Data (by decide +kernel)

private def rootSlice12x608Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,7],.low 2,.low 2,.cycle [0,3,8],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,3]]
private theorem rootSlice12x608 : Span (RootGoal 12) 608 624 :=
  checked (ok:=rootOK 12) (start:=608) rootSound rootSlice12x608Data (by decide +kernel)

private def rootSlice12x624Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,2],.cycle [1,2,9],.cycle [0,1,4],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice12x624 : Span (RootGoal 12) 624 640 :=
  checked (ok:=rootOK 12) (start:=624) rootSound rootSlice12x624Data (by decide +kernel)

private def rootSlice12x640Data : List RootWitness := [.low 0,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.low 4,.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice12x640 : Span (RootGoal 12) 640 656 :=
  checked (ok:=rootOK 12) (start:=640) rootSound rootSlice12x640Data (by decide +kernel)

private def rootSlice12x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,9],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x656 : Span (RootGoal 12) 656 672 :=
  checked (ok:=rootOK 12) (start:=656) rootSound rootSlice12x656Data (by decide +kernel)

private def rootSlice12x672Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,3,8],.cycle [0,1,7],.cycle [0,2,3,4],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice12x672 : Span (RootGoal 12) 672 688 :=
  checked (ok:=rootOK 12) (start:=672) rootSound rootSlice12x672Data (by decide +kernel)

private def rootSlice12x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,7],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x688 : Span (RootGoal 12) 688 704 :=
  checked (ok:=rootOK 12) (start:=688) rootSound rootSlice12x688Data (by decide +kernel)

private def rootSlice12x704Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [0,2,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.cycle [0,4,1,7],.cycle [0,1,4],.cycle [0,2,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice12x704 : Span (RootGoal 12) 704 720 :=
  checked (ok:=rootOK 12) (start:=704) rootSound rootSlice12x704Data (by decide +kernel)

private def rootSlice12x720Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,9],.cycle [0,1,4],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x720 : Span (RootGoal 12) 720 736 :=
  checked (ok:=rootOK 12) (start:=720) rootSound rootSlice12x720Data (by decide +kernel)

private def rootSlice12x736Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,3,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice12x736 : Span (RootGoal 12) 736 752 :=
  checked (ok:=rootOK 12) (start:=736) rootSound rootSlice12x736Data (by decide +kernel)

private def rootSlice12x752Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x752 : Span (RootGoal 12) 752 768 :=
  checked (ok:=rootOK 12) (start:=752) rootSound rootSlice12x752Data (by decide +kernel)

private def rootSlice12x768Data : List RootWitness := [.low 0,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice12x768 : Span (RootGoal 12) 768 784 :=
  checked (ok:=rootOK 12) (start:=768) rootSound rootSlice12x768Data (by decide +kernel)

private def rootSlice12x784Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,2],.cycle [1,2,9],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x784 : Span (RootGoal 12) 784 800 :=
  checked (ok:=rootOK 12) (start:=784) rootSound rootSlice12x784Data (by decide +kernel)

private def rootSlice12x800Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [2,4,6],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,3],.cycle [2,4,6],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice12x800 : Span (RootGoal 12) 800 816 :=
  checked (ok:=rootOK 12) (start:=800) rootSound rootSlice12x800Data (by decide +kernel)

private def rootSlice12x816Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,2],.cycle [1,2,9],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x816 : Span (RootGoal 12) 816 832 :=
  checked (ok:=rootOK 12) (start:=816) rootSound rootSlice12x816Data (by decide +kernel)

private def rootSlice12x832Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [2,4,6],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [2,4,6],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice12x832 : Span (RootGoal 12) 832 848 :=
  checked (ok:=rootOK 12) (start:=832) rootSound rootSlice12x832Data (by decide +kernel)

private def rootSlice12x848Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x848 : Span (RootGoal 12) 848 864 :=
  checked (ok:=rootOK 12) (start:=848) rootSound rootSlice12x848Data (by decide +kernel)

private def rootSlice12x864Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,3,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice12x864 : Span (RootGoal 12) 864 880 :=
  checked (ok:=rootOK 12) (start:=864) rootSound rootSlice12x864Data (by decide +kernel)

private def rootSlice12x880Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,3,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice12x880 : Span (RootGoal 12) 880 896 :=
  checked (ok:=rootOK 12) (start:=880) rootSound rootSlice12x880Data (by decide +kernel)

private def rootSlice12x896Data : List RootWitness := [.low 0,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7],.low 1,.cycle [0,1,7]]
private theorem rootSlice12x896 : Span (RootGoal 12) 896 912 :=
  checked (ok:=rootOK 12) (start:=896) rootSound rootSlice12x896Data (by decide +kernel)

private def rootSlice12x912Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,9],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x912 : Span (RootGoal 12) 912 928 :=
  checked (ok:=rootOK 12) (start:=912) rootSound rootSlice12x912Data (by decide +kernel)

private def rootSlice12x928Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [2,3,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,7],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice12x928 : Span (RootGoal 12) 928 944 :=
  checked (ok:=rootOK 12) (start:=928) rootSound rootSlice12x928Data (by decide +kernel)

private def rootSlice12x944Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,7],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x944 : Span (RootGoal 12) 944 960 :=
  checked (ok:=rootOK 12) (start:=944) rootSound rootSlice12x944Data (by decide +kernel)

private def rootSlice12x960Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [2,3,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,7],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice12x960 : Span (RootGoal 12) 960 976 :=
  checked (ok:=rootOK 12) (start:=960) rootSound rootSlice12x960Data (by decide +kernel)

private def rootSlice12x976Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,4],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x976 : Span (RootGoal 12) 976 992 :=
  checked (ok:=rootOK 12) (start:=976) rootSound rootSlice12x976Data (by decide +kernel)

private def rootSlice12x992Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,3,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice12x992 : Span (RootGoal 12) 992 1008 :=
  checked (ok:=rootOK 12) (start:=992) rootSound rootSlice12x992Data (by decide +kernel)

private def rootSlice12x1008Data : List RootWitness := [.low 0,.cycle [0,1,7],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice12x1008 : Span (RootGoal 12) 1008 1024 :=
  checked (ok:=rootOK 12) (start:=1008) rootSound rootSlice12x1008Data (by decide +kernel)

private theorem rootRow12 : RootRow 12 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice12x0 rootSlice12x16) (splice 48 rootSlice12x32 rootSlice12x48)) (splice 96 (splice 80 rootSlice12x64 rootSlice12x80) (splice 112 rootSlice12x96 rootSlice12x112))) (splice 192 (splice 160 (splice 144 rootSlice12x128 rootSlice12x144) (splice 176 rootSlice12x160 rootSlice12x176)) (splice 224 (splice 208 rootSlice12x192 rootSlice12x208) (splice 240 rootSlice12x224 rootSlice12x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice12x256 rootSlice12x272) (splice 304 rootSlice12x288 rootSlice12x304)) (splice 352 (splice 336 rootSlice12x320 rootSlice12x336) (splice 368 rootSlice12x352 rootSlice12x368))) (splice 448 (splice 416 (splice 400 rootSlice12x384 rootSlice12x400) (splice 432 rootSlice12x416 rootSlice12x432)) (splice 480 (splice 464 rootSlice12x448 rootSlice12x464) (splice 496 rootSlice12x480 rootSlice12x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice12x512 rootSlice12x528) (splice 560 rootSlice12x544 rootSlice12x560)) (splice 608 (splice 592 rootSlice12x576 rootSlice12x592) (splice 624 rootSlice12x608 rootSlice12x624))) (splice 704 (splice 672 (splice 656 rootSlice12x640 rootSlice12x656) (splice 688 rootSlice12x672 rootSlice12x688)) (splice 736 (splice 720 rootSlice12x704 rootSlice12x720) (splice 752 rootSlice12x736 rootSlice12x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice12x768 rootSlice12x784) (splice 816 rootSlice12x800 rootSlice12x816)) (splice 864 (splice 848 rootSlice12x832 rootSlice12x848) (splice 880 rootSlice12x864 rootSlice12x880))) (splice 960 (splice 928 (splice 912 rootSlice12x896 rootSlice12x912) (splice 944 rootSlice12x928 rootSlice12x944)) (splice 992 (splice 976 rootSlice12x960 rootSlice12x976) (splice 1008 rootSlice12x992 rootSlice12x1008))))))

private def rootSlice13x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice13x0 : Span (RootGoal 13) 0 16 :=
  checked (ok:=rootOK 13) (start:=0) rootSound rootSlice13x0Data (by decide +kernel)

private def rootSlice13x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice13x16 : Span (RootGoal 13) 16 32 :=
  checked (ok:=rootOK 13) (start:=16) rootSound rootSlice13x16Data (by decide +kernel)

private def rootSlice13x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice13x32 : Span (RootGoal 13) 32 48 :=
  checked (ok:=rootOK 13) (start:=32) rootSound rootSlice13x32Data (by decide +kernel)

private def rootSlice13x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice13x48 : Span (RootGoal 13) 48 64 :=
  checked (ok:=rootOK 13) (start:=48) rootSound rootSlice13x48Data (by decide +kernel)

private def rootSlice13x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice13x64 : Span (RootGoal 13) 64 80 :=
  checked (ok:=rootOK 13) (start:=64) rootSound rootSlice13x64Data (by decide +kernel)

private def rootSlice13x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice13x80 : Span (RootGoal 13) 80 96 :=
  checked (ok:=rootOK 13) (start:=80) rootSound rootSlice13x80Data (by decide +kernel)

private def rootSlice13x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice13x96 : Span (RootGoal 13) 96 112 :=
  checked (ok:=rootOK 13) (start:=96) rootSound rootSlice13x96Data (by decide +kernel)

private def rootSlice13x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice13x112 : Span (RootGoal 13) 112 128 :=
  checked (ok:=rootOK 13) (start:=112) rootSound rootSlice13x112Data (by decide +kernel)

private def rootSlice13x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice13x128 : Span (RootGoal 13) 128 144 :=
  checked (ok:=rootOK 13) (start:=128) rootSound rootSlice13x128Data (by decide +kernel)

private def rootSlice13x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice13x144 : Span (RootGoal 13) 144 160 :=
  checked (ok:=rootOK 13) (start:=144) rootSound rootSlice13x144Data (by decide +kernel)

private def rootSlice13x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice13x160 : Span (RootGoal 13) 160 176 :=
  checked (ok:=rootOK 13) (start:=160) rootSound rootSlice13x160Data (by decide +kernel)

private def rootSlice13x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice13x176 : Span (RootGoal 13) 176 192 :=
  checked (ok:=rootOK 13) (start:=176) rootSound rootSlice13x176Data (by decide +kernel)

private def rootSlice13x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice13x192 : Span (RootGoal 13) 192 208 :=
  checked (ok:=rootOK 13) (start:=192) rootSound rootSlice13x192Data (by decide +kernel)

private def rootSlice13x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x208 : Span (RootGoal 13) 208 224 :=
  checked (ok:=rootOK 13) (start:=208) rootSound rootSlice13x208Data (by decide +kernel)

private def rootSlice13x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice13x224 : Span (RootGoal 13) 224 240 :=
  checked (ok:=rootOK 13) (start:=224) rootSound rootSlice13x224Data (by decide +kernel)

private def rootSlice13x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x240 : Span (RootGoal 13) 240 256 :=
  checked (ok:=rootOK 13) (start:=240) rootSound rootSlice13x240Data (by decide +kernel)

private def rootSlice13x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice13x256 : Span (RootGoal 13) 256 272 :=
  checked (ok:=rootOK 13) (start:=256) rootSound rootSlice13x256Data (by decide +kernel)

private def rootSlice13x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice13x272 : Span (RootGoal 13) 272 288 :=
  checked (ok:=rootOK 13) (start:=272) rootSound rootSlice13x272Data (by decide +kernel)

private def rootSlice13x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice13x288 : Span (RootGoal 13) 288 304 :=
  checked (ok:=rootOK 13) (start:=288) rootSound rootSlice13x288Data (by decide +kernel)

private def rootSlice13x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,3,7],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice13x304 : Span (RootGoal 13) 304 320 :=
  checked (ok:=rootOK 13) (start:=304) rootSound rootSlice13x304Data (by decide +kernel)

private def rootSlice13x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice13x320 : Span (RootGoal 13) 320 336 :=
  checked (ok:=rootOK 13) (start:=320) rootSound rootSlice13x320Data (by decide +kernel)

private def rootSlice13x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice13x336 : Span (RootGoal 13) 336 352 :=
  checked (ok:=rootOK 13) (start:=336) rootSound rootSlice13x336Data (by decide +kernel)

private def rootSlice13x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice13x352 : Span (RootGoal 13) 352 368 :=
  checked (ok:=rootOK 13) (start:=352) rootSound rootSlice13x352Data (by decide +kernel)

private def rootSlice13x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice13x368 : Span (RootGoal 13) 368 384 :=
  checked (ok:=rootOK 13) (start:=368) rootSound rootSlice13x368Data (by decide +kernel)

private def rootSlice13x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6]]
private theorem rootSlice13x384 : Span (RootGoal 13) 384 400 :=
  checked (ok:=rootOK 13) (start:=384) rootSound rootSlice13x384Data (by decide +kernel)

private def rootSlice13x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x400 : Span (RootGoal 13) 400 416 :=
  checked (ok:=rootOK 13) (start:=400) rootSound rootSlice13x400Data (by decide +kernel)

private def rootSlice13x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,3,7],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,6],.cycle [1,3,7],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice13x416 : Span (RootGoal 13) 416 432 :=
  checked (ok:=rootOK 13) (start:=416) rootSound rootSlice13x416Data (by decide +kernel)

private def rootSlice13x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x432 : Span (RootGoal 13) 432 448 :=
  checked (ok:=rootOK 13) (start:=432) rootSound rootSlice13x432Data (by decide +kernel)

private def rootSlice13x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,2,8],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,6],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice13x448 : Span (RootGoal 13) 448 464 :=
  checked (ok:=rootOK 13) (start:=448) rootSound rootSlice13x448Data (by decide +kernel)

private def rootSlice13x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x464 : Span (RootGoal 13) 464 480 :=
  checked (ok:=rootOK 13) (start:=464) rootSound rootSlice13x464Data (by decide +kernel)

private def rootSlice13x480Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,6],.cycle [1,3,7],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,7],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [1,3,7],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice13x480 : Span (RootGoal 13) 480 496 :=
  checked (ok:=rootOK 13) (start:=480) rootSound rootSlice13x480Data (by decide +kernel)

private def rootSlice13x496Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x496 : Span (RootGoal 13) 496 512 :=
  checked (ok:=rootOK 13) (start:=496) rootSound rootSlice13x496Data (by decide +kernel)

private def rootSlice13x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice13x512 : Span (RootGoal 13) 512 528 :=
  checked (ok:=rootOK 13) (start:=512) rootSound rootSlice13x512Data (by decide +kernel)

private def rootSlice13x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice13x528 : Span (RootGoal 13) 528 544 :=
  checked (ok:=rootOK 13) (start:=528) rootSound rootSlice13x528Data (by decide +kernel)

private def rootSlice13x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice13x544 : Span (RootGoal 13) 544 560 :=
  checked (ok:=rootOK 13) (start:=544) rootSound rootSlice13x544Data (by decide +kernel)

private def rootSlice13x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice13x560 : Span (RootGoal 13) 560 576 :=
  checked (ok:=rootOK 13) (start:=560) rootSound rootSlice13x560Data (by decide +kernel)

private def rootSlice13x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice13x576 : Span (RootGoal 13) 576 592 :=
  checked (ok:=rootOK 13) (start:=576) rootSound rootSlice13x576Data (by decide +kernel)

private def rootSlice13x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice13x592 : Span (RootGoal 13) 592 608 :=
  checked (ok:=rootOK 13) (start:=592) rootSound rootSlice13x592Data (by decide +kernel)

private def rootSlice13x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice13x608 : Span (RootGoal 13) 608 624 :=
  checked (ok:=rootOK 13) (start:=608) rootSound rootSlice13x608Data (by decide +kernel)

private def rootSlice13x624Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice13x624 : Span (RootGoal 13) 624 640 :=
  checked (ok:=rootOK 13) (start:=624) rootSound rootSlice13x624Data (by decide +kernel)

private def rootSlice13x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.cycle [0,1,6]]
private theorem rootSlice13x640 : Span (RootGoal 13) 640 656 :=
  checked (ok:=rootOK 13) (start:=640) rootSound rootSlice13x640Data (by decide +kernel)

private def rootSlice13x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,5,6],.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x656 : Span (RootGoal 13) 656 672 :=
  checked (ok:=rootOK 13) (start:=656) rootSound rootSlice13x656Data (by decide +kernel)

private def rootSlice13x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice13x672 : Span (RootGoal 13) 672 688 :=
  checked (ok:=rootOK 13) (start:=672) rootSound rootSlice13x672Data (by decide +kernel)

private def rootSlice13x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x688 : Span (RootGoal 13) 688 704 :=
  checked (ok:=rootOK 13) (start:=688) rootSound rootSlice13x688Data (by decide +kernel)

private def rootSlice13x704Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice13x704 : Span (RootGoal 13) 704 720 :=
  checked (ok:=rootOK 13) (start:=704) rootSound rootSlice13x704Data (by decide +kernel)

private def rootSlice13x720Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,2,8],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,6],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x720 : Span (RootGoal 13) 720 736 :=
  checked (ok:=rootOK 13) (start:=720) rootSound rootSlice13x720Data (by decide +kernel)

private def rootSlice13x736Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice13x736 : Span (RootGoal 13) 736 752 :=
  checked (ok:=rootOK 13) (start:=736) rootSound rootSlice13x736Data (by decide +kernel)

private def rootSlice13x752Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x752 : Span (RootGoal 13) 752 768 :=
  checked (ok:=rootOK 13) (start:=752) rootSound rootSlice13x752Data (by decide +kernel)

private def rootSlice13x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,6],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,6]]
private theorem rootSlice13x768 : Span (RootGoal 13) 768 784 :=
  checked (ok:=rootOK 13) (start:=768) rootSound rootSlice13x768Data (by decide +kernel)

private def rootSlice13x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4,2,1,7,9,8],.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice13x784 : Span (RootGoal 13) 784 800 :=
  checked (ok:=rootOK 13) (start:=784) rootSound rootSlice13x784Data (by decide +kernel)

private def rootSlice13x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice13x800 : Span (RootGoal 13) 800 816 :=
  checked (ok:=rootOK 13) (start:=800) rootSound rootSlice13x800Data (by decide +kernel)

private def rootSlice13x816Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,3,7],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,3,7],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice13x816 : Span (RootGoal 13) 816 832 :=
  checked (ok:=rootOK 13) (start:=816) rootSound rootSlice13x816Data (by decide +kernel)

private def rootSlice13x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,6],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice13x832 : Span (RootGoal 13) 832 848 :=
  checked (ok:=rootOK 13) (start:=832) rootSound rootSlice13x832Data (by decide +kernel)

private def rootSlice13x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice13x848 : Span (RootGoal 13) 848 864 :=
  checked (ok:=rootOK 13) (start:=848) rootSound rootSlice13x848Data (by decide +kernel)

private def rootSlice13x864Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,6],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice13x864 : Span (RootGoal 13) 864 880 :=
  checked (ok:=rootOK 13) (start:=864) rootSound rootSlice13x864Data (by decide +kernel)

private def rootSlice13x880Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice13x880 : Span (RootGoal 13) 880 896 :=
  checked (ok:=rootOK 13) (start:=880) rootSound rootSlice13x880Data (by decide +kernel)

private def rootSlice13x896Data : List RootWitness := [.low 0,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6],.low 1,.cycle [0,1,6]]
private theorem rootSlice13x896 : Span (RootGoal 13) 896 912 :=
  checked (ok:=rootOK 13) (start:=896) rootSound rootSlice13x896Data (by decide +kernel)

private def rootSlice13x912Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x912 : Span (RootGoal 13) 912 928 :=
  checked (ok:=rootOK 13) (start:=912) rootSound rootSlice13x912Data (by decide +kernel)

private def rootSlice13x928Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,6],.cycle [1,3,7],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,7],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,6],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice13x928 : Span (RootGoal 13) 928 944 :=
  checked (ok:=rootOK 13) (start:=928) rootSound rootSlice13x928Data (by decide +kernel)

private def rootSlice13x944Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,6],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x944 : Span (RootGoal 13) 944 960 :=
  checked (ok:=rootOK 13) (start:=944) rootSound rootSlice13x944Data (by decide +kernel)

private def rootSlice13x960Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,6],.cycle [2,3,4],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,6],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice13x960 : Span (RootGoal 13) 960 976 :=
  checked (ok:=rootOK 13) (start:=960) rootSound rootSlice13x960Data (by decide +kernel)

private def rootSlice13x976Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,6],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x976 : Span (RootGoal 13) 976 992 :=
  checked (ok:=rootOK 13) (start:=976) rootSound rootSlice13x976Data (by decide +kernel)

private def rootSlice13x992Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,6],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice13x992 : Span (RootGoal 13) 992 1008 :=
  checked (ok:=rootOK 13) (start:=992) rootSound rootSlice13x992Data (by decide +kernel)

private def rootSlice13x1008Data : List RootWitness := [.low 0,.cycle [0,1,6],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice13x1008 : Span (RootGoal 13) 1008 1024 :=
  checked (ok:=rootOK 13) (start:=1008) rootSound rootSlice13x1008Data (by decide +kernel)

private theorem rootRow13 : RootRow 13 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice13x0 rootSlice13x16) (splice 48 rootSlice13x32 rootSlice13x48)) (splice 96 (splice 80 rootSlice13x64 rootSlice13x80) (splice 112 rootSlice13x96 rootSlice13x112))) (splice 192 (splice 160 (splice 144 rootSlice13x128 rootSlice13x144) (splice 176 rootSlice13x160 rootSlice13x176)) (splice 224 (splice 208 rootSlice13x192 rootSlice13x208) (splice 240 rootSlice13x224 rootSlice13x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice13x256 rootSlice13x272) (splice 304 rootSlice13x288 rootSlice13x304)) (splice 352 (splice 336 rootSlice13x320 rootSlice13x336) (splice 368 rootSlice13x352 rootSlice13x368))) (splice 448 (splice 416 (splice 400 rootSlice13x384 rootSlice13x400) (splice 432 rootSlice13x416 rootSlice13x432)) (splice 480 (splice 464 rootSlice13x448 rootSlice13x464) (splice 496 rootSlice13x480 rootSlice13x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice13x512 rootSlice13x528) (splice 560 rootSlice13x544 rootSlice13x560)) (splice 608 (splice 592 rootSlice13x576 rootSlice13x592) (splice 624 rootSlice13x608 rootSlice13x624))) (splice 704 (splice 672 (splice 656 rootSlice13x640 rootSlice13x656) (splice 688 rootSlice13x672 rootSlice13x688)) (splice 736 (splice 720 rootSlice13x704 rootSlice13x720) (splice 752 rootSlice13x736 rootSlice13x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice13x768 rootSlice13x784) (splice 816 rootSlice13x800 rootSlice13x816)) (splice 864 (splice 848 rootSlice13x832 rootSlice13x848) (splice 880 rootSlice13x864 rootSlice13x880))) (splice 960 (splice 928 (splice 912 rootSlice13x896 rootSlice13x912) (splice 944 rootSlice13x928 rootSlice13x944)) (splice 992 (splice 976 rootSlice13x960 rootSlice13x976) (splice 1008 rootSlice13x992 rootSlice13x1008))))))

private def rootSlice14x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice14x0 : Span (RootGoal 14) 0 16 :=
  checked (ok:=rootOK 14) (start:=0) rootSound rootSlice14x0Data (by decide +kernel)

private def rootSlice14x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice14x16 : Span (RootGoal 14) 16 32 :=
  checked (ok:=rootOK 14) (start:=16) rootSound rootSlice14x16Data (by decide +kernel)

private def rootSlice14x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice14x32 : Span (RootGoal 14) 32 48 :=
  checked (ok:=rootOK 14) (start:=32) rootSound rootSlice14x32Data (by decide +kernel)

private def rootSlice14x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice14x48 : Span (RootGoal 14) 48 64 :=
  checked (ok:=rootOK 14) (start:=48) rootSound rootSlice14x48Data (by decide +kernel)

private def rootSlice14x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice14x64 : Span (RootGoal 14) 64 80 :=
  checked (ok:=rootOK 14) (start:=64) rootSound rootSlice14x64Data (by decide +kernel)

private def rootSlice14x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice14x80 : Span (RootGoal 14) 80 96 :=
  checked (ok:=rootOK 14) (start:=80) rootSound rootSlice14x80Data (by decide +kernel)

private def rootSlice14x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice14x96 : Span (RootGoal 14) 96 112 :=
  checked (ok:=rootOK 14) (start:=96) rootSound rootSlice14x96Data (by decide +kernel)

private def rootSlice14x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice14x112 : Span (RootGoal 14) 112 128 :=
  checked (ok:=rootOK 14) (start:=112) rootSound rootSlice14x112Data (by decide +kernel)

private def rootSlice14x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice14x128 : Span (RootGoal 14) 128 144 :=
  checked (ok:=rootOK 14) (start:=128) rootSound rootSlice14x128Data (by decide +kernel)

private def rootSlice14x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice14x144 : Span (RootGoal 14) 144 160 :=
  checked (ok:=rootOK 14) (start:=144) rootSound rootSlice14x144Data (by decide +kernel)

private def rootSlice14x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice14x160 : Span (RootGoal 14) 160 176 :=
  checked (ok:=rootOK 14) (start:=160) rootSound rootSlice14x160Data (by decide +kernel)

private def rootSlice14x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice14x176 : Span (RootGoal 14) 176 192 :=
  checked (ok:=rootOK 14) (start:=176) rootSound rootSlice14x176Data (by decide +kernel)

private def rootSlice14x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice14x192 : Span (RootGoal 14) 192 208 :=
  checked (ok:=rootOK 14) (start:=192) rootSound rootSlice14x192Data (by decide +kernel)

private def rootSlice14x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,8],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x208 : Span (RootGoal 14) 208 224 :=
  checked (ok:=rootOK 14) (start:=208) rootSound rootSlice14x208Data (by decide +kernel)

private def rootSlice14x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice14x224 : Span (RootGoal 14) 224 240 :=
  checked (ok:=rootOK 14) (start:=224) rootSound rootSlice14x224Data (by decide +kernel)

private def rootSlice14x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x240 : Span (RootGoal 14) 240 256 :=
  checked (ok:=rootOK 14) (start:=240) rootSound rootSlice14x240Data (by decide +kernel)

private def rootSlice14x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice14x256 : Span (RootGoal 14) 256 272 :=
  checked (ok:=rootOK 14) (start:=256) rootSound rootSlice14x256Data (by decide +kernel)

private def rootSlice14x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice14x272 : Span (RootGoal 14) 272 288 :=
  checked (ok:=rootOK 14) (start:=272) rootSound rootSlice14x272Data (by decide +kernel)

private def rootSlice14x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice14x288 : Span (RootGoal 14) 288 304 :=
  checked (ok:=rootOK 14) (start:=288) rootSound rootSlice14x288Data (by decide +kernel)

private def rootSlice14x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice14x304 : Span (RootGoal 14) 304 320 :=
  checked (ok:=rootOK 14) (start:=304) rootSound rootSlice14x304Data (by decide +kernel)

private def rootSlice14x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice14x320 : Span (RootGoal 14) 320 336 :=
  checked (ok:=rootOK 14) (start:=320) rootSound rootSlice14x320Data (by decide +kernel)

private def rootSlice14x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice14x336 : Span (RootGoal 14) 336 352 :=
  checked (ok:=rootOK 14) (start:=336) rootSound rootSlice14x336Data (by decide +kernel)

private def rootSlice14x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice14x352 : Span (RootGoal 14) 352 368 :=
  checked (ok:=rootOK 14) (start:=352) rootSound rootSlice14x352Data (by decide +kernel)

private def rootSlice14x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice14x368 : Span (RootGoal 14) 368 384 :=
  checked (ok:=rootOK 14) (start:=368) rootSound rootSlice14x368Data (by decide +kernel)

private def rootSlice14x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9]]
private theorem rootSlice14x384 : Span (RootGoal 14) 384 400 :=
  checked (ok:=rootOK 14) (start:=384) rootSound rootSlice14x384Data (by decide +kernel)

private def rootSlice14x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x400 : Span (RootGoal 14) 400 416 :=
  checked (ok:=rootOK 14) (start:=400) rootSound rootSlice14x400Data (by decide +kernel)

private def rootSlice14x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,2,8],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,9],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice14x416 : Span (RootGoal 14) 416 432 :=
  checked (ok:=rootOK 14) (start:=416) rootSound rootSlice14x416Data (by decide +kernel)

private def rootSlice14x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x432 : Span (RootGoal 14) 432 448 :=
  checked (ok:=rootOK 14) (start:=432) rootSound rootSlice14x432Data (by decide +kernel)

private def rootSlice14x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,2,8],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,9],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice14x448 : Span (RootGoal 14) 448 464 :=
  checked (ok:=rootOK 14) (start:=448) rootSound rootSlice14x448Data (by decide +kernel)

private def rootSlice14x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x464 : Span (RootGoal 14) 464 480 :=
  checked (ok:=rootOK 14) (start:=464) rootSound rootSlice14x464Data (by decide +kernel)

private def rootSlice14x480Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice14x480 : Span (RootGoal 14) 480 496 :=
  checked (ok:=rootOK 14) (start:=480) rootSound rootSlice14x480Data (by decide +kernel)

private def rootSlice14x496Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x496 : Span (RootGoal 14) 496 512 :=
  checked (ok:=rootOK 14) (start:=496) rootSound rootSlice14x496Data (by decide +kernel)

private def rootSlice14x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice14x512 : Span (RootGoal 14) 512 528 :=
  checked (ok:=rootOK 14) (start:=512) rootSound rootSlice14x512Data (by decide +kernel)

private def rootSlice14x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice14x528 : Span (RootGoal 14) 528 544 :=
  checked (ok:=rootOK 14) (start:=528) rootSound rootSlice14x528Data (by decide +kernel)

private def rootSlice14x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice14x544 : Span (RootGoal 14) 544 560 :=
  checked (ok:=rootOK 14) (start:=544) rootSound rootSlice14x544Data (by decide +kernel)

private def rootSlice14x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice14x560 : Span (RootGoal 14) 560 576 :=
  checked (ok:=rootOK 14) (start:=560) rootSound rootSlice14x560Data (by decide +kernel)

private def rootSlice14x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice14x576 : Span (RootGoal 14) 576 592 :=
  checked (ok:=rootOK 14) (start:=576) rootSound rootSlice14x576Data (by decide +kernel)

private def rootSlice14x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice14x592 : Span (RootGoal 14) 592 608 :=
  checked (ok:=rootOK 14) (start:=592) rootSound rootSlice14x592Data (by decide +kernel)

private def rootSlice14x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice14x608 : Span (RootGoal 14) 608 624 :=
  checked (ok:=rootOK 14) (start:=608) rootSound rootSlice14x608Data (by decide +kernel)

private def rootSlice14x624Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,2]]
private theorem rootSlice14x624 : Span (RootGoal 14) 624 640 :=
  checked (ok:=rootOK 14) (start:=624) rootSound rootSlice14x624Data (by decide +kernel)

private def rootSlice14x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.cycle [0,1,9]]
private theorem rootSlice14x640 : Span (RootGoal 14) 640 656 :=
  checked (ok:=rootOK 14) (start:=640) rootSound rootSlice14x640Data (by decide +kernel)

private def rootSlice14x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,8,6],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x656 : Span (RootGoal 14) 656 672 :=
  checked (ok:=rootOK 14) (start:=656) rootSound rootSlice14x656Data (by decide +kernel)

private def rootSlice14x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice14x672 : Span (RootGoal 14) 672 688 :=
  checked (ok:=rootOK 14) (start:=672) rootSound rootSlice14x672Data (by decide +kernel)

private def rootSlice14x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x688 : Span (RootGoal 14) 688 704 :=
  checked (ok:=rootOK 14) (start:=688) rootSound rootSlice14x688Data (by decide +kernel)

private def rootSlice14x704Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice14x704 : Span (RootGoal 14) 704 720 :=
  checked (ok:=rootOK 14) (start:=704) rootSound rootSlice14x704Data (by decide +kernel)

private def rootSlice14x720Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,2,8],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,9],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x720 : Span (RootGoal 14) 720 736 :=
  checked (ok:=rootOK 14) (start:=720) rootSound rootSlice14x720Data (by decide +kernel)

private def rootSlice14x736Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice14x736 : Span (RootGoal 14) 736 752 :=
  checked (ok:=rootOK 14) (start:=736) rootSound rootSlice14x736Data (by decide +kernel)

private def rootSlice14x752Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x752 : Span (RootGoal 14) 752 768 :=
  checked (ok:=rootOK 14) (start:=752) rootSound rootSlice14x752Data (by decide +kernel)

private def rootSlice14x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,9],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,9]]
private theorem rootSlice14x768 : Span (RootGoal 14) 768 784 :=
  checked (ok:=rootOK 14) (start:=768) rootSound rootSlice14x768Data (by decide +kernel)

private def rootSlice14x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,5,9],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice14x784 : Span (RootGoal 14) 784 800 :=
  checked (ok:=rootOK 14) (start:=784) rootSound rootSlice14x784Data (by decide +kernel)

private def rootSlice14x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice14x800 : Span (RootGoal 14) 800 816 :=
  checked (ok:=rootOK 14) (start:=800) rootSound rootSlice14x800Data (by decide +kernel)

private def rootSlice14x816Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,3,1,9],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [0,4,2,8],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice14x816 : Span (RootGoal 14) 816 832 :=
  checked (ok:=rootOK 14) (start:=816) rootSound rootSlice14x816Data (by decide +kernel)

private def rootSlice14x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,9],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice14x832 : Span (RootGoal 14) 832 848 :=
  checked (ok:=rootOK 14) (start:=832) rootSound rootSlice14x832Data (by decide +kernel)

private def rootSlice14x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice14x848 : Span (RootGoal 14) 848 864 :=
  checked (ok:=rootOK 14) (start:=848) rootSound rootSlice14x848Data (by decide +kernel)

private def rootSlice14x864Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,8],.cycle [0,1,9],.low 2,.low 2,.cycle [0,2,8],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice14x864 : Span (RootGoal 14) 864 880 :=
  checked (ok:=rootOK 14) (start:=864) rootSound rootSlice14x864Data (by decide +kernel)

private def rootSlice14x880Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice14x880 : Span (RootGoal 14) 880 896 :=
  checked (ok:=rootOK 14) (start:=880) rootSound rootSlice14x880Data (by decide +kernel)

private def rootSlice14x896Data : List RootWitness := [.low 0,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9],.low 1,.cycle [0,1,9]]
private theorem rootSlice14x896 : Span (RootGoal 14) 896 912 :=
  checked (ok:=rootOK 14) (start:=896) rootSound rootSlice14x896Data (by decide +kernel)

private def rootSlice14x912Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x912 : Span (RootGoal 14) 912 928 :=
  checked (ok:=rootOK 14) (start:=912) rootSound rootSlice14x912Data (by decide +kernel)

private def rootSlice14x928Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,9],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice14x928 : Span (RootGoal 14) 928 944 :=
  checked (ok:=rootOK 14) (start:=928) rootSound rootSlice14x928Data (by decide +kernel)

private def rootSlice14x944Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,9],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x944 : Span (RootGoal 14) 944 960 :=
  checked (ok:=rootOK 14) (start:=944) rootSound rootSlice14x944Data (by decide +kernel)

private def rootSlice14x960Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [2,3,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,9],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice14x960 : Span (RootGoal 14) 960 976 :=
  checked (ok:=rootOK 14) (start:=960) rootSound rootSlice14x960Data (by decide +kernel)

private def rootSlice14x976Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,9],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x976 : Span (RootGoal 14) 976 992 :=
  checked (ok:=rootOK 14) (start:=976) rootSound rootSlice14x976Data (by decide +kernel)

private def rootSlice14x992Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice14x992 : Span (RootGoal 14) 992 1008 :=
  checked (ok:=rootOK 14) (start:=992) rootSound rootSlice14x992Data (by decide +kernel)

private def rootSlice14x1008Data : List RootWitness := [.low 0,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice14x1008 : Span (RootGoal 14) 1008 1024 :=
  checked (ok:=rootOK 14) (start:=1008) rootSound rootSlice14x1008Data (by decide +kernel)

private theorem rootRow14 : RootRow 14 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice14x0 rootSlice14x16) (splice 48 rootSlice14x32 rootSlice14x48)) (splice 96 (splice 80 rootSlice14x64 rootSlice14x80) (splice 112 rootSlice14x96 rootSlice14x112))) (splice 192 (splice 160 (splice 144 rootSlice14x128 rootSlice14x144) (splice 176 rootSlice14x160 rootSlice14x176)) (splice 224 (splice 208 rootSlice14x192 rootSlice14x208) (splice 240 rootSlice14x224 rootSlice14x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice14x256 rootSlice14x272) (splice 304 rootSlice14x288 rootSlice14x304)) (splice 352 (splice 336 rootSlice14x320 rootSlice14x336) (splice 368 rootSlice14x352 rootSlice14x368))) (splice 448 (splice 416 (splice 400 rootSlice14x384 rootSlice14x400) (splice 432 rootSlice14x416 rootSlice14x432)) (splice 480 (splice 464 rootSlice14x448 rootSlice14x464) (splice 496 rootSlice14x480 rootSlice14x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice14x512 rootSlice14x528) (splice 560 rootSlice14x544 rootSlice14x560)) (splice 608 (splice 592 rootSlice14x576 rootSlice14x592) (splice 624 rootSlice14x608 rootSlice14x624))) (splice 704 (splice 672 (splice 656 rootSlice14x640 rootSlice14x656) (splice 688 rootSlice14x672 rootSlice14x688)) (splice 736 (splice 720 rootSlice14x704 rootSlice14x720) (splice 752 rootSlice14x736 rootSlice14x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice14x768 rootSlice14x784) (splice 816 rootSlice14x800 rootSlice14x816)) (splice 864 (splice 848 rootSlice14x832 rootSlice14x848) (splice 880 rootSlice14x864 rootSlice14x880))) (splice 960 (splice 928 (splice 912 rootSlice14x896 rootSlice14x912) (splice 944 rootSlice14x928 rootSlice14x944)) (splice 992 (splice 976 rootSlice14x960 rootSlice14x976) (splice 1008 rootSlice14x992 rootSlice14x1008))))))

theorem rootGroup12 : Span RootRow 12 15 :=
  (splice 13 (rowUnit 12 rootRow12) (splice 14 (rowUnit 13 rootRow13) (rowUnit 14 rootRow14)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
