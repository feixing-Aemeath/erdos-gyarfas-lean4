import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def rootSlice24x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice24x0 : Span (RootGoal 24) 0 16 :=
  checked (ok:=rootOK 24) (start:=0) rootSound rootSlice24x0Data (by decide +kernel)

private def rootSlice24x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice24x16 : Span (RootGoal 24) 16 32 :=
  checked (ok:=rootOK 24) (start:=16) rootSound rootSlice24x16Data (by decide +kernel)

private def rootSlice24x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice24x32 : Span (RootGoal 24) 32 48 :=
  checked (ok:=rootOK 24) (start:=32) rootSound rootSlice24x32Data (by decide +kernel)

private def rootSlice24x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice24x48 : Span (RootGoal 24) 48 64 :=
  checked (ok:=rootOK 24) (start:=48) rootSound rootSlice24x48Data (by decide +kernel)

private def rootSlice24x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice24x64 : Span (RootGoal 24) 64 80 :=
  checked (ok:=rootOK 24) (start:=64) rootSound rootSlice24x64Data (by decide +kernel)

private def rootSlice24x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice24x80 : Span (RootGoal 24) 80 96 :=
  checked (ok:=rootOK 24) (start:=80) rootSound rootSlice24x80Data (by decide +kernel)

private def rootSlice24x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice24x96 : Span (RootGoal 24) 96 112 :=
  checked (ok:=rootOK 24) (start:=96) rootSound rootSlice24x96Data (by decide +kernel)

private def rootSlice24x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2]]
private theorem rootSlice24x112 : Span (RootGoal 24) 112 128 :=
  checked (ok:=rootOK 24) (start:=112) rootSound rootSlice24x112Data (by decide +kernel)

private def rootSlice24x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice24x128 : Span (RootGoal 24) 128 144 :=
  checked (ok:=rootOK 24) (start:=128) rootSound rootSlice24x128Data (by decide +kernel)

private def rootSlice24x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice24x144 : Span (RootGoal 24) 144 160 :=
  checked (ok:=rootOK 24) (start:=144) rootSound rootSlice24x144Data (by decide +kernel)

private def rootSlice24x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice24x160 : Span (RootGoal 24) 160 176 :=
  checked (ok:=rootOK 24) (start:=160) rootSound rootSlice24x160Data (by decide +kernel)

private def rootSlice24x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice24x176 : Span (RootGoal 24) 176 192 :=
  checked (ok:=rootOK 24) (start:=176) rootSound rootSlice24x176Data (by decide +kernel)

private def rootSlice24x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice24x192 : Span (RootGoal 24) 192 208 :=
  checked (ok:=rootOK 24) (start:=192) rootSound rootSlice24x192Data (by decide +kernel)

private def rootSlice24x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,9],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x208 : Span (RootGoal 24) 208 224 :=
  checked (ok:=rootOK 24) (start:=208) rootSound rootSlice24x208Data (by decide +kernel)

private def rootSlice24x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice24x224 : Span (RootGoal 24) 224 240 :=
  checked (ok:=rootOK 24) (start:=224) rootSound rootSlice24x224Data (by decide +kernel)

private def rootSlice24x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x240 : Span (RootGoal 24) 240 256 :=
  checked (ok:=rootOK 24) (start:=240) rootSound rootSlice24x240Data (by decide +kernel)

private def rootSlice24x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice24x256 : Span (RootGoal 24) 256 272 :=
  checked (ok:=rootOK 24) (start:=256) rootSound rootSlice24x256Data (by decide +kernel)

private def rootSlice24x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice24x272 : Span (RootGoal 24) 272 288 :=
  checked (ok:=rootOK 24) (start:=272) rootSound rootSlice24x272Data (by decide +kernel)

private def rootSlice24x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice24x288 : Span (RootGoal 24) 288 304 :=
  checked (ok:=rootOK 24) (start:=288) rootSound rootSlice24x288Data (by decide +kernel)

private def rootSlice24x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,8],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice24x304 : Span (RootGoal 24) 304 320 :=
  checked (ok:=rootOK 24) (start:=304) rootSound rootSlice24x304Data (by decide +kernel)

private def rootSlice24x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice24x320 : Span (RootGoal 24) 320 336 :=
  checked (ok:=rootOK 24) (start:=320) rootSound rootSlice24x320Data (by decide +kernel)

private def rootSlice24x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice24x336 : Span (RootGoal 24) 336 352 :=
  checked (ok:=rootOK 24) (start:=336) rootSound rootSlice24x336Data (by decide +kernel)

private def rootSlice24x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice24x352 : Span (RootGoal 24) 352 368 :=
  checked (ok:=rootOK 24) (start:=352) rootSound rootSlice24x352Data (by decide +kernel)

private def rootSlice24x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice24x368 : Span (RootGoal 24) 368 384 :=
  checked (ok:=rootOK 24) (start:=368) rootSound rootSlice24x368Data (by decide +kernel)

private def rootSlice24x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice24x384 : Span (RootGoal 24) 384 400 :=
  checked (ok:=rootOK 24) (start:=384) rootSound rootSlice24x384Data (by decide +kernel)

private def rootSlice24x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x400 : Span (RootGoal 24) 400 416 :=
  checked (ok:=rootOK 24) (start:=400) rootSound rootSlice24x400Data (by decide +kernel)

private def rootSlice24x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,2,9],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [0,3,1,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice24x416 : Span (RootGoal 24) 416 432 :=
  checked (ok:=rootOK 24) (start:=416) rootSound rootSlice24x416Data (by decide +kernel)

private def rootSlice24x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x432 : Span (RootGoal 24) 432 448 :=
  checked (ok:=rootOK 24) (start:=432) rootSound rootSlice24x432Data (by decide +kernel)

private def rootSlice24x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,2,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice24x448 : Span (RootGoal 24) 448 464 :=
  checked (ok:=rootOK 24) (start:=448) rootSound rootSlice24x448Data (by decide +kernel)

private def rootSlice24x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x464 : Span (RootGoal 24) 464 480 :=
  checked (ok:=rootOK 24) (start:=464) rootSound rootSlice24x464Data (by decide +kernel)

private def rootSlice24x480Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,3,1,8],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,8],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice24x480 : Span (RootGoal 24) 480 496 :=
  checked (ok:=rootOK 24) (start:=480) rootSound rootSlice24x480Data (by decide +kernel)

private def rootSlice24x496Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x496 : Span (RootGoal 24) 496 512 :=
  checked (ok:=rootOK 24) (start:=496) rootSound rootSlice24x496Data (by decide +kernel)

private def rootSlice24x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice24x512 : Span (RootGoal 24) 512 528 :=
  checked (ok:=rootOK 24) (start:=512) rootSound rootSlice24x512Data (by decide +kernel)

private def rootSlice24x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2]]
private theorem rootSlice24x528 : Span (RootGoal 24) 528 544 :=
  checked (ok:=rootOK 24) (start:=528) rootSound rootSlice24x528Data (by decide +kernel)

private def rootSlice24x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice24x544 : Span (RootGoal 24) 544 560 :=
  checked (ok:=rootOK 24) (start:=544) rootSound rootSlice24x544Data (by decide +kernel)

private def rootSlice24x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2]]
private theorem rootSlice24x560 : Span (RootGoal 24) 560 576 :=
  checked (ok:=rootOK 24) (start:=560) rootSound rootSlice24x560Data (by decide +kernel)

private def rootSlice24x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice24x576 : Span (RootGoal 24) 576 592 :=
  checked (ok:=rootOK 24) (start:=576) rootSound rootSlice24x576Data (by decide +kernel)

private def rootSlice24x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2]]
private theorem rootSlice24x592 : Span (RootGoal 24) 592 608 :=
  checked (ok:=rootOK 24) (start:=592) rootSound rootSlice24x592Data (by decide +kernel)

private def rootSlice24x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice24x608 : Span (RootGoal 24) 608 624 :=
  checked (ok:=rootOK 24) (start:=608) rootSound rootSlice24x608Data (by decide +kernel)

private def rootSlice24x624Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,9],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,2]]
private theorem rootSlice24x624 : Span (RootGoal 24) 624 640 :=
  checked (ok:=rootOK 24) (start:=624) rootSound rootSlice24x624Data (by decide +kernel)

private def rootSlice24x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,8],.low 1,.low 2,.low 1,.cycle [0,1,8]]
private theorem rootSlice24x640 : Span (RootGoal 24) 640 656 :=
  checked (ok:=rootOK 24) (start:=640) rootSound rootSlice24x640Data (by decide +kernel)

private def rootSlice24x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,3,2,1,7,11,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x656 : Span (RootGoal 24) 656 672 :=
  checked (ok:=rootOK 24) (start:=656) rootSound rootSlice24x656Data (by decide +kernel)

private def rootSlice24x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice24x672 : Span (RootGoal 24) 672 688 :=
  checked (ok:=rootOK 24) (start:=672) rootSound rootSlice24x672Data (by decide +kernel)

private def rootSlice24x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x688 : Span (RootGoal 24) 688 704 :=
  checked (ok:=rootOK 24) (start:=688) rootSound rootSlice24x688Data (by decide +kernel)

private def rootSlice24x704Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,9],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice24x704 : Span (RootGoal 24) 704 720 :=
  checked (ok:=rootOK 24) (start:=704) rootSound rootSlice24x704Data (by decide +kernel)

private def rootSlice24x720Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [0,3,2,9],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,8],.cycle [0,1,4],.cycle [0,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x720 : Span (RootGoal 24) 720 736 :=
  checked (ok:=rootOK 24) (start:=720) rootSound rootSlice24x720Data (by decide +kernel)

private def rootSlice24x736Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,9],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice24x736 : Span (RootGoal 24) 736 752 :=
  checked (ok:=rootOK 24) (start:=736) rootSound rootSlice24x736Data (by decide +kernel)

private def rootSlice24x752Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,9],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x752 : Span (RootGoal 24) 752 768 :=
  checked (ok:=rootOK 24) (start:=752) rootSound rootSlice24x752Data (by decide +kernel)

private def rootSlice24x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,8],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,8]]
private theorem rootSlice24x768 : Span (RootGoal 24) 768 784 :=
  checked (ok:=rootOK 24) (start:=768) rootSound rootSlice24x768Data (by decide +kernel)

private def rootSlice24x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,4,2,1,7,11,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice24x784 : Span (RootGoal 24) 784 800 :=
  checked (ok:=rootOK 24) (start:=784) rootSound rootSlice24x784Data (by decide +kernel)

private def rootSlice24x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,9],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice24x800 : Span (RootGoal 24) 800 816 :=
  checked (ok:=rootOK 24) (start:=800) rootSound rootSlice24x800Data (by decide +kernel)

private def rootSlice24x816Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [0,3,1,8],.cycle [0,1,3],.cycle [0,2,9],.cycle [0,1,2],.cycle [0,4,2,9],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice24x816 : Span (RootGoal 24) 816 832 :=
  checked (ok:=rootOK 24) (start:=816) rootSound rootSlice24x816Data (by decide +kernel)

private def rootSlice24x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,8],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice24x832 : Span (RootGoal 24) 832 848 :=
  checked (ok:=rootOK 24) (start:=832) rootSound rootSlice24x832Data (by decide +kernel)

private def rootSlice24x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice24x848 : Span (RootGoal 24) 848 864 :=
  checked (ok:=rootOK 24) (start:=848) rootSound rootSlice24x848Data (by decide +kernel)

private def rootSlice24x864Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,9],.cycle [0,1,8],.low 2,.low 2,.cycle [0,2,9],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice24x864 : Span (RootGoal 24) 864 880 :=
  checked (ok:=rootOK 24) (start:=864) rootSound rootSlice24x864Data (by decide +kernel)

private def rootSlice24x880Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice24x880 : Span (RootGoal 24) 880 896 :=
  checked (ok:=rootOK 24) (start:=880) rootSound rootSlice24x880Data (by decide +kernel)

private def rootSlice24x896Data : List RootWitness := [.low 0,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8],.low 1,.cycle [0,1,8]]
private theorem rootSlice24x896 : Span (RootGoal 24) 896 912 :=
  checked (ok:=rootOK 24) (start:=896) rootSound rootSlice24x896Data (by decide +kernel)

private def rootSlice24x912Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x912 : Span (RootGoal 24) 912 928 :=
  checked (ok:=rootOK 24) (start:=912) rootSound rootSlice24x912Data (by decide +kernel)

private def rootSlice24x928Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,8],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice24x928 : Span (RootGoal 24) 928 944 :=
  checked (ok:=rootOK 24) (start:=928) rootSound rootSlice24x928Data (by decide +kernel)

private def rootSlice24x944Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,8],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x944 : Span (RootGoal 24) 944 960 :=
  checked (ok:=rootOK 24) (start:=944) rootSound rootSlice24x944Data (by decide +kernel)

private def rootSlice24x960Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,8],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice24x960 : Span (RootGoal 24) 960 976 :=
  checked (ok:=rootOK 24) (start:=960) rootSound rootSlice24x960Data (by decide +kernel)

private def rootSlice24x976Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,8],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x976 : Span (RootGoal 24) 976 992 :=
  checked (ok:=rootOK 24) (start:=976) rootSound rootSlice24x976Data (by decide +kernel)

private def rootSlice24x992Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice24x992 : Span (RootGoal 24) 992 1008 :=
  checked (ok:=rootOK 24) (start:=992) rootSound rootSlice24x992Data (by decide +kernel)

private def rootSlice24x1008Data : List RootWitness := [.low 0,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice24x1008 : Span (RootGoal 24) 1008 1024 :=
  checked (ok:=rootOK 24) (start:=1008) rootSound rootSlice24x1008Data (by decide +kernel)

private theorem rootRow24 : RootRow 24 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice24x0 rootSlice24x16) (splice 48 rootSlice24x32 rootSlice24x48)) (splice 96 (splice 80 rootSlice24x64 rootSlice24x80) (splice 112 rootSlice24x96 rootSlice24x112))) (splice 192 (splice 160 (splice 144 rootSlice24x128 rootSlice24x144) (splice 176 rootSlice24x160 rootSlice24x176)) (splice 224 (splice 208 rootSlice24x192 rootSlice24x208) (splice 240 rootSlice24x224 rootSlice24x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice24x256 rootSlice24x272) (splice 304 rootSlice24x288 rootSlice24x304)) (splice 352 (splice 336 rootSlice24x320 rootSlice24x336) (splice 368 rootSlice24x352 rootSlice24x368))) (splice 448 (splice 416 (splice 400 rootSlice24x384 rootSlice24x400) (splice 432 rootSlice24x416 rootSlice24x432)) (splice 480 (splice 464 rootSlice24x448 rootSlice24x464) (splice 496 rootSlice24x480 rootSlice24x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice24x512 rootSlice24x528) (splice 560 rootSlice24x544 rootSlice24x560)) (splice 608 (splice 592 rootSlice24x576 rootSlice24x592) (splice 624 rootSlice24x608 rootSlice24x624))) (splice 704 (splice 672 (splice 656 rootSlice24x640 rootSlice24x656) (splice 688 rootSlice24x672 rootSlice24x688)) (splice 736 (splice 720 rootSlice24x704 rootSlice24x720) (splice 752 rootSlice24x736 rootSlice24x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice24x768 rootSlice24x784) (splice 816 rootSlice24x800 rootSlice24x816)) (splice 864 (splice 848 rootSlice24x832 rootSlice24x848) (splice 880 rootSlice24x864 rootSlice24x880))) (splice 960 (splice 928 (splice 912 rootSlice24x896 rootSlice24x912) (splice 944 rootSlice24x928 rootSlice24x944)) (splice 992 (splice 976 rootSlice24x960 rootSlice24x976) (splice 1008 rootSlice24x992 rootSlice24x1008))))))

private def rootSlice25x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice25x0 : Span (RootGoal 25) 0 16 :=
  checked (ok:=rootOK 25) (start:=0) rootSound rootSlice25x0Data (by decide +kernel)

private def rootSlice25x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice25x16 : Span (RootGoal 25) 16 32 :=
  checked (ok:=rootOK 25) (start:=16) rootSound rootSlice25x16Data (by decide +kernel)

private def rootSlice25x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice25x32 : Span (RootGoal 25) 32 48 :=
  checked (ok:=rootOK 25) (start:=32) rootSound rootSlice25x32Data (by decide +kernel)

private def rootSlice25x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice25x48 : Span (RootGoal 25) 48 64 :=
  checked (ok:=rootOK 25) (start:=48) rootSound rootSlice25x48Data (by decide +kernel)

private def rootSlice25x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice25x64 : Span (RootGoal 25) 64 80 :=
  checked (ok:=rootOK 25) (start:=64) rootSound rootSlice25x64Data (by decide +kernel)

private def rootSlice25x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice25x80 : Span (RootGoal 25) 80 96 :=
  checked (ok:=rootOK 25) (start:=80) rootSound rootSlice25x80Data (by decide +kernel)

private def rootSlice25x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice25x96 : Span (RootGoal 25) 96 112 :=
  checked (ok:=rootOK 25) (start:=96) rootSound rootSlice25x96Data (by decide +kernel)

private def rootSlice25x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2]]
private theorem rootSlice25x112 : Span (RootGoal 25) 112 128 :=
  checked (ok:=rootOK 25) (start:=112) rootSound rootSlice25x112Data (by decide +kernel)

private def rootSlice25x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice25x128 : Span (RootGoal 25) 128 144 :=
  checked (ok:=rootOK 25) (start:=128) rootSound rootSlice25x128Data (by decide +kernel)

private def rootSlice25x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice25x144 : Span (RootGoal 25) 144 160 :=
  checked (ok:=rootOK 25) (start:=144) rootSound rootSlice25x144Data (by decide +kernel)

private def rootSlice25x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice25x160 : Span (RootGoal 25) 160 176 :=
  checked (ok:=rootOK 25) (start:=160) rootSound rootSlice25x160Data (by decide +kernel)

private def rootSlice25x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice25x176 : Span (RootGoal 25) 176 192 :=
  checked (ok:=rootOK 25) (start:=176) rootSound rootSlice25x176Data (by decide +kernel)

private def rootSlice25x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice25x192 : Span (RootGoal 25) 192 208 :=
  checked (ok:=rootOK 25) (start:=192) rootSound rootSlice25x192Data (by decide +kernel)

private def rootSlice25x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x208 : Span (RootGoal 25) 208 224 :=
  checked (ok:=rootOK 25) (start:=208) rootSound rootSlice25x208Data (by decide +kernel)

private def rootSlice25x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,4,8,9],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice25x224 : Span (RootGoal 25) 224 240 :=
  checked (ok:=rootOK 25) (start:=224) rootSound rootSlice25x224Data (by decide +kernel)

private def rootSlice25x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x240 : Span (RootGoal 25) 240 256 :=
  checked (ok:=rootOK 25) (start:=240) rootSound rootSlice25x240Data (by decide +kernel)

private def rootSlice25x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice25x256 : Span (RootGoal 25) 256 272 :=
  checked (ok:=rootOK 25) (start:=256) rootSound rootSlice25x256Data (by decide +kernel)

private def rootSlice25x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice25x272 : Span (RootGoal 25) 272 288 :=
  checked (ok:=rootOK 25) (start:=272) rootSound rootSlice25x272Data (by decide +kernel)

private def rootSlice25x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice25x288 : Span (RootGoal 25) 288 304 :=
  checked (ok:=rootOK 25) (start:=288) rootSound rootSlice25x288Data (by decide +kernel)

private def rootSlice25x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice25x304 : Span (RootGoal 25) 304 320 :=
  checked (ok:=rootOK 25) (start:=304) rootSound rootSlice25x304Data (by decide +kernel)

private def rootSlice25x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice25x320 : Span (RootGoal 25) 320 336 :=
  checked (ok:=rootOK 25) (start:=320) rootSound rootSlice25x320Data (by decide +kernel)

private def rootSlice25x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice25x336 : Span (RootGoal 25) 336 352 :=
  checked (ok:=rootOK 25) (start:=336) rootSound rootSlice25x336Data (by decide +kernel)

private def rootSlice25x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,7,5],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice25x352 : Span (RootGoal 25) 352 368 :=
  checked (ok:=rootOK 25) (start:=352) rootSound rootSlice25x352Data (by decide +kernel)

private def rootSlice25x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice25x368 : Span (RootGoal 25) 368 384 :=
  checked (ok:=rootOK 25) (start:=368) rootSound rootSlice25x368Data (by decide +kernel)

private def rootSlice25x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,6,5],.low 1,.cycle [0,2,3]]
private theorem rootSlice25x384 : Span (RootGoal 25) 384 400 :=
  checked (ok:=rootOK 25) (start:=384) rootSound rootSlice25x384Data (by decide +kernel)

private def rootSlice25x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x400 : Span (RootGoal 25) 400 416 :=
  checked (ok:=rootOK 25) (start:=400) rootSound rootSlice25x400Data (by decide +kernel)

private def rootSlice25x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,8,9],.cycle [0,1,6,5],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,2,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice25x416 : Span (RootGoal 25) 416 432 :=
  checked (ok:=rootOK 25) (start:=416) rootSound rootSlice25x416Data (by decide +kernel)

private def rootSlice25x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x432 : Span (RootGoal 25) 432 448 :=
  checked (ok:=rootOK 25) (start:=432) rootSound rootSlice25x432Data (by decide +kernel)

private def rootSlice25x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [0,3,7,5],.cycle [0,1,6,5],.cycle [0,2,3],.cycle [0,2,3],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice25x448 : Span (RootGoal 25) 448 464 :=
  checked (ok:=rootOK 25) (start:=448) rootSound rootSlice25x448Data (by decide +kernel)

private def rootSlice25x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x464 : Span (RootGoal 25) 464 480 :=
  checked (ok:=rootOK 25) (start:=464) rootSound rootSlice25x464Data (by decide +kernel)

private def rootSlice25x480Data : List RootWitness := [.low 0,.cycle [0,1,6,5],.cycle [1,3,2,4],.cycle [0,1,3,2],.cycle [0,3,7,5],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,8,9],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice25x480 : Span (RootGoal 25) 480 496 :=
  checked (ok:=rootOK 25) (start:=480) rootSound rootSlice25x480Data (by decide +kernel)

private def rootSlice25x496Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x496 : Span (RootGoal 25) 496 512 :=
  checked (ok:=rootOK 25) (start:=496) rootSound rootSlice25x496Data (by decide +kernel)

private def rootSlice25x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice25x512 : Span (RootGoal 25) 512 528 :=
  checked (ok:=rootOK 25) (start:=512) rootSound rootSlice25x512Data (by decide +kernel)

private def rootSlice25x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice25x528 : Span (RootGoal 25) 528 544 :=
  checked (ok:=rootOK 25) (start:=528) rootSound rootSlice25x528Data (by decide +kernel)

private def rootSlice25x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice25x544 : Span (RootGoal 25) 544 560 :=
  checked (ok:=rootOK 25) (start:=544) rootSound rootSlice25x544Data (by decide +kernel)

private def rootSlice25x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice25x560 : Span (RootGoal 25) 560 576 :=
  checked (ok:=rootOK 25) (start:=560) rootSound rootSlice25x560Data (by decide +kernel)

private def rootSlice25x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice25x576 : Span (RootGoal 25) 576 592 :=
  checked (ok:=rootOK 25) (start:=576) rootSound rootSlice25x576Data (by decide +kernel)

private def rootSlice25x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice25x592 : Span (RootGoal 25) 592 608 :=
  checked (ok:=rootOK 25) (start:=592) rootSound rootSlice25x592Data (by decide +kernel)

private def rootSlice25x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice25x608 : Span (RootGoal 25) 608 624 :=
  checked (ok:=rootOK 25) (start:=608) rootSound rootSlice25x608Data (by decide +kernel)

private def rootSlice25x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [1,2,10],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice25x624 : Span (RootGoal 25) 624 640 :=
  checked (ok:=rootOK 25) (start:=624) rootSound rootSlice25x624Data (by decide +kernel)

private def rootSlice25x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,6,5],.low 1,.low 2,.low 1,.cycle [0,2,3]]
private theorem rootSlice25x640 : Span (RootGoal 25) 640 656 :=
  checked (ok:=rootOK 25) (start:=640) rootSound rootSlice25x640Data (by decide +kernel)

private def rootSlice25x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x656 : Span (RootGoal 25) 656 672 :=
  checked (ok:=rootOK 25) (start:=656) rootSound rootSlice25x656Data (by decide +kernel)

private def rootSlice25x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,3,2],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice25x672 : Span (RootGoal 25) 672 688 :=
  checked (ok:=rootOK 25) (start:=672) rootSound rootSlice25x672Data (by decide +kernel)

private def rootSlice25x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x688 : Span (RootGoal 25) 688 704 :=
  checked (ok:=rootOK 25) (start:=688) rootSound rootSlice25x688Data (by decide +kernel)

private def rootSlice25x704Data : List RootWitness := [.low 0,.low 2,.cycle [1,4,8,6],.cycle [0,1,6,5],.low 2,.low 2,.cycle [0,2,3],.cycle [0,2,3],.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice25x704 : Span (RootGoal 25) 704 720 :=
  checked (ok:=rootOK 25) (start:=704) rootSound rootSlice25x704Data (by decide +kernel)

private def rootSlice25x720Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,4],.cycle [1,2,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x720 : Span (RootGoal 25) 720 736 :=
  checked (ok:=rootOK 25) (start:=720) rootSound rootSlice25x720Data (by decide +kernel)

private def rootSlice25x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice25x736 : Span (RootGoal 25) 736 752 :=
  checked (ok:=rootOK 25) (start:=736) rootSound rootSlice25x736Data (by decide +kernel)

private def rootSlice25x752Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x752 : Span (RootGoal 25) 752 768 :=
  checked (ok:=rootOK 25) (start:=752) rootSound rootSlice25x752Data (by decide +kernel)

private def rootSlice25x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,6,5],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,2,4]]
private theorem rootSlice25x768 : Span (RootGoal 25) 768 784 :=
  checked (ok:=rootOK 25) (start:=768) rootSound rootSlice25x768Data (by decide +kernel)

private def rootSlice25x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,10],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice25x784 : Span (RootGoal 25) 784 800 :=
  checked (ok:=rootOK 25) (start:=784) rootSound rootSlice25x784Data (by decide +kernel)

private def rootSlice25x800Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,4,3,1,6,8,9],.cycle [0,1,6,5],.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,2,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice25x800 : Span (RootGoal 25) 800 816 :=
  checked (ok:=rootOK 25) (start:=800) rootSound rootSlice25x800Data (by decide +kernel)

private def rootSlice25x816Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [0,1,3],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice25x816 : Span (RootGoal 25) 816 832 :=
  checked (ok:=rootOK 25) (start:=816) rootSound rootSlice25x816Data (by decide +kernel)

private def rootSlice25x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,4,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice25x832 : Span (RootGoal 25) 832 848 :=
  checked (ok:=rootOK 25) (start:=832) rootSound rootSlice25x832Data (by decide +kernel)

private def rootSlice25x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice25x848 : Span (RootGoal 25) 848 864 :=
  checked (ok:=rootOK 25) (start:=848) rootSound rootSlice25x848Data (by decide +kernel)

private def rootSlice25x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [1,3,4],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice25x864 : Span (RootGoal 25) 864 880 :=
  checked (ok:=rootOK 25) (start:=864) rootSound rootSlice25x864Data (by decide +kernel)

private def rootSlice25x880Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice25x880 : Span (RootGoal 25) 880 896 :=
  checked (ok:=rootOK 25) (start:=880) rootSound rootSlice25x880Data (by decide +kernel)

private def rootSlice25x896Data : List RootWitness := [.low 0,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,3],.low 1,.cycle [2,3,4],.low 1,.cycle [0,2,4],.low 1,.cycle [0,3,4],.low 1,.cycle [0,2,3]]
private theorem rootSlice25x896 : Span (RootGoal 25) 896 912 :=
  checked (ok:=rootOK 25) (start:=896) rootSound rootSlice25x896Data (by decide +kernel)

private def rootSlice25x912Data : List RootWitness := [.low 0,.cycle [1,2,10],.cycle [1,2,10],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,3,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x912 : Span (RootGoal 25) 912 928 :=
  checked (ok:=rootOK 25) (start:=912) rootSound rootSlice25x912Data (by decide +kernel)

private def rootSlice25x928Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,4],.cycle [0,2,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice25x928 : Span (RootGoal 25) 928 944 :=
  checked (ok:=rootOK 25) (start:=928) rootSound rootSlice25x928Data (by decide +kernel)

private def rootSlice25x944Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [1,2,3],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x944 : Span (RootGoal 25) 944 960 :=
  checked (ok:=rootOK 25) (start:=944) rootSound rootSlice25x944Data (by decide +kernel)

private def rootSlice25x960Data : List RootWitness := [.low 0,.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [2,3,4],.cycle [0,2,3],.cycle [0,2,3],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice25x960 : Span (RootGoal 25) 960 976 :=
  checked (ok:=rootOK 25) (start:=960) rootSound rootSlice25x960Data (by decide +kernel)

private def rootSlice25x976Data : List RootWitness := [.low 0,.cycle [1,2,4],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [1,2,4],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x976 : Span (RootGoal 25) 976 992 :=
  checked (ok:=rootOK 25) (start:=976) rootSound rootSlice25x976Data (by decide +kernel)

private def rootSlice25x992Data : List RootWitness := [.low 0,.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice25x992 : Span (RootGoal 25) 992 1008 :=
  checked (ok:=rootOK 25) (start:=992) rootSound rootSlice25x992Data (by decide +kernel)

private def rootSlice25x1008Data : List RootWitness := [.low 0,.cycle [1,2,3],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice25x1008 : Span (RootGoal 25) 1008 1024 :=
  checked (ok:=rootOK 25) (start:=1008) rootSound rootSlice25x1008Data (by decide +kernel)

private theorem rootRow25 : RootRow 25 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice25x0 rootSlice25x16) (splice 48 rootSlice25x32 rootSlice25x48)) (splice 96 (splice 80 rootSlice25x64 rootSlice25x80) (splice 112 rootSlice25x96 rootSlice25x112))) (splice 192 (splice 160 (splice 144 rootSlice25x128 rootSlice25x144) (splice 176 rootSlice25x160 rootSlice25x176)) (splice 224 (splice 208 rootSlice25x192 rootSlice25x208) (splice 240 rootSlice25x224 rootSlice25x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice25x256 rootSlice25x272) (splice 304 rootSlice25x288 rootSlice25x304)) (splice 352 (splice 336 rootSlice25x320 rootSlice25x336) (splice 368 rootSlice25x352 rootSlice25x368))) (splice 448 (splice 416 (splice 400 rootSlice25x384 rootSlice25x400) (splice 432 rootSlice25x416 rootSlice25x432)) (splice 480 (splice 464 rootSlice25x448 rootSlice25x464) (splice 496 rootSlice25x480 rootSlice25x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice25x512 rootSlice25x528) (splice 560 rootSlice25x544 rootSlice25x560)) (splice 608 (splice 592 rootSlice25x576 rootSlice25x592) (splice 624 rootSlice25x608 rootSlice25x624))) (splice 704 (splice 672 (splice 656 rootSlice25x640 rootSlice25x656) (splice 688 rootSlice25x672 rootSlice25x688)) (splice 736 (splice 720 rootSlice25x704 rootSlice25x720) (splice 752 rootSlice25x736 rootSlice25x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice25x768 rootSlice25x784) (splice 816 rootSlice25x800 rootSlice25x816)) (splice 864 (splice 848 rootSlice25x832 rootSlice25x848) (splice 880 rootSlice25x864 rootSlice25x880))) (splice 960 (splice 928 (splice 912 rootSlice25x896 rootSlice25x912) (splice 944 rootSlice25x928 rootSlice25x944)) (splice 992 (splice 976 rootSlice25x960 rootSlice25x976) (splice 1008 rootSlice25x992 rootSlice25x1008))))))

private def rootSlice26x0Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice26x0 : Span (RootGoal 26) 0 16 :=
  checked (ok:=rootOK 26) (start:=0) rootSound rootSlice26x0Data (by decide +kernel)

private def rootSlice26x16Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice26x16 : Span (RootGoal 26) 16 32 :=
  checked (ok:=rootOK 26) (start:=16) rootSound rootSlice26x16Data (by decide +kernel)

private def rootSlice26x32Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice26x32 : Span (RootGoal 26) 32 48 :=
  checked (ok:=rootOK 26) (start:=32) rootSound rootSlice26x32Data (by decide +kernel)

private def rootSlice26x48Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice26x48 : Span (RootGoal 26) 48 64 :=
  checked (ok:=rootOK 26) (start:=48) rootSound rootSlice26x48Data (by decide +kernel)

private def rootSlice26x64Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice26x64 : Span (RootGoal 26) 64 80 :=
  checked (ok:=rootOK 26) (start:=64) rootSound rootSlice26x64Data (by decide +kernel)

private def rootSlice26x80Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice26x80 : Span (RootGoal 26) 80 96 :=
  checked (ok:=rootOK 26) (start:=80) rootSound rootSlice26x80Data (by decide +kernel)

private def rootSlice26x96Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice26x96 : Span (RootGoal 26) 96 112 :=
  checked (ok:=rootOK 26) (start:=96) rootSound rootSlice26x96Data (by decide +kernel)

private def rootSlice26x112Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,3],.cycle [0,1,2]]
private theorem rootSlice26x112 : Span (RootGoal 26) 112 128 :=
  checked (ok:=rootOK 26) (start:=112) rootSound rootSlice26x112Data (by decide +kernel)

private def rootSlice26x128Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 4]
private theorem rootSlice26x128 : Span (RootGoal 26) 128 144 :=
  checked (ok:=rootOK 26) (start:=128) rootSound rootSlice26x128Data (by decide +kernel)

private def rootSlice26x144Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice26x144 : Span (RootGoal 26) 144 160 :=
  checked (ok:=rootOK 26) (start:=144) rootSound rootSlice26x144Data (by decide +kernel)

private def rootSlice26x160Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4]
private theorem rootSlice26x160 : Span (RootGoal 26) 160 176 :=
  checked (ok:=rootOK 26) (start:=160) rootSound rootSlice26x160Data (by decide +kernel)

private def rootSlice26x176Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4]
private theorem rootSlice26x176 : Span (RootGoal 26) 176 192 :=
  checked (ok:=rootOK 26) (start:=176) rootSound rootSlice26x176Data (by decide +kernel)

private def rootSlice26x192Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice26x192 : Span (RootGoal 26) 192 208 :=
  checked (ok:=rootOK 26) (start:=192) rootSound rootSlice26x192Data (by decide +kernel)

private def rootSlice26x208Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,4,1,10],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x208 : Span (RootGoal 26) 208 224 :=
  checked (ok:=rootOK 26) (start:=208) rootSound rootSlice26x208Data (by decide +kernel)

private def rootSlice26x224Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,4,1,10],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice26x224 : Span (RootGoal 26) 224 240 :=
  checked (ok:=rootOK 26) (start:=224) rootSound rootSlice26x224Data (by decide +kernel)

private def rootSlice26x240Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x240 : Span (RootGoal 26) 240 256 :=
  checked (ok:=rootOK 26) (start:=240) rootSound rootSlice26x240Data (by decide +kernel)

private def rootSlice26x256Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.low 3]
private theorem rootSlice26x256 : Span (RootGoal 26) 256 272 :=
  checked (ok:=rootOK 26) (start:=256) rootSound rootSlice26x256Data (by decide +kernel)

private def rootSlice26x272Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice26x272 : Span (RootGoal 26) 272 288 :=
  checked (ok:=rootOK 26) (start:=272) rootSound rootSlice26x272Data (by decide +kernel)

private def rootSlice26x288Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice26x288 : Span (RootGoal 26) 288 304 :=
  checked (ok:=rootOK 26) (start:=288) rootSound rootSlice26x288Data (by decide +kernel)

private def rootSlice26x304Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,1,10],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice26x304 : Span (RootGoal 26) 304 320 :=
  checked (ok:=rootOK 26) (start:=304) rootSound rootSlice26x304Data (by decide +kernel)

private def rootSlice26x320Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.low 3,.low 3]
private theorem rootSlice26x320 : Span (RootGoal 26) 320 336 :=
  checked (ok:=rootOK 26) (start:=320) rootSound rootSlice26x320Data (by decide +kernel)

private def rootSlice26x336Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3,.low 3]
private theorem rootSlice26x336 : Span (RootGoal 26) 336 352 :=
  checked (ok:=rootOK 26) (start:=336) rootSound rootSlice26x336Data (by decide +kernel)

private def rootSlice26x352Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,1,10],.cycle [0,1,3],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice26x352 : Span (RootGoal 26) 352 368 :=
  checked (ok:=rootOK 26) (start:=352) rootSound rootSlice26x352Data (by decide +kernel)

private def rootSlice26x368Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice26x368 : Span (RootGoal 26) 368 384 :=
  checked (ok:=rootOK 26) (start:=368) rootSound rootSlice26x368Data (by decide +kernel)

private def rootSlice26x384Data : List RootWitness := [.low 0,.low 3,.low 1,.low 3,.low 1,.low 4,.low 1,.low 4,.low 1,.low 3,.low 1,.low 3,.low 1,.cycle [0,1,10],.low 1,.cycle [0,1,10]]
private theorem rootSlice26x384 : Span (RootGoal 26) 384 400 :=
  checked (ok:=rootOK 26) (start:=384) rootSound rootSlice26x384Data (by decide +kernel)

private def rootSlice26x400Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.low 4,.low 4,.low 4,.low 4,.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x400 : Span (RootGoal 26) 400 416 :=
  checked (ok:=rootOK 26) (start:=400) rootSound rootSlice26x400Data (by decide +kernel)

private def rootSlice26x416Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,9,6],.cycle [0,1,10],.cycle [0,2,4],.cycle [0,1,10],.cycle [0,3,1,10],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice26x416 : Span (RootGoal 26) 416 432 :=
  checked (ok:=rootOK 26) (start:=416) rootSound rootSlice26x416Data (by decide +kernel)

private def rootSlice26x432Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x432 : Span (RootGoal 26) 432 448 :=
  checked (ok:=rootOK 26) (start:=432) rootSound rootSlice26x432Data (by decide +kernel)

private def rootSlice26x448Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [2,4,9,7],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,10],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice26x448 : Span (RootGoal 26) 448 464 :=
  checked (ok:=rootOK 26) (start:=448) rootSound rootSlice26x448Data (by decide +kernel)

private def rootSlice26x464Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x464 : Span (RootGoal 26) 464 480 :=
  checked (ok:=rootOK 26) (start:=464) rootSound rootSlice26x464Data (by decide +kernel)

private def rootSlice26x480Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,3,2,4],.cycle [0,1,10],.cycle [0,3,1,10],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [0,4,1,10],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,1,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice26x480 : Span (RootGoal 26) 480 496 :=
  checked (ok:=rootOK 26) (start:=480) rootSound rootSlice26x480Data (by decide +kernel)

private def rootSlice26x496Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x496 : Span (RootGoal 26) 496 512 :=
  checked (ok:=rootOK 26) (start:=496) rootSound rootSlice26x496Data (by decide +kernel)

private def rootSlice26x512Data : List RootWitness := [.low 0,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2,.low 1,.low 2]
private theorem rootSlice26x512 : Span (RootGoal 26) 512 528 :=
  checked (ok:=rootOK 26) (start:=512) rootSound rootSlice26x512Data (by decide +kernel)

private def rootSlice26x528Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice26x528 : Span (RootGoal 26) 528 544 :=
  checked (ok:=rootOK 26) (start:=528) rootSound rootSlice26x528Data (by decide +kernel)

private def rootSlice26x544Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice26x544 : Span (RootGoal 26) 544 560 :=
  checked (ok:=rootOK 26) (start:=544) rootSound rootSlice26x544Data (by decide +kernel)

private def rootSlice26x560Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,1,10],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice26x560 : Span (RootGoal 26) 560 576 :=
  checked (ok:=rootOK 26) (start:=560) rootSound rootSlice26x560Data (by decide +kernel)

private def rootSlice26x576Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice26x576 : Span (RootGoal 26) 576 592 :=
  checked (ok:=rootOK 26) (start:=576) rootSound rootSlice26x576Data (by decide +kernel)

private def rootSlice26x592Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,1,10],.cycle [0,1,2],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice26x592 : Span (RootGoal 26) 592 608 :=
  checked (ok:=rootOK 26) (start:=592) rootSound rootSlice26x592Data (by decide +kernel)

private def rootSlice26x608Data : List RootWitness := [.low 0,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2,.low 2]
private theorem rootSlice26x608 : Span (RootGoal 26) 608 624 :=
  checked (ok:=rootOK 26) (start:=608) rootSound rootSlice26x608Data (by decide +kernel)

private def rootSlice26x624Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,2],.low 2,.low 2,.cycle [0,3,4],.cycle [0,1,2]]
private theorem rootSlice26x624 : Span (RootGoal 26) 624 640 :=
  checked (ok:=rootOK 26) (start:=624) rootSound rootSlice26x624Data (by decide +kernel)

private def rootSlice26x640Data : List RootWitness := [.low 0,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.low 4,.low 1,.low 2,.low 1,.cycle [0,1,10],.low 1,.low 2,.low 1,.cycle [0,1,10]]
private theorem rootSlice26x640 : Span (RootGoal 26) 640 656 :=
  checked (ok:=rootOK 26) (start:=640) rootSound rootSlice26x640Data (by decide +kernel)

private def rootSlice26x656Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [0,4,9,6],.cycle [0,1,10],.cycle [0,2,1,10],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x656 : Span (RootGoal 26) 656 672 :=
  checked (ok:=rootOK 26) (start:=656) rootSound rootSlice26x656Data (by decide +kernel)

private def rootSlice26x672Data : List RootWitness := [.low 0,.low 2,.low 4,.low 4,.low 2,.low 2,.low 4,.low 4,.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,10],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice26x672 : Span (RootGoal 26) 672 688 :=
  checked (ok:=rootOK 26) (start:=672) rootSound rootSlice26x672Data (by decide +kernel)

private def rootSlice26x688Data : List RootWitness := [.low 0,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.low 4,.cycle [1,2,3],.cycle [0,1,10],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x688 : Span (RootGoal 26) 688 704 :=
  checked (ok:=rootOK 26) (start:=688) rootSound rootSlice26x688Data (by decide +kernel)

private def rootSlice26x704Data : List RootWitness := [.low 0,.low 2,.cycle [0,2,3,4,9,7,11,10],.cycle [0,1,10],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,10],.low 2,.low 2,.cycle [0,2,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice26x704 : Span (RootGoal 26) 704 720 :=
  checked (ok:=rootOK 26) (start:=704) rootSound rootSlice26x704Data (by decide +kernel)

private def rootSlice26x720Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [0,2,1,10],.cycle [0,1,2],.cycle [1,2,3,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [0,4,1,10],.cycle [0,1,4],.cycle [0,2,1,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x720 : Span (RootGoal 26) 720 736 :=
  checked (ok:=rootOK 26) (start:=720) rootSound rootSlice26x720Data (by decide +kernel)

private def rootSlice26x736Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,10],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice26x736 : Span (RootGoal 26) 736 752 :=
  checked (ok:=rootOK 26) (start:=736) rootSound rootSlice26x736Data (by decide +kernel)

private def rootSlice26x752Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [1,2,3],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x752 : Span (RootGoal 26) 752 768 :=
  checked (ok:=rootOK 26) (start:=752) rootSound rootSlice26x752Data (by decide +kernel)

private def rootSlice26x768Data : List RootWitness := [.low 0,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,10],.low 1,.low 2,.low 1,.low 3,.low 1,.low 2,.low 1,.cycle [0,1,10]]
private theorem rootSlice26x768 : Span (RootGoal 26) 768 784 :=
  checked (ok:=rootOK 26) (start:=768) rootSound rootSlice26x768Data (by decide +kernel)

private def rootSlice26x784Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [2,4,9,7],.cycle [0,1,10],.cycle [0,2,1,10],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,10],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice26x784 : Span (RootGoal 26) 784 800 :=
  checked (ok:=rootOK 26) (start:=784) rootSound rootSlice26x784Data (by decide +kernel)

private def rootSlice26x800Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,8,5],.cycle [0,1,10],.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,10],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice26x800 : Span (RootGoal 26) 800 816 :=
  checked (ok:=rootOK 26) (start:=800) rootSound rootSlice26x800Data (by decide +kernel)

private def rootSlice26x816Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [0,2,1,10],.cycle [0,1,2],.cycle [0,3,1,10],.cycle [0,1,3],.cycle [0,2,1,3],.cycle [0,1,2],.cycle [0,4,9,6],.cycle [0,1,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice26x816 : Span (RootGoal 26) 816 832 :=
  checked (ok:=rootOK 26) (start:=816) rootSound rootSlice26x816Data (by decide +kernel)

private def rootSlice26x832Data : List RootWitness := [.low 0,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4,3],.cycle [0,1,10],.low 2,.low 2,.low 3,.low 3,.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4]]
private theorem rootSlice26x832 : Span (RootGoal 26) 832 848 :=
  checked (ok:=rootOK 26) (start:=832) rootSound rootSlice26x832Data (by decide +kernel)

private def rootSlice26x848Data : List RootWitness := [.low 0,.low 3,.low 3,.low 3,.cycle [1,2,4],.cycle [0,1,10],.cycle [1,2,4],.cycle [0,1,2],.low 3,.low 3,.low 3,.low 3,.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice26x848 : Span (RootGoal 26) 848 864 :=
  checked (ok:=rootOK 26) (start:=848) rootSound rootSlice26x848Data (by decide +kernel)

private def rootSlice26x864Data : List RootWitness := [.low 0,.low 2,.cycle [1,3,4],.cycle [0,1,10],.low 2,.low 2,.cycle [1,3,4],.cycle [0,1,3],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,4],.low 2,.low 2,.cycle [0,2,4],.cycle [0,1,3]]
private theorem rootSlice26x864 : Span (RootGoal 26) 864 880 :=
  checked (ok:=rootOK 26) (start:=864) rootSound rootSlice26x864Data (by decide +kernel)

private def rootSlice26x880Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,3],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,4],.cycle [0,1,2]]
private theorem rootSlice26x880 : Span (RootGoal 26) 880 896 :=
  checked (ok:=rootOK 26) (start:=880) rootSound rootSlice26x880Data (by decide +kernel)

private def rootSlice26x896Data : List RootWitness := [.low 0,.cycle [0,1,10],.low 1,.cycle [0,1,10],.low 1,.cycle [0,1,10],.low 1,.cycle [0,1,10],.low 1,.cycle [0,1,10],.low 1,.cycle [0,1,10],.low 1,.cycle [0,1,10],.low 1,.cycle [0,1,10]]
private theorem rootSlice26x896 : Span (RootGoal 26) 896 912 :=
  checked (ok:=rootOK 26) (start:=896) rootSound rootSlice26x896Data (by decide +kernel)

private def rootSlice26x912Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [2,3,4],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [2,3,4],.cycle [0,1,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x912 : Span (RootGoal 26) 912 928 :=
  checked (ok:=rootOK 26) (start:=912) rootSound rootSlice26x912Data (by decide +kernel)

private def rootSlice26x928Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [2,3,4],.cycle [0,1,10],.cycle [2,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [2,3,4],.cycle [0,1,10],.cycle [0,2,4],.cycle [0,1,10],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice26x928 : Span (RootGoal 26) 928 944 :=
  checked (ok:=rootOK 26) (start:=928) rootSound rootSlice26x928Data (by decide +kernel)

private def rootSlice26x944Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,10],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x944 : Span (RootGoal 26) 944 960 :=
  checked (ok:=rootOK 26) (start:=944) rootSound rootSlice26x944Data (by decide +kernel)

private def rootSlice26x960Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [2,3,4],.cycle [0,1,10],.cycle [2,3,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,10],.cycle [2,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,4]]
private theorem rootSlice26x960 : Span (RootGoal 26) 960 976 :=
  checked (ok:=rootOK 26) (start:=960) rootSound rootSlice26x960Data (by decide +kernel)

private def rootSlice26x976Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,2,4],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,10],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,4],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x976 : Span (RootGoal 26) 976 992 :=
  checked (ok:=rootOK 26) (start:=976) rootSound rootSlice26x976Data (by decide +kernel)

private def rootSlice26x992Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,3,4],.cycle [0,1,10],.cycle [1,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3],.cycle [1,3,4],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,4],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,3]]
private theorem rootSlice26x992 : Span (RootGoal 26) 992 1008 :=
  checked (ok:=rootOK 26) (start:=992) rootSound rootSlice26x992Data (by decide +kernel)

private def rootSlice26x1008Data : List RootWitness := [.low 0,.cycle [0,1,10],.cycle [1,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2],.cycle [1,2,3],.cycle [0,1,4],.cycle [0,2,4],.cycle [0,1,2],.cycle [0,3,4],.cycle [0,1,3],.cycle [0,2,3],.cycle [0,1,2]]
private theorem rootSlice26x1008 : Span (RootGoal 26) 1008 1024 :=
  checked (ok:=rootOK 26) (start:=1008) rootSound rootSlice26x1008Data (by decide +kernel)

private theorem rootRow26 : RootRow 26 :=
  (splice 512 (splice 256 (splice 128 (splice 64 (splice 32 (splice 16 rootSlice26x0 rootSlice26x16) (splice 48 rootSlice26x32 rootSlice26x48)) (splice 96 (splice 80 rootSlice26x64 rootSlice26x80) (splice 112 rootSlice26x96 rootSlice26x112))) (splice 192 (splice 160 (splice 144 rootSlice26x128 rootSlice26x144) (splice 176 rootSlice26x160 rootSlice26x176)) (splice 224 (splice 208 rootSlice26x192 rootSlice26x208) (splice 240 rootSlice26x224 rootSlice26x240)))) (splice 384 (splice 320 (splice 288 (splice 272 rootSlice26x256 rootSlice26x272) (splice 304 rootSlice26x288 rootSlice26x304)) (splice 352 (splice 336 rootSlice26x320 rootSlice26x336) (splice 368 rootSlice26x352 rootSlice26x368))) (splice 448 (splice 416 (splice 400 rootSlice26x384 rootSlice26x400) (splice 432 rootSlice26x416 rootSlice26x432)) (splice 480 (splice 464 rootSlice26x448 rootSlice26x464) (splice 496 rootSlice26x480 rootSlice26x496))))) (splice 768 (splice 640 (splice 576 (splice 544 (splice 528 rootSlice26x512 rootSlice26x528) (splice 560 rootSlice26x544 rootSlice26x560)) (splice 608 (splice 592 rootSlice26x576 rootSlice26x592) (splice 624 rootSlice26x608 rootSlice26x624))) (splice 704 (splice 672 (splice 656 rootSlice26x640 rootSlice26x656) (splice 688 rootSlice26x672 rootSlice26x688)) (splice 736 (splice 720 rootSlice26x704 rootSlice26x720) (splice 752 rootSlice26x736 rootSlice26x752)))) (splice 896 (splice 832 (splice 800 (splice 784 rootSlice26x768 rootSlice26x784) (splice 816 rootSlice26x800 rootSlice26x816)) (splice 864 (splice 848 rootSlice26x832 rootSlice26x848) (splice 880 rootSlice26x864 rootSlice26x880))) (splice 960 (splice 928 (splice 912 rootSlice26x896 rootSlice26x912) (splice 944 rootSlice26x928 rootSlice26x944)) (splice 992 (splice 976 rootSlice26x960 rootSlice26x976) (splice 1008 rootSlice26x992 rootSlice26x1008))))))

theorem rootGroup24 : Span RootRow 24 27 :=
  (splice 25 (rowUnit 24 rootRow24) (splice 26 (rowUnit 25 rootRow25) (rowUnit 26 rootRow26)))

end ErdosGyarfas.Round7Search.Transfer.EndRules
