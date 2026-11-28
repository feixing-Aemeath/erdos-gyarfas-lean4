import ErdosGyarfas.Round7TW4PartProfileColumns0
import ErdosGyarfas.Round7TW4PartProfileColumns37
import ErdosGyarfas.Round7TW4PartProfileColumns74

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
open FullCatalogue

def column (h : Fin 111) : Nat :=
  if h.val<37 then column0 h else if h.val<74 then column37 h else column74 h
theorem covers (h : Fin 111) (a : Fin 8) : wordCovers (column h) h a=true := by
  match h with
  | 0 => exact covers0 a
  | 1 => exact covers1 a
  | 2 => exact covers2 a
  | 3 => exact covers3 a
  | 4 => exact covers4 a
  | 5 => exact covers5 a
  | 6 => exact covers6 a
  | 7 => exact covers7 a
  | 8 => exact covers8 a
  | 9 => exact covers9 a
  | 10 => exact covers10 a
  | 11 => exact covers11 a
  | 12 => exact covers12 a
  | 13 => exact covers13 a
  | 14 => exact covers14 a
  | 15 => exact covers15 a
  | 16 => exact covers16 a
  | 17 => exact covers17 a
  | 18 => exact covers18 a
  | 19 => exact covers19 a
  | 20 => exact covers20 a
  | 21 => exact covers21 a
  | 22 => exact covers22 a
  | 23 => exact covers23 a
  | 24 => exact covers24 a
  | 25 => exact covers25 a
  | 26 => exact covers26 a
  | 27 => exact covers27 a
  | 28 => exact covers28 a
  | 29 => exact covers29 a
  | 30 => exact covers30 a
  | 31 => exact covers31 a
  | 32 => exact covers32 a
  | 33 => exact covers33 a
  | 34 => exact covers34 a
  | 35 => exact covers35 a
  | 36 => exact covers36 a
  | 37 => exact covers37 a
  | 38 => exact covers38 a
  | 39 => exact covers39 a
  | 40 => exact covers40 a
  | 41 => exact covers41 a
  | 42 => exact covers42 a
  | 43 => exact covers43 a
  | 44 => exact covers44 a
  | 45 => exact covers45 a
  | 46 => exact covers46 a
  | 47 => exact covers47 a
  | 48 => exact covers48 a
  | 49 => exact covers49 a
  | 50 => exact covers50 a
  | 51 => exact covers51 a
  | 52 => exact covers52 a
  | 53 => exact covers53 a
  | 54 => exact covers54 a
  | 55 => exact covers55 a
  | 56 => exact covers56 a
  | 57 => exact covers57 a
  | 58 => exact covers58 a
  | 59 => exact covers59 a
  | 60 => exact covers60 a
  | 61 => exact covers61 a
  | 62 => exact covers62 a
  | 63 => exact covers63 a
  | 64 => exact covers64 a
  | 65 => exact covers65 a
  | 66 => exact covers66 a
  | 67 => exact covers67 a
  | 68 => exact covers68 a
  | 69 => exact covers69 a
  | 70 => exact covers70 a
  | 71 => exact covers71 a
  | 72 => exact covers72 a
  | 73 => exact covers73 a
  | 74 => exact covers74 a
  | 75 => exact covers75 a
  | 76 => exact covers76 a
  | 77 => exact covers77 a
  | 78 => exact covers78 a
  | 79 => exact covers79 a
  | 80 => exact covers80 a
  | 81 => exact covers81 a
  | 82 => exact covers82 a
  | 83 => exact covers83 a
  | 84 => exact covers84 a
  | 85 => exact covers85 a
  | 86 => exact covers86 a
  | 87 => exact covers87 a
  | 88 => exact covers88 a
  | 89 => exact covers89 a
  | 90 => exact covers90 a
  | 91 => exact covers91 a
  | 92 => exact covers92 a
  | 93 => exact covers93 a
  | 94 => exact covers94 a
  | 95 => exact covers95 a
  | 96 => exact covers96 a
  | 97 => exact covers97 a
  | 98 => exact covers98 a
  | 99 => exact covers99 a
  | 100 => exact covers100 a
  | 101 => exact covers101 a
  | 102 => exact covers102 a
  | 103 => exact covers103 a
  | 104 => exact covers104 a
  | 105 => exact covers105 a
  | 106 => exact covers106 a
  | 107 => exact covers107 a
  | 108 => exact covers108 a
  | 109 => exact covers109 a
  | 110 => exact covers110 a
  | ⟨i+111,e⟩ => omega
end ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
