import ErdosGyarfas.Round7TW4ClashMapPart1
import ErdosGyarfas.Round7TW4ClashMapPart2
import ErdosGyarfas.Round7TW4ClashMapPart3
import ErdosGyarfas.Round7TW4ClashMapPart4
set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash

private theorem frameAll (i : Nat) (bound : i<40128) : traceFrameOK i=true := by
  by_cases hi0 : i<10032
  · have yes := frameBlock0 (i-0) (Nat.zero_le _) (by omega)
    change traceFrameOK (0+(i-0))=true at yes
    have e : 0+(i-0)=i := by omega
    exact e ▸ yes
  by_cases hi1 : i<20064
  · have yes := frameBlock1 (i-10032) (Nat.zero_le _) (by omega)
    change traceFrameOK (10032+(i-10032))=true at yes
    have e : 10032+(i-10032)=i := by omega
    exact e ▸ yes
  by_cases hi2 : i<30096
  · have yes := frameBlock2 (i-20064) (Nat.zero_le _) (by omega)
    change traceFrameOK (20064+(i-20064))=true at yes
    have e : 20064+(i-20064)=i := by omega
    exact e ▸ yes
  have yes := frameBlock3 (i-30096) (Nat.zero_le _) (by omega)
  change traceFrameOK (30096+(i-30096))=true at yes
  have e : 30096+(i-30096)=i := by omega
  exact e ▸ yes

/-- An overlap feature gives one of its two actual four-terminal path shapes. -/
theorem semanticTrace_eq (o : Fin 30638) (s : Fin 4) (h : Fin 6) :
    traceMask (semanticTrace o s) h=
      ((FullCatalogue.oriented o).mask (traceShape (localFrame s) h false) |||
       (FullCatalogue.oriented o).mask (traceShape (localFrame s) h true)) := by
  let b:=FullCatalogue.baseOf o
  let f:=traceFrame (FullCatalogue.orientation o) s
  have ok := frameAll (b.val*24+f.val) (by omega)
  have x : ((b.val*24+f.val)/24)%1672=b.val := by omega
  have y : (b.val*24+f.val)%24=f.val := by omega
  simp only [traceFrameOK,x,y,Fin.eta] at ok
  have e := eq_of_beq (List.all_eq_true.mp ok h (List.mem_finRange _))
  simpa only [semanticTrace,FullCatalogue.oriented,shape_frame,b,f] using e

end ErdosGyarfas.Round7Proof.WidthFour.Clash
