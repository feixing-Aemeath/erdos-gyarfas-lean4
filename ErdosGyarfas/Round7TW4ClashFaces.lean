import ErdosGyarfas.Round7TW4ClashTraceProjection
import ErdosGyarfas.Round7TW4ClashTracePairs
import ErdosGyarfas.Round7TW4Geometry

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash.Trace

open FullCatalogue Renaming Operations
private def globalDataPage0 : Array Nat := #[0x13a23adbaf4e7cb8f0dfbb6ecd7ab4e8cd97263c382fdeb9,0xb9012d9af467c98f05fb96ec576ed18ab529919d3660a8f,0xb4f84d5a7467a94e7cd95262c36cd17ab509909d1a28381,0xb0883c58705fa5467cd80fddb966c57ab346098f1828281,0x78802b566c57911e2c37cf5db94a8d09d2e5498f121c281]
private def globalDataPages : Array (Array Nat) := #[globalDataPage0]
private def globalDataGet (i : Nat) : Nat := ((globalDataPages[i/32]?.getD #[])[i%32]?).getD 0

/-- The slot on face f occupied by the vertex omitted by the other face. -/
def privateSlot (f g : Fin 5) : Fin 4 :=
  ⟨(if g.val < f.val then g.val else g.val-1)%4,Nat.mod_lt _ (by decide)⟩

def onFace (f : Fin 5) (h : Fin 27) : Fin 111 :=
  ⟨((globalDataGet f.val >>> (7*h.val))%128)%111,Nat.mod_lt _ (by decide)⟩

private def liftCell (i : Nat) :=
  let f : Fin 5 := ⟨(i/27)%5,Nat.mod_lt _ (by decide)⟩
  let h : Fin 27 := ⟨i%27,Nat.mod_lt _ (by decide)⟩
  let a:=act (inv (liftPerm f)) (onFace f h)
  decide (a≠0 ∧ sourceFace 0 a=h.val)

private def port (f g : Fin 5) (h : Fin 6) (b : Bool) :=
  onFace f (traceShape (localFrame (privateSlot f g)) h b)

private def combineCell (i : Nat) :=
  let f : Fin 5 := ⟨(i/30)%5,Nat.mod_lt _ (by decide)⟩
  let g : Fin 5 := ⟨(i/6)%5,Nat.mod_lt _ (by decide)⟩
  let h : Fin 6 := ⟨i%6,Nat.mod_lt _ (by decide)⟩
  (List.finRange 6).all fun k => [false,true].all fun x => [false,true].all fun y =>
    decide (f ≠ g → complementary h k → Incidence.code (port f g h x).val (port g f k y).val=1)
private theorem liftChecked_0 : Span liftCell 0 18 := byPage _ 0 18 (by decide +kernel)
private theorem liftChecked_18 : Span liftCell 18 36 := byPage _ 18 18 (by decide +kernel)
private theorem liftChecked_36 : Span liftCell 36 54 := byPage _ 36 18 (by decide +kernel)
private theorem liftChecked_54 : Span liftCell 54 72 := byPage _ 54 18 (by decide +kernel)
private theorem liftChecked_72 : Span liftCell 72 90 := byPage _ 72 18 (by decide +kernel)
private theorem liftChecked_90 : Span liftCell 90 108 := byPage _ 90 18 (by decide +kernel)
private theorem liftChecked_108 : Span liftCell 108 126 := byPage _ 108 18 (by decide +kernel)
private theorem liftChecked_126 : Span liftCell 126 135 := byPage _ 126 9 (by decide +kernel)
theorem liftChecked : Span liftCell 0 135 := (splitPage 72 (splitPage 36 (splitPage 18 liftChecked_0 liftChecked_18) (splitPage 54 liftChecked_36 liftChecked_54)) (splitPage 108 (splitPage 90 liftChecked_72 liftChecked_90) (splitPage 126 liftChecked_108 liftChecked_126)))
private theorem combineChecked_0 : Span combineCell 0 12 := byPage _ 0 12 (by decide +kernel)
private theorem combineChecked_12 : Span combineCell 12 24 := byPage _ 12 12 (by decide +kernel)
private theorem combineChecked_24 : Span combineCell 24 36 := byPage _ 24 12 (by decide +kernel)
private theorem combineChecked_36 : Span combineCell 36 48 := byPage _ 36 12 (by decide +kernel)
private theorem combineChecked_48 : Span combineCell 48 60 := byPage _ 48 12 (by decide +kernel)
private theorem combineChecked_60 : Span combineCell 60 72 := byPage _ 60 12 (by decide +kernel)
private theorem combineChecked_72 : Span combineCell 72 84 := byPage _ 72 12 (by decide +kernel)
private theorem combineChecked_84 : Span combineCell 84 96 := byPage _ 84 12 (by decide +kernel)
private theorem combineChecked_96 : Span combineCell 96 108 := byPage _ 96 12 (by decide +kernel)
private theorem combineChecked_108 : Span combineCell 108 120 := byPage _ 108 12 (by decide +kernel)
private theorem combineChecked_120 : Span combineCell 120 132 := byPage _ 120 12 (by decide +kernel)
private theorem combineChecked_132 : Span combineCell 132 144 := byPage _ 132 12 (by decide +kernel)
private theorem combineChecked_144 : Span combineCell 144 150 := byPage _ 144 6 (by decide +kernel)
theorem combineChecked : Span combineCell 0 150 := (splitPage 72 (splitPage 36 (splitPage 12 combineChecked_0 (splitPage 24 combineChecked_12 combineChecked_24)) (splitPage 48 combineChecked_36 (splitPage 60 combineChecked_48 combineChecked_60))) (splitPage 108 (splitPage 84 combineChecked_72 (splitPage 96 combineChecked_84 combineChecked_96)) (splitPage 132 (splitPage 120 combineChecked_108 combineChecked_120) (splitPage 144 combineChecked_132 combineChecked_144))))

theorem lifted_mask (f : Fin 5) (s : State 4 27) (h : Fin 27) :
    (faceLift f s).mask (onFace f h)=s.mask h := by
  have yes := liftChecked (f.val*27+h.val) (Nat.zero_le _) (by omega)
  have v : ((f.val*27+h.val)/27)%5=f.val := by omega
  have w : (f.val*27+h.val)%27=h.val := by omega
  simp only [liftCell,v,w,Fin.eta,decide_eq_true_eq] at yes
  simp [faceLift,push,liftState,yes.1,yes.2,h.isLt]

private theorem boolMem (b : Bool) : b∈[false,true] := by cases b <;> simp

private theorem port_cycle (f g : Fin 5) (h k : Fin 6) (x y : Bool)
    (ne : f≠g) (good : complementary h k) :
    compose (shape5 (port f g h x)) (shape5 (port g f k y))=some .cycle := by
  have check := combineChecked (f.val*30+g.val*6+h.val) (Nat.zero_le _) (by omega)
  have a : ((f.val*30+g.val*6+h.val)/30)%5=f.val := by omega
  have b : ((f.val*30+g.val*6+h.val)/6)%5=g.val := by omega
  have c : (f.val*30+g.val*6+h.val)%6=h.val := by omega
  simp only [combineCell,a,b,c,Fin.eta] at check
  have row := List.all_eq_true.mp check k (List.mem_finRange _)
  have result := List.all_eq_true.mp (List.all_eq_true.mp row x (boolMem x)) y (boolMem y)
  rw [Incidence.correct,of_decide_eq_true result ne good]
  rfl

private theorem port_bit (f g : Fin 5) (a : Fin 30638) (h : Fin 6) (l : Nat)
    (hit : (traceMask (semanticTrace a (privateSlot f g)) h).testBit l=true) :
    ∃ x, ((faceLift f (oriented a)).mask (port f g h x)).testBit l=true := by
  rw [semanticTrace_eq,Nat.testBit_or,Bool.or_eq_true_iff] at hit
  rcases hit with e|e
  · exact ⟨false,by simpa only [port,lifted_mask] using e⟩
  · exact ⟨true,by simpa only [port,lifted_mask] using e⟩

/-- Distinct child faces that fail the sparse neighborhood test force an actual
simple cycle in any graph carrying their two disjoint families of path forests. -/
theorem face_pair_sources {n} {G : SimpleGraphFin n} (C : Fin 5 → Fin n)
    (f g : Fin 5) (ne : f≠g) (a b : Fin 30638) (I J : Fin n → Prop)
    (lhs : ∀ h l, l<32 → ((oriented a).mask h).testBit l=true → Forest G C I (shape5 (onFace f h)) l)
    (rhs : ∀ h l, l<32 → ((oriented b).mask h).testBit l=true → Forest G C J (shape5 (onFace g h)) l)
    (inj : Function.Injective C) (apart : ∀ z, I z → ¬J z) (li : ∀ i, ¬I (C i)) (rj : ∀ i, ¬J (C i)) :
    traceSurvives (semanticTrace a (privateSlot f g)) (semanticTrace b (privateSlot g f))=true ∨
    ∃ t, goodLength t ∧ G.HasCycleOfLen t := by
  rcases pair_cases (semanticTrace a (privateSlot f g)) (semanticTrace b (privateSlot g f)) with survive|clash
  · exact .inl survive
  · obtain ⟨w,c,good,l,r⟩ := clash
    obtain ⟨x,hx⟩ := port_bit f g a _ _ l
    obtain ⟨y,hy⟩ := port_bit g f b _ _ r
    change (((faceLift f (oriented a)).mask (onFace f _)).testBit _)=true at hx
    rw [lifted_mask] at hx
    change (((faceLift g (oriented b)).mask (onFace g _)).testBit _)=true at hy
    rw [lifted_mask] at hy
    have large : 3 ≤ w.1.2.val+w.2.2.val := by rcases good with h|h|h|h <;> omega
    exact .inr ⟨_,good,compose_cycle_sound (lhs _ _ w.1.2.isLt hx) (rhs _ _ w.2.2.isLt hy)
      inj apart li rj (port_cycle _ _ _ _ x y ne c) large⟩

/-- Distinct child faces that fail the sparse neighborhood test force an actual
simple cycle in any graph carrying their two disjoint families of path forests. -/
theorem face_pair_paths {n} {G : SimpleGraphFin n} (C : Fin 5 → Fin n)
    (f g : Fin 5) (ne : f≠g) (a b : Fin 30638) (I J : Fin n → Prop)
    (lhs : ∀ h l, l<32 → ((faceLift f (oriented a)).mask h).testBit l=true → Forest G C I (shape5 h) l)
    (rhs : ∀ h l, l<32 → ((faceLift g (oriented b)).mask h).testBit l=true → Forest G C J (shape5 h) l)
    (inj : Function.Injective C) (apart : ∀ z, I z → ¬J z) (li : ∀ i, ¬I (C i)) (rj : ∀ i, ¬J (C i)) :
    traceSurvives (semanticTrace a (privateSlot f g)) (semanticTrace b (privateSlot g f))=true ∨
    ∃ t, goodLength t ∧ G.HasCycleOfLen t := by
  refine face_pair_sources C f g ne a b I J ?_ ?_ inj apart li rj
  · intro h l bound yes
    apply lhs _ _ bound
    rwa [lifted_mask]
  · intro h l bound yes
    apply rhs _ _ bound
    rwa [lifted_mask]

end ErdosGyarfas.Round7Proof.WidthFour.Clash.Trace
