import ErdosGyarfas.Round7TW4AssemblyBase

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.FirstModel

open FullCatalogue Renaming Clash

def tuple (b : Fin 1672) : Fin 8777 := ⟨b.val,by have := b.isLt; omega⟩

private def stencil : Nat := 0xffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00ffc00fffff00000ffc00ffc00ffc00fffff00000ffc00ffc00ffc00fffff00000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000
private def deadValue : Nat := 0x40000400004000040000400004000040000400004000040000400004000040000400004000040100000004000040000400004010000000400004000040000401000000040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100000
private def live (j : Fin 27) : Fin 111 :=
  (#[57,61,63,65,67,71,73,75,77,81,83,85,87,89,91,93,95,97,99,101,103,105,107,109,58,68,78] : Array (Fin 111))[j.val]?.getD 0

private def cell (b : Fin 1672) (j : Nat) : Bool :=
  if e : j<5 then decide ((plain (tuple b)).deg ⟨j,e⟩=(faceLift 0 (Clash.base b)).deg ⟨j,e⟩)
  else if j=5 then codes (tuple b) &&& stencil == deadValue
  else if j=6 then (plain (tuple b)).mask 0 == 1
  else if e : j-7<27 then
    (plain (tuple b)).mask (live ⟨j-7,e⟩) == (Clash.base b).mask ⟨j-7,e⟩
  else false

def test (i : Nat) : Bool :=
  if e : i/34<1672 then cell ⟨i/34,e⟩ (i%34) else false

private theorem field_dead (z n st v : Nat) (mask : (st >>> n)%2^10=2^10-1)
    (value : (v >>> n)%2^10=1) (ok : z &&& st=v) : pool ((z >>> n)%1024)=0 := by
  have eq := congrArg (fun w : Nat => (w >>> n)%2^10) ok
  simp only [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow,mask,value,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod] at eq
  exact (congrArg pool eq).trans (by decide +kernel : pool 1=0)

private def geometry (h : Fin 111) : Bool :=
  let g := act (inv (liftPerm 0)) h
  if g=0 then h==0
  else if e : Operations.sourceFace 0 g<27 then h==live ⟨_,e⟩
  else decide ((stencil >>> (10*(h.val+1)))%2^10=2^10-1 ∧ (deadValue >>> (10*(h.val+1)))%2^10=1)

private def geometryCell (i : Nat) := geometry ⟨i%111,Nat.mod_lt _ (by decide)⟩
private theorem geometryAll_0 : Span geometryCell 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem geometryAll_16 : Span geometryCell 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem geometryAll_32 : Span geometryCell 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem geometryAll_48 : Span geometryCell 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem geometryAll_64 : Span geometryCell 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem geometryAll_80 : Span geometryCell 80 96 := byPage _ 80 16 (by decide +kernel)
private theorem geometryAll_96 : Span geometryCell 96 111 := byPage _ 96 15 (by decide +kernel)
theorem geometryAll : Span geometryCell 0 111 := (splitPage 48 (splitPage 16 geometryAll_0 (splitPage 32 geometryAll_16 geometryAll_32)) (splitPage 80 (splitPage 64 geometryAll_48 geometryAll_64) (splitPage 96 geometryAll_80 geometryAll_96)))

private theorem physical (s : State 4 27) (x : State 5 111)
    (empty : x.mask 0=1) (active : ∀ j, x.mask (live j)=s.mask j)
    (dead : ∀ h : Fin 111, (stencil >>> (10*(h.val+1)))%2^10=2^10-1 →
      (deadValue >>> (10*(h.val+1)))%2^10=1 → x.mask h=0) (h : Fin 111) :
    x.mask h=(faceLift 0 s).mask h := by
  let g:=act (inv (liftPerm 0)) h
  have ok := geometryAll h.val (Nat.zero_le _) h.isLt
  have geom : geometry h=true := by simpa only [geometryCell,Nat.mod_eq_of_lt h.isLt,Fin.eta] using ok
  change x.mask h=(if g=0 then 1 else if e : Operations.sourceFace 0 g<27 then s.mask ⟨_,e⟩ else 0)
  change (if g=0 then h==0 else if e : Operations.sourceFace 0 g<27 then h==live ⟨_,e⟩ else _) = true at geom
  by_cases z : g=0
  · rw [ite_eq_left z] at geom ⊢
    rw [beq_iff_eq.mp geom]
    exact empty
  · rw [ite_eq_right z] at geom ⊢
    by_cases e : Operations.sourceFace 0 g<27
    · rw [dite_eq_left e] at geom ⊢
      exact (congrArg x.mask (beq_iff_eq.mp geom)).trans (active _)
    · rw [dite_eq_right e] at geom ⊢
      obtain ⟨m,v⟩ := of_decide_eq_true geom
      exact dead _ m v

theorem state {b : Fin 1672} (allRows : Clash.Span test 0 56848) :
    plain (tuple b) = faceLift 0 (Clash.base b) := by
  have get (i : Nat) (hi : i<34) : cell b i=true := by
    have e : (34*b.val+i)/34=b.val := by omega
    have m : (34*b.val+i)%34=i := by omega
    have z := allRows (34*b.val+i) (Nat.zero_le _) (by have := b.isLt; omega)
    simpa only [test,e,m,dite_eq_left b.isLt] using z
  have deg (i : Fin 5) := get i.val (by have := i.isLt; omega)
  have miss : codes (tuple b) &&& stencil = deadValue := by simpa [cell] using get 5 (by decide)
  have empty : (plain (tuple b)).mask 0=1 := by simpa [cell] using get 6 (by decide)
  have act (j : Fin 27) : (plain (tuple b)).mask (live j)=(Clash.base b).mask j := by
    have a := j.isLt
    have g := get (7+j.val) (by omega)
    have e : ¬7+j.val<5 := by omega
    have n : 7+j.val≠5 := by omega
    have m : 7+j.val≠6 := by omega
    simpa [cell,e,n,m,a] using g
  have extS {x y : State 5 111} (d : ∀ i, x.deg i=y.deg i) (m : ∀ h, x.mask h=y.mask h) : x=y := by
    cases x; cases y; congr <;> first | exact funext d | exact funext m
  apply extS
  · intro i; simpa [cell,i.isLt] using deg i
  · apply physical _ _ empty act
    intro h m v
    exact field_dead (codes (tuple b)) (10*(h.val+1)) stencil deadValue m v miss

end ErdosGyarfas.Round7Proof.WidthFour.FirstModel
