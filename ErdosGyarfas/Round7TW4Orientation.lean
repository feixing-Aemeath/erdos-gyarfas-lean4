import ErdosGyarfas.Round7TW4Part4Stabilizers
import ErdosGyarfas.Round7TW4Part4Orientations

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Orientation

open RootCatalogue FullCatalogue Clash Units

theorem orient_mul (p q : Fin 24) (i : Fin 4) : orient (mul p q) i=orient p (orient q i) :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (multAll p q)).1 i (List.mem_finRange i))

theorem index_mul (p q : Fin 24) (h : Fin 27) : index (mul p q) h=index p (index q h) :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (multAll p q)).2 h (List.mem_finRange h))

private theorem state_ext {w k} {a b : State w k} (deg : ∀ j, a.deg j=b.deg j)
    (mask : ∀ h, a.mask h=b.mask h) : a=b := by
  cases a; cases b; congr <;> first | exact funext deg | exact funext mask

private theorem preserves (b : Fin 1672) (d : Fin 24) (yes : (stabilizers b.val).testBit d.val=true) :
    pull4 d (base b)=base b := by
  have row := cAll b.val (Nat.zero_le _) b.isLt
  simp only [baseCheck,fin,Nat.mod_eq_of_lt b.isLt] at row
  have ok := List.all_eq_true.mp row d (List.mem_finRange d)
  by_cases z : d=0
  · subst d
    apply state_ext
    · intro i; exact congrArg (base b).deg (orientId i)
    · intro h; exact congrArg (base b).mask (indexId h)
  · simp only [yes,Bool.not_true,Bool.false_or,beq_eq_false_iff_ne.mpr z,Bool.false_or,stab,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact state_ext (a:=pull4 d (base b)) (b:=base b) (fun i => ok.1 i (List.mem_finRange i)) (fun h => ok.2 h (List.mem_finRange h))

/-- Every physical labelling of any of the 1,672 base states occurs in the
30,638-entry oriented catalogue. -/
theorem select_eq (b : Fin 1672) (p : Fin 24) : oriented (select b p)=pull4 p (base b) := by
  let o := select b p
  let d := correction b p
  have row := lAll b.val (Nat.zero_le _) b.isLt
  simp only [selectCheck,fin,Nat.mod_eq_of_lt b.isLt] at row
  obtain ⟨ob,rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp row p (List.mem_finRange p))
  have bo : baseOf o=b := of_decide_eq_true ob
  have first : oriented o=pull4 (orientation o) (base b) := by
    change pull4 (orientation o) (base (baseOf o)) = _
    exact congrArg (fun k => pull4 (orientation o) (base k)) bo
  apply first.trans
  by_cases e : p=orientation o
  · exact congrArg (fun q => pull4 q (base b)) e.symm
  · have rr : (stabilizers b.val).testBit d.val && decide (mul d (orientation o)=p) := by
      change (if p=orientation o then true else _) = true at rest
      rw [ite_eq_right e] at rest
      exact rest
    obtain ⟨stable,prod⟩ := Bool.and_eq_true_iff.mp rr
    have ident := preserves b d stable
    have pj : mul d (orientation o)=p := of_decide_eq_true prod
    apply state_ext
    · intro j
      have eq := (congrArg (fun s : State 4 27 => s.deg (orient (orientation o) j)) ident).symm
      change (base b).deg (orient (orientation o) j) = (base b).deg (orient d (orient (orientation o) j)) at eq
      exact eq.trans (congrArg (base b).deg ((orient_mul d _ j).symm.trans (congrArg (fun a => orient a j) pj)))
    · intro h
      have eq := (congrArg (fun s : State 4 27 => s.mask (index (orientation o) h)) ident).symm
      change (base b).mask (index (orientation o) h) = (base b).mask (index d (index (orientation o) h)) at eq
      exact eq.trans (congrArg (base b).mask ((index_mul d _ h).symm.trans (congrArg (fun a => index a h) pj)))

/-- A further reordering of an oriented state has a concrete oriented ID. -/
theorem select_after (o : Fin 30638) (q : Fin 24) :
    oriented (select (baseOf o) (mul (orientation o) q)) = pull4 q (oriented o) := by
  apply (select_eq _ _).trans
  apply state_ext
  · intro j
    exact congrArg (base (baseOf o)).deg (orient_mul (orientation o) q j)
  · intro h
    exact congrArg (base (baseOf o)).mask (index_mul (orientation o) q h)

end ErdosGyarfas.Round7Proof.WidthFour.Orientation
