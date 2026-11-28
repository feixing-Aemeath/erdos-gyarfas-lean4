import ErdosGyarfas.Algebraic
import ErdosGyarfas.Round5Search

set_option Elab.async false

namespace ErdosGyarfas.Round7Search
open Round5Search

-- R7 GIRTH BEGIN
namespace WidthFiveGirth

open Structural
variable {n : Nat} {G : SimpleGraphFin n}
private abbrev Adj (G : SimpleGraphFin n) (a b : Fin n) := G.adj a b = true
private def Short (G : SimpleGraphFin n) := ∃ k, k ≤ 6 ∧ G.HasCycleOfLen k
private abbrev Shape (G : SimpleGraphFin n) (a b c d : Fin n) :=
  (Adj G a b ∧ Adj G b c ∧ Adj G c d) ∨ (Adj G a b ∧ Adj G a c ∧ Adj G a d)
private abbrev Four (G : SimpleGraphFin n) (r : Fin n → Nat) (k : Nat) :=
  ∃ a b c d, [a,b,c,d].Nodup ∧ Shape G a b c d ∧
    r a ≤ k ∧ r b ≤ k ∧ r c ≤ k ∧ r d ≤ k

private theorem flip {x y : Fin n} (h : Adj G x y) : Adj G y x :=
  (G.symm y x).trans h

private theorem different {x y : Fin n} (h : Adj G x y) : x ≠ y := by
  rintro rfl
  exact Bool.false_ne_true ((G.loopless x).symm.trans h)


private theorem twoMore {v w : Fin n} (h : Adj G v w) (deg : 3 ≤ G.degree v) :
    ∃ a b, a ≠ b ∧ a ≠ w ∧ b ≠ w ∧ Adj G v a ∧ Adj G v b := by
  let ns := neighbors G v
  have nd : ns.Nodup := (List.nodup_finRange n).filter _
  have mem {z} : z ∈ ns ↔ Adj G v z := by simp [ns,neighbors,Adj,List.mem_finRange]
  have len : ns.length = G.degree v := List.countP_eq_length_filter.symm
  have bound : 2 ≤ (ns.erase w).length := by rw [List.length_erase_of_mem (mem.mpr h),len]; omega
  have ex : ∃ a b, a ≠ b ∧ a ∈ ns.erase w ∧ b ∈ ns.erase w := by
    have no := nd.erase w
    generalize ns.erase w = xs at bound no ⊢
    cases xs with
    | nil => simp at bound
    | cons a xs =>
      cases xs with
      | nil => simp at bound
      | cons b rest =>
        exact ⟨a,b,fun eq => (List.nodup_cons.mp no).1 (by simp [eq]),by simp,by simp⟩
  obtain ⟨a,b,ab,ha,hb⟩ := ex
  obtain ⟨aw,av⟩ := nd.mem_erase_iff.mp ha
  obtain ⟨bw,bv⟩ := nd.mem_erase_iff.mp hb
  exact ⟨a,b,ab,aw,bw,mem.mp av,mem.mp bv⟩

private theorem extra {v w : Fin n} (z : Fin n) (h : Adj G v w) (deg : 3 ≤ G.degree v) :
    ∃ t, Adj G v t ∧ t ≠ w ∧ t ≠ z := by
  obtain ⟨a,b,ab,aw,bw,va,vb⟩ := twoMore h deg
  by_cases az : a=z
  · exact ⟨b,vb,bw,az ▸ ab.symm⟩
  · exact ⟨a,va,aw,az⟩

private theorem leastRank {α : Type} (f : α → Nat) (P : α → Prop) (existsP : ∃ x,P x) :
    ∃ p, P p ∧ ∀ y, f y < f p → ¬ P y := by
  obtain ⟨x,hx⟩ := existsP
  have go (m : Nat) (z : α) (eq : f z=m) (hz : P z) :
      ∃ p, P p ∧ ∀ y, f y < f p → ¬ P y := by
    induction m using Nat.strongRecOn generalizing z with
    | ind m ih =>
      by_cases less : ∃ y, f y < m ∧ P y
      · obtain ⟨y,hy,py⟩ := less
        exact ih (f y) hy y rfl py
      · exact ⟨z,hz,fun y h py => less ⟨y,eq ▸ h,py⟩⟩
  exact go _ x rfl hx


variable (O : Round5Search.EliminationCertificate G 5)
private theorem liftOne {p u t : Fin n} (pu : Adj G p u) (ut : Adj G u t)
    (up : O.rank u < O.rank p) (pt : O.rank p < O.rank t) : t∈O.later p :=
  O.clique u p t (O.covers _ _ (flip pu) up) (O.covers _ _ ut (by omega)) pt

private theorem liftTwo {p u v t : Fin n} (pu : Adj G p u) (uv : Adj G u v) (vt : Adj G v t)
    (up : O.rank u < O.rank p) (vp : O.rank v < O.rank p)
    (pt : O.rank p < O.rank t) : t∈O.later p := by
  have neq : O.rank u ≠ O.rank v := fun eq => different uv (O.distinguish eq)
  have puB := O.covers _ _ (flip pu) up
  have vtB := O.covers _ _ vt (by omega : O.rank v < O.rank t)
  by_cases before : O.rank u < O.rank v
  · have vpB := O.clique _ _ _ (O.covers _ _ uv before) puB vp
    exact O.clique _ _ _ vpB vtB pt
  · have utB := O.clique _ _ _ (O.covers _ _ (flip uv) (by omega)) vtB (by omega)
    exact O.clique _ _ _ puB utB pt


private theorem liftThree {p u v w t : Fin n} (pu : Adj G p u) (uv : Adj G u v)
    (vw : Adj G v w) (wt : Adj G w t) (up : O.rank u < O.rank p)
    (vp : O.rank v < O.rank p) (wp : O.rank w < O.rank p)
    (pt : O.rank p < O.rank t) : t ∈ O.later p := by
  have np := fun {x y : Fin n} (e : Adj G x y) => fun (h : O.rank x = O.rank y) => different e (O.distinguish h)
  have cu := O.covers _ _ (flip pu) up
  have cw := O.covers _ _ wt (by omega : O.rank w < O.rank t)
  by_cases uv' : O.rank u < O.rank v
  · have cp := O.clique _ _ _ (O.covers _ _ uv uv') cu vp
    by_cases vw' : O.rank v < O.rank w
    · exact O.clique _ _ _ (O.clique _ _ _ (O.covers _ _ vw vw') cp wp) cw pt
    · have wv : O.rank w < O.rank v := by have neq : O.rank v ≠ O.rank w := np vw; omega
      exact O.clique _ _ _ cp (O.clique _ _ _ (O.covers _ _ (flip vw) wv) cw (by omega)) pt
  · have vu : O.rank v < O.rank u := by have neq : O.rank u ≠ O.rank v := np uv; omega
    by_cases vw' : O.rank v < O.rank w
    · have cu' := O.covers _ _ (flip uv) vu
      have cw' := O.covers _ _ vw vw'
      by_cases uw : O.rank u < O.rank w
      · have uw' := O.clique _ _ _ cu' cw' uw
        exact O.clique _ _ _ (O.clique _ _ _ uw' cu wp) cw pt
      · by_cases eq : O.rank w = O.rank u
        · have same := O.distinguish eq
          subst w
          exact O.clique _ _ _ cu cw pt
        · have wu : O.rank w < O.rank u := by omega
          exact O.clique _ _ _ cu (O.clique _ _ _ (O.clique _ _ _ cw' cu' wu) cw (by omega)) pt
    · have wv : O.rank w < O.rank v := by have neq : O.rank v ≠ O.rank w := np vw; omega
      have vt := O.clique _ _ _ (O.covers _ _ (flip vw) wv) cw (by omega : O.rank v < O.rank t)
      exact O.clique _ _ _ cu (O.clique _ _ _ (O.covers _ _ (flip uv) vu) vt (by omega)) pt

private def Facts {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: rest => P a ∧ Facts P rest

private theorem ofFacts {α : Type} {P : α → Prop} {xs : List α} (facts : Facts P xs)
    {x} (mem : x ∈ xs) : P x := by
  induction xs with
  | nil => simp at mem
  | cons h t ih =>
    rcases List.mem_cons.mp mem with rfl|hm
    · exact facts.1
    · exact ih facts.2 hm

private def edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,16),(7,17),(8,18),(8,19),(9,20),(9,21),(10,22),(10,23),(11,24),(11,25),(12,26),(12,27),(13,28),(13,29),(14,30),(14,31),(15,32),(15,33),(16,34),(16,35),(17,36),(17,37),(18,38),(18,39),(19,40),(19,41),(20,42),(20,43),(21,44),(21,45)]
private def turns : List (Nat × Nat) := [(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,10),(1,11),(1,12),(1,13),(2,3),(2,14),(2,15),(2,16),(2,17),(3,18),(3,19),(3,20),(3,21),(4,5),(4,22),(4,23),(4,24),(4,25),(5,26),(5,27),(5,28),(5,29),(6,7),(6,30),(6,31),(6,32),(6,33),(7,34),(7,35),(7,36),(7,37),(8,9),(8,38),(8,39),(8,40),(8,41),(9,42),(9,43),(9,44),(9,45),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45)]
private structure Ball (G : SimpleGraphFin n) where
  v : Nat → Fin n
  edge : Facts (fun ij => Adj G (v ij.1) (v ij.2)) edges
  turn : Facts (fun ij => v ij.1 ≠ v ij.2) turns
private def pair (a b : Nat) := (min a b, max a b)
private theorem bedge (F : Ball G) {a b : Nat} (h : (pair a b) ∈ edges) :
    Adj G (F.v a) (F.v b) := by
  have e := ofFacts F.edge h
  by_cases ab : a ≤ b
  · simpa [pair, Nat.min_eq_left ab, Nat.max_eq_right ab] using e
  · have ba : b ≤ a := by omega
    exact flip (by simpa [pair, Nat.min_eq_right ba, Nat.max_eq_left ba] using e)
private theorem bturn (F : Ball G) {a b : Nat} (h : (pair a b) ∈ turns) :
    F.v a ≠ F.v b := by
  have e := ofFacts F.turn h
  by_cases ab : a ≤ b
  · simpa [pair, Nat.min_eq_left ab, Nat.max_eq_right ab] using e
  · have ba : b ≤ a := by omega
    exact Ne.symm (by simpa [pair, Nat.min_eq_right ba, Nat.max_eq_left ba] using e)
private def index (q : List Nat) (i : Nat) := q[i]?.getD 0
private def walkOK (q : List Nat) (a b : Nat) : Bool :=
  let d := q.length-1
  decide (0<d ∧ d≤6 ∧ index q 0=a ∧ index q d=b) &&
  ((List.range d).all fun i => edges.contains (pair (index q i) (index q (i+1)))) &&
  ((List.range (d-1)).all fun i => turns.contains (pair (index q i) (index q (i+2))))
private theorem separated (F : Ball G) (no : ¬ Short G) (q : List Nat) {a b : Nat}
    (valid : walkOK q a b = true) : F.v a ≠ F.v b := by
  let d := q.length-1
  obtain ⟨left,nb⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨flags,steps⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨pos,bound,first,last⟩ := of_decide_eq_true flags
  intro same
  have e := Algebraic.simpleCycle_of_nonbacktracking_segment G (fun i => F.v (index q i)) 0 d pos
    (by simpa [first,last,d] using same) (by
      intro i hi
      have h := List.all_eq_true.mp steps i (List.mem_range.mpr hi)
      exact bedge F (by simpa using h)) (by
      intro i hi
      have h := List.all_eq_true.mp nb i (List.mem_range.mpr (by change i<d-1; omega))
      exact bturn F (by simpa using h))
  obtain ⟨s,hs,hit⟩ := e
  exact no ⟨s,Nat.le_trans hs bound,hit⟩

private theorem sixSlots {xs : List (Fin n)} (small : xs.length ≤ 5)
    {a b c d e f : Fin n} (m : [a,b,c,d,e,f] ⊆ xs) (nd : [a,b,c,d,e,f].Nodup) : False := by
  have h := nd.length_le_of_subset m
  change 6 ≤ xs.length at h
  omega
private abbrev Absent (O : Round5Search.EliminationCertificate G 5) (p : Fin n) :=
  ∀ a b c d, [a,b,c,d].Nodup → Shape G a b c d →
    O.rank a < O.rank p → O.rank b < O.rank p →
    O.rank c < O.rank p → O.rank d < O.rank p → False

private theorem be1 (F : Ball G) : Adj G (F.v 0) (F.v 1) := bedge F (by decide)
private theorem be2 (F : Ball G) : Adj G (F.v 0) (F.v 2) := bedge F (by decide)
private theorem be3 (F : Ball G) : Adj G (F.v 0) (F.v 3) := bedge F (by decide)
private theorem be4 (F : Ball G) : Adj G (F.v 1) (F.v 4) := bedge F (by decide)
private theorem be5 (F : Ball G) : Adj G (F.v 1) (F.v 5) := bedge F (by decide)
private theorem be6 (F : Ball G) : Adj G (F.v 2) (F.v 6) := bedge F (by decide)
private theorem be7 (F : Ball G) : Adj G (F.v 2) (F.v 7) := bedge F (by decide)
private theorem be8 (F : Ball G) : Adj G (F.v 3) (F.v 8) := bedge F (by decide)
private theorem be9 (F : Ball G) : Adj G (F.v 3) (F.v 9) := bedge F (by decide)
private theorem be10 (F : Ball G) : Adj G (F.v 4) (F.v 10) := bedge F (by decide)
private theorem be11 (F : Ball G) : Adj G (F.v 4) (F.v 11) := bedge F (by decide)
private theorem be12 (F : Ball G) : Adj G (F.v 5) (F.v 12) := bedge F (by decide)
private theorem be13 (F : Ball G) : Adj G (F.v 5) (F.v 13) := bedge F (by decide)
private theorem be14 (F : Ball G) : Adj G (F.v 6) (F.v 14) := bedge F (by decide)
private theorem be15 (F : Ball G) : Adj G (F.v 6) (F.v 15) := bedge F (by decide)
private theorem be16 (F : Ball G) : Adj G (F.v 7) (F.v 16) := bedge F (by decide)
private theorem be17 (F : Ball G) : Adj G (F.v 7) (F.v 17) := bedge F (by decide)
private theorem be18 (F : Ball G) : Adj G (F.v 8) (F.v 18) := bedge F (by decide)
private theorem be19 (F : Ball G) : Adj G (F.v 8) (F.v 19) := bedge F (by decide)
private theorem be20 (F : Ball G) : Adj G (F.v 9) (F.v 20) := bedge F (by decide)
private theorem be21 (F : Ball G) : Adj G (F.v 9) (F.v 21) := bedge F (by decide)
private theorem be22 (F : Ball G) : Adj G (F.v 10) (F.v 22) := bedge F (by decide)
private theorem be23 (F : Ball G) : Adj G (F.v 10) (F.v 23) := bedge F (by decide)
private theorem be24 (F : Ball G) : Adj G (F.v 11) (F.v 24) := bedge F (by decide)
private theorem be25 (F : Ball G) : Adj G (F.v 11) (F.v 25) := bedge F (by decide)
private theorem be26 (F : Ball G) : Adj G (F.v 12) (F.v 26) := bedge F (by decide)
private theorem be27 (F : Ball G) : Adj G (F.v 12) (F.v 27) := bedge F (by decide)
private theorem be28 (F : Ball G) : Adj G (F.v 13) (F.v 28) := bedge F (by decide)
private theorem be29 (F : Ball G) : Adj G (F.v 13) (F.v 29) := bedge F (by decide)
private theorem be30 (F : Ball G) : Adj G (F.v 14) (F.v 30) := bedge F (by decide)
private theorem be31 (F : Ball G) : Adj G (F.v 14) (F.v 31) := bedge F (by decide)
private theorem be32 (F : Ball G) : Adj G (F.v 15) (F.v 32) := bedge F (by decide)
private theorem be33 (F : Ball G) : Adj G (F.v 15) (F.v 33) := bedge F (by decide)
private theorem be34 (F : Ball G) : Adj G (F.v 16) (F.v 34) := bedge F (by decide)
private theorem be35 (F : Ball G) : Adj G (F.v 16) (F.v 35) := bedge F (by decide)
private theorem be36 (F : Ball G) : Adj G (F.v 17) (F.v 36) := bedge F (by decide)
private theorem be37 (F : Ball G) : Adj G (F.v 17) (F.v 37) := bedge F (by decide)
private theorem be38 (F : Ball G) : Adj G (F.v 18) (F.v 38) := bedge F (by decide)
private theorem be39 (F : Ball G) : Adj G (F.v 18) (F.v 39) := bedge F (by decide)
private theorem be40 (F : Ball G) : Adj G (F.v 19) (F.v 40) := bedge F (by decide)
private theorem be41 (F : Ball G) : Adj G (F.v 19) (F.v 41) := bedge F (by decide)
private theorem be42 (F : Ball G) : Adj G (F.v 20) (F.v 42) := bedge F (by decide)
private theorem be43 (F : Ball G) : Adj G (F.v 20) (F.v 43) := bedge F (by decide)
private theorem be44 (F : Ball G) : Adj G (F.v 21) (F.v 44) := bedge F (by decide)
private theorem be45 (F : Ball G) : Adj G (F.v 21) (F.v 45) := bedge F (by decide)
private theorem s0_2 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 2 := separated F no [0,2] (by decide)
private theorem s0_3 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 3 := separated F no [0,3] (by decide)
private theorem s0_4 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 4 := separated F no [0,1,4] (by decide)
private theorem s0_5 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 5 := separated F no [0,1,5] (by decide)
private theorem s0_6 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 6 := separated F no [0,2,6] (by decide)
private theorem s0_7 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 7 := separated F no [0,2,7] (by decide)
private theorem s0_8 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 8 := separated F no [0,3,8] (by decide)
private theorem s0_9 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 9 := separated F no [0,3,9] (by decide)
private theorem s0_10 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 10 := separated F no [0,1,4,10] (by decide)
private theorem s0_11 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 11 := separated F no [0,1,4,11] (by decide)
private theorem s0_12 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 12 := separated F no [0,1,5,12] (by decide)
private theorem s0_13 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 13 := separated F no [0,1,5,13] (by decide)
private theorem s0_14 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 14 := separated F no [0,2,6,14] (by decide)
private theorem s0_15 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 15 := separated F no [0,2,6,15] (by decide)
private theorem s0_16 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 16 := separated F no [0,2,7,16] (by decide)
private theorem s0_17 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 17 := separated F no [0,2,7,17] (by decide)
private theorem s0_18 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 18 := separated F no [0,3,8,18] (by decide)
private theorem s0_19 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 19 := separated F no [0,3,8,19] (by decide)
private theorem s0_20 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 20 := separated F no [0,3,9,20] (by decide)
private theorem s0_21 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 21 := separated F no [0,3,9,21] (by decide)
private theorem s0_22 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 22 := separated F no [0,1,4,10,22] (by decide)
private theorem s0_23 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 23 := separated F no [0,1,4,10,23] (by decide)
private theorem s0_24 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 24 := separated F no [0,1,4,11,24] (by decide)
private theorem s0_25 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 25 := separated F no [0,1,4,11,25] (by decide)
private theorem s0_26 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 26 := separated F no [0,1,5,12,26] (by decide)
private theorem s0_27 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 27 := separated F no [0,1,5,12,27] (by decide)
private theorem s0_28 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 28 := separated F no [0,1,5,13,28] (by decide)
private theorem s0_29 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 29 := separated F no [0,1,5,13,29] (by decide)
private theorem s0_30 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 30 := separated F no [0,2,6,14,30] (by decide)
private theorem s0_32 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 32 := separated F no [0,2,6,15,32] (by decide)
private theorem s0_34 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 34 := separated F no [0,2,7,16,34] (by decide)
private theorem s0_36 (F : Ball G) (no : ¬ Short G) : F.v 0 ≠ F.v 36 := separated F no [0,2,7,17,36] (by decide)
private theorem s1_4 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 4 := separated F no [1,4] (by decide)
private theorem s1_5 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 5 := separated F no [1,5] (by decide)
private theorem s1_10 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 10 := separated F no [1,4,10] (by decide)
private theorem s1_11 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 11 := separated F no [1,4,11] (by decide)
private theorem s1_12 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 12 := separated F no [1,5,12] (by decide)
private theorem s1_13 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 13 := separated F no [1,5,13] (by decide)
private theorem s1_22 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 22 := separated F no [1,4,10,22] (by decide)
private theorem s1_23 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 23 := separated F no [1,4,10,23] (by decide)
private theorem s1_24 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 24 := separated F no [1,4,11,24] (by decide)
private theorem s1_25 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 25 := separated F no [1,4,11,25] (by decide)
private theorem s1_26 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 26 := separated F no [1,5,12,26] (by decide)
private theorem s1_27 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 27 := separated F no [1,5,12,27] (by decide)
private theorem s1_28 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 28 := separated F no [1,5,13,28] (by decide)
private theorem s1_29 (F : Ball G) (no : ¬ Short G) : F.v 1 ≠ F.v 29 := separated F no [1,5,13,29] (by decide)
private theorem s2_3 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 3 := separated F no [2,0,3] (by decide)
private theorem s2_5 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 5 := separated F no [2,0,1,5] (by decide)
private theorem s2_6 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 6 := separated F no [2,6] (by decide)
private theorem s2_7 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 7 := separated F no [2,7] (by decide)
private theorem s2_8 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 8 := separated F no [2,0,3,8] (by decide)
private theorem s2_9 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 9 := separated F no [2,0,3,9] (by decide)
private theorem s2_10 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 10 := separated F no [2,0,1,4,10] (by decide)
private theorem s2_11 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 11 := separated F no [2,0,1,4,11] (by decide)
private theorem s2_12 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 12 := separated F no [2,0,1,5,12] (by decide)
private theorem s2_13 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 13 := separated F no [2,0,1,5,13] (by decide)
private theorem s2_14 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 14 := separated F no [2,6,14] (by decide)
private theorem s2_15 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 15 := separated F no [2,6,15] (by decide)
private theorem s2_16 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 16 := separated F no [2,7,16] (by decide)
private theorem s2_17 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 17 := separated F no [2,7,17] (by decide)
private theorem s2_18 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 18 := separated F no [2,0,3,8,18] (by decide)
private theorem s2_19 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 19 := separated F no [2,0,3,8,19] (by decide)
private theorem s2_20 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 20 := separated F no [2,0,3,9,20] (by decide)
private theorem s2_22 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 22 := separated F no [2,0,1,4,10,22] (by decide)
private theorem s2_23 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 23 := separated F no [2,0,1,4,10,23] (by decide)
private theorem s2_30 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 30 := separated F no [2,6,14,30] (by decide)
private theorem s2_32 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 32 := separated F no [2,6,15,32] (by decide)
private theorem s2_34 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 34 := separated F no [2,7,16,34] (by decide)
private theorem s2_36 (F : Ball G) (no : ¬ Short G) : F.v 2 ≠ F.v 36 := separated F no [2,7,17,36] (by decide)
private theorem s3_5 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 5 := separated F no [3,0,1,5] (by decide)
private theorem s3_6 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 6 := separated F no [3,0,2,6] (by decide)
private theorem s3_7 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 7 := separated F no [3,0,2,7] (by decide)
private theorem s3_8 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 8 := separated F no [3,8] (by decide)
private theorem s3_9 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 9 := separated F no [3,9] (by decide)
private theorem s3_10 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 10 := separated F no [3,0,1,4,10] (by decide)
private theorem s3_11 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 11 := separated F no [3,0,1,4,11] (by decide)
private theorem s3_12 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 12 := separated F no [3,0,1,5,12] (by decide)
private theorem s3_13 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 13 := separated F no [3,0,1,5,13] (by decide)
private theorem s3_14 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 14 := separated F no [3,0,2,6,14] (by decide)
private theorem s3_15 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 15 := separated F no [3,0,2,6,15] (by decide)
private theorem s3_16 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 16 := separated F no [3,0,2,7,16] (by decide)
private theorem s3_17 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 17 := separated F no [3,0,2,7,17] (by decide)
private theorem s3_18 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 18 := separated F no [3,8,18] (by decide)
private theorem s3_19 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 19 := separated F no [3,8,19] (by decide)
private theorem s3_20 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 20 := separated F no [3,9,20] (by decide)
private theorem s3_21 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 21 := separated F no [3,9,21] (by decide)
private theorem s3_22 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 22 := separated F no [3,0,1,4,10,22] (by decide)
private theorem s3_23 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 23 := separated F no [3,0,1,4,10,23] (by decide)
private theorem s3_24 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 24 := separated F no [3,0,1,4,11,24] (by decide)
private theorem s3_25 (F : Ball G) (no : ¬ Short G) : F.v 3 ≠ F.v 25 := separated F no [3,0,1,4,11,25] (by decide)
private theorem s4_5 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 5 := separated F no [4,1,5] (by decide)
private theorem s4_6 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 6 := separated F no [4,1,0,2,6] (by decide)
private theorem s4_7 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 7 := separated F no [4,1,0,2,7] (by decide)
private theorem s4_8 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 8 := separated F no [4,1,0,3,8] (by decide)
private theorem s4_9 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 9 := separated F no [4,1,0,3,9] (by decide)
private theorem s4_10 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 10 := separated F no [4,10] (by decide)
private theorem s4_11 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 11 := separated F no [4,11] (by decide)
private theorem s4_12 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 12 := separated F no [4,1,5,12] (by decide)
private theorem s4_13 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 13 := separated F no [4,1,5,13] (by decide)
private theorem s4_14 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 14 := separated F no [4,1,0,2,6,14] (by decide)
private theorem s4_15 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 15 := separated F no [4,1,0,2,6,15] (by decide)
private theorem s4_16 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 16 := separated F no [4,1,0,2,7,16] (by decide)
private theorem s4_17 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 17 := separated F no [4,1,0,2,7,17] (by decide)
private theorem s4_18 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 18 := separated F no [4,1,0,3,8,18] (by decide)
private theorem s4_19 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 19 := separated F no [4,1,0,3,8,19] (by decide)
private theorem s4_20 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 20 := separated F no [4,1,0,3,9,20] (by decide)
private theorem s4_21 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 21 := separated F no [4,1,0,3,9,21] (by decide)
private theorem s4_22 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 22 := separated F no [4,10,22] (by decide)
private theorem s4_23 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 23 := separated F no [4,10,23] (by decide)
private theorem s4_24 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 24 := separated F no [4,11,24] (by decide)
private theorem s4_25 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 25 := separated F no [4,11,25] (by decide)
private theorem s4_26 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 26 := separated F no [4,1,5,12,26] (by decide)
private theorem s4_27 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 27 := separated F no [4,1,5,12,27] (by decide)
private theorem s4_28 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 28 := separated F no [4,1,5,13,28] (by decide)
private theorem s4_29 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 29 := separated F no [4,1,5,13,29] (by decide)
private theorem s4_30 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 30 := separated F no [4,1,0,2,6,14,30] (by decide)
private theorem s4_32 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 32 := separated F no [4,1,0,2,6,15,32] (by decide)
private theorem s4_34 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 34 := separated F no [4,1,0,2,7,16,34] (by decide)
private theorem s4_36 (F : Ball G) (no : ¬ Short G) : F.v 4 ≠ F.v 36 := separated F no [4,1,0,2,7,17,36] (by decide)
private theorem s5_6 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 6 := separated F no [5,1,0,2,6] (by decide)
private theorem s5_7 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 7 := separated F no [5,1,0,2,7] (by decide)
private theorem s5_8 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 8 := separated F no [5,1,0,3,8] (by decide)
private theorem s5_9 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 9 := separated F no [5,1,0,3,9] (by decide)
private theorem s5_10 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 10 := separated F no [5,1,4,10] (by decide)
private theorem s5_11 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 11 := separated F no [5,1,4,11] (by decide)
private theorem s5_12 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 12 := separated F no [5,12] (by decide)
private theorem s5_13 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 13 := separated F no [5,13] (by decide)
private theorem s5_14 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 14 := separated F no [5,1,0,2,6,14] (by decide)
private theorem s5_15 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 15 := separated F no [5,1,0,2,6,15] (by decide)
private theorem s5_16 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 16 := separated F no [5,1,0,2,7,16] (by decide)
private theorem s5_17 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 17 := separated F no [5,1,0,2,7,17] (by decide)
private theorem s5_18 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 18 := separated F no [5,1,0,3,8,18] (by decide)
private theorem s5_19 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 19 := separated F no [5,1,0,3,8,19] (by decide)
private theorem s5_20 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 20 := separated F no [5,1,0,3,9,20] (by decide)
private theorem s5_21 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 21 := separated F no [5,1,0,3,9,21] (by decide)
private theorem s5_22 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 22 := separated F no [5,1,4,10,22] (by decide)
private theorem s5_23 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 23 := separated F no [5,1,4,10,23] (by decide)
private theorem s5_24 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 24 := separated F no [5,1,4,11,24] (by decide)
private theorem s5_25 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 25 := separated F no [5,1,4,11,25] (by decide)
private theorem s5_26 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 26 := separated F no [5,12,26] (by decide)
private theorem s5_27 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 27 := separated F no [5,12,27] (by decide)
private theorem s5_28 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 28 := separated F no [5,13,28] (by decide)
private theorem s5_29 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 29 := separated F no [5,13,29] (by decide)
private theorem s5_30 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 30 := separated F no [5,1,0,2,6,14,30] (by decide)
private theorem s5_32 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 32 := separated F no [5,1,0,2,6,15,32] (by decide)
private theorem s5_34 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 34 := separated F no [5,1,0,2,7,16,34] (by decide)
private theorem s5_36 (F : Ball G) (no : ¬ Short G) : F.v 5 ≠ F.v 36 := separated F no [5,1,0,2,7,17,36] (by decide)
private theorem s6_7 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 7 := separated F no [6,2,7] (by decide)
private theorem s6_8 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 8 := separated F no [6,2,0,3,8] (by decide)
private theorem s6_9 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 9 := separated F no [6,2,0,3,9] (by decide)
private theorem s6_10 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 10 := separated F no [6,2,0,1,4,10] (by decide)
private theorem s6_11 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 11 := separated F no [6,2,0,1,4,11] (by decide)
private theorem s6_12 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 12 := separated F no [6,2,0,1,5,12] (by decide)
private theorem s6_13 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 13 := separated F no [6,2,0,1,5,13] (by decide)
private theorem s6_14 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 14 := separated F no [6,14] (by decide)
private theorem s6_15 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 15 := separated F no [6,15] (by decide)
private theorem s6_16 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 16 := separated F no [6,2,7,16] (by decide)
private theorem s6_17 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 17 := separated F no [6,2,7,17] (by decide)
private theorem s6_18 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 18 := separated F no [6,2,0,3,8,18] (by decide)
private theorem s6_19 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 19 := separated F no [6,2,0,3,8,19] (by decide)
private theorem s6_20 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 20 := separated F no [6,2,0,3,9,20] (by decide)
private theorem s6_21 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 21 := separated F no [6,2,0,3,9,21] (by decide)
private theorem s6_22 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 22 := separated F no [6,2,0,1,4,10,22] (by decide)
private theorem s6_23 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 23 := separated F no [6,2,0,1,4,10,23] (by decide)
private theorem s6_24 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 24 := separated F no [6,2,0,1,4,11,24] (by decide)
private theorem s6_25 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 25 := separated F no [6,2,0,1,4,11,25] (by decide)
private theorem s6_26 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 26 := separated F no [6,2,0,1,5,12,26] (by decide)
private theorem s6_27 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 27 := separated F no [6,2,0,1,5,12,27] (by decide)
private theorem s6_28 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 28 := separated F no [6,2,0,1,5,13,28] (by decide)
private theorem s6_29 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 29 := separated F no [6,2,0,1,5,13,29] (by decide)
private theorem s6_30 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 30 := separated F no [6,14,30] (by decide)
private theorem s6_32 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 32 := separated F no [6,15,32] (by decide)
private theorem s6_34 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 34 := separated F no [6,2,7,16,34] (by decide)
private theorem s6_36 (F : Ball G) (no : ¬ Short G) : F.v 6 ≠ F.v 36 := separated F no [6,2,7,17,36] (by decide)
private theorem s7_8 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 8 := separated F no [7,2,0,3,8] (by decide)
private theorem s7_9 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 9 := separated F no [7,2,0,3,9] (by decide)
private theorem s7_10 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 10 := separated F no [7,2,0,1,4,10] (by decide)
private theorem s7_11 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 11 := separated F no [7,2,0,1,4,11] (by decide)
private theorem s7_12 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 12 := separated F no [7,2,0,1,5,12] (by decide)
private theorem s7_13 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 13 := separated F no [7,2,0,1,5,13] (by decide)
private theorem s7_14 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 14 := separated F no [7,2,6,14] (by decide)
private theorem s7_15 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 15 := separated F no [7,2,6,15] (by decide)
private theorem s7_16 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 16 := separated F no [7,16] (by decide)
private theorem s7_17 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 17 := separated F no [7,17] (by decide)
private theorem s7_18 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 18 := separated F no [7,2,0,3,8,18] (by decide)
private theorem s7_19 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 19 := separated F no [7,2,0,3,8,19] (by decide)
private theorem s7_20 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 20 := separated F no [7,2,0,3,9,20] (by decide)
private theorem s7_21 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 21 := separated F no [7,2,0,3,9,21] (by decide)
private theorem s7_22 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 22 := separated F no [7,2,0,1,4,10,22] (by decide)
private theorem s7_23 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 23 := separated F no [7,2,0,1,4,10,23] (by decide)
private theorem s7_24 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 24 := separated F no [7,2,0,1,4,11,24] (by decide)
private theorem s7_25 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 25 := separated F no [7,2,0,1,4,11,25] (by decide)
private theorem s7_26 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 26 := separated F no [7,2,0,1,5,12,26] (by decide)
private theorem s7_27 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 27 := separated F no [7,2,0,1,5,12,27] (by decide)
private theorem s7_28 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 28 := separated F no [7,2,0,1,5,13,28] (by decide)
private theorem s7_29 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 29 := separated F no [7,2,0,1,5,13,29] (by decide)
private theorem s7_30 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 30 := separated F no [7,2,6,14,30] (by decide)
private theorem s7_32 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 32 := separated F no [7,2,6,15,32] (by decide)
private theorem s7_34 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 34 := separated F no [7,16,34] (by decide)
private theorem s7_36 (F : Ball G) (no : ¬ Short G) : F.v 7 ≠ F.v 36 := separated F no [7,17,36] (by decide)
private theorem s8_9 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 9 := separated F no [8,3,9] (by decide)
private theorem s8_10 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 10 := separated F no [8,3,0,1,4,10] (by decide)
private theorem s8_11 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 11 := separated F no [8,3,0,1,4,11] (by decide)
private theorem s8_12 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 12 := separated F no [8,3,0,1,5,12] (by decide)
private theorem s8_13 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 13 := separated F no [8,3,0,1,5,13] (by decide)
private theorem s8_14 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 14 := separated F no [8,3,0,2,6,14] (by decide)
private theorem s8_15 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 15 := separated F no [8,3,0,2,6,15] (by decide)
private theorem s8_16 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 16 := separated F no [8,3,0,2,7,16] (by decide)
private theorem s8_17 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 17 := separated F no [8,3,0,2,7,17] (by decide)
private theorem s8_18 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 18 := separated F no [8,18] (by decide)
private theorem s8_19 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 19 := separated F no [8,19] (by decide)
private theorem s8_20 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 20 := separated F no [8,3,9,20] (by decide)
private theorem s8_21 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 21 := separated F no [8,3,9,21] (by decide)
private theorem s8_22 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 22 := separated F no [8,3,0,1,4,10,22] (by decide)
private theorem s8_23 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 23 := separated F no [8,3,0,1,4,10,23] (by decide)
private theorem s8_24 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 24 := separated F no [8,3,0,1,4,11,24] (by decide)
private theorem s8_25 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 25 := separated F no [8,3,0,1,4,11,25] (by decide)
private theorem s8_26 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 26 := separated F no [8,3,0,1,5,12,26] (by decide)
private theorem s8_27 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 27 := separated F no [8,3,0,1,5,12,27] (by decide)
private theorem s8_28 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 28 := separated F no [8,3,0,1,5,13,28] (by decide)
private theorem s8_29 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 29 := separated F no [8,3,0,1,5,13,29] (by decide)
private theorem s8_30 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 30 := separated F no [8,3,0,2,6,14,30] (by decide)
private theorem s8_32 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 32 := separated F no [8,3,0,2,6,15,32] (by decide)
private theorem s8_34 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 34 := separated F no [8,3,0,2,7,16,34] (by decide)
private theorem s8_36 (F : Ball G) (no : ¬ Short G) : F.v 8 ≠ F.v 36 := separated F no [8,3,0,2,7,17,36] (by decide)
private theorem s9_10 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 10 := separated F no [9,3,0,1,4,10] (by decide)
private theorem s9_11 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 11 := separated F no [9,3,0,1,4,11] (by decide)
private theorem s9_12 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 12 := separated F no [9,3,0,1,5,12] (by decide)
private theorem s9_13 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 13 := separated F no [9,3,0,1,5,13] (by decide)
private theorem s9_14 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 14 := separated F no [9,3,0,2,6,14] (by decide)
private theorem s9_15 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 15 := separated F no [9,3,0,2,6,15] (by decide)
private theorem s9_16 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 16 := separated F no [9,3,0,2,7,16] (by decide)
private theorem s9_17 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 17 := separated F no [9,3,0,2,7,17] (by decide)
private theorem s9_18 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 18 := separated F no [9,3,8,18] (by decide)
private theorem s9_19 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 19 := separated F no [9,3,8,19] (by decide)
private theorem s9_20 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 20 := separated F no [9,20] (by decide)
private theorem s9_21 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 21 := separated F no [9,21] (by decide)
private theorem s9_22 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 22 := separated F no [9,3,0,1,4,10,22] (by decide)
private theorem s9_23 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 23 := separated F no [9,3,0,1,4,10,23] (by decide)
private theorem s9_24 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 24 := separated F no [9,3,0,1,4,11,24] (by decide)
private theorem s9_25 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 25 := separated F no [9,3,0,1,4,11,25] (by decide)
private theorem s9_26 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 26 := separated F no [9,3,0,1,5,12,26] (by decide)
private theorem s9_27 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 27 := separated F no [9,3,0,1,5,12,27] (by decide)
private theorem s9_28 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 28 := separated F no [9,3,0,1,5,13,28] (by decide)
private theorem s9_29 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 29 := separated F no [9,3,0,1,5,13,29] (by decide)
private theorem s9_30 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 30 := separated F no [9,3,0,2,6,14,30] (by decide)
private theorem s9_32 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 32 := separated F no [9,3,0,2,6,15,32] (by decide)
private theorem s9_34 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 34 := separated F no [9,3,0,2,7,16,34] (by decide)
private theorem s9_36 (F : Ball G) (no : ¬ Short G) : F.v 9 ≠ F.v 36 := separated F no [9,3,0,2,7,17,36] (by decide)
private theorem s10_11 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 11 := separated F no [10,4,11] (by decide)
private theorem s10_12 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 12 := separated F no [10,4,1,5,12] (by decide)
private theorem s10_13 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 13 := separated F no [10,4,1,5,13] (by decide)
private theorem s10_14 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 14 := separated F no [10,4,1,0,2,6,14] (by decide)
private theorem s10_15 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 15 := separated F no [10,4,1,0,2,6,15] (by decide)
private theorem s10_16 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 16 := separated F no [10,4,1,0,2,7,16] (by decide)
private theorem s10_17 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 17 := separated F no [10,4,1,0,2,7,17] (by decide)
private theorem s10_18 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 18 := separated F no [10,4,1,0,3,8,18] (by decide)
private theorem s10_22 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 22 := separated F no [10,22] (by decide)
private theorem s10_23 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 23 := separated F no [10,23] (by decide)
private theorem s10_24 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 24 := separated F no [10,4,11,24] (by decide)
private theorem s10_25 (F : Ball G) (no : ¬ Short G) : F.v 10 ≠ F.v 25 := separated F no [10,4,11,25] (by decide)
private theorem s11_12 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 12 := separated F no [11,4,1,5,12] (by decide)
private theorem s11_13 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 13 := separated F no [11,4,1,5,13] (by decide)
private theorem s11_14 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 14 := separated F no [11,4,1,0,2,6,14] (by decide)
private theorem s11_15 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 15 := separated F no [11,4,1,0,2,6,15] (by decide)
private theorem s11_16 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 16 := separated F no [11,4,1,0,2,7,16] (by decide)
private theorem s11_17 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 17 := separated F no [11,4,1,0,2,7,17] (by decide)
private theorem s11_18 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 18 := separated F no [11,4,1,0,3,8,18] (by decide)
private theorem s11_19 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 19 := separated F no [11,4,1,0,3,8,19] (by decide)
private theorem s11_20 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 20 := separated F no [11,4,1,0,3,9,20] (by decide)
private theorem s11_22 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 22 := separated F no [11,4,10,22] (by decide)
private theorem s11_23 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 23 := separated F no [11,4,10,23] (by decide)
private theorem s11_24 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 24 := separated F no [11,24] (by decide)
private theorem s11_25 (F : Ball G) (no : ¬ Short G) : F.v 11 ≠ F.v 25 := separated F no [11,25] (by decide)
private theorem s12_13 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 13 := separated F no [12,5,13] (by decide)
private theorem s12_14 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 14 := separated F no [12,5,1,0,2,6,14] (by decide)
private theorem s12_15 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 15 := separated F no [12,5,1,0,2,6,15] (by decide)
private theorem s12_16 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 16 := separated F no [12,5,1,0,2,7,16] (by decide)
private theorem s12_17 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 17 := separated F no [12,5,1,0,2,7,17] (by decide)
private theorem s12_18 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 18 := separated F no [12,5,1,0,3,8,18] (by decide)
private theorem s12_26 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 26 := separated F no [12,26] (by decide)
private theorem s12_27 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 27 := separated F no [12,27] (by decide)
private theorem s12_28 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 28 := separated F no [12,5,13,28] (by decide)
private theorem s12_29 (F : Ball G) (no : ¬ Short G) : F.v 12 ≠ F.v 29 := separated F no [12,5,13,29] (by decide)
private theorem s13_14 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 14 := separated F no [13,5,1,0,2,6,14] (by decide)
private theorem s13_15 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 15 := separated F no [13,5,1,0,2,6,15] (by decide)
private theorem s13_16 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 16 := separated F no [13,5,1,0,2,7,16] (by decide)
private theorem s13_17 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 17 := separated F no [13,5,1,0,2,7,17] (by decide)
private theorem s13_18 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 18 := separated F no [13,5,1,0,3,8,18] (by decide)
private theorem s13_26 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 26 := separated F no [13,5,12,26] (by decide)
private theorem s13_27 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 27 := separated F no [13,5,12,27] (by decide)
private theorem s13_28 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 28 := separated F no [13,28] (by decide)
private theorem s13_29 (F : Ball G) (no : ¬ Short G) : F.v 13 ≠ F.v 29 := separated F no [13,29] (by decide)
private theorem s14_15 (F : Ball G) (no : ¬ Short G) : F.v 14 ≠ F.v 15 := separated F no [14,6,15] (by decide)
private theorem s14_16 (F : Ball G) (no : ¬ Short G) : F.v 14 ≠ F.v 16 := separated F no [14,6,2,7,16] (by decide)
private theorem s14_17 (F : Ball G) (no : ¬ Short G) : F.v 14 ≠ F.v 17 := separated F no [14,6,2,7,17] (by decide)
private theorem s14_18 (F : Ball G) (no : ¬ Short G) : F.v 14 ≠ F.v 18 := separated F no [14,6,2,0,3,8,18] (by decide)
private theorem s14_30 (F : Ball G) (no : ¬ Short G) : F.v 14 ≠ F.v 30 := separated F no [14,30] (by decide)
private theorem s14_32 (F : Ball G) (no : ¬ Short G) : F.v 14 ≠ F.v 32 := separated F no [14,6,15,32] (by decide)
private theorem s15_16 (F : Ball G) (no : ¬ Short G) : F.v 15 ≠ F.v 16 := separated F no [15,6,2,7,16] (by decide)
private theorem s15_17 (F : Ball G) (no : ¬ Short G) : F.v 15 ≠ F.v 17 := separated F no [15,6,2,7,17] (by decide)
private theorem s15_18 (F : Ball G) (no : ¬ Short G) : F.v 15 ≠ F.v 18 := separated F no [15,6,2,0,3,8,18] (by decide)
private theorem s15_30 (F : Ball G) (no : ¬ Short G) : F.v 15 ≠ F.v 30 := separated F no [15,6,14,30] (by decide)
private theorem s15_32 (F : Ball G) (no : ¬ Short G) : F.v 15 ≠ F.v 32 := separated F no [15,32] (by decide)
private theorem s16_17 (F : Ball G) (no : ¬ Short G) : F.v 16 ≠ F.v 17 := separated F no [16,7,17] (by decide)
private theorem s16_18 (F : Ball G) (no : ¬ Short G) : F.v 16 ≠ F.v 18 := separated F no [16,7,2,0,3,8,18] (by decide)
private theorem s16_34 (F : Ball G) (no : ¬ Short G) : F.v 16 ≠ F.v 34 := separated F no [16,34] (by decide)
private theorem s16_36 (F : Ball G) (no : ¬ Short G) : F.v 16 ≠ F.v 36 := separated F no [16,7,17,36] (by decide)
private theorem s17_18 (F : Ball G) (no : ¬ Short G) : F.v 17 ≠ F.v 18 := separated F no [17,7,2,0,3,8,18] (by decide)
private theorem s17_34 (F : Ball G) (no : ¬ Short G) : F.v 17 ≠ F.v 34 := separated F no [17,7,16,34] (by decide)
private theorem s17_36 (F : Ball G) (no : ¬ Short G) : F.v 17 ≠ F.v 36 := separated F no [17,36] (by decide)
private theorem s18_19 (F : Ball G) (no : ¬ Short G) : F.v 18 ≠ F.v 19 := separated F no [18,8,19] (by decide)
private theorem s18_20 (F : Ball G) (no : ¬ Short G) : F.v 18 ≠ F.v 20 := separated F no [18,8,3,9,20] (by decide)
private theorem s18_21 (F : Ball G) (no : ¬ Short G) : F.v 18 ≠ F.v 21 := separated F no [18,8,3,9,21] (by decide)
private theorem s19_20 (F : Ball G) (no : ¬ Short G) : F.v 19 ≠ F.v 20 := separated F no [19,8,3,9,20] (by decide)
private theorem s19_21 (F : Ball G) (no : ¬ Short G) : F.v 19 ≠ F.v 21 := separated F no [19,8,3,9,21] (by decide)
private theorem s20_21 (F : Ball G) (no : ¬ Short G) : F.v 20 ≠ F.v 21 := separated F no [20,9,21] (by decide)
private theorem s22_23 (F : Ball G) (no : ¬ Short G) : F.v 22 ≠ F.v 23 := separated F no [22,10,23] (by decide)
private theorem s24_25 (F : Ball G) (no : ¬ Short G) : F.v 24 ≠ F.v 25 := separated F no [24,11,25] (by decide)
private theorem s26_27 (F : Ball G) (no : ¬ Short G) : F.v 26 ≠ F.v 27 := separated F no [26,12,27] (by decide)
private theorem s28_29 (F : Ball G) (no : ¬ Short G) : F.v 28 ≠ F.v 29 := separated F no [28,13,29] (by decide)
private theorem slot1 (F : Ball G)  (h1 : O.rank (F.v 0) < O.rank (F.v 1)) : F.v 1 ∈ O.later (F.v 0) :=
  O.covers _ _ (be1 F) h1
private theorem slot2 (F : Ball G)  (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : F.v 2 ∈ O.later (F.v 0) :=
  O.covers _ _ (be2 F) h2
private theorem slot3 (F : Ball G)  (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : F.v 3 ∈ O.later (F.v 0) :=
  O.covers _ _ (be3 F) h3
private theorem slot4 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) : F.v 4 ∈ O.later (F.v 0) :=
  liftOne O (be1 F) (be4 F) l1 h4
private theorem slot5 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : F.v 5 ∈ O.later (F.v 0) :=
  liftOne O (be1 F) (be5 F) l1 h5
private theorem slot6 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : F.v 6 ∈ O.later (F.v 0) :=
  liftOne O (be2 F) (be6 F) l2 h6
private theorem slot7 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : F.v 7 ∈ O.later (F.v 0) :=
  liftOne O (be2 F) (be7 F) l2 h7
private theorem slot8 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : F.v 8 ∈ O.later (F.v 0) :=
  liftOne O (be3 F) (be8 F) l3 h8
private theorem slot9 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : F.v 9 ∈ O.later (F.v 0) :=
  liftOne O (be3 F) (be9 F) l3 h9
private theorem slot10 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : F.v 10 ∈ O.later (F.v 0) :=
  liftTwo O (be1 F) (be4 F) (be10 F) l1 l4 h10
private theorem slot11 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : F.v 11 ∈ O.later (F.v 0) :=
  liftTwo O (be1 F) (be4 F) (be11 F) l1 l4 h11
private theorem slot12 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : F.v 12 ∈ O.later (F.v 0) :=
  liftTwo O (be1 F) (be5 F) (be12 F) l1 l5 h12
private theorem slot13 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : F.v 13 ∈ O.later (F.v 0) :=
  liftTwo O (be1 F) (be5 F) (be13 F) l1 l5 h13
private theorem slot14 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : F.v 14 ∈ O.later (F.v 0) :=
  liftTwo O (be2 F) (be6 F) (be14 F) l2 l6 h14
private theorem slot15 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h15 : O.rank (F.v 0) < O.rank (F.v 15)) : F.v 15 ∈ O.later (F.v 0) :=
  liftTwo O (be2 F) (be6 F) (be15 F) l2 l6 h15
private theorem slot16 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : F.v 16 ∈ O.later (F.v 0) :=
  liftTwo O (be2 F) (be7 F) (be16 F) l2 l7 h16
private theorem slot17 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h17 : O.rank (F.v 0) < O.rank (F.v 17)) : F.v 17 ∈ O.later (F.v 0) :=
  liftTwo O (be2 F) (be7 F) (be17 F) l2 l7 h17
private theorem slot18 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h18 : O.rank (F.v 0) < O.rank (F.v 18)) : F.v 18 ∈ O.later (F.v 0) :=
  liftTwo O (be3 F) (be8 F) (be18 F) l3 l8 h18
private theorem slot19 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h19 : O.rank (F.v 0) < O.rank (F.v 19)) : F.v 19 ∈ O.later (F.v 0) :=
  liftTwo O (be3 F) (be8 F) (be19 F) l3 l8 h19
private theorem slot20 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h20 : O.rank (F.v 0) < O.rank (F.v 20)) : F.v 20 ∈ O.later (F.v 0) :=
  liftTwo O (be3 F) (be9 F) (be20 F) l3 l9 h20
private theorem slot21 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h21 : O.rank (F.v 0) < O.rank (F.v 21)) : F.v 21 ∈ O.later (F.v 0) :=
  liftTwo O (be3 F) (be9 F) (be21 F) l3 l9 h21
private theorem slot22 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h22 : O.rank (F.v 0) < O.rank (F.v 22)) : F.v 22 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be4 F) (be10 F) (be22 F) l1 l4 l10 h22
private theorem slot23 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h23 : O.rank (F.v 0) < O.rank (F.v 23)) : F.v 23 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be4 F) (be10 F) (be23 F) l1 l4 l10 h23
private theorem slot24 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h24 : O.rank (F.v 0) < O.rank (F.v 24)) : F.v 24 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be4 F) (be11 F) (be24 F) l1 l4 l11 h24
private theorem slot25 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h25 : O.rank (F.v 0) < O.rank (F.v 25)) : F.v 25 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be4 F) (be11 F) (be25 F) l1 l4 l11 h25
private theorem slot26 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h26 : O.rank (F.v 0) < O.rank (F.v 26)) : F.v 26 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be5 F) (be12 F) (be26 F) l1 l5 l12 h26
private theorem slot27 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h27 : O.rank (F.v 0) < O.rank (F.v 27)) : F.v 27 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be5 F) (be12 F) (be27 F) l1 l5 l12 h27
private theorem slot28 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h28 : O.rank (F.v 0) < O.rank (F.v 28)) : F.v 28 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be5 F) (be13 F) (be28 F) l1 l5 l13 h28
private theorem slot29 (F : Ball G) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h29 : O.rank (F.v 0) < O.rank (F.v 29)) : F.v 29 ∈ O.later (F.v 0) :=
  liftThree O (be1 F) (be5 F) (be13 F) (be29 F) l1 l5 l13 h29
private theorem slot30 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h30 : O.rank (F.v 0) < O.rank (F.v 30)) : F.v 30 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be6 F) (be14 F) (be30 F) l2 l6 l14 h30
private theorem slot31 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h31 : O.rank (F.v 0) < O.rank (F.v 31)) : F.v 31 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be6 F) (be14 F) (be31 F) l2 l6 l14 h31
private theorem slot32 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l15 : O.rank (F.v 15) < O.rank (F.v 0)) (h32 : O.rank (F.v 0) < O.rank (F.v 32)) : F.v 32 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be6 F) (be15 F) (be32 F) l2 l6 l15 h32
private theorem slot33 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l15 : O.rank (F.v 15) < O.rank (F.v 0)) (h33 : O.rank (F.v 0) < O.rank (F.v 33)) : F.v 33 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be6 F) (be15 F) (be33 F) l2 l6 l15 h33
private theorem slot34 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h34 : O.rank (F.v 0) < O.rank (F.v 34)) : F.v 34 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be7 F) (be16 F) (be34 F) l2 l7 l16 h34
private theorem slot35 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h35 : O.rank (F.v 0) < O.rank (F.v 35)) : F.v 35 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be7 F) (be16 F) (be35 F) l2 l7 l16 h35
private theorem slot36 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l17 : O.rank (F.v 17) < O.rank (F.v 0)) (h36 : O.rank (F.v 0) < O.rank (F.v 36)) : F.v 36 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be7 F) (be17 F) (be36 F) l2 l7 l17 h36
private theorem slot37 (F : Ball G) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l17 : O.rank (F.v 17) < O.rank (F.v 0)) (h37 : O.rank (F.v 0) < O.rank (F.v 37)) : F.v 37 ∈ O.later (F.v 0) :=
  liftThree O (be2 F) (be7 F) (be17 F) (be37 F) l2 l7 l17 h37
private theorem slot38 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l18 : O.rank (F.v 18) < O.rank (F.v 0)) (h38 : O.rank (F.v 0) < O.rank (F.v 38)) : F.v 38 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be8 F) (be18 F) (be38 F) l3 l8 l18 h38
private theorem slot39 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l18 : O.rank (F.v 18) < O.rank (F.v 0)) (h39 : O.rank (F.v 0) < O.rank (F.v 39)) : F.v 39 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be8 F) (be18 F) (be39 F) l3 l8 l18 h39
private theorem slot40 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l19 : O.rank (F.v 19) < O.rank (F.v 0)) (h40 : O.rank (F.v 0) < O.rank (F.v 40)) : F.v 40 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be8 F) (be19 F) (be40 F) l3 l8 l19 h40
private theorem slot41 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l19 : O.rank (F.v 19) < O.rank (F.v 0)) (h41 : O.rank (F.v 0) < O.rank (F.v 41)) : F.v 41 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be8 F) (be19 F) (be41 F) l3 l8 l19 h41
private theorem slot42 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l20 : O.rank (F.v 20) < O.rank (F.v 0)) (h42 : O.rank (F.v 0) < O.rank (F.v 42)) : F.v 42 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be9 F) (be20 F) (be42 F) l3 l9 l20 h42
private theorem slot43 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l20 : O.rank (F.v 20) < O.rank (F.v 0)) (h43 : O.rank (F.v 0) < O.rank (F.v 43)) : F.v 43 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be9 F) (be20 F) (be43 F) l3 l9 l20 h43
private theorem slot44 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l21 : O.rank (F.v 21) < O.rank (F.v 0)) (h44 : O.rank (F.v 0) < O.rank (F.v 44)) : F.v 44 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be9 F) (be21 F) (be44 F) l3 l9 l21 h44
private theorem slot45 (F : Ball G) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l21 : O.rank (F.v 21) < O.rank (F.v 0)) (h45 : O.rank (F.v 0) < O.rank (F.v 45)) : F.v 45 ∈ O.later (F.v 0) :=
  liftThree O (be3 F) (be9 F) (be21 F) (be45 F) l3 l9 l21 h45
set_option linter.unusedVariables false in
private theorem case0aaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0))  : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m11 := slot11 O F l1 l4 h11
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 11)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_11 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s11_14 F no),(s11_15 F no),(s11_16 F no),(s11_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case0aaabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m11 := slot11 O F l1 l4 h11
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 11)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_11 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s7_11 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s11_18 F no),(s11_19 F no),(s11_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case0aaabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_9 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s9_11 F no),(s9_22 F no),(s9_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0aaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case0aaabaa O F no none l1 l2 l3 l4 l6 l8 l9 l10 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case0aaabab O F no none l1 l2 l3 l4 l6 l8 l10 h7 h9
set_option linter.unusedVariables false in
private theorem case0aaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_8 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s8_11 F no),(s8_22 F no),(s8_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0aaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case0aaaba O F no none l1 l2 l3 l4 l6 l8 l10 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case0aaabb O F no none l1 l2 l3 l4 l6 l10 h7 h8
set_option linter.unusedVariables false in
private theorem case0aaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0))  : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case0aaaa O F no none l1 l2 l3 l4 l6 l7 l10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case0aaab O F no none l1 l2 l3 l4 l6 l10 h7
set_option linter.unusedVariables false in
private theorem case0aabaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m11 := slot11 O F l1 l4 h11
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 11)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_11 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s6_11 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s11_18 F no),(s11_19 F no),(s11_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case0aabaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_9 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s9_11 F no),(s9_22 F no),(s9_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0aabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case0aabaaa O F no none l1 l2 l3 l4 l7 l8 l9 l10 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case0aabaab O F no none l1 l2 l3 l4 l7 l8 l10 h6 h9
set_option linter.unusedVariables false in
private theorem case0aabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_8 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s8_11 F no),(s8_22 F no),(s8_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0aaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case0aabaa O F no none l1 l2 l3 l4 l7 l8 l10 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case0aabab O F no none l1 l2 l3 l4 l7 l10 h6 h8
set_option linter.unusedVariables false in
private theorem case0aabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_7 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0aab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case0aaba O F no none l1 l2 l3 l4 l7 l10 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case0aabb O F no none l1 l2 l3 l4 l10 h6 h7
set_option linter.unusedVariables false in
private theorem case0aa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0))  : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case0aaa O F no none l1 l2 l3 l4 l6 l10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case0aab O F no none l1 l2 l3 l4 l10 h6
set_option linter.unusedVariables false in
private theorem case0abaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m11 := slot11 O F l1 l4 h11
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 11)) (d:=(F.v 14)) (e:=(F.v 15)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_11 F no),(s3_14 F no),(s3_15 F no),(s3_16 F no),(s5_11 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s11_14 F no),(s11_15 F no),(s11_16 F no),(s14_15 F no),(s14_16 F no),(s15_16 F no)])
set_option linter.unusedVariables false in
private theorem case0abab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_7 F no),(s3_11 F no),(s3_22 F no),(s3_23 F no),(s5_7 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0aba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case0abaa O F no none l1 l2 l4 l6 l7 l10 h3
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case0abab O F no none l1 l2 l4 l6 l10 h3 h7
set_option linter.unusedVariables false in
private theorem case0abb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_11 F no),(s3_22 F no),(s3_23 F no),(s5_6 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0ab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case0aba O F no none l1 l2 l4 l6 l10 h3
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case0abb O F no none l1 l2 l4 l10 h3 h6
set_option linter.unusedVariables false in
private theorem case0a (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0))  : False := by
  by_cases l3 : O.rank (F.v 3) < O.rank (F.v 0)
  · exact case0aa O F no none l1 l2 l3 l4 l10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 3) := fun eq => (s0_3 F no) (O.distinguish eq)
    have h3 : O.rank (F.v 0) < O.rank (F.v 3) := by omega
    exact case0ab O F no none l1 l2 l4 l10 h3
set_option linter.unusedVariables false in
private theorem case0baaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m2 := slot2 O F  h2
  have m5 := slot5 O F l1 h5
  have m11 := slot11 O F l1 l4 h11
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 5)) (c:=(F.v 11)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_5 F no),(s2_11 F no),(s2_18 F no),(s2_19 F no),(s2_20 F no),(s5_11 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s11_18 F no),(s11_19 F no),(s11_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case0baab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m2 := slot2 O F  h2
  have m5 := slot5 O F l1 h5
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 5)) (c:=(F.v 9)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_5 F no),(s2_9 F no),(s2_11 F no),(s2_22 F no),(s2_23 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s9_11 F no),(s9_22 F no),(s9_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0baa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case0baaa O F no none l1 l3 l4 l8 l9 l10 h2
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case0baab O F no none l1 l3 l4 l8 l10 h2 h9
set_option linter.unusedVariables false in
private theorem case0bab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m2 := slot2 O F  h2
  have m5 := slot5 O F l1 h5
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 5)) (c:=(F.v 8)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_5 F no),(s2_8 F no),(s2_11 F no),(s2_22 F no),(s2_23 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s8_11 F no),(s8_22 F no),(s8_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0ba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case0baa O F no none l1 l3 l4 l8 l10 h2
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case0bab O F no none l1 l3 l4 l10 h2 h8
set_option linter.unusedVariables false in
private theorem case0bb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by
    have neq : O.rank (F.v 5) ≠ O.rank (F.v 0) := fun eq => (s0_5 F no).symm (O.distinguish eq)
    by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
    · exact (none (F.v 10) (F.v 4) (F.v 1) (F.v 5) (by simp [(s4_10 F no).symm,(s1_10 F no).symm,(s5_10 F no).symm,(s1_4 F no).symm,(s4_5 F no),(s1_5 F no)]) (.inl ⟨(flip (be10 F)),(flip (be4 F)),(be5 F)⟩) l10 l4 l1 l5).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m2 := slot2 O F  h2
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 3)) (c:=(F.v 5)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_3 F no),(s2_5 F no),(s2_11 F no),(s2_22 F no),(s2_23 F no),(s3_5 F no),(s3_11 F no),(s3_22 F no),(s3_23 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case0b (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  by_cases l3 : O.rank (F.v 3) < O.rank (F.v 0)
  · exact case0ba O F no none l1 l3 l4 l10 h2
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 3) := fun eq => (s0_3 F no) (O.distinguish eq)
    have h3 : O.rank (F.v 0) < O.rank (F.v 3) := by omega
    exact case0bb O F no none l1 l4 l10 h2 h3
set_option linter.unusedVariables false in
private theorem case0 (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0))  : False := by
  by_cases l2 : O.rank (F.v 2) < O.rank (F.v 0)
  · exact case0a O F no none l1 l2 l4 l10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 2) := fun eq => (s0_2 F no) (O.distinguish eq)
    have h2 : O.rank (F.v 0) < O.rank (F.v 2) := by omega
    exact case0b O F no none l1 l4 l10 h2
set_option linter.unusedVariables false in
private theorem case1aaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0))  : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 10)) (b:=(F.v 11)) (c:=(F.v 12)) (d:=(F.v 13)) (e:=(F.v 14)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_14 F no),(s10_15 F no),(s11_12 F no),(s11_13 F no),(s11_14 F no),(s11_15 F no),(s12_13 F no),(s12_14 F no),(s12_15 F no),(s13_14 F no),(s13_15 F no),(s14_15 F no)])
set_option linter.unusedVariables false in
private theorem case1aaabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s7_18 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_18 F no),(s11_12 F no),(s11_13 F no),(s11_18 F no),(s12_13 F no),(s12_18 F no),(s13_18 F no)])
set_option linter.unusedVariables false in
private theorem case1aaabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 9)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_9 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s9_10 F no),(s9_11 F no),(s9_12 F no),(s9_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case1aaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1aaabaa O F no none l1 l2 l3 l4 l5 l6 l8 l9 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1aaabab O F no none l1 l2 l3 l4 l5 l6 l8 h7 h9
set_option linter.unusedVariables false in
private theorem case1aaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 8)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_8 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s8_10 F no),(s8_11 F no),(s8_12 F no),(s8_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case1aaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case1aaaba O F no none l1 l2 l3 l4 l5 l6 l8 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case1aaabb O F no none l1 l2 l3 l4 l5 l6 h7 h8
set_option linter.unusedVariables false in
private theorem case1aaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0))  : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case1aaaa O F no none l1 l2 l3 l4 l5 l6 l7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case1aaab O F no none l1 l2 l3 l4 l5 l6 h7
set_option linter.unusedVariables false in
private theorem case1aabaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s6_18 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_18 F no),(s11_12 F no),(s11_13 F no),(s11_18 F no),(s12_13 F no),(s12_18 F no),(s13_18 F no)])
set_option linter.unusedVariables false in
private theorem case1aabaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 9)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_9 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s9_10 F no),(s9_11 F no),(s9_12 F no),(s9_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case1aabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1aabaaa O F no none l1 l2 l3 l4 l5 l7 l8 l9 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1aabaab O F no none l1 l2 l3 l4 l5 l7 l8 h6 h9
set_option linter.unusedVariables false in
private theorem case1aabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 8)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_8 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s8_10 F no),(s8_11 F no),(s8_12 F no),(s8_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case1aaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case1aabaa O F no none l1 l2 l3 l4 l5 l7 l8 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case1aabab O F no none l1 l2 l3 l4 l5 l7 h6 h8
set_option linter.unusedVariables false in
private theorem case1aabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 7)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_7 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case1aab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case1aaba O F no none l1 l2 l3 l4 l5 l7 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case1aabb O F no none l1 l2 l3 l4 l5 h6 h7
set_option linter.unusedVariables false in
private theorem case1aa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0))  : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case1aaa O F no none l1 l2 l3 l4 l5 l6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case1aab O F no none l1 l2 l3 l4 l5 h6
set_option linter.unusedVariables false in
private theorem case1abaaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 14)) (c:=(F.v 15)) (d:=(F.v 16)) (e:=(F.v 17)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s5_18 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s14_18 F no),(s15_16 F no),(s15_17 F no),(s15_18 F no),(s16_17 F no),(s16_18 F no),(s17_18 F no)])
set_option linter.unusedVariables false in
private theorem case1abaaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m9 := slot9 O F l3 h9
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 9)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_9 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s9_14 F no),(s9_15 F no),(s9_16 F no),(s9_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case1abaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1abaaaa O F no none l1 l2 l3 l4 l6 l7 l8 l9 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1abaaab O F no none l1 l2 l3 l4 l6 l7 l8 h5 h9
set_option linter.unusedVariables false in
private theorem case1abaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m8 := slot8 O F l3 h8
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 8)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_8 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s8_14 F no),(s8_15 F no),(s8_16 F no),(s8_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case1abaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case1abaaa O F no none l1 l2 l3 l4 l6 l7 l8 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case1abaab O F no none l1 l2 l3 l4 l6 l7 h5 h8
set_option linter.unusedVariables false in
private theorem case1ababaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have h21 : O.rank (F.v 0) < O.rank (F.v 21) := by
    have neq : O.rank (F.v 21) ≠ O.rank (F.v 0) := fun eq => (s0_21 F no).symm (O.distinguish eq)
    by_cases l21 : O.rank (F.v 21) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 21) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_21 F no),(s3_9 F no),(s3_21 F no),(s9_21 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be21 F)⟩) l8 l3 l9 l21).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  have m21 := slot21 O F l3 l9 h21
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 18)) (d:=(F.v 19)) (e:=(F.v 20)) (f:=(F.v 21))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s5_21 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s7_21 F no),(s18_19 F no),(s18_20 F no),(s18_21 F no),(s19_20 F no),(s19_21 F no),(s20_21 F no)])
set_option linter.unusedVariables false in
private theorem case1abababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_9 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s9_11 F no),(s9_22 F no),(s9_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case1abababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s7_9 F no),(s7_10 F no),(s7_24 F no),(s7_25 F no),(s9_10 F no),(s9_24 F no),(s9_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case1abababbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_15 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s7_15 F no),(s9_10 F no),(s9_11 F no),(s9_15 F no),(s10_11 F no),(s10_15 F no),(s11_15 F no)])
set_option linter.unusedVariables false in
private theorem case1abababbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_14 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s7_14 F no),(s9_10 F no),(s9_11 F no),(s9_14 F no),(s10_11 F no),(s10_14 F no),(s11_14 F no)])
set_option linter.unusedVariables false in
private theorem case1abababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case1abababbba O F no none l1 l2 l3 l4 l6 l8 l14 h5 h7 h9 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case1abababbbb O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9 h10 h11 h14
set_option linter.unusedVariables false in
private theorem case1abababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1abababba O F no none l1 l2 l3 l4 l6 l8 l11 h5 h7 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1abababbb O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case1ababab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1abababa O F no none l1 l2 l3 l4 l6 l8 l10 h5 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1abababb O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9 h10
set_option linter.unusedVariables false in
private theorem case1ababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1ababaa O F no none l1 l2 l3 l4 l6 l8 l9 h5 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1ababab O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9
set_option linter.unusedVariables false in
private theorem case1ababbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_8 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s8_11 F no),(s8_22 F no),(s8_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case1ababbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s7_8 F no),(s7_10 F no),(s7_24 F no),(s7_25 F no),(s8_10 F no),(s8_24 F no),(s8_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case1ababbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_15 F no),(s7_8 F no),(s7_10 F no),(s7_11 F no),(s7_15 F no),(s8_10 F no),(s8_11 F no),(s8_15 F no),(s10_11 F no),(s10_15 F no),(s11_15 F no)])
set_option linter.unusedVariables false in
private theorem case1ababbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_14 F no),(s7_8 F no),(s7_10 F no),(s7_11 F no),(s7_14 F no),(s8_10 F no),(s8_11 F no),(s8_14 F no),(s10_11 F no),(s10_14 F no),(s11_14 F no)])
set_option linter.unusedVariables false in
private theorem case1ababbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case1ababbabba O F no none l1 l2 l3 l4 l6 l9 l14 h5 h7 h8 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case1ababbabbb O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8 h10 h11 h14
set_option linter.unusedVariables false in
private theorem case1ababbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1ababbaba O F no none l1 l2 l3 l4 l6 l9 l11 h5 h7 h8 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1ababbabb O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8 h10 h11
set_option linter.unusedVariables false in
private theorem case1ababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1ababbaa O F no none l1 l2 l3 l4 l6 l9 l10 h5 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1ababbab O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8 h10
set_option linter.unusedVariables false in
private theorem case1ababbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s7_8 F no),(s7_9 F no),(s7_11 F no),(s7_22 F no),(s8_9 F no),(s8_11 F no),(s8_22 F no),(s9_11 F no),(s9_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case1ababbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s7_8 F no),(s7_9 F no),(s7_10 F no),(s7_24 F no),(s8_9 F no),(s8_10 F no),(s8_24 F no),(s9_10 F no),(s9_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case1ababbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s7_8 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s8_9 F no),(s8_10 F no),(s8_11 F no),(s9_10 F no),(s9_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case1ababbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1ababbbba O F no none l1 l2 l3 l4 l6 l11 h5 h7 h8 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1ababbbbb O F no none l1 l2 l3 l4 l6 h5 h7 h8 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case1ababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1ababbba O F no none l1 l2 l3 l4 l6 l10 h5 h7 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1ababbbb O F no none l1 l2 l3 l4 l6 h5 h7 h8 h9 h10
set_option linter.unusedVariables false in
private theorem case1ababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1ababba O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1ababbb O F no none l1 l2 l3 l4 l6 h5 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case1abab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case1ababa O F no none l1 l2 l3 l4 l6 l8 h5 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case1ababb O F no none l1 l2 l3 l4 l6 h5 h7 h8
set_option linter.unusedVariables false in
private theorem case1aba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case1abaa O F no none l1 l2 l3 l4 l6 l7 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case1abab O F no none l1 l2 l3 l4 l6 h5 h7
set_option linter.unusedVariables false in
private theorem case1abbaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have h21 : O.rank (F.v 0) < O.rank (F.v 21) := by
    have neq : O.rank (F.v 21) ≠ O.rank (F.v 0) := fun eq => (s0_21 F no).symm (O.distinguish eq)
    by_cases l21 : O.rank (F.v 21) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 21) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_21 F no),(s3_9 F no),(s3_21 F no),(s9_21 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be21 F)⟩) l8 l3 l9 l21).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  have m21 := slot21 O F l3 l9 h21
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 18)) (d:=(F.v 19)) (e:=(F.v 20)) (f:=(F.v 21))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s5_21 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s6_21 F no),(s18_19 F no),(s18_20 F no),(s18_21 F no),(s19_20 F no),(s19_21 F no),(s20_21 F no)])
set_option linter.unusedVariables false in
private theorem case1abbaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_9 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s9_11 F no),(s9_22 F no),(s9_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case1abbaabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s6_9 F no),(s6_10 F no),(s6_24 F no),(s6_25 F no),(s9_10 F no),(s9_24 F no),(s9_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case1abbaabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_17 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s6_17 F no),(s9_10 F no),(s9_11 F no),(s9_17 F no),(s10_11 F no),(s10_17 F no),(s11_17 F no)])
set_option linter.unusedVariables false in
private theorem case1abbaabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_16 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s6_16 F no),(s9_10 F no),(s9_11 F no),(s9_16 F no),(s10_11 F no),(s10_16 F no),(s11_16 F no)])
set_option linter.unusedVariables false in
private theorem case1abbaabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case1abbaabbba O F no none l1 l2 l3 l4 l7 l8 l16 h5 h6 h9 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case1abbaabbbb O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9 h10 h11 h16
set_option linter.unusedVariables false in
private theorem case1abbaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1abbaabba O F no none l1 l2 l3 l4 l7 l8 l11 h5 h6 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1abbaabbb O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case1abbaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1abbaaba O F no none l1 l2 l3 l4 l7 l8 l10 h5 h6 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1abbaabb O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9 h10
set_option linter.unusedVariables false in
private theorem case1abbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1abbaaa O F no none l1 l2 l3 l4 l7 l8 l9 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1abbaab O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9
set_option linter.unusedVariables false in
private theorem case1abbabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_8 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s8_11 F no),(s8_22 F no),(s8_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case1abbababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s6_8 F no),(s6_10 F no),(s6_24 F no),(s6_25 F no),(s8_10 F no),(s8_24 F no),(s8_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case1abbababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_17 F no),(s6_8 F no),(s6_10 F no),(s6_11 F no),(s6_17 F no),(s8_10 F no),(s8_11 F no),(s8_17 F no),(s10_11 F no),(s10_17 F no),(s11_17 F no)])
set_option linter.unusedVariables false in
private theorem case1abbababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_16 F no),(s6_8 F no),(s6_10 F no),(s6_11 F no),(s6_16 F no),(s8_10 F no),(s8_11 F no),(s8_16 F no),(s10_11 F no),(s10_16 F no),(s11_16 F no)])
set_option linter.unusedVariables false in
private theorem case1abbababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case1abbababba O F no none l1 l2 l3 l4 l7 l9 l16 h5 h6 h8 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case1abbababbb O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8 h10 h11 h16
set_option linter.unusedVariables false in
private theorem case1abbabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1abbababa O F no none l1 l2 l3 l4 l7 l9 l11 h5 h6 h8 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1abbababb O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8 h10 h11
set_option linter.unusedVariables false in
private theorem case1abbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1abbabaa O F no none l1 l2 l3 l4 l7 l9 l10 h5 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1abbabab O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8 h10
set_option linter.unusedVariables false in
private theorem case1abbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s6_8 F no),(s6_9 F no),(s6_11 F no),(s6_22 F no),(s8_9 F no),(s8_11 F no),(s8_22 F no),(s9_11 F no),(s9_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case1abbabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s6_8 F no),(s6_9 F no),(s6_10 F no),(s6_24 F no),(s8_9 F no),(s8_10 F no),(s8_24 F no),(s9_10 F no),(s9_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case1abbabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s6_8 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s8_9 F no),(s8_10 F no),(s8_11 F no),(s9_10 F no),(s9_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case1abbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1abbabbba O F no none l1 l2 l3 l4 l7 l11 h5 h6 h8 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1abbabbbb O F no none l1 l2 l3 l4 l7 h5 h6 h8 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case1abbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1abbabba O F no none l1 l2 l3 l4 l7 l10 h5 h6 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1abbabbb O F no none l1 l2 l3 l4 l7 h5 h6 h8 h9 h10
set_option linter.unusedVariables false in
private theorem case1abbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1abbaba O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1abbabb O F no none l1 l2 l3 l4 l7 h5 h6 h8 h9
set_option linter.unusedVariables false in
private theorem case1abba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case1abbaa O F no none l1 l2 l3 l4 l7 l8 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case1abbab O F no none l1 l2 l3 l4 l7 h5 h6 h8
set_option linter.unusedVariables false in
private theorem case1abbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s6_7 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s6_7 F no),(s6_9 F no),(s6_11 F no),(s6_22 F no),(s7_9 F no),(s7_11 F no),(s7_22 F no),(s9_11 F no),(s9_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s6_7 F no),(s6_9 F no),(s6_10 F no),(s6_24 F no),(s7_9 F no),(s7_10 F no),(s7_24 F no),(s9_10 F no),(s9_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s6_7 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s9_10 F no),(s9_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1abbbabba O F no none l1 l2 l3 l4 l8 l11 h5 h6 h7 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1abbbabbb O F no none l1 l2 l3 l4 l8 h5 h6 h7 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case1abbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1abbbaba O F no none l1 l2 l3 l4 l8 l10 h5 h6 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1abbbabb O F no none l1 l2 l3 l4 l8 h5 h6 h7 h9 h10
set_option linter.unusedVariables false in
private theorem case1abbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1abbbaa O F no none l1 l2 l3 l4 l8 l9 h5 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1abbbab O F no none l1 l2 l3 l4 l8 h5 h6 h7 h9
set_option linter.unusedVariables false in
private theorem case1abbbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s6_7 F no),(s6_8 F no),(s6_11 F no),(s6_22 F no),(s7_8 F no),(s7_11 F no),(s7_22 F no),(s8_11 F no),(s8_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_24 F no),(s6_7 F no),(s6_8 F no),(s6_10 F no),(s6_24 F no),(s7_8 F no),(s7_10 F no),(s7_24 F no),(s8_10 F no),(s8_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s6_7 F no),(s6_8 F no),(s6_10 F no),(s6_11 F no),(s7_8 F no),(s7_10 F no),(s7_11 F no),(s8_10 F no),(s8_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1abbbbaba O F no none l1 l2 l3 l4 l9 l11 h5 h6 h7 h8 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1abbbbabb O F no none l1 l2 l3 l4 l9 h5 h6 h7 h8 h10 h11
set_option linter.unusedVariables false in
private theorem case1abbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1abbbbaa O F no none l1 l2 l3 l4 l9 l10 h5 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1abbbbab O F no none l1 l2 l3 l4 l9 h5 h6 h7 h8 h10
set_option linter.unusedVariables false in
private theorem case1abbbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_11 F no),(s6_7 F no),(s6_8 F no),(s6_9 F no),(s6_11 F no),(s7_8 F no),(s7_9 F no),(s7_11 F no),(s8_9 F no),(s8_11 F no),(s9_11 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 10))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s6_7 F no),(s6_8 F no),(s6_9 F no),(s6_10 F no),(s7_8 F no),(s7_9 F no),(s7_10 F no),(s8_9 F no),(s8_10 F no),(s9_10 F no)])
set_option linter.unusedVariables false in
private theorem case1abbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1abbbbba O F no none l1 l2 l3 l4 l10 h5 h6 h7 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1abbbbbb O F no none l1 l2 l3 l4 h5 h6 h7 h8 h9 h10
set_option linter.unusedVariables false in
private theorem case1abbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case1abbbba O F no none l1 l2 l3 l4 l9 h5 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case1abbbbb O F no none l1 l2 l3 l4 h5 h6 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case1abbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case1abbba O F no none l1 l2 l3 l4 l8 h5 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case1abbbb O F no none l1 l2 l3 l4 h5 h6 h7 h8
set_option linter.unusedVariables false in
private theorem case1abb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case1abba O F no none l1 l2 l3 l4 l7 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case1abbb O F no none l1 l2 l3 l4 h5 h6 h7
set_option linter.unusedVariables false in
private theorem case1ab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case1aba O F no none l1 l2 l3 l4 l6 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case1abb O F no none l1 l2 l3 l4 h5 h6
set_option linter.unusedVariables false in
private theorem case1a (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0))  : False := by
  by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
  · exact case1aa O F no none l1 l2 l3 l4 l5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 5) := fun eq => (s0_5 F no) (O.distinguish eq)
    have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by omega
    exact case1ab O F no none l1 l2 l3 l4 h5
set_option linter.unusedVariables false in
private theorem case1baaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have m3 := slot3 O F  h3
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_10 F no),(s3_11 F no),(s3_12 F no),(s3_13 F no),(s3_14 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_14 F no),(s11_12 F no),(s11_13 F no),(s11_14 F no),(s12_13 F no),(s12_14 F no),(s13_14 F no)])
set_option linter.unusedVariables false in
private theorem case1baab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m3 := slot3 O F  h3
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 7)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_7 F no),(s3_10 F no),(s3_11 F no),(s3_12 F no),(s3_13 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case1baa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case1baaa O F no none l1 l2 l4 l5 l6 l7 h3
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case1baab O F no none l1 l2 l4 l5 l6 h3 h7
set_option linter.unusedVariables false in
private theorem case1bab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m3 := slot3 O F  h3
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 6)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_6 F no),(s3_10 F no),(s3_11 F no),(s3_12 F no),(s3_13 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case1ba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case1baa O F no none l1 l2 l4 l5 l6 h3
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case1bab O F no none l1 l2 l4 l5 h3 h6
set_option linter.unusedVariables false in
private theorem case1bbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_14 F no),(s3_15 F no),(s3_16 F no),(s3_17 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case1bbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_7 F no),(s3_11 F no),(s3_22 F no),(s3_23 F no),(s5_7 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case1bbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_7 F no),(s3_10 F no),(s3_24 F no),(s3_25 F no),(s5_7 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s7_10 F no),(s7_24 F no),(s7_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case1bbabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_7 F no),(s3_10 F no),(s3_11 F no),(s3_15 F no),(s5_7 F no),(s5_10 F no),(s5_11 F no),(s5_15 F no),(s7_10 F no),(s7_11 F no),(s7_15 F no),(s10_11 F no),(s10_15 F no),(s11_15 F no)])
set_option linter.unusedVariables false in
private theorem case1bbabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_7 F no),(s3_10 F no),(s3_11 F no),(s3_14 F no),(s5_7 F no),(s5_10 F no),(s5_11 F no),(s5_14 F no),(s7_10 F no),(s7_11 F no),(s7_14 F no),(s10_11 F no),(s10_14 F no),(s11_14 F no)])
set_option linter.unusedVariables false in
private theorem case1bbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case1bbabbba O F no none l1 l2 l4 l6 l14 h3 h5 h7 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case1bbabbbb O F no none l1 l2 l4 l6 h3 h5 h7 h10 h11 h14
set_option linter.unusedVariables false in
private theorem case1bbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1bbabba O F no none l1 l2 l4 l6 l11 h3 h5 h7 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1bbabbb O F no none l1 l2 l4 l6 h3 h5 h7 h10 h11
set_option linter.unusedVariables false in
private theorem case1bbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1bbaba O F no none l1 l2 l4 l6 l10 h3 h5 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1bbabb O F no none l1 l2 l4 l6 h3 h5 h7 h10
set_option linter.unusedVariables false in
private theorem case1bba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case1bbaa O F no none l1 l2 l4 l6 l7 h3 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case1bbab O F no none l1 l2 l4 l6 h3 h5 h7
set_option linter.unusedVariables false in
private theorem case1bbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_11 F no),(s3_22 F no),(s3_23 F no),(s5_6 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case1bbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_10 F no),(s3_24 F no),(s3_25 F no),(s5_6 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s6_10 F no),(s6_24 F no),(s6_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case1bbbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_10 F no),(s3_11 F no),(s3_17 F no),(s5_6 F no),(s5_10 F no),(s5_11 F no),(s5_17 F no),(s6_10 F no),(s6_11 F no),(s6_17 F no),(s10_11 F no),(s10_17 F no),(s11_17 F no)])
set_option linter.unusedVariables false in
private theorem case1bbbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_10 F no),(s3_11 F no),(s3_16 F no),(s5_6 F no),(s5_10 F no),(s5_11 F no),(s5_16 F no),(s6_10 F no),(s6_11 F no),(s6_16 F no),(s10_11 F no),(s10_16 F no),(s11_16 F no)])
set_option linter.unusedVariables false in
private theorem case1bbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case1bbbabba O F no none l1 l2 l4 l7 l16 h3 h5 h6 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case1bbbabbb O F no none l1 l2 l4 l7 h3 h5 h6 h10 h11 h16
set_option linter.unusedVariables false in
private theorem case1bbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1bbbaba O F no none l1 l2 l4 l7 l11 h3 h5 h6 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1bbbabb O F no none l1 l2 l4 l7 h3 h5 h6 h10 h11
set_option linter.unusedVariables false in
private theorem case1bbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1bbbaa O F no none l1 l2 l4 l7 l10 h3 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1bbbab O F no none l1 l2 l4 l7 h3 h5 h6 h10
set_option linter.unusedVariables false in
private theorem case1bbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_7 F no),(s3_11 F no),(s3_22 F no),(s5_6 F no),(s5_7 F no),(s5_11 F no),(s5_22 F no),(s6_7 F no),(s6_11 F no),(s6_22 F no),(s7_11 F no),(s7_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case1bbbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_7 F no),(s3_10 F no),(s3_24 F no),(s5_6 F no),(s5_7 F no),(s5_10 F no),(s5_24 F no),(s6_7 F no),(s6_10 F no),(s6_24 F no),(s7_10 F no),(s7_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case1bbbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m3 := slot3 O F  h3
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_5 F no),(s3_6 F no),(s3_7 F no),(s3_10 F no),(s3_11 F no),(s5_6 F no),(s5_7 F no),(s5_10 F no),(s5_11 F no),(s6_7 F no),(s6_10 F no),(s6_11 F no),(s7_10 F no),(s7_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case1bbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case1bbbbba O F no none l1 l2 l4 l11 h3 h5 h6 h7 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case1bbbbbb O F no none l1 l2 l4 h3 h5 h6 h7 h10 h11
set_option linter.unusedVariables false in
private theorem case1bbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case1bbbba O F no none l1 l2 l4 l10 h3 h5 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case1bbbbb O F no none l1 l2 l4 h3 h5 h6 h7 h10
set_option linter.unusedVariables false in
private theorem case1bbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case1bbba O F no none l1 l2 l4 l7 h3 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case1bbbb O F no none l1 l2 l4 h3 h5 h6 h7
set_option linter.unusedVariables false in
private theorem case1bb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case1bba O F no none l1 l2 l4 l6 h3 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case1bbb O F no none l1 l2 l4 h3 h5 h6
set_option linter.unusedVariables false in
private theorem case1b (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
  · exact case1ba O F no none l1 l2 l4 l5 h3
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 5) := fun eq => (s0_5 F no) (O.distinguish eq)
    have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by omega
    exact case1bb O F no none l1 l2 l4 h3 h5
set_option linter.unusedVariables false in
private theorem case1 (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0))  : False := by
  by_cases l3 : O.rank (F.v 3) < O.rank (F.v 0)
  · exact case1a O F no none l1 l2 l3 l4
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 3) := fun eq => (s0_3 F no) (O.distinguish eq)
    have h3 : O.rank (F.v 0) < O.rank (F.v 3) := by omega
    exact case1b O F no none l1 l2 l4 h3
set_option linter.unusedVariables false in
private theorem case2aaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0))  : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 10)) (b:=(F.v 11)) (c:=(F.v 12)) (d:=(F.v 13)) (e:=(F.v 14)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_14 F no),(s10_15 F no),(s11_12 F no),(s11_13 F no),(s11_14 F no),(s11_15 F no),(s12_13 F no),(s12_14 F no),(s12_15 F no),(s13_14 F no),(s13_15 F no),(s14_15 F no)])
set_option linter.unusedVariables false in
private theorem case2aaabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s7_18 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_18 F no),(s11_12 F no),(s11_13 F no),(s11_18 F no),(s12_13 F no),(s12_18 F no),(s13_18 F no)])
set_option linter.unusedVariables false in
private theorem case2aaabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 9)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_9 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s9_10 F no),(s9_11 F no),(s9_12 F no),(s9_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2aaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2aaabaa O F no none l1 l2 l3 l4 l5 l6 l8 l9 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2aaabab O F no none l1 l2 l3 l4 l5 l6 l8 h7 h9
set_option linter.unusedVariables false in
private theorem case2aaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 8)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_8 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s8_10 F no),(s8_11 F no),(s8_12 F no),(s8_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2aaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2aaaba O F no none l1 l2 l3 l4 l5 l6 l8 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2aaabb O F no none l1 l2 l3 l4 l5 l6 h7 h8
set_option linter.unusedVariables false in
private theorem case2aaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0))  : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2aaaa O F no none l1 l2 l3 l4 l5 l6 l7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2aaab O F no none l1 l2 l3 l4 l5 l6 h7
set_option linter.unusedVariables false in
private theorem case2aabaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s6_18 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_18 F no),(s11_12 F no),(s11_13 F no),(s11_18 F no),(s12_13 F no),(s12_18 F no),(s13_18 F no)])
set_option linter.unusedVariables false in
private theorem case2aabaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 9)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_9 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s9_10 F no),(s9_11 F no),(s9_12 F no),(s9_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2aabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2aabaaa O F no none l1 l2 l3 l4 l5 l7 l8 l9 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2aabaab O F no none l1 l2 l3 l4 l5 l7 l8 h6 h9
set_option linter.unusedVariables false in
private theorem case2aabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 8)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_8 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s8_10 F no),(s8_11 F no),(s8_12 F no),(s8_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2aaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2aabaa O F no none l1 l2 l3 l4 l5 l7 l8 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2aabab O F no none l1 l2 l3 l4 l5 l7 h6 h8
set_option linter.unusedVariables false in
private theorem case2aabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 7)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_7 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2aab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2aaba O F no none l1 l2 l3 l4 l5 l7 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2aabb O F no none l1 l2 l3 l4 l5 h6 h7
set_option linter.unusedVariables false in
private theorem case2aa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0))  : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case2aaa O F no none l1 l2 l3 l4 l5 l6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case2aab O F no none l1 l2 l3 l4 l5 h6
set_option linter.unusedVariables false in
private theorem case2abaaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 14)) (c:=(F.v 15)) (d:=(F.v 16)) (e:=(F.v 17)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s5_18 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s14_18 F no),(s15_16 F no),(s15_17 F no),(s15_18 F no),(s16_17 F no),(s16_18 F no),(s17_18 F no)])
set_option linter.unusedVariables false in
private theorem case2abaaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m9 := slot9 O F l3 h9
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 9)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_9 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s9_14 F no),(s9_15 F no),(s9_16 F no),(s9_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case2abaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2abaaaa O F no none l1 l2 l3 l4 l6 l7 l8 l9 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2abaaab O F no none l1 l2 l3 l4 l6 l7 l8 h5 h9
set_option linter.unusedVariables false in
private theorem case2abaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m8 := slot8 O F l3 h8
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 8)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_8 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s8_14 F no),(s8_15 F no),(s8_16 F no),(s8_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case2abaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2abaaa O F no none l1 l2 l3 l4 l6 l7 l8 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2abaab O F no none l1 l2 l3 l4 l6 l7 h5 h8
set_option linter.unusedVariables false in
private theorem case2ababaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have h21 : O.rank (F.v 0) < O.rank (F.v 21) := by
    have neq : O.rank (F.v 21) ≠ O.rank (F.v 0) := fun eq => (s0_21 F no).symm (O.distinguish eq)
    by_cases l21 : O.rank (F.v 21) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 21) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_21 F no),(s3_9 F no),(s3_21 F no),(s9_21 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be21 F)⟩) l8 l3 l9 l21).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  have m21 := slot21 O F l3 l9 h21
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 18)) (d:=(F.v 19)) (e:=(F.v 20)) (f:=(F.v 21))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s5_21 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s7_21 F no),(s18_19 F no),(s18_20 F no),(s18_21 F no),(s19_20 F no),(s19_21 F no),(s20_21 F no)])
set_option linter.unusedVariables false in
private theorem case2abababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_9 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s9_11 F no),(s9_22 F no),(s9_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case2abababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s7_9 F no),(s7_10 F no),(s7_24 F no),(s7_25 F no),(s9_10 F no),(s9_24 F no),(s9_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case2abababbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_15 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s7_15 F no),(s9_10 F no),(s9_11 F no),(s9_15 F no),(s10_11 F no),(s10_15 F no),(s11_15 F no)])
set_option linter.unusedVariables false in
private theorem case2abababbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_14 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s7_14 F no),(s9_10 F no),(s9_11 F no),(s9_14 F no),(s10_11 F no),(s10_14 F no),(s11_14 F no)])
set_option linter.unusedVariables false in
private theorem case2abababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case2abababbba O F no none l1 l2 l3 l4 l6 l8 l14 h5 h7 h9 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case2abababbbb O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9 h10 h11 h14
set_option linter.unusedVariables false in
private theorem case2abababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2abababba O F no none l1 l2 l3 l4 l6 l8 l11 h5 h7 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2abababbb O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case2ababab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2abababa O F no none l1 l2 l3 l4 l6 l8 l10 h5 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2abababb O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9 h10
set_option linter.unusedVariables false in
private theorem case2ababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2ababaa O F no none l1 l2 l3 l4 l6 l8 l9 h5 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2ababab O F no none l1 l2 l3 l4 l6 l8 h5 h7 h9
set_option linter.unusedVariables false in
private theorem case2ababbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s7_8 F no),(s7_11 F no),(s7_22 F no),(s7_23 F no),(s8_11 F no),(s8_22 F no),(s8_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case2ababbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s7_8 F no),(s7_10 F no),(s7_24 F no),(s7_25 F no),(s8_10 F no),(s8_24 F no),(s8_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case2ababbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_15 F no),(s7_8 F no),(s7_10 F no),(s7_11 F no),(s7_15 F no),(s8_10 F no),(s8_11 F no),(s8_15 F no),(s10_11 F no),(s10_15 F no),(s11_15 F no)])
set_option linter.unusedVariables false in
private theorem case2ababbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_14 F no),(s7_8 F no),(s7_10 F no),(s7_11 F no),(s7_14 F no),(s8_10 F no),(s8_11 F no),(s8_14 F no),(s10_11 F no),(s10_14 F no),(s11_14 F no)])
set_option linter.unusedVariables false in
private theorem case2ababbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case2ababbabba O F no none l1 l2 l3 l4 l6 l9 l14 h5 h7 h8 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case2ababbabbb O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8 h10 h11 h14
set_option linter.unusedVariables false in
private theorem case2ababbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2ababbaba O F no none l1 l2 l3 l4 l6 l9 l11 h5 h7 h8 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2ababbabb O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8 h10 h11
set_option linter.unusedVariables false in
private theorem case2ababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2ababbaa O F no none l1 l2 l3 l4 l6 l9 l10 h5 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2ababbab O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8 h10
set_option linter.unusedVariables false in
private theorem case2ababbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s7_8 F no),(s7_9 F no),(s7_11 F no),(s7_22 F no),(s8_9 F no),(s8_11 F no),(s8_22 F no),(s9_11 F no),(s9_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case2ababbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s7_8 F no),(s7_9 F no),(s7_10 F no),(s7_24 F no),(s8_9 F no),(s8_10 F no),(s8_24 F no),(s9_10 F no),(s9_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case2ababbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s7_8 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s8_9 F no),(s8_10 F no),(s8_11 F no),(s9_10 F no),(s9_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case2ababbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2ababbbba O F no none l1 l2 l3 l4 l6 l11 h5 h7 h8 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2ababbbbb O F no none l1 l2 l3 l4 l6 h5 h7 h8 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case2ababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2ababbba O F no none l1 l2 l3 l4 l6 l10 h5 h7 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2ababbbb O F no none l1 l2 l3 l4 l6 h5 h7 h8 h9 h10
set_option linter.unusedVariables false in
private theorem case2ababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2ababba O F no none l1 l2 l3 l4 l6 l9 h5 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2ababbb O F no none l1 l2 l3 l4 l6 h5 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case2abab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2ababa O F no none l1 l2 l3 l4 l6 l8 h5 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2ababb O F no none l1 l2 l3 l4 l6 h5 h7 h8
set_option linter.unusedVariables false in
private theorem case2aba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2abaa O F no none l1 l2 l3 l4 l6 l7 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2abab O F no none l1 l2 l3 l4 l6 h5 h7
set_option linter.unusedVariables false in
private theorem case2abbaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have h21 : O.rank (F.v 0) < O.rank (F.v 21) := by
    have neq : O.rank (F.v 21) ≠ O.rank (F.v 0) := fun eq => (s0_21 F no).symm (O.distinguish eq)
    by_cases l21 : O.rank (F.v 21) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 21) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_21 F no),(s3_9 F no),(s3_21 F no),(s9_21 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be21 F)⟩) l8 l3 l9 l21).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  have m21 := slot21 O F l3 l9 h21
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 18)) (d:=(F.v 19)) (e:=(F.v 20)) (f:=(F.v 21))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s5_21 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s6_21 F no),(s18_19 F no),(s18_20 F no),(s18_21 F no),(s19_20 F no),(s19_21 F no),(s20_21 F no)])
set_option linter.unusedVariables false in
private theorem case2abbaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_9 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s9_11 F no),(s9_22 F no),(s9_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case2abbaabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s6_9 F no),(s6_10 F no),(s6_24 F no),(s6_25 F no),(s9_10 F no),(s9_24 F no),(s9_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case2abbaabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_17 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s6_17 F no),(s9_10 F no),(s9_11 F no),(s9_17 F no),(s10_11 F no),(s10_17 F no),(s11_17 F no)])
set_option linter.unusedVariables false in
private theorem case2abbaabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s5_16 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s6_16 F no),(s9_10 F no),(s9_11 F no),(s9_16 F no),(s10_11 F no),(s10_16 F no),(s11_16 F no)])
set_option linter.unusedVariables false in
private theorem case2abbaabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case2abbaabbba O F no none l1 l2 l3 l4 l7 l8 l16 h5 h6 h9 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case2abbaabbbb O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9 h10 h11 h16
set_option linter.unusedVariables false in
private theorem case2abbaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2abbaabba O F no none l1 l2 l3 l4 l7 l8 l11 h5 h6 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2abbaabbb O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case2abbaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2abbaaba O F no none l1 l2 l3 l4 l7 l8 l10 h5 h6 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2abbaabb O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9 h10
set_option linter.unusedVariables false in
private theorem case2abbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2abbaaa O F no none l1 l2 l3 l4 l7 l8 l9 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2abbaab O F no none l1 l2 l3 l4 l7 l8 h5 h6 h9
set_option linter.unusedVariables false in
private theorem case2abbabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have h23 : O.rank (F.v 0) < O.rank (F.v 23) := by
    have neq : O.rank (F.v 23) ≠ O.rank (F.v 0) := fun eq => (s0_23 F no).symm (O.distinguish eq)
    by_cases l23 : O.rank (F.v 23) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 23) (by simp [(s1_4 F no),(s1_10 F no),(s1_23 F no),(s4_10 F no),(s4_23 F no),(s10_23 F no)]) (.inl ⟨(be4 F),(be10 F),(be23 F)⟩) l1 l4 l10 l23).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  have m23 := slot23 O F l1 l4 l10 h23
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 11)) (e:=(F.v 22)) (f:=(F.v 23))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s5_23 F no),(s6_8 F no),(s6_11 F no),(s6_22 F no),(s6_23 F no),(s8_11 F no),(s8_22 F no),(s8_23 F no),(s11_22 F no),(s11_23 F no),(s22_23 F no)])
set_option linter.unusedVariables false in
private theorem case2abbababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have h25 : O.rank (F.v 0) < O.rank (F.v 25) := by
    have neq : O.rank (F.v 25) ≠ O.rank (F.v 0) := fun eq => (s0_25 F no).symm (O.distinguish eq)
    by_cases l25 : O.rank (F.v 25) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 25) (by simp [(s1_4 F no),(s1_11 F no),(s1_25 F no),(s4_11 F no),(s4_25 F no),(s11_25 F no)]) (.inl ⟨(be4 F),(be11 F),(be25 F)⟩) l1 l4 l11 l25).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  have m25 := slot25 O F l1 l4 l11 h25
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 24)) (f:=(F.v 25))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_10 F no),(s5_24 F no),(s5_25 F no),(s6_8 F no),(s6_10 F no),(s6_24 F no),(s6_25 F no),(s8_10 F no),(s8_24 F no),(s8_25 F no),(s10_24 F no),(s10_25 F no),(s24_25 F no)])
set_option linter.unusedVariables false in
private theorem case2abbababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_17 F no),(s6_8 F no),(s6_10 F no),(s6_11 F no),(s6_17 F no),(s8_10 F no),(s8_11 F no),(s8_17 F no),(s10_11 F no),(s10_17 F no),(s11_17 F no)])
set_option linter.unusedVariables false in
private theorem case2abbababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 10)) (e:=(F.v 11)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s5_16 F no),(s6_8 F no),(s6_10 F no),(s6_11 F no),(s6_16 F no),(s8_10 F no),(s8_11 F no),(s8_16 F no),(s10_11 F no),(s10_16 F no),(s11_16 F no)])
set_option linter.unusedVariables false in
private theorem case2abbababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case2abbababba O F no none l1 l2 l3 l4 l7 l9 l16 h5 h6 h8 h10 h11
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case2abbababbb O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8 h10 h11 h16
set_option linter.unusedVariables false in
private theorem case2abbabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2abbababa O F no none l1 l2 l3 l4 l7 l9 l11 h5 h6 h8 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2abbababb O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8 h10 h11
set_option linter.unusedVariables false in
private theorem case2abbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2abbabaa O F no none l1 l2 l3 l4 l7 l9 l10 h5 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2abbabab O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8 h10
set_option linter.unusedVariables false in
private theorem case2abbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s6_8 F no),(s6_9 F no),(s6_11 F no),(s6_22 F no),(s8_9 F no),(s8_11 F no),(s8_22 F no),(s9_11 F no),(s9_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case2abbabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s6_8 F no),(s6_9 F no),(s6_10 F no),(s6_24 F no),(s8_9 F no),(s8_10 F no),(s8_24 F no),(s9_10 F no),(s9_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case2abbabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s6_8 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s8_9 F no),(s8_10 F no),(s8_11 F no),(s9_10 F no),(s9_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case2abbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2abbabbba O F no none l1 l2 l3 l4 l7 l11 h5 h6 h8 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2abbabbbb O F no none l1 l2 l3 l4 l7 h5 h6 h8 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case2abbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2abbabba O F no none l1 l2 l3 l4 l7 l10 h5 h6 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2abbabbb O F no none l1 l2 l3 l4 l7 h5 h6 h8 h9 h10
set_option linter.unusedVariables false in
private theorem case2abbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2abbaba O F no none l1 l2 l3 l4 l7 l9 h5 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2abbabb O F no none l1 l2 l3 l4 l7 h5 h6 h8 h9
set_option linter.unusedVariables false in
private theorem case2abba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2abbaa O F no none l1 l2 l3 l4 l7 l8 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2abbab O F no none l1 l2 l3 l4 l7 h5 h6 h8
set_option linter.unusedVariables false in
private theorem case2abbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s6_7 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_11 F no),(s5_22 F no),(s6_7 F no),(s6_9 F no),(s6_11 F no),(s6_22 F no),(s7_9 F no),(s7_11 F no),(s7_22 F no),(s9_11 F no),(s9_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_24 F no),(s6_7 F no),(s6_9 F no),(s6_10 F no),(s6_24 F no),(s7_9 F no),(s7_10 F no),(s7_24 F no),(s9_10 F no),(s9_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_10 F no),(s5_11 F no),(s6_7 F no),(s6_9 F no),(s6_10 F no),(s6_11 F no),(s7_9 F no),(s7_10 F no),(s7_11 F no),(s9_10 F no),(s9_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2abbbabba O F no none l1 l2 l3 l4 l8 l11 h5 h6 h7 h9 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2abbbabbb O F no none l1 l2 l3 l4 l8 h5 h6 h7 h9 h10 h11
set_option linter.unusedVariables false in
private theorem case2abbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2abbbaba O F no none l1 l2 l3 l4 l8 l10 h5 h6 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2abbbabb O F no none l1 l2 l3 l4 l8 h5 h6 h7 h9 h10
set_option linter.unusedVariables false in
private theorem case2abbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2abbbaa O F no none l1 l2 l3 l4 l8 l9 h5 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2abbbab O F no none l1 l2 l3 l4 l8 h5 h6 h7 h9
set_option linter.unusedVariables false in
private theorem case2abbbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have h22 : O.rank (F.v 0) < O.rank (F.v 22) := by
    have neq : O.rank (F.v 22) ≠ O.rank (F.v 0) := fun eq => (s0_22 F no).symm (O.distinguish eq)
    by_cases l22 : O.rank (F.v 22) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 10) (F.v 22) (by simp [(s1_4 F no),(s1_10 F no),(s1_22 F no),(s4_10 F no),(s4_22 F no),(s10_22 F no)]) (.inl ⟨(be4 F),(be10 F),(be22 F)⟩) l1 l4 l10 l22).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m11 := slot11 O F l1 l4 h11
  have m22 := slot22 O F l1 l4 l10 h22
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 11)) (f:=(F.v 22))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_11 F no),(s5_22 F no),(s6_7 F no),(s6_8 F no),(s6_11 F no),(s6_22 F no),(s7_8 F no),(s7_11 F no),(s7_22 F no),(s8_11 F no),(s8_22 F no),(s11_22 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l11 : O.rank (F.v 11) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have h24 : O.rank (F.v 0) < O.rank (F.v 24) := by
    have neq : O.rank (F.v 24) ≠ O.rank (F.v 0) := fun eq => (s0_24 F no).symm (O.distinguish eq)
    by_cases l24 : O.rank (F.v 24) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 4) (F.v 11) (F.v 24) (by simp [(s1_4 F no),(s1_11 F no),(s1_24 F no),(s4_11 F no),(s4_24 F no),(s11_24 F no)]) (.inl ⟨(be4 F),(be11 F),(be24 F)⟩) l1 l4 l11 l24).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m24 := slot24 O F l1 l4 l11 h24
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 10)) (f:=(F.v 24))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_24 F no),(s6_7 F no),(s6_8 F no),(s6_10 F no),(s6_24 F no),(s7_8 F no),(s7_10 F no),(s7_24 F no),(s8_10 F no),(s8_24 F no),(s10_24 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) (h11 : O.rank (F.v 0) < O.rank (F.v 11)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 10)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_10 F no),(s5_11 F no),(s6_7 F no),(s6_8 F no),(s6_10 F no),(s6_11 F no),(s7_8 F no),(s7_10 F no),(s7_11 F no),(s8_10 F no),(s8_11 F no),(s10_11 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
  · exact case2abbbbaba O F no none l1 l2 l3 l4 l9 l11 h5 h6 h7 h8 h10
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 11) := fun eq => (s0_11 F no) (O.distinguish eq)
    have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by omega
    exact case2abbbbabb O F no none l1 l2 l3 l4 l9 h5 h6 h7 h8 h10 h11
set_option linter.unusedVariables false in
private theorem case2abbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2abbbbaa O F no none l1 l2 l3 l4 l9 l10 h5 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2abbbbab O F no none l1 l2 l3 l4 l9 h5 h6 h7 h8 h10
set_option linter.unusedVariables false in
private theorem case2abbbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l10 : O.rank (F.v 10) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 10) (F.v 11) (by simp [(s1_4 F no).symm,(s4_10 F no),(s4_11 F no),(s1_10 F no),(s1_11 F no),(s10_11 F no)]) (.inr ⟨(flip (be4 F)),(be10 F),(be11 F)⟩) l4 l1 l10 l11).elim
    · omega
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m11 := slot11 O F l1 l4 h11
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 11))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_11 F no),(s6_7 F no),(s6_8 F no),(s6_9 F no),(s6_11 F no),(s7_8 F no),(s7_9 F no),(s7_11 F no),(s8_9 F no),(s8_11 F no),(s9_11 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h10 : O.rank (F.v 0) < O.rank (F.v 10)) : False := by
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 5)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 10))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_10 F no),(s6_7 F no),(s6_8 F no),(s6_9 F no),(s6_10 F no),(s7_8 F no),(s7_9 F no),(s7_10 F no),(s8_9 F no),(s8_10 F no),(s9_10 F no)])
set_option linter.unusedVariables false in
private theorem case2abbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
  · exact case2abbbbba O F no none l1 l2 l3 l4 l10 h5 h6 h7 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 10) := fun eq => (s0_10 F no) (O.distinguish eq)
    have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by omega
    exact case2abbbbbb O F no none l1 l2 l3 l4 h5 h6 h7 h8 h9 h10
set_option linter.unusedVariables false in
private theorem case2abbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2abbbba O F no none l1 l2 l3 l4 l9 h5 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2abbbbb O F no none l1 l2 l3 l4 h5 h6 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case2abbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2abbba O F no none l1 l2 l3 l4 l8 h5 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2abbbb O F no none l1 l2 l3 l4 h5 h6 h7 h8
set_option linter.unusedVariables false in
private theorem case2abb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2abba O F no none l1 l2 l3 l4 l7 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2abbb O F no none l1 l2 l3 l4 h5 h6 h7
set_option linter.unusedVariables false in
private theorem case2ab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case2aba O F no none l1 l2 l3 l4 l6 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case2abb O F no none l1 l2 l3 l4 h5 h6
set_option linter.unusedVariables false in
private theorem case2a (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0))  : False := by
  by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
  · exact case2aa O F no none l1 l2 l3 l4 l5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 5) := fun eq => (s0_5 F no) (O.distinguish eq)
    have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by omega
    exact case2ab O F no none l1 l2 l3 l4 h5
set_option linter.unusedVariables false in
private theorem case2baaaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 14)) (c:=(F.v 15)) (d:=(F.v 16)) (e:=(F.v 17)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_14 F no),(s4_15 F no),(s4_16 F no),(s4_17 F no),(s4_18 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s14_18 F no),(s15_16 F no),(s15_17 F no),(s15_18 F no),(s16_17 F no),(s16_18 F no),(s17_18 F no)])
set_option linter.unusedVariables false in
private theorem case2baaaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m9 := slot9 O F l3 h9
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 9)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_9 F no),(s4_14 F no),(s4_15 F no),(s4_16 F no),(s4_17 F no),(s9_14 F no),(s9_15 F no),(s9_16 F no),(s9_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case2baaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2baaaaa O F no none l1 l2 l3 l5 l6 l7 l8 l9 h4
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2baaaab O F no none l1 l2 l3 l5 l6 l7 l8 h4 h9
set_option linter.unusedVariables false in
private theorem case2baaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m8 := slot8 O F l3 h8
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 8)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_8 F no),(s4_14 F no),(s4_15 F no),(s4_16 F no),(s4_17 F no),(s8_14 F no),(s8_15 F no),(s8_16 F no),(s8_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case2baaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2baaaa O F no none l1 l2 l3 l5 l6 l7 l8 h4
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2baaab O F no none l1 l2 l3 l5 l6 l7 h4 h8
set_option linter.unusedVariables false in
private theorem case2baabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have h21 : O.rank (F.v 0) < O.rank (F.v 21) := by
    have neq : O.rank (F.v 21) ≠ O.rank (F.v 0) := fun eq => (s0_21 F no).symm (O.distinguish eq)
    by_cases l21 : O.rank (F.v 21) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 21) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_21 F no),(s3_9 F no),(s3_21 F no),(s9_21 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be21 F)⟩) l8 l3 l9 l21).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  have m21 := slot21 O F l3 l9 h21
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 18)) (d:=(F.v 19)) (e:=(F.v 20)) (f:=(F.v 21))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_18 F no),(s4_19 F no),(s4_20 F no),(s4_21 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s7_21 F no),(s18_19 F no),(s18_20 F no),(s18_21 F no),(s19_20 F no),(s19_21 F no),(s20_21 F no)])
set_option linter.unusedVariables false in
private theorem case2baababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have h27 : O.rank (F.v 0) < O.rank (F.v 27) := by
    have neq : O.rank (F.v 27) ≠ O.rank (F.v 0) := fun eq => (s0_27 F no).symm (O.distinguish eq)
    by_cases l27 : O.rank (F.v 27) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 27) (by simp [(s1_5 F no),(s1_12 F no),(s1_27 F no),(s5_12 F no),(s5_27 F no),(s12_27 F no)]) (.inl ⟨(be5 F),(be12 F),(be27 F)⟩) l1 l5 l12 l27).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  have m27 := slot27 O F l1 l5 l12 h27
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 13)) (e:=(F.v 26)) (f:=(F.v 27))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_9 F no),(s4_13 F no),(s4_26 F no),(s4_27 F no),(s7_9 F no),(s7_13 F no),(s7_26 F no),(s7_27 F no),(s9_13 F no),(s9_26 F no),(s9_27 F no),(s13_26 F no),(s13_27 F no),(s26_27 F no)])
set_option linter.unusedVariables false in
private theorem case2baababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have h29 : O.rank (F.v 0) < O.rank (F.v 29) := by
    have neq : O.rank (F.v 29) ≠ O.rank (F.v 0) := fun eq => (s0_29 F no).symm (O.distinguish eq)
    by_cases l29 : O.rank (F.v 29) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 29) (by simp [(s1_5 F no),(s1_13 F no),(s1_29 F no),(s5_13 F no),(s5_29 F no),(s13_29 F no)]) (.inl ⟨(be5 F),(be13 F),(be29 F)⟩) l1 l5 l13 l29).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  have m29 := slot29 O F l1 l5 l13 h29
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 12)) (e:=(F.v 28)) (f:=(F.v 29))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_9 F no),(s4_12 F no),(s4_28 F no),(s4_29 F no),(s7_9 F no),(s7_12 F no),(s7_28 F no),(s7_29 F no),(s9_12 F no),(s9_28 F no),(s9_29 F no),(s12_28 F no),(s12_29 F no),(s28_29 F no)])
set_option linter.unusedVariables false in
private theorem case2baababbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_9 F no),(s4_12 F no),(s4_13 F no),(s4_15 F no),(s7_9 F no),(s7_12 F no),(s7_13 F no),(s7_15 F no),(s9_12 F no),(s9_13 F no),(s9_15 F no),(s12_13 F no),(s12_15 F no),(s13_15 F no)])
set_option linter.unusedVariables false in
private theorem case2baababbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 9)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_9 F no),(s4_12 F no),(s4_13 F no),(s4_14 F no),(s7_9 F no),(s7_12 F no),(s7_13 F no),(s7_14 F no),(s9_12 F no),(s9_13 F no),(s9_14 F no),(s12_13 F no),(s12_14 F no),(s13_14 F no)])
set_option linter.unusedVariables false in
private theorem case2baababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case2baababbba O F no none l1 l2 l3 l5 l6 l8 l14 h4 h7 h9 h12 h13
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case2baababbbb O F no none l1 l2 l3 l5 l6 l8 h4 h7 h9 h12 h13 h14
set_option linter.unusedVariables false in
private theorem case2baababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2baababba O F no none l1 l2 l3 l5 l6 l8 l13 h4 h7 h9 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2baababbb O F no none l1 l2 l3 l5 l6 l8 h4 h7 h9 h12 h13
set_option linter.unusedVariables false in
private theorem case2baabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2baababa O F no none l1 l2 l3 l5 l6 l8 l12 h4 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2baababb O F no none l1 l2 l3 l5 l6 l8 h4 h7 h9 h12
set_option linter.unusedVariables false in
private theorem case2baaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2baabaa O F no none l1 l2 l3 l5 l6 l8 l9 h4 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2baabab O F no none l1 l2 l3 l5 l6 l8 h4 h7 h9
set_option linter.unusedVariables false in
private theorem case2baabbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have h27 : O.rank (F.v 0) < O.rank (F.v 27) := by
    have neq : O.rank (F.v 27) ≠ O.rank (F.v 0) := fun eq => (s0_27 F no).symm (O.distinguish eq)
    by_cases l27 : O.rank (F.v 27) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 27) (by simp [(s1_5 F no),(s1_12 F no),(s1_27 F no),(s5_12 F no),(s5_27 F no),(s12_27 F no)]) (.inl ⟨(be5 F),(be12 F),(be27 F)⟩) l1 l5 l12 l27).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  have m27 := slot27 O F l1 l5 l12 h27
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 13)) (e:=(F.v 26)) (f:=(F.v 27))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_8 F no),(s4_13 F no),(s4_26 F no),(s4_27 F no),(s7_8 F no),(s7_13 F no),(s7_26 F no),(s7_27 F no),(s8_13 F no),(s8_26 F no),(s8_27 F no),(s13_26 F no),(s13_27 F no),(s26_27 F no)])
set_option linter.unusedVariables false in
private theorem case2baabbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have h29 : O.rank (F.v 0) < O.rank (F.v 29) := by
    have neq : O.rank (F.v 29) ≠ O.rank (F.v 0) := fun eq => (s0_29 F no).symm (O.distinguish eq)
    by_cases l29 : O.rank (F.v 29) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 29) (by simp [(s1_5 F no),(s1_13 F no),(s1_29 F no),(s5_13 F no),(s5_29 F no),(s13_29 F no)]) (.inl ⟨(be5 F),(be13 F),(be29 F)⟩) l1 l5 l13 l29).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  have m29 := slot29 O F l1 l5 l13 h29
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 12)) (e:=(F.v 28)) (f:=(F.v 29))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_8 F no),(s4_12 F no),(s4_28 F no),(s4_29 F no),(s7_8 F no),(s7_12 F no),(s7_28 F no),(s7_29 F no),(s8_12 F no),(s8_28 F no),(s8_29 F no),(s12_28 F no),(s12_29 F no),(s28_29 F no)])
set_option linter.unusedVariables false in
private theorem case2baabbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_8 F no),(s4_12 F no),(s4_13 F no),(s4_15 F no),(s7_8 F no),(s7_12 F no),(s7_13 F no),(s7_15 F no),(s8_12 F no),(s8_13 F no),(s8_15 F no),(s12_13 F no),(s12_15 F no),(s13_15 F no)])
set_option linter.unusedVariables false in
private theorem case2baabbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_8 F no),(s4_12 F no),(s4_13 F no),(s4_14 F no),(s7_8 F no),(s7_12 F no),(s7_13 F no),(s7_14 F no),(s8_12 F no),(s8_13 F no),(s8_14 F no),(s12_13 F no),(s12_14 F no),(s13_14 F no)])
set_option linter.unusedVariables false in
private theorem case2baabbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case2baabbabba O F no none l1 l2 l3 l5 l6 l9 l14 h4 h7 h8 h12 h13
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case2baabbabbb O F no none l1 l2 l3 l5 l6 l9 h4 h7 h8 h12 h13 h14
set_option linter.unusedVariables false in
private theorem case2baabbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2baabbaba O F no none l1 l2 l3 l5 l6 l9 l13 h4 h7 h8 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2baabbabb O F no none l1 l2 l3 l5 l6 l9 h4 h7 h8 h12 h13
set_option linter.unusedVariables false in
private theorem case2baabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2baabbaa O F no none l1 l2 l3 l5 l6 l9 l12 h4 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2baabbab O F no none l1 l2 l3 l5 l6 l9 h4 h7 h8 h12
set_option linter.unusedVariables false in
private theorem case2baabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 13)) (f:=(F.v 26))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_8 F no),(s4_9 F no),(s4_13 F no),(s4_26 F no),(s7_8 F no),(s7_9 F no),(s7_13 F no),(s7_26 F no),(s8_9 F no),(s8_13 F no),(s8_26 F no),(s9_13 F no),(s9_26 F no),(s13_26 F no)])
set_option linter.unusedVariables false in
private theorem case2baabbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 12)) (f:=(F.v 28))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_8 F no),(s4_9 F no),(s4_12 F no),(s4_28 F no),(s7_8 F no),(s7_9 F no),(s7_12 F no),(s7_28 F no),(s8_9 F no),(s8_12 F no),(s8_28 F no),(s9_12 F no),(s9_28 F no),(s12_28 F no)])
set_option linter.unusedVariables false in
private theorem case2baabbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have m4 := slot4 O F l1 h4
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 7)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_7 F no),(s4_8 F no),(s4_9 F no),(s4_12 F no),(s4_13 F no),(s7_8 F no),(s7_9 F no),(s7_12 F no),(s7_13 F no),(s8_9 F no),(s8_12 F no),(s8_13 F no),(s9_12 F no),(s9_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2baabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2baabbbba O F no none l1 l2 l3 l5 l6 l13 h4 h7 h8 h9 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2baabbbbb O F no none l1 l2 l3 l5 l6 h4 h7 h8 h9 h12 h13
set_option linter.unusedVariables false in
private theorem case2baabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2baabbba O F no none l1 l2 l3 l5 l6 l12 h4 h7 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2baabbbb O F no none l1 l2 l3 l5 l6 h4 h7 h8 h9 h12
set_option linter.unusedVariables false in
private theorem case2baabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2baabba O F no none l1 l2 l3 l5 l6 l9 h4 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2baabbb O F no none l1 l2 l3 l5 l6 h4 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case2baab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2baaba O F no none l1 l2 l3 l5 l6 l8 h4 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2baabb O F no none l1 l2 l3 l5 l6 h4 h7 h8
set_option linter.unusedVariables false in
private theorem case2baa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2baaa O F no none l1 l2 l3 l5 l6 l7 h4
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2baab O F no none l1 l2 l3 l5 l6 h4 h7
set_option linter.unusedVariables false in
private theorem case2babaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have h21 : O.rank (F.v 0) < O.rank (F.v 21) := by
    have neq : O.rank (F.v 21) ≠ O.rank (F.v 0) := fun eq => (s0_21 F no).symm (O.distinguish eq)
    by_cases l21 : O.rank (F.v 21) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 21) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_21 F no),(s3_9 F no),(s3_21 F no),(s9_21 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be21 F)⟩) l8 l3 l9 l21).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  have m21 := slot21 O F l3 l9 h21
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 18)) (d:=(F.v 19)) (e:=(F.v 20)) (f:=(F.v 21))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_18 F no),(s4_19 F no),(s4_20 F no),(s4_21 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s6_21 F no),(s18_19 F no),(s18_20 F no),(s18_21 F no),(s19_20 F no),(s19_21 F no),(s20_21 F no)])
set_option linter.unusedVariables false in
private theorem case2babaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have h27 : O.rank (F.v 0) < O.rank (F.v 27) := by
    have neq : O.rank (F.v 27) ≠ O.rank (F.v 0) := fun eq => (s0_27 F no).symm (O.distinguish eq)
    by_cases l27 : O.rank (F.v 27) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 27) (by simp [(s1_5 F no),(s1_12 F no),(s1_27 F no),(s5_12 F no),(s5_27 F no),(s12_27 F no)]) (.inl ⟨(be5 F),(be12 F),(be27 F)⟩) l1 l5 l12 l27).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  have m27 := slot27 O F l1 l5 l12 h27
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 13)) (e:=(F.v 26)) (f:=(F.v 27))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_9 F no),(s4_13 F no),(s4_26 F no),(s4_27 F no),(s6_9 F no),(s6_13 F no),(s6_26 F no),(s6_27 F no),(s9_13 F no),(s9_26 F no),(s9_27 F no),(s13_26 F no),(s13_27 F no),(s26_27 F no)])
set_option linter.unusedVariables false in
private theorem case2babaabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have h29 : O.rank (F.v 0) < O.rank (F.v 29) := by
    have neq : O.rank (F.v 29) ≠ O.rank (F.v 0) := fun eq => (s0_29 F no).symm (O.distinguish eq)
    by_cases l29 : O.rank (F.v 29) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 29) (by simp [(s1_5 F no),(s1_13 F no),(s1_29 F no),(s5_13 F no),(s5_29 F no),(s13_29 F no)]) (.inl ⟨(be5 F),(be13 F),(be29 F)⟩) l1 l5 l13 l29).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  have m29 := slot29 O F l1 l5 l13 h29
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 12)) (e:=(F.v 28)) (f:=(F.v 29))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_9 F no),(s4_12 F no),(s4_28 F no),(s4_29 F no),(s6_9 F no),(s6_12 F no),(s6_28 F no),(s6_29 F no),(s9_12 F no),(s9_28 F no),(s9_29 F no),(s12_28 F no),(s12_29 F no),(s28_29 F no)])
set_option linter.unusedVariables false in
private theorem case2babaabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_9 F no),(s4_12 F no),(s4_13 F no),(s4_17 F no),(s6_9 F no),(s6_12 F no),(s6_13 F no),(s6_17 F no),(s9_12 F no),(s9_13 F no),(s9_17 F no),(s12_13 F no),(s12_17 F no),(s13_17 F no)])
set_option linter.unusedVariables false in
private theorem case2babaabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 9)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_9 F no),(s4_12 F no),(s4_13 F no),(s4_16 F no),(s6_9 F no),(s6_12 F no),(s6_13 F no),(s6_16 F no),(s9_12 F no),(s9_13 F no),(s9_16 F no),(s12_13 F no),(s12_16 F no),(s13_16 F no)])
set_option linter.unusedVariables false in
private theorem case2babaabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case2babaabbba O F no none l1 l2 l3 l5 l7 l8 l16 h4 h6 h9 h12 h13
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case2babaabbbb O F no none l1 l2 l3 l5 l7 l8 h4 h6 h9 h12 h13 h16
set_option linter.unusedVariables false in
private theorem case2babaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2babaabba O F no none l1 l2 l3 l5 l7 l8 l13 h4 h6 h9 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2babaabbb O F no none l1 l2 l3 l5 l7 l8 h4 h6 h9 h12 h13
set_option linter.unusedVariables false in
private theorem case2babaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2babaaba O F no none l1 l2 l3 l5 l7 l8 l12 h4 h6 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2babaabb O F no none l1 l2 l3 l5 l7 l8 h4 h6 h9 h12
set_option linter.unusedVariables false in
private theorem case2babaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2babaaa O F no none l1 l2 l3 l5 l7 l8 l9 h4 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2babaab O F no none l1 l2 l3 l5 l7 l8 h4 h6 h9
set_option linter.unusedVariables false in
private theorem case2bababaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have h27 : O.rank (F.v 0) < O.rank (F.v 27) := by
    have neq : O.rank (F.v 27) ≠ O.rank (F.v 0) := fun eq => (s0_27 F no).symm (O.distinguish eq)
    by_cases l27 : O.rank (F.v 27) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 27) (by simp [(s1_5 F no),(s1_12 F no),(s1_27 F no),(s5_12 F no),(s5_27 F no),(s12_27 F no)]) (.inl ⟨(be5 F),(be12 F),(be27 F)⟩) l1 l5 l12 l27).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  have m27 := slot27 O F l1 l5 l12 h27
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 13)) (e:=(F.v 26)) (f:=(F.v 27))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_8 F no),(s4_13 F no),(s4_26 F no),(s4_27 F no),(s6_8 F no),(s6_13 F no),(s6_26 F no),(s6_27 F no),(s8_13 F no),(s8_26 F no),(s8_27 F no),(s13_26 F no),(s13_27 F no),(s26_27 F no)])
set_option linter.unusedVariables false in
private theorem case2babababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have h29 : O.rank (F.v 0) < O.rank (F.v 29) := by
    have neq : O.rank (F.v 29) ≠ O.rank (F.v 0) := fun eq => (s0_29 F no).symm (O.distinguish eq)
    by_cases l29 : O.rank (F.v 29) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 29) (by simp [(s1_5 F no),(s1_13 F no),(s1_29 F no),(s5_13 F no),(s5_29 F no),(s13_29 F no)]) (.inl ⟨(be5 F),(be13 F),(be29 F)⟩) l1 l5 l13 l29).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  have m29 := slot29 O F l1 l5 l13 h29
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 12)) (e:=(F.v 28)) (f:=(F.v 29))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_8 F no),(s4_12 F no),(s4_28 F no),(s4_29 F no),(s6_8 F no),(s6_12 F no),(s6_28 F no),(s6_29 F no),(s8_12 F no),(s8_28 F no),(s8_29 F no),(s12_28 F no),(s12_29 F no),(s28_29 F no)])
set_option linter.unusedVariables false in
private theorem case2babababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_8 F no),(s4_12 F no),(s4_13 F no),(s4_17 F no),(s6_8 F no),(s6_12 F no),(s6_13 F no),(s6_17 F no),(s8_12 F no),(s8_13 F no),(s8_17 F no),(s12_13 F no),(s12_17 F no),(s13_17 F no)])
set_option linter.unusedVariables false in
private theorem case2babababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_8 F no),(s4_12 F no),(s4_13 F no),(s4_16 F no),(s6_8 F no),(s6_12 F no),(s6_13 F no),(s6_16 F no),(s8_12 F no),(s8_13 F no),(s8_16 F no),(s12_13 F no),(s12_16 F no),(s13_16 F no)])
set_option linter.unusedVariables false in
private theorem case2babababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case2babababba O F no none l1 l2 l3 l5 l7 l9 l16 h4 h6 h8 h12 h13
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case2babababbb O F no none l1 l2 l3 l5 l7 l9 h4 h6 h8 h12 h13 h16
set_option linter.unusedVariables false in
private theorem case2bababab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2babababa O F no none l1 l2 l3 l5 l7 l9 l13 h4 h6 h8 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2babababb O F no none l1 l2 l3 l5 l7 l9 h4 h6 h8 h12 h13
set_option linter.unusedVariables false in
private theorem case2bababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2bababaa O F no none l1 l2 l3 l5 l7 l9 l12 h4 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2bababab O F no none l1 l2 l3 l5 l7 l9 h4 h6 h8 h12
set_option linter.unusedVariables false in
private theorem case2bababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 13)) (f:=(F.v 26))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_8 F no),(s4_9 F no),(s4_13 F no),(s4_26 F no),(s6_8 F no),(s6_9 F no),(s6_13 F no),(s6_26 F no),(s8_9 F no),(s8_13 F no),(s8_26 F no),(s9_13 F no),(s9_26 F no),(s13_26 F no)])
set_option linter.unusedVariables false in
private theorem case2bababbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 12)) (f:=(F.v 28))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_8 F no),(s4_9 F no),(s4_12 F no),(s4_28 F no),(s6_8 F no),(s6_9 F no),(s6_12 F no),(s6_28 F no),(s8_9 F no),(s8_12 F no),(s8_28 F no),(s9_12 F no),(s9_28 F no),(s12_28 F no)])
set_option linter.unusedVariables false in
private theorem case2bababbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 8)) (d:=(F.v 9)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_8 F no),(s4_9 F no),(s4_12 F no),(s4_13 F no),(s6_8 F no),(s6_9 F no),(s6_12 F no),(s6_13 F no),(s8_9 F no),(s8_12 F no),(s8_13 F no),(s9_12 F no),(s9_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2bababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2bababbba O F no none l1 l2 l3 l5 l7 l13 h4 h6 h8 h9 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2bababbbb O F no none l1 l2 l3 l5 l7 h4 h6 h8 h9 h12 h13
set_option linter.unusedVariables false in
private theorem case2bababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2bababba O F no none l1 l2 l3 l5 l7 l12 h4 h6 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2bababbb O F no none l1 l2 l3 l5 l7 h4 h6 h8 h9 h12
set_option linter.unusedVariables false in
private theorem case2babab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2bababa O F no none l1 l2 l3 l5 l7 l9 h4 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2bababb O F no none l1 l2 l3 l5 l7 h4 h6 h8 h9
set_option linter.unusedVariables false in
private theorem case2baba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2babaa O F no none l1 l2 l3 l5 l7 l8 h4 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2babab O F no none l1 l2 l3 l5 l7 h4 h6 h8
set_option linter.unusedVariables false in
private theorem case2babbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_18 F no),(s4_19 F no),(s4_20 F no),(s6_7 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case2babbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 13)) (f:=(F.v 26))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_9 F no),(s4_13 F no),(s4_26 F no),(s6_7 F no),(s6_9 F no),(s6_13 F no),(s6_26 F no),(s7_9 F no),(s7_13 F no),(s7_26 F no),(s9_13 F no),(s9_26 F no),(s13_26 F no)])
set_option linter.unusedVariables false in
private theorem case2babbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 12)) (f:=(F.v 28))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_9 F no),(s4_12 F no),(s4_28 F no),(s6_7 F no),(s6_9 F no),(s6_12 F no),(s6_28 F no),(s7_9 F no),(s7_12 F no),(s7_28 F no),(s9_12 F no),(s9_28 F no),(s12_28 F no)])
set_option linter.unusedVariables false in
private theorem case2babbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_9 F no),(s4_12 F no),(s4_13 F no),(s6_7 F no),(s6_9 F no),(s6_12 F no),(s6_13 F no),(s7_9 F no),(s7_12 F no),(s7_13 F no),(s9_12 F no),(s9_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2babbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2babbabba O F no none l1 l2 l3 l5 l8 l13 h4 h6 h7 h9 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2babbabbb O F no none l1 l2 l3 l5 l8 h4 h6 h7 h9 h12 h13
set_option linter.unusedVariables false in
private theorem case2babbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2babbaba O F no none l1 l2 l3 l5 l8 l12 h4 h6 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2babbabb O F no none l1 l2 l3 l5 l8 h4 h6 h7 h9 h12
set_option linter.unusedVariables false in
private theorem case2babba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2babbaa O F no none l1 l2 l3 l5 l8 l9 h4 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2babbab O F no none l1 l2 l3 l5 l8 h4 h6 h7 h9
set_option linter.unusedVariables false in
private theorem case2babbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have h26 : O.rank (F.v 0) < O.rank (F.v 26) := by
    have neq : O.rank (F.v 26) ≠ O.rank (F.v 0) := fun eq => (s0_26 F no).symm (O.distinguish eq)
    by_cases l26 : O.rank (F.v 26) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 12) (F.v 26) (by simp [(s1_5 F no),(s1_12 F no),(s1_26 F no),(s5_12 F no),(s5_26 F no),(s12_26 F no)]) (.inl ⟨(be5 F),(be12 F),(be26 F)⟩) l1 l5 l12 l26).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m13 := slot13 O F l1 l5 h13
  have m26 := slot26 O F l1 l5 l12 h26
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 13)) (f:=(F.v 26))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_13 F no),(s4_26 F no),(s6_7 F no),(s6_8 F no),(s6_13 F no),(s6_26 F no),(s7_8 F no),(s7_13 F no),(s7_26 F no),(s8_13 F no),(s8_26 F no),(s13_26 F no)])
set_option linter.unusedVariables false in
private theorem case2babbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l13 : O.rank (F.v 13) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have h28 : O.rank (F.v 0) < O.rank (F.v 28) := by
    have neq : O.rank (F.v 28) ≠ O.rank (F.v 0) := fun eq => (s0_28 F no).symm (O.distinguish eq)
    by_cases l28 : O.rank (F.v 28) < O.rank (F.v 0)
    · exact (none (F.v 1) (F.v 5) (F.v 13) (F.v 28) (by simp [(s1_5 F no),(s1_13 F no),(s1_28 F no),(s5_13 F no),(s5_28 F no),(s13_28 F no)]) (.inl ⟨(be5 F),(be13 F),(be28 F)⟩) l1 l5 l13 l28).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m28 := slot28 O F l1 l5 l13 h28
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 12)) (f:=(F.v 28))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_12 F no),(s4_28 F no),(s6_7 F no),(s6_8 F no),(s6_12 F no),(s6_28 F no),(s7_8 F no),(s7_12 F no),(s7_28 F no),(s8_12 F no),(s8_28 F no),(s12_28 F no)])
set_option linter.unusedVariables false in
private theorem case2babbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) (h13 : O.rank (F.v 0) < O.rank (F.v 13)) : False := by
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_12 F no),(s4_13 F no),(s6_7 F no),(s6_8 F no),(s6_12 F no),(s6_13 F no),(s7_8 F no),(s7_12 F no),(s7_13 F no),(s8_12 F no),(s8_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case2babbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
  · exact case2babbbaba O F no none l1 l2 l3 l5 l9 l13 h4 h6 h7 h8 h12
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 13) := fun eq => (s0_13 F no) (O.distinguish eq)
    have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by omega
    exact case2babbbabb O F no none l1 l2 l3 l5 l9 h4 h6 h7 h8 h12 h13
set_option linter.unusedVariables false in
private theorem case2babbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2babbbaa O F no none l1 l2 l3 l5 l9 l12 h4 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2babbbab O F no none l1 l2 l3 l5 l9 h4 h6 h7 h8 h12
set_option linter.unusedVariables false in
private theorem case2babbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l12 : O.rank (F.v 12) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 12) (F.v 13) (by simp [(s1_5 F no).symm,(s5_12 F no),(s5_13 F no),(s1_12 F no),(s1_13 F no),(s12_13 F no)]) (.inr ⟨(flip (be5 F)),(be12 F),(be13 F)⟩) l5 l1 l12 l13).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_9 F no),(s4_13 F no),(s6_7 F no),(s6_8 F no),(s6_9 F no),(s6_13 F no),(s7_8 F no),(s7_9 F no),(s7_13 F no),(s8_9 F no),(s8_13 F no),(s9_13 F no)])
set_option linter.unusedVariables false in
private theorem case2babbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h12 : O.rank (F.v 0) < O.rank (F.v 12)) : False := by
  have m4 := slot4 O F l1 h4
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m12 := slot12 O F l1 l5 h12
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 6)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 12))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_9 F no),(s4_12 F no),(s6_7 F no),(s6_8 F no),(s6_9 F no),(s6_12 F no),(s7_8 F no),(s7_9 F no),(s7_12 F no),(s8_9 F no),(s8_12 F no),(s9_12 F no)])
set_option linter.unusedVariables false in
private theorem case2babbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
  · exact case2babbbba O F no none l1 l2 l3 l5 l12 h4 h6 h7 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 12) := fun eq => (s0_12 F no) (O.distinguish eq)
    have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by omega
    exact case2babbbbb O F no none l1 l2 l3 l5 h4 h6 h7 h8 h9 h12
set_option linter.unusedVariables false in
private theorem case2babbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2babbba O F no none l1 l2 l3 l5 l9 h4 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2babbbb O F no none l1 l2 l3 l5 h4 h6 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case2babb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2babba O F no none l1 l2 l3 l5 l8 h4 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2babbb O F no none l1 l2 l3 l5 h4 h6 h7 h8
set_option linter.unusedVariables false in
private theorem case2bab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2baba O F no none l1 l2 l3 l5 l7 h4 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2babb O F no none l1 l2 l3 l5 h4 h6 h7
set_option linter.unusedVariables false in
private theorem case2ba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case2baa O F no none l1 l2 l3 l5 l6 h4
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case2bab O F no none l1 l2 l3 l5 h4 h6
set_option linter.unusedVariables false in
private theorem case2bbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by
    have neq : O.rank (F.v 16) ≠ O.rank (F.v 0) := fun eq => (s0_16 F no).symm (O.distinguish eq)
    by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 16) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_16 F no),(s2_7 F no),(s2_16 F no),(s7_16 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be16 F)⟩) l6 l2 l7 l16).elim
    · omega
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 7) (F.v 17) (by simp [(s2_6 F no).symm,(s6_7 F no),(s6_17 F no),(s2_7 F no),(s2_17 F no),(s7_17 F no)]) (.inl ⟨(flip (be6 F)),(be7 F),(be17 F)⟩) l6 l2 l7 l17).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 14)) (d:=(F.v 15)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_14 F no),(s4_15 F no),(s4_16 F no),(s4_17 F no),(s5_14 F no),(s5_15 F no),(s5_16 F no),(s5_17 F no),(s14_15 F no),(s14_16 F no),(s14_17 F no),(s15_16 F no),(s15_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case2bbabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_18 F no),(s4_19 F no),(s4_20 F no),(s5_7 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s7_18 F no),(s7_19 F no),(s7_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case2bbababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have h30 : O.rank (F.v 0) < O.rank (F.v 30) := by
    have neq : O.rank (F.v 30) ≠ O.rank (F.v 0) := fun eq => (s0_30 F no).symm (O.distinguish eq)
    by_cases l30 : O.rank (F.v 30) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 6) (F.v 14) (F.v 30) (by simp [(s2_6 F no),(s2_14 F no),(s2_30 F no),(s6_14 F no),(s6_30 F no),(s14_30 F no)]) (.inl ⟨(be6 F),(be14 F),(be30 F)⟩) l2 l6 l14 l30).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m15 := slot15 O F l2 l6 h15
  have m30 := slot30 O F l2 l6 l14 h30
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 15)) (f:=(F.v 30))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_9 F no),(s4_15 F no),(s4_30 F no),(s5_7 F no),(s5_9 F no),(s5_15 F no),(s5_30 F no),(s7_9 F no),(s7_15 F no),(s7_30 F no),(s9_15 F no),(s9_30 F no),(s15_30 F no)])
set_option linter.unusedVariables false in
private theorem case2bbababba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l15 : O.rank (F.v 15) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have h32 : O.rank (F.v 0) < O.rank (F.v 32) := by
    have neq : O.rank (F.v 32) ≠ O.rank (F.v 0) := fun eq => (s0_32 F no).symm (O.distinguish eq)
    by_cases l32 : O.rank (F.v 32) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 6) (F.v 15) (F.v 32) (by simp [(s2_6 F no),(s2_15 F no),(s2_32 F no),(s6_15 F no),(s6_32 F no),(s15_32 F no)]) (.inl ⟨(be6 F),(be15 F),(be32 F)⟩) l2 l6 l15 l32).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m14 := slot14 O F l2 l6 h14
  have m32 := slot32 O F l2 l6 l15 h32
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 14)) (f:=(F.v 32))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_9 F no),(s4_14 F no),(s4_32 F no),(s5_7 F no),(s5_9 F no),(s5_14 F no),(s5_32 F no),(s7_9 F no),(s7_14 F no),(s7_32 F no),(s9_14 F no),(s9_32 F no),(s14_32 F no)])
set_option linter.unusedVariables false in
private theorem case2bbababbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) (h15 : O.rank (F.v 0) < O.rank (F.v 15)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 9)) (e:=(F.v 14)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_9 F no),(s4_14 F no),(s4_15 F no),(s5_7 F no),(s5_9 F no),(s5_14 F no),(s5_15 F no),(s7_9 F no),(s7_14 F no),(s7_15 F no),(s9_14 F no),(s9_15 F no),(s14_15 F no)])
set_option linter.unusedVariables false in
private theorem case2bbababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
  · exact case2bbababba O F no none l1 l2 l3 l6 l8 l15 h4 h5 h7 h9 h14
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 15) := fun eq => (s0_15 F no) (O.distinguish eq)
    have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by omega
    exact case2bbababbb O F no none l1 l2 l3 l6 l8 h4 h5 h7 h9 h14 h15
set_option linter.unusedVariables false in
private theorem case2bbabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case2bbababa O F no none l1 l2 l3 l6 l8 l14 h4 h5 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case2bbababb O F no none l1 l2 l3 l6 l8 h4 h5 h7 h9 h14
set_option linter.unusedVariables false in
private theorem case2bbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2bbabaa O F no none l1 l2 l3 l6 l8 l9 h4 h5 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2bbabab O F no none l1 l2 l3 l6 l8 h4 h5 h7 h9
set_option linter.unusedVariables false in
private theorem case2bbabbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have h30 : O.rank (F.v 0) < O.rank (F.v 30) := by
    have neq : O.rank (F.v 30) ≠ O.rank (F.v 0) := fun eq => (s0_30 F no).symm (O.distinguish eq)
    by_cases l30 : O.rank (F.v 30) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 6) (F.v 14) (F.v 30) (by simp [(s2_6 F no),(s2_14 F no),(s2_30 F no),(s6_14 F no),(s6_30 F no),(s14_30 F no)]) (.inl ⟨(be6 F),(be14 F),(be30 F)⟩) l2 l6 l14 l30).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m15 := slot15 O F l2 l6 h15
  have m30 := slot30 O F l2 l6 l14 h30
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 15)) (f:=(F.v 30))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_8 F no),(s4_15 F no),(s4_30 F no),(s5_7 F no),(s5_8 F no),(s5_15 F no),(s5_30 F no),(s7_8 F no),(s7_15 F no),(s7_30 F no),(s8_15 F no),(s8_30 F no),(s15_30 F no)])
set_option linter.unusedVariables false in
private theorem case2bbabbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l15 : O.rank (F.v 15) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have h32 : O.rank (F.v 0) < O.rank (F.v 32) := by
    have neq : O.rank (F.v 32) ≠ O.rank (F.v 0) := fun eq => (s0_32 F no).symm (O.distinguish eq)
    by_cases l32 : O.rank (F.v 32) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 6) (F.v 15) (F.v 32) (by simp [(s2_6 F no),(s2_15 F no),(s2_32 F no),(s6_15 F no),(s6_32 F no),(s15_32 F no)]) (.inl ⟨(be6 F),(be15 F),(be32 F)⟩) l2 l6 l15 l32).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m14 := slot14 O F l2 l6 h14
  have m32 := slot32 O F l2 l6 l15 h32
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 14)) (f:=(F.v 32))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_8 F no),(s4_14 F no),(s4_32 F no),(s5_7 F no),(s5_8 F no),(s5_14 F no),(s5_32 F no),(s7_8 F no),(s7_14 F no),(s7_32 F no),(s8_14 F no),(s8_32 F no),(s14_32 F no)])
set_option linter.unusedVariables false in
private theorem case2bbabbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) (h15 : O.rank (F.v 0) < O.rank (F.v 15)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 14)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_8 F no),(s4_14 F no),(s4_15 F no),(s5_7 F no),(s5_8 F no),(s5_14 F no),(s5_15 F no),(s7_8 F no),(s7_14 F no),(s7_15 F no),(s8_14 F no),(s8_15 F no),(s14_15 F no)])
set_option linter.unusedVariables false in
private theorem case2bbabbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
  · exact case2bbabbaba O F no none l1 l2 l3 l6 l9 l15 h4 h5 h7 h8 h14
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 15) := fun eq => (s0_15 F no) (O.distinguish eq)
    have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by omega
    exact case2bbabbabb O F no none l1 l2 l3 l6 l9 h4 h5 h7 h8 h14 h15
set_option linter.unusedVariables false in
private theorem case2bbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case2bbabbaa O F no none l1 l2 l3 l6 l9 l14 h4 h5 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case2bbabbab O F no none l1 l2 l3 l6 l9 h4 h5 h7 h8 h14
set_option linter.unusedVariables false in
private theorem case2bbabbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l14 : O.rank (F.v 14) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 6) (F.v 2) (F.v 14) (F.v 15) (by simp [(s2_6 F no).symm,(s6_14 F no),(s6_15 F no),(s2_14 F no),(s2_15 F no),(s14_15 F no)]) (.inr ⟨(flip (be6 F)),(be14 F),(be15 F)⟩) l6 l2 l14 l15).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_8 F no),(s4_9 F no),(s4_15 F no),(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_15 F no),(s7_8 F no),(s7_9 F no),(s7_15 F no),(s8_9 F no),(s8_15 F no),(s9_15 F no)])
set_option linter.unusedVariables false in
private theorem case2bbabbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h14 : O.rank (F.v 0) < O.rank (F.v 14)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 7)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_7 F no),(s4_8 F no),(s4_9 F no),(s4_14 F no),(s5_7 F no),(s5_8 F no),(s5_9 F no),(s5_14 F no),(s7_8 F no),(s7_9 F no),(s7_14 F no),(s8_9 F no),(s8_14 F no),(s9_14 F no)])
set_option linter.unusedVariables false in
private theorem case2bbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
  · exact case2bbabbba O F no none l1 l2 l3 l6 l14 h4 h5 h7 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 14) := fun eq => (s0_14 F no) (O.distinguish eq)
    have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by omega
    exact case2bbabbbb O F no none l1 l2 l3 l6 h4 h5 h7 h8 h9 h14
set_option linter.unusedVariables false in
private theorem case2bbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2bbabba O F no none l1 l2 l3 l6 l9 h4 h5 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2bbabbb O F no none l1 l2 l3 l6 h4 h5 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case2bbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2bbaba O F no none l1 l2 l3 l6 l8 h4 h5 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2bbabb O F no none l1 l2 l3 l6 h4 h5 h7 h8
set_option linter.unusedVariables false in
private theorem case2bba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2bbaa O F no none l1 l2 l3 l6 l7 h4 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2bbab O F no none l1 l2 l3 l6 h4 h5 h7
set_option linter.unusedVariables false in
private theorem case2bbbaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by
    have neq : O.rank (F.v 20) ≠ O.rank (F.v 0) := fun eq => (s0_20 F no).symm (O.distinguish eq)
    by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 9) (F.v 20) (by simp [(s3_8 F no).symm,(s8_9 F no),(s8_20 F no),(s3_9 F no),(s3_20 F no),(s9_20 F no)]) (.inl ⟨(flip (be8 F)),(be9 F),(be20 F)⟩) l8 l3 l9 l20).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 18)) (e:=(F.v 19)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_18 F no),(s4_19 F no),(s4_20 F no),(s5_6 F no),(s5_18 F no),(s5_19 F no),(s5_20 F no),(s6_18 F no),(s6_19 F no),(s6_20 F no),(s18_19 F no),(s18_20 F no),(s19_20 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have h34 : O.rank (F.v 0) < O.rank (F.v 34) := by
    have neq : O.rank (F.v 34) ≠ O.rank (F.v 0) := fun eq => (s0_34 F no).symm (O.distinguish eq)
    by_cases l34 : O.rank (F.v 34) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 7) (F.v 16) (F.v 34) (by simp [(s2_7 F no),(s2_16 F no),(s2_34 F no),(s7_16 F no),(s7_34 F no),(s16_34 F no)]) (.inl ⟨(be7 F),(be16 F),(be34 F)⟩) l2 l7 l16 l34).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m17 := slot17 O F l2 l7 h17
  have m34 := slot34 O F l2 l7 l16 h34
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 9)) (e:=(F.v 17)) (f:=(F.v 34))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_9 F no),(s4_17 F no),(s4_34 F no),(s5_6 F no),(s5_9 F no),(s5_17 F no),(s5_34 F no),(s6_9 F no),(s6_17 F no),(s6_34 F no),(s9_17 F no),(s9_34 F no),(s17_34 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbaabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l17 : O.rank (F.v 17) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have h36 : O.rank (F.v 0) < O.rank (F.v 36) := by
    have neq : O.rank (F.v 36) ≠ O.rank (F.v 0) := fun eq => (s0_36 F no).symm (O.distinguish eq)
    by_cases l36 : O.rank (F.v 36) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 7) (F.v 17) (F.v 36) (by simp [(s2_7 F no),(s2_17 F no),(s2_36 F no),(s7_17 F no),(s7_36 F no),(s17_36 F no)]) (.inl ⟨(be7 F),(be17 F),(be36 F)⟩) l2 l7 l17 l36).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m16 := slot16 O F l2 l7 h16
  have m36 := slot36 O F l2 l7 l17 h36
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 9)) (e:=(F.v 16)) (f:=(F.v 36))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_9 F no),(s4_16 F no),(s4_36 F no),(s5_6 F no),(s5_9 F no),(s5_16 F no),(s5_36 F no),(s6_9 F no),(s6_16 F no),(s6_36 F no),(s9_16 F no),(s9_36 F no),(s16_36 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbaabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) (h17 : O.rank (F.v 0) < O.rank (F.v 17)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 9)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_9 F no),(s4_16 F no),(s4_17 F no),(s5_6 F no),(s5_9 F no),(s5_16 F no),(s5_17 F no),(s6_9 F no),(s6_16 F no),(s6_17 F no),(s9_16 F no),(s9_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
  · exact case2bbbaabba O F no none l1 l2 l3 l7 l8 l17 h4 h5 h6 h9 h16
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 17) := fun eq => (s0_17 F no) (O.distinguish eq)
    have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by omega
    exact case2bbbaabbb O F no none l1 l2 l3 l7 l8 h4 h5 h6 h9 h16 h17
set_option linter.unusedVariables false in
private theorem case2bbbaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case2bbbaaba O F no none l1 l2 l3 l7 l8 l16 h4 h5 h6 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case2bbbaabb O F no none l1 l2 l3 l7 l8 h4 h5 h6 h9 h16
set_option linter.unusedVariables false in
private theorem case2bbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2bbbaaa O F no none l1 l2 l3 l7 l8 l9 h4 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2bbbaab O F no none l1 l2 l3 l7 l8 h4 h5 h6 h9
set_option linter.unusedVariables false in
private theorem case2bbbabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have h34 : O.rank (F.v 0) < O.rank (F.v 34) := by
    have neq : O.rank (F.v 34) ≠ O.rank (F.v 0) := fun eq => (s0_34 F no).symm (O.distinguish eq)
    by_cases l34 : O.rank (F.v 34) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 7) (F.v 16) (F.v 34) (by simp [(s2_7 F no),(s2_16 F no),(s2_34 F no),(s7_16 F no),(s7_34 F no),(s16_34 F no)]) (.inl ⟨(be7 F),(be16 F),(be34 F)⟩) l2 l7 l16 l34).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m17 := slot17 O F l2 l7 h17
  have m34 := slot34 O F l2 l7 l16 h34
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 8)) (e:=(F.v 17)) (f:=(F.v 34))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_8 F no),(s4_17 F no),(s4_34 F no),(s5_6 F no),(s5_8 F no),(s5_17 F no),(s5_34 F no),(s6_8 F no),(s6_17 F no),(s6_34 F no),(s8_17 F no),(s8_34 F no),(s17_34 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbababa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l17 : O.rank (F.v 17) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have h36 : O.rank (F.v 0) < O.rank (F.v 36) := by
    have neq : O.rank (F.v 36) ≠ O.rank (F.v 0) := fun eq => (s0_36 F no).symm (O.distinguish eq)
    by_cases l36 : O.rank (F.v 36) < O.rank (F.v 0)
    · exact (none (F.v 2) (F.v 7) (F.v 17) (F.v 36) (by simp [(s2_7 F no),(s2_17 F no),(s2_36 F no),(s7_17 F no),(s7_36 F no),(s17_36 F no)]) (.inl ⟨(be7 F),(be17 F),(be36 F)⟩) l2 l7 l17 l36).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m16 := slot16 O F l2 l7 h16
  have m36 := slot36 O F l2 l7 l17 h36
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 8)) (e:=(F.v 16)) (f:=(F.v 36))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_8 F no),(s4_16 F no),(s4_36 F no),(s5_6 F no),(s5_8 F no),(s5_16 F no),(s5_36 F no),(s6_8 F no),(s6_16 F no),(s6_36 F no),(s8_16 F no),(s8_36 F no),(s16_36 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbababb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) (h17 : O.rank (F.v 0) < O.rank (F.v 17)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m16 := slot16 O F l2 l7 h16
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 8)) (e:=(F.v 16)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_8 F no),(s4_16 F no),(s4_17 F no),(s5_6 F no),(s5_8 F no),(s5_16 F no),(s5_17 F no),(s6_8 F no),(s6_16 F no),(s6_17 F no),(s8_16 F no),(s8_17 F no),(s16_17 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
  · exact case2bbbababa O F no none l1 l2 l3 l7 l9 l17 h4 h5 h6 h8 h16
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 17) := fun eq => (s0_17 F no) (O.distinguish eq)
    have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by omega
    exact case2bbbababb O F no none l1 l2 l3 l7 l9 h4 h5 h6 h8 h16 h17
set_option linter.unusedVariables false in
private theorem case2bbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case2bbbabaa O F no none l1 l2 l3 l7 l9 l16 h4 h5 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case2bbbabab O F no none l1 l2 l3 l7 l9 h4 h5 h6 h8 h16
set_option linter.unusedVariables false in
private theorem case2bbbabba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l16 : O.rank (F.v 16) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h17 : O.rank (F.v 0) < O.rank (F.v 17) := by
    have neq : O.rank (F.v 17) ≠ O.rank (F.v 0) := fun eq => (s0_17 F no).symm (O.distinguish eq)
    by_cases l17 : O.rank (F.v 17) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 16) (F.v 17) (by simp [(s2_7 F no).symm,(s7_16 F no),(s7_17 F no),(s2_16 F no),(s2_17 F no),(s16_17 F no)]) (.inr ⟨(flip (be7 F)),(be16 F),(be17 F)⟩) l7 l2 l16 l17).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m17 := slot17 O F l2 l7 h17
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 17))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_8 F no),(s4_9 F no),(s4_17 F no),(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_17 F no),(s6_8 F no),(s6_9 F no),(s6_17 F no),(s8_9 F no),(s8_17 F no),(s9_17 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbabbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h16 : O.rank (F.v 0) < O.rank (F.v 16)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  have m16 := slot16 O F l2 l7 h16
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 8)) (e:=(F.v 9)) (f:=(F.v 16))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_8 F no),(s4_9 F no),(s4_16 F no),(s5_6 F no),(s5_8 F no),(s5_9 F no),(s5_16 F no),(s6_8 F no),(s6_9 F no),(s6_16 F no),(s8_9 F no),(s8_16 F no),(s9_16 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l16 : O.rank (F.v 16) < O.rank (F.v 0)
  · exact case2bbbabba O F no none l1 l2 l3 l7 l16 h4 h5 h6 h8 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 16) := fun eq => (s0_16 F no) (O.distinguish eq)
    have h16 : O.rank (F.v 0) < O.rank (F.v 16) := by omega
    exact case2bbbabbb O F no none l1 l2 l3 l7 h4 h5 h6 h8 h9 h16
set_option linter.unusedVariables false in
private theorem case2bbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2bbbaba O F no none l1 l2 l3 l7 l9 h4 h5 h6 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2bbbabb O F no none l1 l2 l3 l7 h4 h5 h6 h8 h9
set_option linter.unusedVariables false in
private theorem case2bbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2bbbaa O F no none l1 l2 l3 l7 l8 h4 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2bbbab O F no none l1 l2 l3 l7 h4 h5 h6 h8
set_option linter.unusedVariables false in
private theorem case2bbbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 19) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_19 F no),(s3_8 F no),(s3_19 F no),(s8_19 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be19 F)⟩) l9 l3 l8 l19).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m18 := slot18 O F l3 l8 h18
  have m19 := slot19 O F l3 l8 h19
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 18)) (f:=(F.v 19))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_7 F no),(s4_18 F no),(s4_19 F no),(s5_6 F no),(s5_7 F no),(s5_18 F no),(s5_19 F no),(s6_7 F no),(s6_18 F no),(s6_19 F no),(s7_18 F no),(s7_19 F no),(s18_19 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbbaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l18 : O.rank (F.v 18) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h19 : O.rank (F.v 0) < O.rank (F.v 19) := by
    have neq : O.rank (F.v 19) ≠ O.rank (F.v 0) := fun eq => (s0_19 F no).symm (O.distinguish eq)
    by_cases l19 : O.rank (F.v 19) < O.rank (F.v 0)
    · exact (none (F.v 8) (F.v 3) (F.v 18) (F.v 19) (by simp [(s3_8 F no).symm,(s8_18 F no),(s8_19 F no),(s3_18 F no),(s3_19 F no),(s18_19 F no)]) (.inr ⟨(flip (be8 F)),(be18 F),(be19 F)⟩) l8 l3 l18 l19).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m19 := slot19 O F l3 l8 h19
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 9)) (f:=(F.v 19))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_7 F no),(s4_9 F no),(s4_19 F no),(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_19 F no),(s6_7 F no),(s6_9 F no),(s6_19 F no),(s7_9 F no),(s7_19 F no),(s9_19 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbbabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) (h18 : O.rank (F.v 0) < O.rank (F.v 18)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 9)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_7 F no),(s4_9 F no),(s4_18 F no),(s5_6 F no),(s5_7 F no),(s5_9 F no),(s5_18 F no),(s6_7 F no),(s6_9 F no),(s6_18 F no),(s7_9 F no),(s7_18 F no),(s9_18 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
  · exact case2bbbbaba O F no none l1 l2 l3 l8 l18 h4 h5 h6 h7 h9
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 18) := fun eq => (s0_18 F no) (O.distinguish eq)
    have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by omega
    exact case2bbbbabb O F no none l1 l2 l3 l8 h4 h5 h6 h7 h9 h18
set_option linter.unusedVariables false in
private theorem case2bbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2bbbbaa O F no none l1 l2 l3 l8 l9 h4 h5 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2bbbbab O F no none l1 l2 l3 l8 h4 h5 h6 h7 h9
set_option linter.unusedVariables false in
private theorem case2bbbbbaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (l20 : O.rank (F.v 20) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h21 : O.rank (F.v 0) < O.rank (F.v 21) := by
    have neq : O.rank (F.v 21) ≠ O.rank (F.v 0) := fun eq => (s0_21 F no).symm (O.distinguish eq)
    by_cases l21 : O.rank (F.v 21) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 20) (F.v 21) (by simp [(s3_9 F no).symm,(s9_20 F no),(s9_21 F no),(s3_20 F no),(s3_21 F no),(s20_21 F no)]) (.inr ⟨(flip (be9 F)),(be20 F),(be21 F)⟩) l9 l3 l20 l21).elim
    · omega
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m21 := slot21 O F l3 l9 h21
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 8)) (f:=(F.v 21))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_21 F no),(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_21 F no),(s6_7 F no),(s6_8 F no),(s6_21 F no),(s7_8 F no),(s7_21 F no),(s8_21 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbbbab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h20 : O.rank (F.v 0) < O.rank (F.v 20)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m20 := slot20 O F l3 l9 h20
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 8)) (f:=(F.v 20))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_20 F no),(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_20 F no),(s6_7 F no),(s6_8 F no),(s6_20 F no),(s7_8 F no),(s7_20 F no),(s8_20 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbbba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l20 : O.rank (F.v 20) < O.rank (F.v 0)
  · exact case2bbbbbaa O F no none l1 l2 l3 l9 l20 h4 h5 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 20) := fun eq => (s0_20 F no) (O.distinguish eq)
    have h20 : O.rank (F.v 0) < O.rank (F.v 20) := by omega
    exact case2bbbbbab O F no none l1 l2 l3 l9 h4 h5 h6 h7 h8 h20
set_option linter.unusedVariables false in
private theorem case2bbbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have m4 := slot4 O F l1 h4
  have m5 := slot5 O F l1 h5
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m9 := slot9 O F l3 h9
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 4)) (b:=(F.v 5)) (c:=(F.v 6)) (d:=(F.v 7)) (e:=(F.v 8)) (f:=(F.v 9))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s4_5 F no),(s4_6 F no),(s4_7 F no),(s4_8 F no),(s4_9 F no),(s5_6 F no),(s5_7 F no),(s5_8 F no),(s5_9 F no),(s6_7 F no),(s6_8 F no),(s6_9 F no),(s7_8 F no),(s7_9 F no),(s8_9 F no)])
set_option linter.unusedVariables false in
private theorem case2bbbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case2bbbbba O F no none l1 l2 l3 l9 h4 h5 h6 h7 h8
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case2bbbbbb O F no none l1 l2 l3 h4 h5 h6 h7 h8 h9
set_option linter.unusedVariables false in
private theorem case2bbbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case2bbbba O F no none l1 l2 l3 l8 h4 h5 h6 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case2bbbbb O F no none l1 l2 l3 h4 h5 h6 h7 h8
set_option linter.unusedVariables false in
private theorem case2bbb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case2bbba O F no none l1 l2 l3 l7 h4 h5 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case2bbbb O F no none l1 l2 l3 h4 h5 h6 h7
set_option linter.unusedVariables false in
private theorem case2bb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) (h5 : O.rank (F.v 0) < O.rank (F.v 5)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case2bba O F no none l1 l2 l3 l6 h4 h5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case2bbb O F no none l1 l2 l3 h4 h5 h6
set_option linter.unusedVariables false in
private theorem case2b (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (h4 : O.rank (F.v 0) < O.rank (F.v 4)) : False := by
  by_cases l5 : O.rank (F.v 5) < O.rank (F.v 0)
  · exact case2ba O F no none l1 l2 l3 l5 h4
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 5) := fun eq => (s0_5 F no) (O.distinguish eq)
    have h5 : O.rank (F.v 0) < O.rank (F.v 5) := by omega
    exact case2bb O F no none l1 l2 l3 h4 h5
set_option linter.unusedVariables false in
private theorem case2 (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0))  : False := by
  by_cases l4 : O.rank (F.v 4) < O.rank (F.v 0)
  · exact case2a O F no none l1 l2 l3 l4
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 4) := fun eq => (s0_4 F no) (O.distinguish eq)
    have h4 : O.rank (F.v 0) < O.rank (F.v 4) := by omega
    exact case2b O F no none l1 l2 l3 h4
set_option linter.unusedVariables false in
private theorem case3aaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0))  : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have h15 : O.rank (F.v 0) < O.rank (F.v 15) := by
    have neq : O.rank (F.v 15) ≠ O.rank (F.v 0) := fun eq => (s0_15 F no).symm (O.distinguish eq)
    by_cases l15 : O.rank (F.v 15) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 15) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_15 F no),(s2_6 F no),(s2_15 F no),(s6_15 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be15 F)⟩) l7 l2 l6 l15).elim
    · omega
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m14 := slot14 O F l2 l6 h14
  have m15 := slot15 O F l2 l6 h15
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 10)) (b:=(F.v 11)) (c:=(F.v 12)) (d:=(F.v 13)) (e:=(F.v 14)) (f:=(F.v 15))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_14 F no),(s10_15 F no),(s11_12 F no),(s11_13 F no),(s11_14 F no),(s11_15 F no),(s12_13 F no),(s12_14 F no),(s12_15 F no),(s13_14 F no),(s13_15 F no),(s14_15 F no)])
set_option linter.unusedVariables false in
private theorem case3aaabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s7_18 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_18 F no),(s11_12 F no),(s11_13 F no),(s11_18 F no),(s12_13 F no),(s12_18 F no),(s13_18 F no)])
set_option linter.unusedVariables false in
private theorem case3aaabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 9)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_9 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s9_10 F no),(s9_11 F no),(s9_12 F no),(s9_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3aaaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case3aaabaa O F no none l1 l2 l3 l4 l5 l6 l8 l9 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case3aaabab O F no none l1 l2 l3 l4 l5 l6 l8 h7 h9
set_option linter.unusedVariables false in
private theorem case3aaabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m7 := slot7 O F l2 h7
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 7)) (b:=(F.v 8)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s7_8 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s8_10 F no),(s8_11 F no),(s8_12 F no),(s8_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3aaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case3aaaba O F no none l1 l2 l3 l4 l5 l6 l8 h7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case3aaabb O F no none l1 l2 l3 l4 l5 l6 h7 h8
set_option linter.unusedVariables false in
private theorem case3aaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0))  : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case3aaaa O F no none l1 l2 l3 l4 l5 l6 l7
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case3aaab O F no none l1 l2 l3 l4 l5 l6 h7
set_option linter.unusedVariables false in
private theorem case3aabaaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s6_18 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_18 F no),(s11_12 F no),(s11_13 F no),(s11_18 F no),(s12_13 F no),(s12_18 F no),(s13_18 F no)])
set_option linter.unusedVariables false in
private theorem case3aabaab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 9)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_9 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s9_10 F no),(s9_11 F no),(s9_12 F no),(s9_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3aabaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case3aabaaa O F no none l1 l2 l3 l4 l5 l7 l8 l9 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case3aabaab O F no none l1 l2 l3 l4 l5 l7 l8 h6 h9
set_option linter.unusedVariables false in
private theorem case3aabab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 8)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_8 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s8_10 F no),(s8_11 F no),(s8_12 F no),(s8_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3aaba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case3aabaa O F no none l1 l2 l3 l4 l5 l7 l8 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case3aabab O F no none l1 l2 l3 l4 l5 l7 h6 h8
set_option linter.unusedVariables false in
private theorem case3aabb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m6 := slot6 O F l2 h6
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 6)) (b:=(F.v 7)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s6_7 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3aab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case3aaba O F no none l1 l2 l3 l4 l5 l7 h6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case3aabb O F no none l1 l2 l3 l4 l5 h6 h7
set_option linter.unusedVariables false in
private theorem case3aa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0))  : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case3aaa O F no none l1 l2 l3 l4 l5 l6
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case3aab O F no none l1 l2 l3 l4 l5 h6
set_option linter.unusedVariables false in
private theorem case3abaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (l7 : O.rank (F.v 7) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h14 : O.rank (F.v 0) < O.rank (F.v 14) := by
    have neq : O.rank (F.v 14) ≠ O.rank (F.v 0) := fun eq => (s0_14 F no).symm (O.distinguish eq)
    by_cases l14 : O.rank (F.v 14) < O.rank (F.v 0)
    · exact (none (F.v 7) (F.v 2) (F.v 6) (F.v 14) (by simp [(s2_7 F no).symm,(s6_7 F no).symm,(s7_14 F no),(s2_6 F no),(s2_14 F no),(s6_14 F no)]) (.inl ⟨(flip (be7 F)),(be6 F),(be14 F)⟩) l7 l2 l6 l14).elim
    · omega
  have m3 := slot3 O F  h3
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m14 := slot14 O F l2 l6 h14
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 14))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_10 F no),(s3_11 F no),(s3_12 F no),(s3_13 F no),(s3_14 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_14 F no),(s11_12 F no),(s11_13 F no),(s11_14 F no),(s12_13 F no),(s12_14 F no),(s13_14 F no)])
set_option linter.unusedVariables false in
private theorem case3abab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h7 : O.rank (F.v 0) < O.rank (F.v 7)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m3 := slot3 O F  h3
  have m7 := slot7 O F l2 h7
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 7)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_7 F no),(s3_10 F no),(s3_11 F no),(s3_12 F no),(s3_13 F no),(s7_10 F no),(s7_11 F no),(s7_12 F no),(s7_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3aba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l6 : O.rank (F.v 6) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  by_cases l7 : O.rank (F.v 7) < O.rank (F.v 0)
  · exact case3abaa O F no none l1 l2 l4 l5 l6 l7 h3
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 7) := fun eq => (s0_7 F no) (O.distinguish eq)
    have h7 : O.rank (F.v 0) < O.rank (F.v 7) := by omega
    exact case3abab O F no none l1 l2 l4 l5 l6 h3 h7
set_option linter.unusedVariables false in
private theorem case3abb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) (h6 : O.rank (F.v 0) < O.rank (F.v 6)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m3 := slot3 O F  h3
  have m6 := slot6 O F l2 h6
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 3)) (b:=(F.v 6)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s3_6 F no),(s3_10 F no),(s3_11 F no),(s3_12 F no),(s3_13 F no),(s6_10 F no),(s6_11 F no),(s6_12 F no),(s6_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3ab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  by_cases l6 : O.rank (F.v 6) < O.rank (F.v 0)
  · exact case3aba O F no none l1 l2 l4 l5 l6 h3
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 6) := fun eq => (s0_6 F no) (O.distinguish eq)
    have h6 : O.rank (F.v 0) < O.rank (F.v 6) := by omega
    exact case3abb O F no none l1 l2 l4 l5 h3 h6
set_option linter.unusedVariables false in
private theorem case3a (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l2 : O.rank (F.v 2) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0))  : False := by
  by_cases l3 : O.rank (F.v 3) < O.rank (F.v 0)
  · exact case3aa O F no none l1 l2 l3 l4 l5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 3) := fun eq => (s0_3 F no) (O.distinguish eq)
    have h3 : O.rank (F.v 0) < O.rank (F.v 3) := by omega
    exact case3ab O F no none l1 l2 l4 l5 h3
set_option linter.unusedVariables false in
private theorem case3baaa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (l9 : O.rank (F.v 9) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have h18 : O.rank (F.v 0) < O.rank (F.v 18) := by
    have neq : O.rank (F.v 18) ≠ O.rank (F.v 0) := fun eq => (s0_18 F no).symm (O.distinguish eq)
    by_cases l18 : O.rank (F.v 18) < O.rank (F.v 0)
    · exact (none (F.v 9) (F.v 3) (F.v 8) (F.v 18) (by simp [(s3_9 F no).symm,(s8_9 F no).symm,(s9_18 F no),(s3_8 F no),(s3_18 F no),(s8_18 F no)]) (.inl ⟨(flip (be9 F)),(be8 F),(be18 F)⟩) l9 l3 l8 l18).elim
    · omega
  have m2 := slot2 O F  h2
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  have m18 := slot18 O F l3 l8 h18
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 10)) (c:=(F.v 11)) (d:=(F.v 12)) (e:=(F.v 13)) (f:=(F.v 18))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_10 F no),(s2_11 F no),(s2_12 F no),(s2_13 F no),(s2_18 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s10_18 F no),(s11_12 F no),(s11_13 F no),(s11_18 F no),(s12_13 F no),(s12_18 F no),(s13_18 F no)])
set_option linter.unusedVariables false in
private theorem case3baab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) (h9 : O.rank (F.v 0) < O.rank (F.v 9)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m2 := slot2 O F  h2
  have m9 := slot9 O F l3 h9
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 9)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_9 F no),(s2_10 F no),(s2_11 F no),(s2_12 F no),(s2_13 F no),(s9_10 F no),(s9_11 F no),(s9_12 F no),(s9_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3baa (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (l8 : O.rank (F.v 8) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  by_cases l9 : O.rank (F.v 9) < O.rank (F.v 0)
  · exact case3baaa O F no none l1 l3 l4 l5 l8 l9 h2
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 9) := fun eq => (s0_9 F no) (O.distinguish eq)
    have h9 : O.rank (F.v 0) < O.rank (F.v 9) := by omega
    exact case3baab O F no none l1 l3 l4 l5 l8 h2 h9
set_option linter.unusedVariables false in
private theorem case3bab (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) (h8 : O.rank (F.v 0) < O.rank (F.v 8)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m2 := slot2 O F  h2
  have m8 := slot8 O F l3 h8
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 8)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_8 F no),(s2_10 F no),(s2_11 F no),(s2_12 F no),(s2_13 F no),(s8_10 F no),(s8_11 F no),(s8_12 F no),(s8_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3ba (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l3 : O.rank (F.v 3) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  by_cases l8 : O.rank (F.v 8) < O.rank (F.v 0)
  · exact case3baa O F no none l1 l3 l4 l5 l8 h2
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 8) := fun eq => (s0_8 F no) (O.distinguish eq)
    have h8 : O.rank (F.v 0) < O.rank (F.v 8) := by omega
    exact case3bab O F no none l1 l3 l4 l5 h2 h8
set_option linter.unusedVariables false in
private theorem case3bb (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) (h3 : O.rank (F.v 0) < O.rank (F.v 3)) : False := by
  have h10 : O.rank (F.v 0) < O.rank (F.v 10) := by
    have neq : O.rank (F.v 10) ≠ O.rank (F.v 0) := fun eq => (s0_10 F no).symm (O.distinguish eq)
    by_cases l10 : O.rank (F.v 10) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 10) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_10 F no),(s1_4 F no),(s1_10 F no),(s4_10 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be10 F)⟩) l5 l1 l4 l10).elim
    · omega
  have h11 : O.rank (F.v 0) < O.rank (F.v 11) := by
    have neq : O.rank (F.v 11) ≠ O.rank (F.v 0) := fun eq => (s0_11 F no).symm (O.distinguish eq)
    by_cases l11 : O.rank (F.v 11) < O.rank (F.v 0)
    · exact (none (F.v 5) (F.v 1) (F.v 4) (F.v 11) (by simp [(s1_5 F no).symm,(s4_5 F no).symm,(s5_11 F no),(s1_4 F no),(s1_11 F no),(s4_11 F no)]) (.inl ⟨(flip (be5 F)),(be4 F),(be11 F)⟩) l5 l1 l4 l11).elim
    · omega
  have h12 : O.rank (F.v 0) < O.rank (F.v 12) := by
    have neq : O.rank (F.v 12) ≠ O.rank (F.v 0) := fun eq => (s0_12 F no).symm (O.distinguish eq)
    by_cases l12 : O.rank (F.v 12) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 12) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_12 F no),(s1_5 F no),(s1_12 F no),(s5_12 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be12 F)⟩) l4 l1 l5 l12).elim
    · omega
  have h13 : O.rank (F.v 0) < O.rank (F.v 13) := by
    have neq : O.rank (F.v 13) ≠ O.rank (F.v 0) := fun eq => (s0_13 F no).symm (O.distinguish eq)
    by_cases l13 : O.rank (F.v 13) < O.rank (F.v 0)
    · exact (none (F.v 4) (F.v 1) (F.v 5) (F.v 13) (by simp [(s1_4 F no).symm,(s4_5 F no),(s4_13 F no),(s1_5 F no),(s1_13 F no),(s5_13 F no)]) (.inl ⟨(flip (be4 F)),(be5 F),(be13 F)⟩) l4 l1 l5 l13).elim
    · omega
  have m2 := slot2 O F  h2
  have m3 := slot3 O F  h3
  have m10 := slot10 O F l1 l4 h10
  have m11 := slot11 O F l1 l4 h11
  have m12 := slot12 O F l1 l5 h12
  have m13 := slot13 O F l1 l5 h13
  apply sixSlots (O.width (F.v 0)) (a:=(F.v 2)) (b:=(F.v 3)) (c:=(F.v 10)) (d:=(F.v 11)) (e:=(F.v 12)) (f:=(F.v 13))
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact (by simp [(s2_3 F no),(s2_10 F no),(s2_11 F no),(s2_12 F no),(s2_13 F no),(s3_10 F no),(s3_11 F no),(s3_12 F no),(s3_13 F no),(s10_11 F no),(s10_12 F no),(s10_13 F no),(s11_12 F no),(s11_13 F no),(s12_13 F no)])
set_option linter.unusedVariables false in
private theorem case3b (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0)) (h2 : O.rank (F.v 0) < O.rank (F.v 2)) : False := by
  by_cases l3 : O.rank (F.v 3) < O.rank (F.v 0)
  · exact case3ba O F no none l1 l3 l4 l5 h2
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 3) := fun eq => (s0_3 F no) (O.distinguish eq)
    have h3 : O.rank (F.v 0) < O.rank (F.v 3) := by omega
    exact case3bb O F no none l1 l4 l5 h2 h3
set_option linter.unusedVariables false in
private theorem case3 (F : Ball G) (no : ¬ Short G) (none : Absent O (F.v 0)) (l1 : O.rank (F.v 1) < O.rank (F.v 0)) (l4 : O.rank (F.v 4) < O.rank (F.v 0)) (l5 : O.rank (F.v 5) < O.rank (F.v 0))  : False := by
  by_cases l2 : O.rank (F.v 2) < O.rank (F.v 0)
  · exact case3a O F no none l1 l2 l4 l5
  · have neq : O.rank (F.v 0) ≠ O.rank (F.v 2) := fun eq => (s0_2 F no) (O.distinguish eq)
    have h2 : O.rank (F.v 0) < O.rank (F.v 2) := by omega
    exact case3b O F no none l1 l4 l5 h2
set_option linter.unusedVariables false in
private theorem root0 (deg : ∀ v, 3 ≤ G.degree v) (no : ¬ Short G) (z0 z1 z4 z10 : Fin n) (none : Absent O z0) (l1 : O.rank z1 < O.rank z0) (l4 : O.rank z4 < O.rank z0) (l10 : O.rank z10 < O.rank z0) (e1 : Adj G z0 z1) (e4 : Adj G z1 z4) (e10 : Adj G z4 z10) (d0_1 : z0 ≠ z1) (d0_4 : z0 ≠ z4) (d0_10 : z0 ≠ z10) (d1_4 : z1 ≠ z4) (d1_10 : z1 ≠ z10) (d4_10 : z4 ≠ z10) : False := by
  obtain ⟨z2,z3,d2_3,d2_1,d3_1,e2,e3⟩ := twoMore e1 (deg z0)
  obtain ⟨z5,e5,d5_0,d5_4⟩ := extra z4 (flip e1) (deg z1)
  obtain ⟨z6,z7,d6_7,d6_0,d7_0,e6,e7⟩ := twoMore (flip e2) (deg z2)
  obtain ⟨z8,z9,d8_9,d8_0,d9_0,e8,e9⟩ := twoMore (flip e3) (deg z3)
  obtain ⟨z11,e11,d11_1,d11_10⟩ := extra z10 (flip e4) (deg z4)
  obtain ⟨z12,z13,d12_13,d12_1,d13_1,e12,e13⟩ := twoMore (flip e5) (deg z5)
  obtain ⟨z14,z15,d14_15,d14_2,d15_2,e14,e15⟩ := twoMore (flip e6) (deg z6)
  obtain ⟨z16,z17,d16_17,d16_2,d17_2,e16,e17⟩ := twoMore (flip e7) (deg z7)
  obtain ⟨z18,z19,d18_19,d18_3,d19_3,e18,e19⟩ := twoMore (flip e8) (deg z8)
  obtain ⟨z20,z21,d20_21,d20_3,d21_3,e20,e21⟩ := twoMore (flip e9) (deg z9)
  obtain ⟨z22,z23,d22_23,d22_4,d23_4,e22,e23⟩ := twoMore (flip e10) (deg z10)
  obtain ⟨z24,z25,d24_25,d24_4,d25_4,e24,e25⟩ := twoMore (flip e11) (deg z11)
  obtain ⟨z26,z27,d26_27,d26_5,d27_5,e26,e27⟩ := twoMore (flip e12) (deg z12)
  obtain ⟨z28,z29,d28_29,d28_5,d29_5,e28,e29⟩ := twoMore (flip e13) (deg z13)
  obtain ⟨z30,z31,d30_31,d30_6,d31_6,e30,e31⟩ := twoMore (flip e14) (deg z14)
  obtain ⟨z32,z33,d32_33,d32_6,d33_6,e32,e33⟩ := twoMore (flip e15) (deg z15)
  obtain ⟨z34,z35,d34_35,d34_7,d35_7,e34,e35⟩ := twoMore (flip e16) (deg z16)
  obtain ⟨z36,z37,d36_37,d36_7,d37_7,e36,e37⟩ := twoMore (flip e17) (deg z17)
  obtain ⟨z38,z39,d38_39,d38_8,d39_8,e38,e39⟩ := twoMore (flip e18) (deg z18)
  obtain ⟨z40,z41,d40_41,d40_8,d41_8,e40,e41⟩ := twoMore (flip e19) (deg z19)
  obtain ⟨z42,z43,d42_43,d42_9,d43_9,e42,e43⟩ := twoMore (flip e20) (deg z20)
  obtain ⟨z44,z45,d44_45,d44_9,d45_9,e44,e45⟩ := twoMore (flip e21) (deg z21)
  let f : Nat → Fin n := fun i => ([z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45] : List (Fin n))[i]?.getD z0
  let F : Ball G := ⟨f, ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,True.intro⟩,
    ⟨d0_4,d5_0.symm,d6_0.symm,d7_0.symm,d8_0.symm,d9_0.symm,d2_1.symm,d3_1.symm,d1_10,d11_1.symm,d12_1.symm,d13_1.symm,d2_3,d14_2.symm,d15_2.symm,d16_2.symm,d17_2.symm,d18_3.symm,d19_3.symm,d20_3.symm,d21_3.symm,d5_4.symm,d22_4.symm,d23_4.symm,d24_4.symm,d25_4.symm,d26_5.symm,d27_5.symm,d28_5.symm,d29_5.symm,d6_7,d30_6.symm,d31_6.symm,d32_6.symm,d33_6.symm,d34_7.symm,d35_7.symm,d36_7.symm,d37_7.symm,d8_9,d38_8.symm,d39_8.symm,d40_8.symm,d41_8.symm,d42_9.symm,d43_9.symm,d44_9.symm,d45_9.symm,d11_10.symm,d12_13,d14_15,d16_17,d18_19,d20_21,d22_23,d24_25,d26_27,d28_29,d30_31,d32_33,d34_35,d36_37,d38_39,d40_41,d42_43,d44_45,True.intro⟩⟩
  exact case0 O F no none l1 l4 l10
set_option linter.unusedVariables false in
private theorem root1 (deg : ∀ v, 3 ≤ G.degree v) (no : ¬ Short G) (z0 z1 z2 z4 : Fin n) (none : Absent O z0) (l1 : O.rank z1 < O.rank z0) (l2 : O.rank z2 < O.rank z0) (l4 : O.rank z4 < O.rank z0) (e1 : Adj G z0 z1) (e2 : Adj G z0 z2) (e4 : Adj G z1 z4) (d0_1 : z0 ≠ z1) (d0_2 : z0 ≠ z2) (d0_4 : z0 ≠ z4) (d1_2 : z1 ≠ z2) (d1_4 : z1 ≠ z4) (d2_4 : z2 ≠ z4) : False := by
  obtain ⟨z3,e3,d3_1,d3_2⟩ := extra z2 e1 (deg z0)
  obtain ⟨z5,e5,d5_0,d5_4⟩ := extra z4 (flip e1) (deg z1)
  obtain ⟨z6,z7,d6_7,d6_0,d7_0,e6,e7⟩ := twoMore (flip e2) (deg z2)
  obtain ⟨z8,z9,d8_9,d8_0,d9_0,e8,e9⟩ := twoMore (flip e3) (deg z3)
  obtain ⟨z10,z11,d10_11,d10_1,d11_1,e10,e11⟩ := twoMore (flip e4) (deg z4)
  obtain ⟨z12,z13,d12_13,d12_1,d13_1,e12,e13⟩ := twoMore (flip e5) (deg z5)
  obtain ⟨z14,z15,d14_15,d14_2,d15_2,e14,e15⟩ := twoMore (flip e6) (deg z6)
  obtain ⟨z16,z17,d16_17,d16_2,d17_2,e16,e17⟩ := twoMore (flip e7) (deg z7)
  obtain ⟨z18,z19,d18_19,d18_3,d19_3,e18,e19⟩ := twoMore (flip e8) (deg z8)
  obtain ⟨z20,z21,d20_21,d20_3,d21_3,e20,e21⟩ := twoMore (flip e9) (deg z9)
  obtain ⟨z22,z23,d22_23,d22_4,d23_4,e22,e23⟩ := twoMore (flip e10) (deg z10)
  obtain ⟨z24,z25,d24_25,d24_4,d25_4,e24,e25⟩ := twoMore (flip e11) (deg z11)
  obtain ⟨z26,z27,d26_27,d26_5,d27_5,e26,e27⟩ := twoMore (flip e12) (deg z12)
  obtain ⟨z28,z29,d28_29,d28_5,d29_5,e28,e29⟩ := twoMore (flip e13) (deg z13)
  obtain ⟨z30,z31,d30_31,d30_6,d31_6,e30,e31⟩ := twoMore (flip e14) (deg z14)
  obtain ⟨z32,z33,d32_33,d32_6,d33_6,e32,e33⟩ := twoMore (flip e15) (deg z15)
  obtain ⟨z34,z35,d34_35,d34_7,d35_7,e34,e35⟩ := twoMore (flip e16) (deg z16)
  obtain ⟨z36,z37,d36_37,d36_7,d37_7,e36,e37⟩ := twoMore (flip e17) (deg z17)
  obtain ⟨z38,z39,d38_39,d38_8,d39_8,e38,e39⟩ := twoMore (flip e18) (deg z18)
  obtain ⟨z40,z41,d40_41,d40_8,d41_8,e40,e41⟩ := twoMore (flip e19) (deg z19)
  obtain ⟨z42,z43,d42_43,d42_9,d43_9,e42,e43⟩ := twoMore (flip e20) (deg z20)
  obtain ⟨z44,z45,d44_45,d44_9,d45_9,e44,e45⟩ := twoMore (flip e21) (deg z21)
  let f : Nat → Fin n := fun i => ([z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45] : List (Fin n))[i]?.getD z0
  let F : Ball G := ⟨f, ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,True.intro⟩,
    ⟨d0_4,d5_0.symm,d6_0.symm,d7_0.symm,d8_0.symm,d9_0.symm,d1_2,d3_1.symm,d10_1.symm,d11_1.symm,d12_1.symm,d13_1.symm,d3_2.symm,d14_2.symm,d15_2.symm,d16_2.symm,d17_2.symm,d18_3.symm,d19_3.symm,d20_3.symm,d21_3.symm,d5_4.symm,d22_4.symm,d23_4.symm,d24_4.symm,d25_4.symm,d26_5.symm,d27_5.symm,d28_5.symm,d29_5.symm,d6_7,d30_6.symm,d31_6.symm,d32_6.symm,d33_6.symm,d34_7.symm,d35_7.symm,d36_7.symm,d37_7.symm,d8_9,d38_8.symm,d39_8.symm,d40_8.symm,d41_8.symm,d42_9.symm,d43_9.symm,d44_9.symm,d45_9.symm,d10_11,d12_13,d14_15,d16_17,d18_19,d20_21,d22_23,d24_25,d26_27,d28_29,d30_31,d32_33,d34_35,d36_37,d38_39,d40_41,d42_43,d44_45,True.intro⟩⟩
  exact case1 O F no none l1 l2 l4
set_option linter.unusedVariables false in
private theorem root2 (deg : ∀ v, 3 ≤ G.degree v) (no : ¬ Short G) (z0 z1 z2 z3 : Fin n) (none : Absent O z0) (l1 : O.rank z1 < O.rank z0) (l2 : O.rank z2 < O.rank z0) (l3 : O.rank z3 < O.rank z0) (e1 : Adj G z0 z1) (e2 : Adj G z0 z2) (e3 : Adj G z0 z3) (d0_1 : z0 ≠ z1) (d0_2 : z0 ≠ z2) (d0_3 : z0 ≠ z3) (d1_2 : z1 ≠ z2) (d1_3 : z1 ≠ z3) (d2_3 : z2 ≠ z3) : False := by
  obtain ⟨z4,z5,d4_5,d4_0,d5_0,e4,e5⟩ := twoMore (flip e1) (deg z1)
  obtain ⟨z6,z7,d6_7,d6_0,d7_0,e6,e7⟩ := twoMore (flip e2) (deg z2)
  obtain ⟨z8,z9,d8_9,d8_0,d9_0,e8,e9⟩ := twoMore (flip e3) (deg z3)
  obtain ⟨z10,z11,d10_11,d10_1,d11_1,e10,e11⟩ := twoMore (flip e4) (deg z4)
  obtain ⟨z12,z13,d12_13,d12_1,d13_1,e12,e13⟩ := twoMore (flip e5) (deg z5)
  obtain ⟨z14,z15,d14_15,d14_2,d15_2,e14,e15⟩ := twoMore (flip e6) (deg z6)
  obtain ⟨z16,z17,d16_17,d16_2,d17_2,e16,e17⟩ := twoMore (flip e7) (deg z7)
  obtain ⟨z18,z19,d18_19,d18_3,d19_3,e18,e19⟩ := twoMore (flip e8) (deg z8)
  obtain ⟨z20,z21,d20_21,d20_3,d21_3,e20,e21⟩ := twoMore (flip e9) (deg z9)
  obtain ⟨z22,z23,d22_23,d22_4,d23_4,e22,e23⟩ := twoMore (flip e10) (deg z10)
  obtain ⟨z24,z25,d24_25,d24_4,d25_4,e24,e25⟩ := twoMore (flip e11) (deg z11)
  obtain ⟨z26,z27,d26_27,d26_5,d27_5,e26,e27⟩ := twoMore (flip e12) (deg z12)
  obtain ⟨z28,z29,d28_29,d28_5,d29_5,e28,e29⟩ := twoMore (flip e13) (deg z13)
  obtain ⟨z30,z31,d30_31,d30_6,d31_6,e30,e31⟩ := twoMore (flip e14) (deg z14)
  obtain ⟨z32,z33,d32_33,d32_6,d33_6,e32,e33⟩ := twoMore (flip e15) (deg z15)
  obtain ⟨z34,z35,d34_35,d34_7,d35_7,e34,e35⟩ := twoMore (flip e16) (deg z16)
  obtain ⟨z36,z37,d36_37,d36_7,d37_7,e36,e37⟩ := twoMore (flip e17) (deg z17)
  obtain ⟨z38,z39,d38_39,d38_8,d39_8,e38,e39⟩ := twoMore (flip e18) (deg z18)
  obtain ⟨z40,z41,d40_41,d40_8,d41_8,e40,e41⟩ := twoMore (flip e19) (deg z19)
  obtain ⟨z42,z43,d42_43,d42_9,d43_9,e42,e43⟩ := twoMore (flip e20) (deg z20)
  obtain ⟨z44,z45,d44_45,d44_9,d45_9,e44,e45⟩ := twoMore (flip e21) (deg z21)
  let f : Nat → Fin n := fun i => ([z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45] : List (Fin n))[i]?.getD z0
  let F : Ball G := ⟨f, ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,True.intro⟩,
    ⟨d4_0.symm,d5_0.symm,d6_0.symm,d7_0.symm,d8_0.symm,d9_0.symm,d1_2,d1_3,d10_1.symm,d11_1.symm,d12_1.symm,d13_1.symm,d2_3,d14_2.symm,d15_2.symm,d16_2.symm,d17_2.symm,d18_3.symm,d19_3.symm,d20_3.symm,d21_3.symm,d4_5,d22_4.symm,d23_4.symm,d24_4.symm,d25_4.symm,d26_5.symm,d27_5.symm,d28_5.symm,d29_5.symm,d6_7,d30_6.symm,d31_6.symm,d32_6.symm,d33_6.symm,d34_7.symm,d35_7.symm,d36_7.symm,d37_7.symm,d8_9,d38_8.symm,d39_8.symm,d40_8.symm,d41_8.symm,d42_9.symm,d43_9.symm,d44_9.symm,d45_9.symm,d10_11,d12_13,d14_15,d16_17,d18_19,d20_21,d22_23,d24_25,d26_27,d28_29,d30_31,d32_33,d34_35,d36_37,d38_39,d40_41,d42_43,d44_45,True.intro⟩⟩
  exact case2 O F no none l1 l2 l3
set_option linter.unusedVariables false in
private theorem root3 (deg : ∀ v, 3 ≤ G.degree v) (no : ¬ Short G) (z0 z1 z4 z5 : Fin n) (none : Absent O z0) (l1 : O.rank z1 < O.rank z0) (l4 : O.rank z4 < O.rank z0) (l5 : O.rank z5 < O.rank z0) (e1 : Adj G z0 z1) (e4 : Adj G z1 z4) (e5 : Adj G z1 z5) (d0_1 : z0 ≠ z1) (d0_4 : z0 ≠ z4) (d0_5 : z0 ≠ z5) (d1_4 : z1 ≠ z4) (d1_5 : z1 ≠ z5) (d4_5 : z4 ≠ z5) : False := by
  obtain ⟨z2,z3,d2_3,d2_1,d3_1,e2,e3⟩ := twoMore e1 (deg z0)
  obtain ⟨z6,z7,d6_7,d6_0,d7_0,e6,e7⟩ := twoMore (flip e2) (deg z2)
  obtain ⟨z8,z9,d8_9,d8_0,d9_0,e8,e9⟩ := twoMore (flip e3) (deg z3)
  obtain ⟨z10,z11,d10_11,d10_1,d11_1,e10,e11⟩ := twoMore (flip e4) (deg z4)
  obtain ⟨z12,z13,d12_13,d12_1,d13_1,e12,e13⟩ := twoMore (flip e5) (deg z5)
  obtain ⟨z14,z15,d14_15,d14_2,d15_2,e14,e15⟩ := twoMore (flip e6) (deg z6)
  obtain ⟨z16,z17,d16_17,d16_2,d17_2,e16,e17⟩ := twoMore (flip e7) (deg z7)
  obtain ⟨z18,z19,d18_19,d18_3,d19_3,e18,e19⟩ := twoMore (flip e8) (deg z8)
  obtain ⟨z20,z21,d20_21,d20_3,d21_3,e20,e21⟩ := twoMore (flip e9) (deg z9)
  obtain ⟨z22,z23,d22_23,d22_4,d23_4,e22,e23⟩ := twoMore (flip e10) (deg z10)
  obtain ⟨z24,z25,d24_25,d24_4,d25_4,e24,e25⟩ := twoMore (flip e11) (deg z11)
  obtain ⟨z26,z27,d26_27,d26_5,d27_5,e26,e27⟩ := twoMore (flip e12) (deg z12)
  obtain ⟨z28,z29,d28_29,d28_5,d29_5,e28,e29⟩ := twoMore (flip e13) (deg z13)
  obtain ⟨z30,z31,d30_31,d30_6,d31_6,e30,e31⟩ := twoMore (flip e14) (deg z14)
  obtain ⟨z32,z33,d32_33,d32_6,d33_6,e32,e33⟩ := twoMore (flip e15) (deg z15)
  obtain ⟨z34,z35,d34_35,d34_7,d35_7,e34,e35⟩ := twoMore (flip e16) (deg z16)
  obtain ⟨z36,z37,d36_37,d36_7,d37_7,e36,e37⟩ := twoMore (flip e17) (deg z17)
  obtain ⟨z38,z39,d38_39,d38_8,d39_8,e38,e39⟩ := twoMore (flip e18) (deg z18)
  obtain ⟨z40,z41,d40_41,d40_8,d41_8,e40,e41⟩ := twoMore (flip e19) (deg z19)
  obtain ⟨z42,z43,d42_43,d42_9,d43_9,e42,e43⟩ := twoMore (flip e20) (deg z20)
  obtain ⟨z44,z45,d44_45,d44_9,d45_9,e44,e45⟩ := twoMore (flip e21) (deg z21)
  let f : Nat → Fin n := fun i => ([z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45] : List (Fin n))[i]?.getD z0
  let F : Ball G := ⟨f, ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,True.intro⟩,
    ⟨d0_4,d0_5,d6_0.symm,d7_0.symm,d8_0.symm,d9_0.symm,d2_1.symm,d3_1.symm,d10_1.symm,d11_1.symm,d12_1.symm,d13_1.symm,d2_3,d14_2.symm,d15_2.symm,d16_2.symm,d17_2.symm,d18_3.symm,d19_3.symm,d20_3.symm,d21_3.symm,d4_5,d22_4.symm,d23_4.symm,d24_4.symm,d25_4.symm,d26_5.symm,d27_5.symm,d28_5.symm,d29_5.symm,d6_7,d30_6.symm,d31_6.symm,d32_6.symm,d33_6.symm,d34_7.symm,d35_7.symm,d36_7.symm,d37_7.symm,d8_9,d38_8.symm,d39_8.symm,d40_8.symm,d41_8.symm,d42_9.symm,d43_9.symm,d44_9.symm,d45_9.symm,d10_11,d12_13,d14_15,d16_17,d18_19,d20_21,d22_23,d24_25,d26_27,d28_29,d30_31,d32_33,d34_35,d36_37,d38_39,d40_41,d42_43,d44_45,True.intro⟩⟩
  exact case3 O F no none l1 l4 l5
/-- A nonempty graph of minimum degree at least three with a width-five
elimination certificate contains a simple cycle of length between three and six. -/
theorem girth_le_six_of_width_five (O : EliminationCertificate G 5) (nonempty : 0<n) (deg : ∀ v, 3 ≤ G.degree v) :
    ∃ k, k ≤ 6 ∧ G.HasCycleOfLen k := by
  classical
  apply Classical.byContradiction
  change (¬ Short G) → False
  intro no
  let x : Fin n := ⟨0,nonempty⟩
  have pos : 0 < (List.finRange n).countP (G.adj x) := Nat.lt_of_lt_of_le (by decide : 0<3) (deg x)
  obtain ⟨y,_,xy⟩ := List.countP_pos_iff.mp pos
  obtain ⟨u,v,uv,uy,vy,xu,xv⟩ := twoMore (G:=G) (v:=x) (w:=y) xy (deg x)
  have existsP : ∃ k, Four G O.rank k := by
    refine ⟨max (max (O.rank x) (O.rank y)) (max (O.rank u) (O.rank v)),
      x,y,u,v,?_,.inr ⟨xy,xu,xv⟩,by omega,by omega,by omega,by omega⟩
    simp [different (G:=G) (x:=x) (y:=y) xy, different xu, different xv, uv,uy.symm,vy.symm]
  obtain ⟨k,⟨a,b,c,d,nd,sh,ak,bk,ck,dk⟩,first⟩ := leastRank id (Four G O.rank) existsP
  have noEarly {t} (tk : t=k) {a b c d : Fin n} (nd : [a,b,c,d].Nodup)
      (sh : Shape G a b c d) (a' : O.rank a < t) (b' : O.rank b < t)
      (c' : O.rank c < t) (d' : O.rank d < t) : False := by
    subst t
    exact first (k-1) (by change k-1<k; omega)
      ⟨a,b,c,d,nd,sh,by omega,by omega,by omega,by omega⟩
  have none {v} (h : O.rank v=k) : Absent O v := by
    intro a b c d nd sh l1 l2 l3 l4
    exact noEarly h nd sh l1 l2 l3 l4
  have hit : O.rank a=k ∨ O.rank b=k ∨ O.rank c=k ∨ O.rank d=k := by
    by_cases ha : O.rank a=k
    · exact .inl ha
    by_cases hb : O.rank b=k
    · exact .inr (.inl hb)
    by_cases hc : O.rank c=k
    · exact .inr (.inr (.inl hc))
    by_cases hd : O.rank d=k
    · exact .inr (.inr (.inr hd))
    exact (noEarly (t:=k) rfl nd sh (by omega) (by omega) (by omega) (by omega)).elim
  have firstN := (List.nodup_cons.mp nd).1
  have tailN := (List.nodup_cons.mp nd).2
  have secondN := (List.nodup_cons.mp tailN).1
  have thirdN := (List.nodup_cons.mp (List.nodup_cons.mp tailN).2).1
  have ab : a≠b := fun eq => firstN (by simp [eq])
  have ac : a≠c := fun eq => firstN (by simp [eq])
  have ad : a≠d := fun eq => firstN (by simp [eq])
  have bc : b≠c := fun eq => secondN (by simp [eq])
  have bd : b≠d := fun eq => secondN (by simp [eq])
  have cd : c≠d := fun eq => thirdN (by simp [eq])
  have lt {i j} (le : O.rank i ≤ k) (eq : O.rank j=k) (ne : i≠j) : O.rank i < O.rank j := by
    have nr : O.rank i ≠ O.rank j := fun e => ne (O.distinguish e)
    omega
  rcases sh with ⟨eab,ebc,ecd⟩|⟨eab,eac,ead⟩ <;> rcases hit with h|h|h|h
  · exact root0 O deg no a b c d (none h) (lt bk h ab.symm) (lt ck h ac.symm) (lt dk h ad.symm) eab ebc ecd ab ac ad bc bd cd
  · exact root1 O deg no b c a d (none h) (lt ck h bc.symm) (lt ak h ab) (lt dk h bd.symm) ebc (flip eab) ecd bc ab.symm bd ac.symm cd ad
  · exact root1 O deg no c b d a (none h) (lt bk h bc) (lt dk h cd.symm) (lt ak h ac) (flip ebc) ecd (flip eab) bc.symm cd ac.symm bd ab.symm ad.symm
  · exact root0 O deg no d c b a (none h) (lt ck h cd) (lt bk h bd) (lt ak h ad) (flip ecd) (flip ebc) (flip eab) cd.symm bd.symm ad.symm bc.symm ac.symm ab.symm
  · exact root2 O deg no a b c d (none h) (lt bk h ab.symm) (lt ck h ac.symm) (lt dk h ad.symm) eab eac ead ab ac ad bc bd cd
  · exact root3 O deg no b a c d (none h) (lt ak h ab) (lt ck h bc.symm) (lt dk h bd.symm) (flip eab) eac ead ab.symm bc bd ac ad cd
  · exact root3 O deg no c a b d (none h) (lt ak h ac) (lt bk h bc) (lt dk h cd.symm) (flip eac) eab ead ac.symm bc.symm cd ab ad bd
  · exact root3 O deg no d a b c (none h) (lt ak h ad) (lt bk h bd) (lt ck h cd) (flip ead) eab eac ad.symm bd.symm cd.symm ab ac bc
/-- Width five forces a triangle, a quadrilateral, a pentagon, or a hexagon. -/
theorem triangle_square_pentagon_or_hexagon_of_width_five (O : EliminationCertificate G 5) (hn : 0<n) (deg : ∀ v, 3 ≤ G.degree v) :
    G.HasCycleOfLen 3 ∨ G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 5 ∨ G.HasCycleOfLen 6 := by
  obtain ⟨k,hi,h⟩ := girth_le_six_of_width_five O hn deg
  have lo := h.choose
  have cases : k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end WidthFiveGirth

-- R7 GIRTH END

end ErdosGyarfas.Round7Search
