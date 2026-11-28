import ErdosGyarfas.Problem
import ErdosGyarfas.Counterexample
import ErdosGyarfas.Round4Search

namespace ErdosGyarfas.Round5Search

open Structural

/-- A width-`k` elimination order in the standard chordal-completion formulation.
The bag after a vertex contains its later neighbors in the completion. Original
edges must be covered and each later neighborhood must be a clique in the completion. -/
structure EliminationCertificate {n : Nat} (G : SimpleGraphFin n) (k : Nat) where
  rank : Fin n → Nat
  distinguish : Function.Injective rank
  later : Fin n → List (Fin n)
  increasing : ∀ x y, y ∈ later x → rank x < rank y
  covers : ∀ x y, G.adj x y = true → rank x < rank y → y ∈ later x
  clique : ∀ x y z, y ∈ later x → z ∈ later x → rank y < rank z → z ∈ later y
  width : ∀ x, (later x).length ≤ k

variable {n : Nat} {G : SimpleGraphFin n}

private theorem edge_ne {x y : Fin n} (e : G.adj x y = true) : x ≠ y := by
  rintro rfl
  simp [G.loopless] at e

private theorem mem_neighbors {x y : Fin n} : y ∈ neighbors G x ↔ G.adj x y = true := by
  simp [neighbors,List.mem_finRange]

private theorem near_len (x : Fin n) : (neighbors G x).length = G.degree x :=
  List.countP_eq_length_filter.symm

private theorem other_mem {x y z : Fin n} :
    z ∈ (neighbors G x).erase y ↔ z ≠ y ∧ G.adj x z = true := by
  have nd : (neighbors G x).Nodup := (List.nodup_finRange n).filter _
  rw [nd.mem_erase_iff,mem_neighbors]

private theorem two_others {x y : Fin n} (e : G.adj x y = true) (deg : 3 ≤ G.degree x) :
    2 ≤ ((neighbors G x).erase y).length := by
  rw [List.length_erase_of_mem (mem_neighbors.mpr e),near_len]
  omega

private theorem overlap_of_three (A B T : List (Fin n)) (an : A.Nodup) (bn : B.Nodup)
    (asub : A ⊆ T) (bsub : B ⊆ T) (largeA : 2 ≤ A.length) (largeB : 2 ≤ B.length)
    (small : T.length ≤ 3) : ∃ x, x ∈ A ∧ x ∈ B := by
  apply Classical.byContradiction
  intro none
  have nd : (A++B).Nodup := List.nodup_append.mpr ⟨an,bn,by
    rintro x hx _ hy rfl
    exact none ⟨x,hx,hy⟩⟩
  have bound := nd.length_le_of_subset (l₂:=T) (fun _ h => (List.mem_append.mp h).elim (asub ·) (bsub ·))
  rw [List.length_append] at bound
  omega

private theorem least_with_rank {α : Type} (f : α → Nat) (P : α → Prop) (existsP : ∃ x,P x) :
    ∃ p, P p ∧ ∀ y, f y < f p → ¬ P y := by
  obtain ⟨x,hx⟩ := existsP
  have desc (m : Nat) (z : α) (eq : f z = m) (hz : P z) :
      ∃ p, P p ∧ ∀ y, f y < f p → ¬ P y := by
    induction m using Nat.strongRecOn generalizing z with
    | ind m ih =>
      by_cases less : ∃ y, f y < m ∧ P y
      · obtain ⟨y,hy,py⟩ := less
        exact ih (f y) hy y rfl py
      · exact ⟨z,hz,fun y h py => less ⟨y,eq ▸ h,py⟩⟩
  exact desc _ x rfl hx

private theorem triangle_of_edges {a b c : Fin n}
    (ab : G.adj a b = true) (bc : G.adj b c = true) (ca : G.adj c a = true) :
    G.HasCycleOfLen 3 := by
  let w : SegmentWalk G a [a,b,c] a := .step ab (.step bc (.step ca (.nil _)))
  exact w.toCycle (by simp [edge_ne ab,edge_ne bc,(edge_ne ca).symm]) (by change 3 ≤ 3; decide)

/-- Every nonempty graph of minimum degree three and treewidth at most three
has a triangle or a square. The width input is a perfect elimination order of
a chordal completion, and edges of the output cycle lie in the original graph. -/
theorem triangle_or_square_of_width_three (order : EliminationCertificate G 3)
    (nonempty : 0 < n) (degree : ∀ x, 3 ≤ G.degree x) :
    G.HasCycleOfLen 3 ∨ G.HasCycleOfLen 4 := by
  classical
  by_cases square : G.HasCycleOfLen 4
  · exact Or.inr square
  left
  let a : Fin n := ⟨0,nonempty⟩
  have pos : 0 < (List.finRange n).countP (G.adj a) := Nat.lt_of_lt_of_le (by decide : 0<3) (degree a)
  obtain ⟨b,_,ab⟩ := List.countP_pos_iff.mp pos
  have unequal : order.rank a ≠ order.rank b := fun e => edge_ne ab (order.distinguish e)
  let reached (z : Fin n) : Prop := ∃ x, z ∈ order.later x
  have existsReached : ∃ z, reached z := by
    by_cases before : order.rank a < order.rank b
    · exact ⟨b,a,order.covers _ _ ab before⟩
    · exact ⟨a,b,order.covers _ _ ((G.symm ..).trans ab) (by omega)⟩
  obtain ⟨p,⟨x,hx⟩,earliest⟩ := least_with_rank order.rank reached existsReached
  have forward {v y : Fin n} (vp : order.rank v < order.rank p) (e : G.adj v y = true) :
      y ∈ order.later v := by
    by_cases lt : order.rank v < order.rank y
    · exact order.covers _ _ e lt
    · have ne : order.rank v ≠ order.rank y := fun eq => edge_ne e (order.distinguish eq)
      exact (earliest v vp ⟨y,order.covers _ _ ((G.symm ..).trans e) (by omega)⟩).elim
  have saturated {v y : Fin n} (vp : order.rank v < order.rank p) (inBag : y ∈ order.later v) :
      G.adj v y = true := by
    apply Classical.byContradiction
    intro absent
    have nnd : (neighbors G v).Nodup := (List.nodup_finRange n).filter _
    have nd : (y::neighbors G v).Nodup := List.nodup_cons.mpr ⟨fun h => absent (mem_neighbors.mp h),nnd⟩
    have bound := nd.length_le_of_subset (l₂:=order.later v) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact inBag
      · exact forward vp (mem_neighbors.mp ht))
    rw [List.length_cons,near_len] at bound
    have := order.width v
    have := degree v
    omega
  have inBag {v : Fin n} (pv : p ∈ order.later v) :
      (neighbors G v).erase p ⊆ order.later p := by
    intro t ht
    obtain ⟨ne,vt⟩ := other_mem.mp ht
    have earlier := order.increasing _ _ pv
    have tv := forward earlier vt
    have ranks : order.rank p ≠ order.rank t := fun e => ne (order.distinguish e).symm
    by_cases before : order.rank t < order.rank p
    · exact (earliest t before ⟨v,tv⟩).elim
    · exact order.clique _ _ _ pv tv (by omega)
  have unique (v : Fin n) (hv : p ∈ order.later v) : v=x := by
    apply Classical.byContradiction
    intro ne
    have vp := saturated (order.increasing _ _ hv) hv
    have xp := saturated (order.increasing _ _ hx) hx
    obtain ⟨t,tv,tx⟩ := overlap_of_three _ _ (order.later p)
      (((List.nodup_finRange n).filter _).erase _) (((List.nodup_finRange n).filter _).erase _)
      (inBag hv) (inBag hx) (two_others vp (degree v)) (two_others xp (degree x)) (order.width p)
    obtain ⟨np,vt⟩ := other_mem.mp tv
    exact square (four_cycle_of_common_neighbors ne np.symm vp xp vt (other_mem.mp tx).2)
  have xp := saturated (order.increasing _ _ hx) hx
  have remaining : (neighbors G p).erase x ⊆ order.later p := by
    intro t ht
    obtain ⟨ne,pt⟩ := other_mem.mp ht
    have ranks : order.rank p ≠ order.rank t := fun e => edge_ne pt (order.distinguish e)
    by_cases lt : order.rank p < order.rank t
    · exact order.covers _ _ pt lt
    · exact (ne (unique t (order.covers _ _ ((G.symm ..).trans pt) (by omega)))).elim
  obtain ⟨t,tx,tp⟩ := overlap_of_three _ _ (order.later p)
    (((List.nodup_finRange n).filter _).erase _) (((List.nodup_finRange n).filter _).erase _)
    (inBag hx) remaining (two_others xp (degree x)) (two_others ((G.symm ..).trans xp) (degree p)) (order.width p)
  exact triangle_of_edges xp (other_mem.mp tp).2 ((G.symm ..).trans (other_mem.mp tx).2)

/-- The first vertex in an elimination order sees all its original neighbors later. -/
theorem minDegree_le_width {k d : Nat} (order : EliminationCertificate G k) (nonempty : 0 < n)
    (degree : ∀ x, d ≤ G.degree x) : d ≤ k := by
  obtain ⟨v,_,first⟩ := least_with_rank order.rank (fun _ => True) ⟨⟨0,nonempty⟩,trivial⟩
  have nd : (neighbors G v).Nodup := (List.nodup_finRange n).filter _
  have le := nd.length_le_of_subset (l₂:=order.later v) (by
    intro y hy
    have vy := mem_neighbors.mp hy
    have ne : order.rank v ≠ order.rank y := fun eq => edge_ne vy (order.distinguish eq)
    have h : ¬ order.rank y < order.rank v := fun lt => first y lt trivial
    exact order.covers _ _ vy (by omega))
  rw [near_len] at le
  exact Nat.le_trans (degree v) (Nat.le_trans le (order.width v))

/-- Search one simple path branch, closing the cycle at the root after exactly
the prescribed number of additional vertices. -/
def closesBranch (rows : Fin n → List (Fin n)) (root here : Fin n) (used : List (Fin n)) : Nat → Bool
  | 0 => (rows here).contains root
  | d+1 => (rows here).any fun x => !used.contains x && closesBranch rows root x (x::used) d

private theorem branch_of_ordering (rows : Fin n → List (Fin n))
    (cover : ∀ v w, G.adj v w = true → w ∈ rows v)
    {L : Nat} (hL : 0 < L) (c : Fin L → Fin n) (inj : Function.Injective c)
    (edges : ∀ i : Fin L, G.adj (c i) (c ⟨(i.val+1)%L,Nat.mod_lt _ hL⟩) = true)
    (d i : Nat) (hi : i < L) (len : i+d+1=L) (used : List (Fin n))
    (earlier : ∀ x ∈ used, ∃ j : Fin L, j.val ≤ i ∧ c j = x) :
    closesBranch rows (c ⟨0,hL⟩) (c ⟨i,hi⟩) used d = true := by
  induction d generalizing i used with
  | zero =>
    apply List.contains_iff_mem.mpr
    have e := edges ⟨i,hi⟩
    have eq : i+1=L := by omega
    simpa [eq] using cover _ _ e
  | succ d ih =>
    have next : i+1 < L := by omega
    let j : Fin L := ⟨i+1,next⟩
    have e := edges ⟨i,hi⟩
    have mem : c j ∈ rows (c ⟨i,hi⟩) := by
      simpa only [j,Nat.mod_eq_of_lt next] using cover _ _ e
    have fresh : c j ∉ used := by
      intro already
      obtain ⟨a,ha,eq⟩ := earlier _ already
      have eq' := congrArg Fin.val (inj eq)
      change a.val=i+1 at eq'
      omega
    simp only [closesBranch,List.any_eq_true,Bool.and_eq_true]
    refine ⟨c j,mem,by simp [fresh],ih (i+1) next (by omega) (c j::used) ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨j,Nat.le_refl _,rfl⟩
    · obtain ⟨a,ha,eq⟩ := earlier _ hx
      exact ⟨a,by omega,eq⟩

/-- It suffices to check one bounded branch per directed starting edge. The
candidate rows may overapproximate the neighbors, so no completeness of an
enumeration routine is being assumed. -/
theorem no_cycle_of_branch_checks (rows : Fin n → List (Fin n))
    (cover : ∀ v w, G.adj v w = true → w ∈ rows v) {L : Nat} (long : 3 ≤ L)
    (checked : ∀ r, ∀ v ∈ rows r, closesBranch rows r v [v,r] (L-2) = false) :
    ¬ G.HasCycleOfLen L := by
  rintro ⟨_,c,ci,ce⟩
  let z : Fin L := ⟨0,by omega⟩
  let o : Fin L := ⟨1,by omega⟩
  have mem : c o ∈ rows (c z) := by
    have he := ce z
    simpa only [o,z,Nat.zero_add,Nat.mod_eq_of_lt (show 1<L by omega)] using cover _ _ he
  have hit := branch_of_ordering rows cover (by omega) c ci ce (L-2) 1 (by omega) (by omega)
    [c o,c z] (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨o,Nat.le_refl _,rfl⟩
      · exact ⟨z,Nat.zero_le _,rfl⟩)
  have no := checked (c z) (c o) mem
  rw [no] at hit
  contradiction

namespace EliminationCertificate

variable {k : Nat} (E : EliminationCertificate G k)

/-- Parents are the earliest later neighbors in the chordal completion. -/
def IsParent (v p : Fin n) : Prop :=
  p ∈ E.later v ∧ ∀ t ∈ E.later v, E.rank p ≤ E.rank t

/-- The descendant relation is oriented from a vertex up to one of its ancestors. -/
inductive Ascends : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Ascends v v
  | next {v p a : Fin n} : E.IsParent v p → Ascends p a → Ascends v a

theorem parent_exists {v y : Fin n} (hy : y ∈ E.later v) : ∃ p, E.IsParent v p := by
  obtain ⟨p,mem,least⟩ := least_with_rank E.rank (fun z => z ∈ E.later v) ⟨y,hy⟩
  exact ⟨p,mem,fun t ht => Nat.le_of_not_gt (fun h => least t h ht)⟩

theorem parent_unique {v p q : Fin n} (a : E.IsParent v p) (b : E.IsParent v q) : p=q :=
  E.distinguish (Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1))

/-- Every non-parent vertex in a lower bag propagates to the parent's later bag. -/
theorem parent_bag {v p t : Fin n} (h : E.IsParent v p) (ht : t ∈ E.later v) :
    t = p ∨ t ∈ E.later p := by
  by_cases eq : t=p
  · exact Or.inl eq
  · have lt : E.rank p < E.rank t := Nat.lt_of_le_of_ne (h.2 _ ht)
      (fun e => eq (E.distinguish e).symm)
    exact Or.inr (E.clique _ _ _ h.1 ht lt)

theorem ascends_trans {v p a : Fin n} (vp : E.Ascends v p) (pa : E.Ascends p a) :
    E.Ascends v a := by
  induction vp with
  | refl => exact pa
  | next h _ ih => exact .next h (ih pa)

theorem ascends_monotone {v a : Fin n} (h : E.Ascends v a) : E.rank v ≤ E.rank a := by
  induction h with
  | refl => exact Nat.le_refl _
  | next par _ ih => exact Nat.le_trans (Nat.le_of_lt (E.increasing _ _ par.1)) ih

/-- An edge of the completion follows the elimination tree as far as its later endpoint. -/
theorem later_is_ancestor {v y : Fin n} (hy : y ∈ E.later v) : E.Ascends v y := by
  obtain ⟨p,par⟩ := E.parent_exists hy
  rcases E.parent_bag par hy with rfl | carried
  · exact .next par (.refl _)
  · exact .next par (later_is_ancestor carried)
termination_by E.rank y - E.rank v
decreasing_by
  have := E.increasing _ _ par.1
  have := E.increasing _ _ carried
  omega

theorem ancestors_comparable {v a b : Fin n} (ha : E.Ascends v a) (hb : E.Ascends v b) :
    E.Ascends a b ∨ E.Ascends b a := by
  induction ha with
  | refl => exact .inl hb
  | @next v p a pa tail ih =>
    cases hb with
    | refl => exact .inr (.next pa tail)
    | next pb tail' =>
      obtain rfl := E.parent_unique pa pb
      exact ih tail'

theorem edge_comparable {v w : Fin n} (e : G.adj v w = true) :
    E.Ascends v w ∨ E.Ascends w v := by
  have ne : E.rank v ≠ E.rank w := fun h => edge_ne e (E.distinguish h)
  by_cases lt : E.rank v < E.rank w
  · exact Or.inl (E.later_is_ancestor (E.covers _ _ e lt))
  · exact Or.inr (E.later_is_ancestor (E.covers _ _ ((G.symm ..).trans e) (by omega)))

private theorem forward_boundary {v a w : Fin n} (path : E.Ascends v a) (edge : w ∈ E.later v) :
    E.Ascends w a ∨ w ∈ E.later a := by
  induction path with
  | refl => exact .inr edge
  | next par tail ih =>
    rcases E.parent_bag par edge with rfl | carried
    · exact .inl tail
    · exact ih carried

/-- Every original edge leaving a descendant region ends at a member of its
root's later bag. The separator has at most the certified width, even when the
original graph is disconnected or some bags have unused slots. -/
theorem subtree_boundary {v a w : Fin n} (inside : E.Ascends v a) (e : G.adj v w = true)
    (outside : ¬ E.Ascends w a) : w ∈ E.later a := by
  by_cases lt : E.rank v < E.rank w
  · exact (E.forward_boundary inside (E.covers _ _ e lt)).resolve_left outside
  · have ne : E.rank v ≠ E.rank w := fun h => edge_ne e (E.distinguish h)
    have desc := E.later_is_ancestor (E.covers _ _ ((G.symm ..).trans e) (by omega))
    exact (outside (E.ascends_trans desc inside)).elim

private theorem child_incomparable {a b p : Fin n} (ap : E.IsParent a p) (bp : E.IsParent b p)
    (ne : a ≠ b) : ¬ E.Ascends a b := by
  intro ab
  cases ab with
  | refl => exact ne rfl
  | next aq tail =>
    obtain rfl := E.parent_unique ap aq
    have := E.ascends_monotone tail
    have := E.increasing _ _ bp.1
    omega

theorem sibling_regions_disjoint {a b p v : Fin n} (ap : E.IsParent a p) (bp : E.IsParent b p)
    (ne : a ≠ b) (va : E.Ascends v a) : ¬ E.Ascends v b := by
  intro vb
  exact (E.ancestors_comparable va vb).elim (E.child_incomparable ap bp ne)
    (E.child_incomparable bp ap ne.symm)

/-- Different child regions have no original edge between their interiors. -/
theorem sibling_regions_nonadjacent {a b p v w : Fin n} (ap : E.IsParent a p) (bp : E.IsParent b p)
    (ne : a ≠ b) (va : E.Ascends v a) (wb : E.Ascends w b) : G.adj v w = false := by
  cases e : G.adj v w
  · rfl
  · rcases E.edge_comparable e with vw | wv
    · exact (E.sibling_regions_disjoint ap bp ne va (E.ascends_trans vw wb)).elim
    · exact (E.sibling_regions_disjoint bp ap ne.symm wb (E.ascends_trans wv va)).elim

/-- The attachment face of each width-three child is its parent together with
at most two members of the parent's later bag. -/
theorem three_boundary_child {E : EliminationCertificate G 3} {c p : Fin n} (h : E.IsParent c p) :
    ∃ face : List (Fin n), face.length ≤ 2 ∧ face ⊆ E.later p ∧
      ∀ v w, E.Ascends v c → ¬ E.Ascends w c → G.adj v w = true → w ∈ p::face := by
  -- Erasing repeated copies of the parent also works for nonminimal certificates.
  let clean := (E.later c).filter (fun w => w != p)
  have short : clean.length ≤ 2 := by
    have small := E.width c
    have dropped := (List.filter_append_perm (fun w => w != p) (E.later c)).length_eq
    have mem : p ∈ (E.later c).filter (fun w => !(w != p)) := by simp [h.1]
    have pos := List.length_pos_of_mem mem
    simp only [List.length_append] at dropped
    change ((E.later c).filter (fun w => w != p)).length ≤ 2
    omega
  refine ⟨clean,short,?_,?_⟩
  · intro w hw
    obtain ⟨wc,ne⟩ := List.mem_filter.mp hw
    exact (E.parent_bag h wc).resolve_left (by simpa using ne)
  · intro v w vc wc edge
    have atRoot := E.subtree_boundary vc edge wc
    by_cases eq : w=p
    · simp [eq]
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨atRoot,by simpa using eq⟩)

end EliminationCertificate

namespace Catalogue

structure Template where
  orderMinusOne : Nat
  edges : List (Nat × Nat)
deriving Inhabited

/-- Representatives of the independent-boundary networks with all interior
degrees at least three in the three-target closure. Vertices 0, 1 and 2 are ports. -/
private def templates : List Template := [
  ⟨3,[(0,3),(1,3),(2,3)]⟩,
  ⟨4,[(0,3),(1,3),(1,4),(2,4),(3,4)]⟩,
  ⟨5,[(0,3),(1,4),(2,5),(3,4),(3,5),(4,5)]⟩,
  ⟨6,[(0,5),(0,6),(1,3),(1,4),(2,4),(2,5),(3,4),(3,6),(5,6)]⟩,
  ⟨7,[(0,6),(0,7),(1,4),(2,5),(2,6),(3,4),(3,5),(3,7),(4,5),(6,7)]⟩,
  ⟨6,[(0,3),(0,4),(1,3),(1,5),(2,3),(2,6),(4,5),(4,6),(5,6)]⟩,
  ⟨8,[(0,6),(1,4),(2,5),(2,7),(3,4),(3,5),(3,8),(4,5),(6,7),(6,8),(7,8)]⟩,
  ⟨7,[(0,3),(1,6),(1,7),(2,4),(2,5),(3,5),(3,6),(4,5),(4,7),(6,7)]⟩,
  ⟨8,[(0,3),(1,7),(1,8),(2,5),(3,6),(3,7),(4,5),(4,6),(4,8),(5,6),(7,8)]⟩,
  ⟨7,[(0,3),(1,4),(1,5),(2,4),(2,6),(3,4),(3,7),(5,6),(5,7),(6,7)]⟩,
  ⟨9,[(0,3),(1,7),(2,5),(3,6),(3,8),(4,5),(4,6),(4,9),(5,6),(7,8),(7,9),(8,9)]⟩,
  ⟨14,[(0,11),(0,13),(1,6),(1,7),(2,5),(2,12),(3,7),(3,8),(3,10),(4,5),(4,6),(4,8),(5,6),(7,8),(9,10),(9,11),(9,14),(10,11),(12,13),(12,14),(13,14)]⟩,
  ⟨15,[(0,10),(1,6),(1,8),(2,7),(2,12),(3,5),(3,14),(3,15),(4,5),(4,6),(4,9),(5,6),(7,8),(7,9),(8,9),(10,13),(10,14),(11,12),(11,13),(11,15),(12,13),(14,15)]⟩,
  ⟨8,[(0,3),(1,4),(2,5),(2,6),(3,5),(3,7),(4,5),(4,8),(6,7),(6,8),(7,8)]⟩,
  ⟨16,[(0,10),(1,4),(2,6),(2,14),(3,8),(3,9),(3,12),(4,7),(4,8),(5,6),(5,7),(5,9),(6,7),(8,9),(10,13),(10,15),(11,12),(11,13),(11,16),(12,13),(14,15),(14,16),(15,16)]⟩,
  ⟨15,[(0,3),(1,12),(1,14),(2,7),(2,8),(3,6),(3,13),(4,8),(4,9),(4,11),(5,6),(5,7),(5,9),(6,7),(8,9),(10,11),(10,12),(10,15),(11,12),(13,14),(13,15),(14,15)]⟩,
  ⟨16,[(0,3),(1,11),(2,7),(2,9),(3,8),(3,13),(4,6),(4,15),(4,16),(5,6),(5,7),(5,10),(6,7),(8,9),(8,10),(9,10),(11,14),(11,15),(12,13),(12,14),(12,16),(13,14),(15,16)]⟩,
  ⟨9,[(0,3),(1,4),(2,5),(3,6),(3,7),(4,6),(4,8),(5,6),(5,9),(7,8),(7,9),(8,9)]⟩,
  ⟨17,[(0,3),(1,11),(2,5),(3,7),(3,15),(4,9),(4,10),(4,13),(5,8),(5,9),(6,7),(6,8),(6,10),(7,8),(9,10),(11,14),(11,16),(12,13),(12,14),(12,17),(13,14),(15,16),(15,17),(16,17)]⟩]

def template (i : Fin 19) : Template := templates[i.val]!

private def unsignedGraph (n : Nat) (edges : List (Nat × Nat)) : SimpleGraphFin n where
  adj u v := decide (u ≠ v) && (edges.contains (u.val,v.val) || edges.contains (v.val,u.val))
  symm u v := by simp [ne_comm,Bool.or_comm]
  loopless u := by simp

/-- Complete a network by inserting any chosen set of its three boundary edges.
The mask bits are 01, 02 and 12 in that order. -/
def finished (i : Fin 19) (mask : Fin 8) : SimpleGraphFin ((template i).orderMinusOne+1) :=
  let edges := (template i).edges ++
    (if mask.val.testBit 0 then [(0,1)] else []) ++
    (if mask.val.testBit 1 then [(0,2)] else []) ++
    (if mask.val.testBit 2 then [(1,2)] else [])
  unsignedGraph _ edges

private inductive RootWitness where
  | low (v : Nat)
  | cycle (vs : List Nat)
deriving Inhabited

private def rootWitnesses : List (List RootWitness) := [
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,3,2,1]],
  [.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.cycle [0,3,4,2]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,3,5,2]],
  [.low 0,.low 2,.low 1,.cycle [0,6,5,2],.low 0,.cycle [0,6,3,1],.cycle [0,6,5,2],.cycle [0,6,5,2]],
  [.low 0,.low 1,.low 1,.low 1,.low 0,.cycle [0,6,2,1],.low 1,.cycle [0,7,6,2]],
  [.low 0,.low 2,.low 1,.cycle [0,4,6,2],.low 0,.cycle [0,4,5,1],.cycle [0,4,6,2],.cycle [0,4,6,2]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,6,7,2]],
  [.low 0,.low 0,.low 0,.cycle [0,3,6,1],.low 0,.low 0,.low 0,.cycle [0,3,6,1]],
  [.low 0,.low 0,.low 0,.low 2,.low 0,.low 0,.low 0,.cycle [0,3,7,1]],
  [.low 0,.low 0,.low 0,.cycle [0,3,4,2],.low 0,.low 0,.low 0,.cycle [0,3,4,2]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,3,8,9,4,6,5,2]],
  [.low 0,.low 2,.low 1,.cycle [0,13,12,2],.low 0,.cycle [1,6,5,2],.cycle [0,13,12,2],.cycle [0,13,12,2]],
  [.low 0,.low 0,.low 0,.cycle [0,10,14,15,11,13,12,2],.low 0,.low 0,.low 0,.cycle [1,8,7,2]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,3,5,2]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,10,13,12,11,16,14,2]],
  [.low 0,.low 0,.low 0,.cycle [0,3,13,15,10,11,12,1],.low 0,.low 0,.low 0,.cycle [0,3,13,15,10,12,1,2]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,3,13,12,16,15,11,1]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,3,7,9,8,4,1,2]],
  [.low 0,.low 0,.low 0,.low 1,.low 0,.low 0,.low 0,.cycle [0,3,15,17,16,11,1,2]]]

private def accepts {q : Nat} (G : SimpleGraphFin (q+1)) : RootWitness → Bool
  | .low v => decide (G.degree (Fin.ofNat (q+1) v) < 3)
  | .cycle vs => decide (vs.length = 4 ∨ vs.length = 8 ∨ vs.length = 16) &&
      Counterexample.checkCycle G (vs.map (Fin.ofNat (q+1)))

private theorem accepts_sound {q : Nat} {G : SimpleGraphFin (q+1)} (w : RootWitness)
    (good : accepts G w = true) (degree : ∀ v, 3 ≤ G.degree v) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 := by
  cases w with
  | low v =>
    have l := of_decide_eq_true good
    have := degree (Fin.ofNat (q+1) v)
    omega
  | cycle vs =>
    obtain ⟨lengths,cyc⟩ := Bool.and_eq_true_iff.mp good
    have h := Counterexample.checkCycle_sound cyc
    rw [List.length_map] at h
    rcases of_decide_eq_true lengths with l | l | l
    · exact Or.inl (l ▸ h)
    · exact Or.inr (Or.inl (l ▸ h))
    · exact Or.inr (Or.inr (l ▸ h))

private def rootCheck (i : Fin 19) (m : Fin 8) :=
  accepts (finished i m) ((rootWitnesses[i.val]!)[m.val]!)

private theorem rootRow0 : ∀ m : Fin 8, rootCheck 0 m = true := by decide
private theorem rootRow1 : ∀ m : Fin 8, rootCheck 1 m = true := by decide
private theorem rootRow2 : ∀ m : Fin 8, rootCheck 2 m = true := by decide
private theorem rootRow3 : ∀ m : Fin 8, rootCheck 3 m = true := by decide
private theorem rootRow4 : ∀ m : Fin 8, rootCheck 4 m = true := by decide
private theorem rootRow5 : ∀ m : Fin 8, rootCheck 5 m = true := by decide
private theorem rootRow6 : ∀ m : Fin 8, rootCheck 6 m = true := by decide
private theorem rootRow7 : ∀ m : Fin 8, rootCheck 7 m = true := by decide
private theorem rootRow8 : ∀ m : Fin 8, rootCheck 8 m = true := by decide
private theorem rootRow9 : ∀ m : Fin 8, rootCheck 9 m = true := by decide
private theorem rootRow10 : ∀ m : Fin 8, rootCheck 10 m = true := by decide
private theorem rootRow11 : ∀ m : Fin 8, rootCheck 11 m = true := by decide
private theorem rootRow12 : ∀ m : Fin 8, rootCheck 12 m = true := by decide
private theorem rootRow13 : ∀ m : Fin 8, rootCheck 13 m = true := by decide
private theorem rootRow14 : ∀ m : Fin 8, rootCheck 14 m = true := by decide
private theorem rootRow15 : ∀ m : Fin 8, rootCheck 15 m = true := by decide
private theorem rootRow16 : ∀ m : Fin 8, rootCheck 16 m = true := by decide
private theorem rootRow17 : ∀ m : Fin 8, rootCheck 17 m = true := by decide
private theorem rootRow18 : ∀ m : Fin 8, rootCheck 18 m = true := by decide

private theorem rootChecks : ∀ (i : Fin 19) (m : Fin 8), rootCheck i m = true := by
  refine Fin.cases rootRow0 (fun i => ?_)
  refine Fin.cases rootRow1 (fun i => ?_) i
  refine Fin.cases rootRow2 (fun i => ?_) i
  refine Fin.cases rootRow3 (fun i => ?_) i
  refine Fin.cases rootRow4 (fun i => ?_) i
  refine Fin.cases rootRow5 (fun i => ?_) i
  refine Fin.cases rootRow6 (fun i => ?_) i
  refine Fin.cases rootRow7 (fun i => ?_) i
  refine Fin.cases rootRow8 (fun i => ?_) i
  refine Fin.cases rootRow9 (fun i => ?_) i
  refine Fin.cases rootRow10 (fun i => ?_) i
  refine Fin.cases rootRow11 (fun i => ?_) i
  refine Fin.cases rootRow12 (fun i => ?_) i
  refine Fin.cases rootRow13 (fun i => ?_) i
  refine Fin.cases rootRow14 (fun i => ?_) i
  refine Fin.cases rootRow15 (fun i => ?_) i
  refine Fin.cases rootRow16 (fun i => ?_) i
  refine Fin.cases rootRow17 (fun i => ?_) i
  refine Fin.cases rootRow18 (fun i => ?_) i
  exact i.elim0

/-- All 152 root closures have a deficient vertex or contain a 4-, 8- or
16-cycle. This statement ranges over the concrete graphs and all boundary masks. -/
theorem finished_has_four_eight_or_sixteen (i : Fin 19) (m : Fin 8)
    (degree : ∀ v, 3 ≤ (finished i m).degree v) :
    (finished i m).HasCycleOfLen 4 ∨ (finished i m).HasCycleOfLen 8 ∨
      (finished i m).HasCycleOfLen 16 :=
  accepts_sound _ (rootChecks i m) degree

end Catalogue

namespace Catalogue

private def orientations : List (Fin 19 × List Nat) := [
  (0,[0,1,2]),(1,[0,1,2]),(1,[0,2,1]),(1,[1,0,2]),(2,[0,1,2]),(3,[0,1,2]),
  (3,[0,2,1]),(3,[1,2,0]),(4,[0,1,2]),(4,[0,2,1]),(4,[1,0,2]),(4,[1,2,0]),
  (4,[2,0,1]),(4,[2,1,0]),(5,[0,1,2]),(6,[0,1,2]),(6,[0,2,1]),(6,[1,2,0]),
  (7,[0,1,2]),(7,[1,0,2]),(7,[2,0,1]),(8,[0,1,2]),(8,[0,2,1]),(8,[1,0,2]),
  (8,[1,2,0]),(8,[2,0,1]),(8,[2,1,0]),(9,[0,1,2]),(9,[1,0,2]),(9,[2,0,1]),
  (10,[0,1,2]),(10,[1,0,2]),(10,[2,0,1]),(11,[0,1,2]),(11,[0,2,1]),(11,[1,2,0]),
  (12,[0,1,2]),(12,[0,2,1]),(12,[1,0,2]),(12,[1,2,0]),(12,[2,0,1]),(12,[2,1,0]),
  (13,[0,1,2]),(13,[0,2,1]),(13,[1,2,0]),(14,[0,1,2]),(14,[0,2,1]),(14,[1,2,0]),
  (15,[0,1,2]),(15,[1,0,2]),(15,[2,0,1]),(16,[0,1,2]),(16,[0,2,1]),(16,[1,0,2]),
  (16,[1,2,0]),(16,[2,0,1]),(16,[2,1,0]),(17,[0,1,2]),(18,[0,1,2]),(18,[1,0,2]),
  (18,[2,0,1])]

private def mapEdges (f : Nat → Nat) (edges : List (Nat × Nat)) :=
  edges.map (fun (a,b) => (f a,f b))

def oriented (i : Nat) : Template :=
  let (index,perm) := orientations[i]!
  let t := template index
  ⟨t.orderMinusOne,mapEdges (fun x => if x<3 then perm[x]! else x) t.edges⟩

/-- Children of a tetrahedral node use the faces 123, 023 and 013.
A parallel node identifies all three terminals. -/
structure Formation where
  tetra : Bool
  children : List Nat
deriving Inhabited

private def gluedEdges (tetra : Bool) (children : List Nat) (slot fresh : Nat) : List (Nat × Nat) :=
  match children with
  | [] => []
  | j::rest =>
    let Q := oriented j
    let f (x : Nat) := if 3 ≤ x then fresh + (x-3) else
      if tetra && slot ≤ x then x+1 else x
    mapEdges f Q.edges ++ gluedEdges tetra rest (slot+1) (fresh+Q.orderMinusOne-2)

def Formation.graphData (f : Formation) (mask : Fin 8) : Template :=
  let base := if f.tetra then 4 else 3
  let n := base + (f.children.map (fun q => (oriented q).orderMinusOne-2)).sum
  let star := if f.tetra then ([0,1,2] : List Nat).filterMap (fun i =>
    if mask.val.testBit i then some (i,3) else none) else []
  ⟨n-1,gluedEdges f.tetra f.children 0 base ++ star⟩

def Template.graph (t : Template) := unsignedGraph (t.orderMinusOne+1) t.edges

private def applyMap (f : List Nat) (q x : Nat) := Fin.ofNat (q+1) (f[x]!)

private def coversEdges (s t : Template) (f : List Nat) : Bool :=
  s.edges.all (fun (a,b) => t.graph.adj (applyMap f t.orderMinusOne a) (applyMap f t.orderMinusOne b))

private theorem coversEdges_sound {s t : Template} {f : List Nat} (good : coversEdges s t f = true)
    {x y : Fin (s.orderMinusOne+1)} (edge : s.graph.adj x y = true) :
    t.graph.adj (applyMap f t.orderMinusOne x.val) (applyMap f t.orderMinusOne y.val) = true := by
  have he := (Bool.and_eq_true_iff.mp edge).2
  rcases Bool.or_eq_true_iff.mp he with h | h
  · exact List.all_eq_true.mp good (x.val,y.val) (List.contains_iff_mem.mp h)
  · exact (t.graph.symm ..).trans (List.all_eq_true.mp good (y.val,x.val) (List.contains_iff_mem.mp h))

/-- An actual vertex bijection preserving all edges, nonedges, and the set of ports. -/
def PortIsomorphic (s t : Template) : Prop :=
  ∃ (f : Fin (s.orderMinusOne+1) → Fin (t.orderMinusOne+1))
    (g : Fin (t.orderMinusOne+1) → Fin (s.orderMinusOne+1)),
    (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    (∀ x, (f x).val < 3 ↔ x.val < 3) ∧ (∀ x y, s.graph.adj x y = t.graph.adj (f x) (f y))

private def isoCheck (s t : Template) (f g : List Nat) : Bool :=
  let F (x : Fin (s.orderMinusOne+1)) := applyMap f t.orderMinusOne x.val
  let R (x : Fin (t.orderMinusOne+1)) := applyMap g s.orderMinusOne x.val
  decide (∀ x, R (F x) = x ∧ ((F x).val < 3 ↔ x.val < 3)) &&
    decide (∀ x, F (R x) = x) && coversEdges s t f && coversEdges t s g

private theorem isoCheck_sound {s t : Template} {f g : List Nat} (good : isoCheck s t f g = true) :
    PortIsomorphic s t := by
  simp only [isoCheck,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨left,right⟩,fwd⟩,back⟩ := good
  let F (x : Fin (s.orderMinusOne+1)) := applyMap f t.orderMinusOne x.val
  let R (x : Fin (t.orderMinusOne+1)) := applyMap g s.orderMinusOne x.val
  refine ⟨F,R,fun x => (left x).1,right,fun x => (left x).2,?_⟩
  intro x y
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact coversEdges_sound fwd
  · intro h
    have rev := coversEdges_sound back h
    change s.graph.adj (R (F x)) (R (F y)) = true at rev
    simpa only [show R (F x) = x from (left x).1,show R (F y) = y from (left y).1] using rev

private inductive TransitionWitness where
  | deficit
  | cycle (vs : List Nat)
  | isomorph (i : Fin 19) (forward backward : List Nat)
deriving Inhabited

private def acceptFormation (f : Formation) (mask : Fin 8) (w : TransitionWitness) : Bool :=
  let s := f.graphData mask
  match w with
  | .deficit => f.tetra && decide (s.graph.degree (Fin.ofNat (s.orderMinusOne+1) 3) < 3)
  | .cycle vs => decide (vs.length = 4 ∨ vs.length = 8 ∨ vs.length = 16) &&
      Counterexample.checkCycle s.graph (vs.map (Fin.ofNat (s.orderMinusOne+1)))
  | .isomorph i a b => isoCheck s (template i) a b

private def forms : List Formation := [
  ⟨true,[]⟩,⟨false,[0,4]⟩,⟨true,[0]⟩,⟨true,[1]⟩,
  ⟨true,[2]⟩,⟨true,[3]⟩,⟨true,[4]⟩,⟨true,[5]⟩,
  ⟨true,[6]⟩,⟨true,[7]⟩,⟨true,[8]⟩,⟨true,[9]⟩,
  ⟨true,[10]⟩,⟨true,[11]⟩,⟨true,[12]⟩,⟨true,[13]⟩,
  ⟨true,[14]⟩,⟨true,[15]⟩,⟨true,[16]⟩,⟨true,[17]⟩,
  ⟨true,[18]⟩,⟨true,[19]⟩,⟨true,[20]⟩,⟨true,[21]⟩,
  ⟨true,[22]⟩,⟨true,[23]⟩,⟨true,[24]⟩,⟨true,[25]⟩,
  ⟨true,[26]⟩,⟨true,[27]⟩,⟨true,[28]⟩,⟨true,[29]⟩,
  ⟨true,[30]⟩,⟨true,[31]⟩,⟨true,[32]⟩,⟨true,[33]⟩,
  ⟨true,[34]⟩,⟨true,[35]⟩,⟨true,[36]⟩,⟨true,[37]⟩,
  ⟨true,[38]⟩,⟨true,[39]⟩,⟨true,[40]⟩,⟨true,[41]⟩,
  ⟨true,[42]⟩,⟨true,[43]⟩,⟨true,[44]⟩,⟨true,[45]⟩,
  ⟨true,[46]⟩,⟨true,[47]⟩,⟨true,[48]⟩,⟨true,[49]⟩,
  ⟨true,[50]⟩,⟨true,[51]⟩,⟨true,[52]⟩,⟨true,[53]⟩,
  ⟨true,[54]⟩,⟨true,[55]⟩,⟨true,[56]⟩,⟨true,[57]⟩,
  ⟨true,[58]⟩,⟨true,[59]⟩,⟨true,[60]⟩,⟨true,[0,3]⟩,
  ⟨true,[0,4]⟩,⟨true,[1,3]⟩,⟨true,[1,4]⟩,⟨true,[2,3]⟩,
  ⟨true,[2,4]⟩,⟨true,[3,1]⟩,⟨true,[3,2]⟩,⟨true,[11,17]⟩,
  ⟨true,[11,30]⟩,⟨true,[13,17]⟩,⟨true,[13,30]⟩,⟨true,[17,21]⟩,
  ⟨true,[17,22]⟩,⟨true,[21,30]⟩,⟨true,[22,30]⟩,⟨true,[0,3,4]⟩,
  ⟨true,[1,3,1]⟩,⟨true,[2,3,4]⟩,⟨true,[3,1,3]⟩,⟨true,[3,2,4]⟩]

def remainingFormation (i : Fin 84) : Formation := forms[i.val]!

private def transitionWitnesses : List (List TransitionWitness) := [
  [.deficit,.deficit,.deficit,.deficit,.deficit,.deficit,.deficit,.isomorph 0 [0,1,2,3] [0,1,2,3]],
  [.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.isomorph 5 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6]],
  [.deficit,.deficit,.deficit,.isomorph 1 [0,1,2,3,4] [0,1,2,3,4],.deficit,.isomorph 1 [0,2,1,3,4] [0,2,1,3,4],.cycle [1,4,2,3],.cycle [1,4,2,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,5,3],.deficit,.cycle [2,4,5,3],.cycle [1,4,5,3],.cycle [1,4,5,3]],
  [.deficit,.isomorph 2 [0,1,2,3,4,5] [0,1,2,3,4,5],.cycle [1,4,5,3],.cycle [1,4,5,3],.cycle [2,5,4,3],.cycle [2,5,4,3],.cycle [1,4,5,3],.cycle [1,4,5,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,5,3],.deficit,.cycle [2,4,5,3],.cycle [1,4,5,3],.cycle [1,4,5,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,6,3],.deficit,.cycle [2,5,6,3],.cycle [1,4,6,3],.cycle [1,4,6,3]],
  [.deficit,.isomorph 7 [0,1,2,3,4,5,6,7] [0,1,2,3,4,5,6,7],.cycle [1,7,6,3],.cycle [1,7,6,3],.cycle [2,4,5,3],.cycle [2,4,5,3],.cycle [1,7,6,3],.cycle [1,7,6,3]],
  [.deficit,.isomorph 4 [1,0,2,4,3,5,6,7] [1,0,2,4,3,5,6,7],.cycle [1,7,4,3],.cycle [1,7,4,3],.cycle [2,5,4,3],.cycle [2,5,4,3],.cycle [1,7,4,3],.cycle [1,7,4,3]],
  [.deficit,.isomorph 4 [1,2,0,4,3,5,6,7] [2,0,1,4,3,5,6,7],.cycle [1,5,4,3],.cycle [1,5,4,3],.cycle [2,7,4,3],.cycle [2,7,4,3],.cycle [1,6,2,3],.cycle [1,6,2,3]],
  [.deficit,.isomorph 8 [0,1,2,3,4,5,6,7,8] [0,1,2,3,4,5,6,7,8],.cycle [1,8,7,3],.cycle [1,8,7,3],.cycle [2,5,6,3],.cycle [2,5,6,3],.cycle [1,8,7,3],.cycle [1,8,7,3]],
  [.deficit,.deficit,.deficit,.cycle [1,8,7,2,6,4,5,3],.deficit,.cycle [2,6,5,3],.cycle [1,7,2,3],.cycle [1,7,2,3]],
  [.deficit,.isomorph 8 [0,2,1,3,4,5,6,7,8] [0,2,1,3,4,5,6,7,8],.cycle [1,5,6,3],.cycle [1,5,6,3],.cycle [2,8,7,3],.cycle [2,8,7,3],.cycle [1,5,6,3],.cycle [1,5,6,3]],
  [.deficit,.deficit,.deficit,.cycle [1,6,5,3],.deficit,.cycle [1,7,8,2,3,5,4,6],.cycle [1,7,2,3],.cycle [1,7,2,3]],
  [.deficit,.isomorph 6 [0,1,2,6,3,4,5,7,8] [0,1,2,4,5,6,3,7,8],.cycle [1,5,4,6,2,7,8,3],.cycle [1,5,4,6,2,7,8,3],.cycle [2,7,8,3],.cycle [2,7,8,3],.cycle [2,7,8,3],.cycle [2,7,8,3]],
  [.deficit,.isomorph 6 [0,2,1,6,3,4,5,7,8] [0,2,1,4,5,6,3,7,8],.cycle [1,7,8,3],.cycle [1,7,8,3],.cycle [1,7,8,3,2,5,4,6],.cycle [1,7,8,3,2,5,4,6],.cycle [1,7,8,3],.cycle [1,7,8,3]],
  [.deficit,.isomorph 9 [0,1,2,3,4,5,6,7] [0,1,2,3,4,5,6,7],.cycle [1,5,7,3],.cycle [1,5,7,3],.cycle [2,6,7,3],.cycle [2,6,7,3],.cycle [1,5,7,3],.cycle [1,5,7,3]],
  [.deficit,.isomorph 10 [0,1,2,3,4,5,6,7,8,9] [0,1,2,3,4,5,6,7,8,9],.cycle [1,7,8,3],.cycle [1,7,8,3],.cycle [2,5,6,3],.cycle [2,5,6,3],.cycle [1,7,8,3],.cycle [1,7,8,3]],
  [.deficit,.deficit,.deficit,.cycle [1,7,9,8,2,6,5,3],.deficit,.cycle [2,6,5,3],.cycle [2,6,5,3],.cycle [2,6,5,3]],
  [.deficit,.deficit,.deficit,.cycle [1,6,5,3],.deficit,.cycle [1,8,9,7,2,3,5,6],.cycle [1,6,5,3],.cycle [1,6,5,3]],
  [.deficit,.isomorph 8 [2,0,1,5,3,4,6,7,8] [1,2,0,4,5,3,6,7,8],.cycle [1,4,6,3],.cycle [1,4,6,3],.cycle [2,8,5,3],.cycle [2,8,5,3],.cycle [1,4,6,3],.cycle [1,4,6,3]],
  [.deficit,.isomorph 8 [2,1,0,5,3,4,6,7,8] [2,1,0,4,5,3,6,7,8],.cycle [1,8,5,3],.cycle [1,8,5,3],.cycle [2,4,6,3],.cycle [2,4,6,3],.cycle [1,8,5,3],.cycle [1,8,5,3]],
  [.deficit,.deficit,.deficit,.cycle [1,7,4,3],.deficit,.cycle [2,6,4,3],.cycle [1,7,4,3],.cycle [1,7,4,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,8,9,5,7,6,3],.deficit,.cycle [2,9,8,4,7,5,6,3],.cycle [1,4,8,9,5,7,6,3],.cycle [1,4,8,9,5,7,6,3]],
  [.deficit,.isomorph 10 [1,0,2,7,3,4,5,6,8,9] [1,0,2,4,5,6,7,3,8,9],.cycle [1,4,8,3],.cycle [1,4,8,3],.cycle [2,6,5,7,4,8,9,3],.cycle [2,6,5,7,4,8,9,3],.cycle [1,4,8,3],.cycle [1,4,8,3]],
  [.deficit,.deficit,.deficit,.cycle [1,9,8,4,7,5,6,3],.deficit,.cycle [1,9,5,6,3,2,4,8],.cycle [1,9,8,4,7,5,6,3],.cycle [1,9,8,4,7,5,6,3]],
  [.deficit,.isomorph 10 [1,2,0,7,3,4,5,6,8,9] [2,0,1,4,5,6,7,3,8,9],.cycle [1,6,5,7,4,8,9,3],.cycle [1,6,5,7,4,8,9,3],.cycle [2,4,8,3],.cycle [2,4,8,3],.cycle [2,4,8,3],.cycle [2,4,8,3]],
  [.deficit,.deficit,.deficit,.cycle [1,8,4,3],.deficit,.cycle [1,9,5,6,2,3,4,8],.cycle [1,8,4,3],.cycle [1,8,4,3]],
  [.deficit,.deficit,.deficit,.cycle [1,6,7,5,9,8,4,3],.deficit,.cycle [2,8,4,3],.cycle [2,8,4,3],.cycle [2,8,4,3]],
  [.deficit,.isomorph 13 [0,1,2,3,4,5,6,7,8] [0,1,2,3,4,5,6,7,8],.cycle [1,4,5,3],.cycle [1,4,5,3],.cycle [2,6,7,3],.cycle [2,6,7,3],.cycle [1,4,5,3],.cycle [1,4,5,3]],
  [.deficit,.isomorph 13 [0,2,1,3,4,5,6,7,8] [0,2,1,3,4,5,6,7,8],.cycle [1,6,7,3],.cycle [1,6,7,3],.cycle [2,4,5,3],.cycle [2,4,5,3],.cycle [1,6,7,3],.cycle [1,6,7,3]],
  [.deficit,.deficit,.deficit,.cycle [1,5,4,3],.deficit,.cycle [2,5,4,3],.cycle [1,5,4,3],.cycle [1,5,4,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,9,10,5,7,6,3],.deficit,.cycle [2,8,10,9,4,7,6,3],.cycle [1,4,9,10,5,7,6,3],.cycle [1,4,9,10,5,7,6,3]],
  [.deficit,.deficit,.deficit,.cycle [1,8,10,9,4,7,6,3],.deficit,.cycle [2,4,9,10,5,7,6,3],.cycle [1,8,10,9,4,7,6,3],.cycle [1,8,10,9,4,7,6,3]],
  [.deficit,.deficit,.deficit,.cycle [1,8,10,5,6,7,4,3],.deficit,.cycle [2,6,7,5,10,9,4,3],.cycle [1,8,10,5,7,6,2,3],.cycle [1,8,10,5,7,6,2,3]],
  [.deficit,.isomorph 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],.cycle [1,14,13,3],.cycle [1,14,13,3],.cycle [2,7,6,3],.cycle [2,7,6,3],.cycle [1,14,13,3],.cycle [1,14,13,3]],
  [.deficit,.isomorph 12 [0,1,2,10,3,11,12,13,14,15,4,5,6,7,8,9] [0,1,2,4,10,11,12,13,14,15,3,5,6,7,8,9],.cycle [1,14,15,13,2,6,7,3],.cycle [1,14,15,13,2,6,7,3],.cycle [2,6,7,3],.cycle [2,6,7,3],.cycle [2,6,7,3],.cycle [2,6,7,3]],
  [.deficit,.isomorph 12 [0,2,1,10,3,11,12,13,14,15,4,5,6,7,8,9] [0,2,1,4,10,11,12,13,14,15,3,5,6,7,8,9],.cycle [1,6,7,3],.cycle [1,6,7,3],.cycle [1,13,15,14,2,3,7,6],.cycle [1,13,15,14,2,3,7,6],.cycle [1,6,7,3],.cycle [1,6,7,3]],
  [.deficit,.isomorph 16 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],.cycle [1,11,15,16,12,14,13,3],.cycle [1,11,15,16,12,14,13,3],.cycle [2,9,8,3],.cycle [2,9,8,3],.cycle [2,9,8,3],.cycle [2,9,8,3]],
  [.deficit,.isomorph 14 [1,0,2,4,12,9,3,8,6,7,5,10,16,14,15,13,11] [1,0,2,6,3,10,8,9,7,5,11,16,4,15,13,14,12],.cycle [1,11,15,16,4,6,7,3],.cycle [1,11,15,16,4,6,7,3],.cycle [2,8,9,3],.cycle [2,8,9,3],.cycle [2,8,9,3],.cycle [2,8,9,3]],
  [.deficit,.isomorph 16 [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16] [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16],.cycle [1,9,8,3],.cycle [1,9,8,3],.cycle [2,11,15,16,12,14,13,3],.cycle [2,11,15,16,12,14,13,3],.cycle [1,9,8,3],.cycle [1,9,8,3]],
  [.deficit,.isomorph 14 [1,2,0,4,12,9,3,8,6,7,5,10,16,14,15,13,11] [2,0,1,6,3,10,8,9,7,5,11,16,4,15,13,14,12],.cycle [1,8,9,3],.cycle [1,8,9,3],.cycle [1,13,14,11,2,3,9,8],.cycle [1,13,14,11,2,3,9,8],.cycle [1,8,9,3],.cycle [1,8,9,3]],
  [.deficit,.deficit,.deficit,.cycle [1,9,8,2,13,14,11,3],.deficit,.cycle [2,13,14,12,16,15,11,3],.cycle [1,9,8,2,13,14,11,3],.cycle [1,9,8,2,13,14,11,3]],
  [.deficit,.deficit,.deficit,.cycle [1,13,14,12,16,15,11,3],.deficit,.cycle [1,13,14,11,3,2,9,8],.cycle [1,13,14,12,16,15,11,3],.cycle [1,13,14,12,16,15,11,3]],
  [.deficit,.isomorph 17 [0,1,2,3,4,5,6,7,8,9] [0,1,2,3,4,5,6,7,8,9],.cycle [1,4,6,3],.cycle [1,4,6,3],.cycle [2,5,6,3],.cycle [2,5,6,3],.cycle [1,4,6,3],.cycle [1,4,6,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,8,7,2,6,5,3],.deficit,.cycle [2,6,5,3],.cycle [2,6,5,3],.cycle [2,6,5,3]],
  [.deficit,.deficit,.deficit,.cycle [1,6,5,3],.deficit,.cycle [1,7,9,5,3,2,4,6],.cycle [1,6,5,3],.cycle [1,6,5,3]],
  [.deficit,.isomorph 18 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.cycle [1,11,14,13,12,17,15,3],.cycle [1,11,14,13,12,17,15,3],.cycle [2,5,9,10,6,8,7,3],.cycle [2,5,9,10,6,8,7,3],.cycle [1,11,14,13,12,17,15,3],.cycle [1,11,14,13,12,17,15,3]],
  [.deficit,.deficit,.deficit,.cycle [1,11,14,13,4,9,5,3],.deficit,.cycle [2,7,8,6,10,9,5,3],.cycle [1,11,14,13,4,9,5,3],.cycle [1,11,14,13,4,9,5,3]],
  [.deficit,.deficit,.deficit,.cycle [1,7,8,6,10,9,5,3],.deficit,.cycle [2,11,14,13,4,9,5,3],.cycle [1,15,17,12,14,11,2,3],.cycle [1,15,17,12,14,11,2,3]],
  [.deficit,.isomorph 16 [1,0,2,11,3,4,12,13,14,15,16,5,6,7,8,9,10] [1,0,2,4,5,11,12,13,14,15,16,3,6,7,8,9,10],.cycle [1,4,7,8,6,10,9,3],.cycle [1,4,7,8,6,10,9,3],.cycle [2,15,16,14,4,7,8,3],.cycle [2,15,16,14,4,7,8,3],.cycle [1,4,14,16,11,13,2,3],.cycle [1,4,14,16,11,13,2,3]],
  [.deficit,.isomorph 16 [1,2,0,11,3,4,12,13,14,15,16,5,6,7,8,9,10] [2,0,1,4,5,11,12,13,14,15,16,3,6,7,8,9,10],.cycle [1,15,16,14,4,7,8,3],.cycle [1,15,16,14,4,7,8,3],.cycle [2,4,7,8,6,10,9,3],.cycle [2,4,7,8,6,10,9,3],.cycle [1,15,16,14,4,7,8,3],.cycle [1,15,16,14,4,7,8,3]],
  [.deficit,.deficit,.deficit,.cycle [1,13,12,11,16,14,4,3],.deficit,.cycle [2,9,10,6,8,7,4,3],.cycle [1,15,14,4,7,8,2,3],.cycle [1,15,14,4,7,8,2,3]],
  [.deficit,.isomorph 18 [2,0,1,5,3,13,10,4,9,7,8,6,11,17,15,16,14,12] [1,2,0,4,7,3,11,9,10,8,6,12,17,5,16,14,15,13],.cycle [1,4,9,11,6,7,8,3],.cycle [1,4,9,11,6,7,8,3],.cycle [2,12,16,17,5,7,8,3],.cycle [2,12,16,17,5,7,8,3],.cycle [1,4,14,13,15,12,2,3],.cycle [1,4,14,13,15,12,2,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,14,13,17,16,12,3],.deficit,.cycle [2,10,9,4,14,15,12,3],.cycle [1,4,14,13,17,16,12,3],.cycle [1,4,14,13,17,16,12,3]],
  [.deficit,.isomorph 18 [2,1,0,5,3,13,10,4,9,7,8,6,11,17,15,16,14,12] [2,1,0,4,7,3,11,9,10,8,6,12,17,5,16,14,15,13],.cycle [1,12,16,17,5,7,8,3],.cycle [1,12,16,17,5,7,8,3],.cycle [2,4,9,11,6,7,8,3],.cycle [2,4,9,11,6,7,8,3],.cycle [1,12,16,17,5,7,8,3],.cycle [1,12,16,17,5,7,8,3]],
  [.deficit,.deficit,.deficit,.cycle [1,10,9,4,14,15,12,3],.deficit,.cycle [2,4,14,13,17,16,12,3],.cycle [1,10,9,4,14,15,12,3],.cycle [1,10,9,4,14,15,12,3]],
  [.deficit,.deficit,.deficit,.cycle [1,12,16,17,13,14,4,3],.deficit,.cycle [2,8,7,6,11,9,4,3],.cycle [1,12,16,17,13,14,4,3],.cycle [1,12,16,17,13,14,4,3]],
  [.deficit,.deficit,.deficit,.cycle [1,8,7,6,11,9,4,3],.deficit,.cycle [2,12,16,17,13,14,4,3],.cycle [1,8,7,6,11,9,4,3],.cycle [1,8,7,6,11,9,4,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,8,9,5,7,6,3],.deficit,.cycle [2,5,9,8,4,7,6,3],.cycle [1,4,8,10,9,5,2,3],.cycle [1,4,8,10,9,5,2,3]],
  [.deficit,.deficit,.deficit,.cycle [1,4,8,7,11,10,6,3],.deficit,.cycle [2,12,15,14,5,10,6,3],.cycle [1,4,16,18,17,12,2,3],.cycle [1,4,16,18,17,12,2,3]],
  [.deficit,.deficit,.deficit,.cycle [1,12,15,14,5,10,6,3],.deficit,.cycle [2,4,8,7,11,10,6,3],.cycle [1,12,17,18,16,4,2,3],.cycle [1,12,17,18,16,4,2,3]],
  [.deficit,.deficit,.deficit,.cycle [1,12,15,13,18,16,4,3],.deficit,.cycle [2,6,10,11,7,8,4,3],.cycle [1,12,15,13,18,16,4,3],.cycle [1,12,15,13,18,16,4,3]],
  [.deficit,.cycle [0,5,6,3],.isomorph 3 [0,1,2,3,4,5,6] [0,1,2,3,4,5,6],.cycle [0,5,6,3],.cycle [2,5,6,3],.cycle [0,5,6,3],.cycle [1,4,2,3],.cycle [0,5,6,3]],
  [.deficit,.cycle [0,5,7,3],.isomorph 4 [1,0,2,7,6,4,5,3] [1,0,2,7,5,6,4,3],.cycle [0,5,7,3],.cycle [2,6,7,3],.cycle [0,5,7,3],.cycle [1,4,2,3],.cycle [0,5,7,3]],
  [.deficit,.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3],.cycle [2,6,7,3],.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3]],
  [.deficit,.cycle [0,6,8,3],.cycle [1,4,5,3],.cycle [0,6,8,3],.cycle [2,7,8,3],.cycle [0,6,8,3],.cycle [1,4,5,3],.cycle [0,6,8,3]],
  [.isomorph 4 [0,1,2,3,4,5,6,7] [0,1,2,3,4,5,6,7],.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3],.cycle [2,6,7,3],.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3]],
  [.isomorph 6 [0,1,2,3,4,5,6,7,8] [0,1,2,3,4,5,6,7,8],.cycle [0,6,8,3],.cycle [1,4,5,3],.cycle [0,6,8,3],.cycle [2,7,8,3],.cycle [0,6,8,3],.cycle [1,4,5,3],.cycle [0,6,8,3]],
  [.deficit,.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3],.cycle [2,6,7,3],.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3]],
  [.isomorph 4 [1,0,2,3,6,7,4,5] [1,0,2,3,6,7,4,5],.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3],.cycle [2,7,6,3],.cycle [0,6,7,3],.cycle [1,4,5,3],.cycle [0,6,7,3]],
  [.deficit,.cycle [0,11,10,3],.cycle [1,6,5,3],.cycle [0,11,10,3],.cycle [0,13,14,12,2,3,10,11],.cycle [0,11,10,3],.cycle [1,7,2,3],.cycle [0,11,10,3]],
  [.deficit,.cycle [0,9,14,15,10,12,11,3],.cycle [1,6,5,3],.cycle [1,6,5,3],.cycle [1,7,8,2,3,5,4,6],.cycle [0,9,14,15,10,12,11,3],.cycle [1,7,2,3],.cycle [1,7,2,3]],
  [.isomorph 11 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],.cycle [0,11,10,3],.cycle [1,7,8,3],.cycle [0,11,10,3],.cycle [0,13,14,12,2,3,10,11],.cycle [0,11,10,3],.cycle [1,7,8,3],.cycle [0,11,10,3]],
  [.isomorph 12 [0,1,2,5,9,7,8,6,4,10,15,3,14,12,13,11] [0,1,2,11,8,3,7,5,6,4,9,15,13,14,12,10],.cycle [0,9,14,15,10,12,11,3],.cycle [1,7,8,3],.cycle [1,7,8,3],.cycle [1,7,8,3,2,5,4,6],.cycle [0,9,14,15,10,12,11,3],.cycle [1,7,8,3],.cycle [1,7,8,3]],
  [.deficit,.cycle [0,10,14,15,11,13,12,3],.cycle [1,6,5,3],.cycle [1,6,5,3],.cycle [1,8,9,7,2,3,5,6],.cycle [0,10,14,15,11,13,12,3],.cycle [1,6,5,3],.cycle [1,6,5,3]],
  [.isomorph 12 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],.cycle [0,10,14,3],.cycle [1,6,5,3],.cycle [0,10,14,3],.cycle [1,8,9,7,2,3,5,6],.cycle [0,10,14,3],.cycle [1,6,5,3],.cycle [0,10,14,3]],
  [.deficit,.cycle [0,10,15,16,11,13,12,3],.cycle [1,4,8,9,5,7,6,3],.cycle [0,10,15,16,11,13,12,3],.cycle [2,14,16,15,10,13,12,3],.cycle [0,10,15,16,11,13,12,3],.cycle [1,4,8,9,5,7,6,3],.cycle [0,10,15,16,11,13,12,3]],
  [.isomorph 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],.cycle [0,10,15,16,11,13,12,3],.cycle [1,4,8,3],.cycle [1,4,8,3],.cycle [2,14,16,15,10,13,12,3],.cycle [0,10,15,16,11,13,12,3],.cycle [1,4,8,3],.cycle [1,4,8,3]],
  [.cycle [0,7,9,8,1,4,3,6],.cycle [0,7,9,3],.cycle [1,8,9,3],.cycle [0,7,9,3],.cycle [2,5,6,3],.cycle [0,7,9,3],.cycle [1,8,9,3],.cycle [0,7,9,3]],
  [.cycle [0,8,9,3,5,4,2,6],.cycle [0,8,9,3],.cycle [1,8,9,3],.cycle [0,8,9,3],.cycle [2,6,7,3],.cycle [0,8,9,3],.cycle [1,8,9,3],.cycle [0,8,9,3]],
  [.cycle [0,8,10,9,1,4,3,7],.cycle [0,8,10,3],.cycle [1,9,10,3],.cycle [0,8,10,3],.cycle [2,6,7,3],.cycle [0,8,10,3],.cycle [1,9,10,3],.cycle [0,8,10,3]],
  [.cycle [0,9,8,1,5,4,2,6],.cycle [0,8,9,3],.cycle [1,8,9,3],.cycle [0,8,9,3],.cycle [2,6,7,3],.cycle [0,8,9,3],.cycle [1,8,9,3],.cycle [0,8,9,3]],
  [.cycle [0,8,10,9,1,5,3,6],.cycle [0,8,10,3],.cycle [1,9,10,3],.cycle [0,8,10,3],.cycle [2,7,6,3],.cycle [0,8,10,3],.cycle [1,9,10,3],.cycle [0,8,10,3]]]

private def rowCheck (i : Fin 84) (m : Fin 8) :=
  acceptFormation (forms[i.val]!) m ((transitionWitnesses[i.val]!)[m.val]!)

private theorem eightCases {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  refine Fin.cases h0 (fun i => ?_)
  refine Fin.cases h1 (fun i => ?_) i
  refine Fin.cases h2 (fun i => ?_) i
  refine Fin.cases h3 (fun i => ?_) i
  refine Fin.cases h4 (fun i => ?_) i
  refine Fin.cases h5 (fun i => ?_) i
  refine Fin.cases h6 (fun i => ?_) i
  refine Fin.cases h7 (fun i => ?_) i
  exact i.elim0

private theorem formationRow0 : ∀ m : Fin 8, rowCheck 0 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow1 : ∀ m : Fin 8, rowCheck 1 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow2 : ∀ m : Fin 8, rowCheck 2 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow3 : ∀ m : Fin 8, rowCheck 3 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow4 : ∀ m : Fin 8, rowCheck 4 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow5 : ∀ m : Fin 8, rowCheck 5 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow6 : ∀ m : Fin 8, rowCheck 6 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow7 : ∀ m : Fin 8, rowCheck 7 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow8 : ∀ m : Fin 8, rowCheck 8 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow9 : ∀ m : Fin 8, rowCheck 9 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow10 : ∀ m : Fin 8, rowCheck 10 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow11 : ∀ m : Fin 8, rowCheck 11 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow12 : ∀ m : Fin 8, rowCheck 12 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow13 : ∀ m : Fin 8, rowCheck 13 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow14 : ∀ m : Fin 8, rowCheck 14 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow15 : ∀ m : Fin 8, rowCheck 15 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow16 : ∀ m : Fin 8, rowCheck 16 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow17 : ∀ m : Fin 8, rowCheck 17 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow18 : ∀ m : Fin 8, rowCheck 18 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow19 : ∀ m : Fin 8, rowCheck 19 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow20 : ∀ m : Fin 8, rowCheck 20 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow21 : ∀ m : Fin 8, rowCheck 21 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow22 : ∀ m : Fin 8, rowCheck 22 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow23 : ∀ m : Fin 8, rowCheck 23 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow24 : ∀ m : Fin 8, rowCheck 24 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow25 : ∀ m : Fin 8, rowCheck 25 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow26 : ∀ m : Fin 8, rowCheck 26 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow27 : ∀ m : Fin 8, rowCheck 27 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow28 : ∀ m : Fin 8, rowCheck 28 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow29 : ∀ m : Fin 8, rowCheck 29 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow30 : ∀ m : Fin 8, rowCheck 30 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow31 : ∀ m : Fin 8, rowCheck 31 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow32 : ∀ m : Fin 8, rowCheck 32 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow33 : ∀ m : Fin 8, rowCheck 33 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow34 : ∀ m : Fin 8, rowCheck 34 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow35 : ∀ m : Fin 8, rowCheck 35 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow36 : ∀ m : Fin 8, rowCheck 36 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow37 : ∀ m : Fin 8, rowCheck 37 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow38 : ∀ m : Fin 8, rowCheck 38 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow39 : ∀ m : Fin 8, rowCheck 39 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow40 : ∀ m : Fin 8, rowCheck 40 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow41 : ∀ m : Fin 8, rowCheck 41 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow42 : ∀ m : Fin 8, rowCheck 42 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow43 : ∀ m : Fin 8, rowCheck 43 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow44 : ∀ m : Fin 8, rowCheck 44 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow45 : ∀ m : Fin 8, rowCheck 45 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow46 : ∀ m : Fin 8, rowCheck 46 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow47 : ∀ m : Fin 8, rowCheck 47 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow48 : ∀ m : Fin 8, rowCheck 48 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow49 : ∀ m : Fin 8, rowCheck 49 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow50 : ∀ m : Fin 8, rowCheck 50 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow51 : ∀ m : Fin 8, rowCheck 51 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow52 : ∀ m : Fin 8, rowCheck 52 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow53 : ∀ m : Fin 8, rowCheck 53 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow54 : ∀ m : Fin 8, rowCheck 54 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow55 : ∀ m : Fin 8, rowCheck 55 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow56 : ∀ m : Fin 8, rowCheck 56 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow57 : ∀ m : Fin 8, rowCheck 57 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow58 : ∀ m : Fin 8, rowCheck 58 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow59 : ∀ m : Fin 8, rowCheck 59 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow60 : ∀ m : Fin 8, rowCheck 60 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow61 : ∀ m : Fin 8, rowCheck 61 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow62 : ∀ m : Fin 8, rowCheck 62 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow63 : ∀ m : Fin 8, rowCheck 63 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow64 : ∀ m : Fin 8, rowCheck 64 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow65 : ∀ m : Fin 8, rowCheck 65 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow66 : ∀ m : Fin 8, rowCheck 66 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow67 : ∀ m : Fin 8, rowCheck 67 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow68 : ∀ m : Fin 8, rowCheck 68 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow69 : ∀ m : Fin 8, rowCheck 69 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow70 : ∀ m : Fin 8, rowCheck 70 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow71 : ∀ m : Fin 8, rowCheck 71 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow72 : ∀ m : Fin 8, rowCheck 72 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow73 : ∀ m : Fin 8, rowCheck 73 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow74 : ∀ m : Fin 8, rowCheck 74 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow75 : ∀ m : Fin 8, rowCheck 75 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow76 : ∀ m : Fin 8, rowCheck 76 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow77 : ∀ m : Fin 8, rowCheck 77 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow78 : ∀ m : Fin 8, rowCheck 78 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow79 : ∀ m : Fin 8, rowCheck 79 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow80 : ∀ m : Fin 8, rowCheck 80 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow81 : ∀ m : Fin 8, rowCheck 81 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow82 : ∀ m : Fin 8, rowCheck 82 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem formationRow83 : ∀ m : Fin 8, rowCheck 83 m = true :=
  eightCases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem formationRows : ∀ (i : Fin 84) (m : Fin 8), rowCheck i m = true := by
  refine Fin.cases formationRow0 (fun i => ?_)
  refine Fin.cases formationRow1 (fun i => ?_) i
  refine Fin.cases formationRow2 (fun i => ?_) i
  refine Fin.cases formationRow3 (fun i => ?_) i
  refine Fin.cases formationRow4 (fun i => ?_) i
  refine Fin.cases formationRow5 (fun i => ?_) i
  refine Fin.cases formationRow6 (fun i => ?_) i
  refine Fin.cases formationRow7 (fun i => ?_) i
  refine Fin.cases formationRow8 (fun i => ?_) i
  refine Fin.cases formationRow9 (fun i => ?_) i
  refine Fin.cases formationRow10 (fun i => ?_) i
  refine Fin.cases formationRow11 (fun i => ?_) i
  refine Fin.cases formationRow12 (fun i => ?_) i
  refine Fin.cases formationRow13 (fun i => ?_) i
  refine Fin.cases formationRow14 (fun i => ?_) i
  refine Fin.cases formationRow15 (fun i => ?_) i
  refine Fin.cases formationRow16 (fun i => ?_) i
  refine Fin.cases formationRow17 (fun i => ?_) i
  refine Fin.cases formationRow18 (fun i => ?_) i
  refine Fin.cases formationRow19 (fun i => ?_) i
  refine Fin.cases formationRow20 (fun i => ?_) i
  refine Fin.cases formationRow21 (fun i => ?_) i
  refine Fin.cases formationRow22 (fun i => ?_) i
  refine Fin.cases formationRow23 (fun i => ?_) i
  refine Fin.cases formationRow24 (fun i => ?_) i
  refine Fin.cases formationRow25 (fun i => ?_) i
  refine Fin.cases formationRow26 (fun i => ?_) i
  refine Fin.cases formationRow27 (fun i => ?_) i
  refine Fin.cases formationRow28 (fun i => ?_) i
  refine Fin.cases formationRow29 (fun i => ?_) i
  refine Fin.cases formationRow30 (fun i => ?_) i
  refine Fin.cases formationRow31 (fun i => ?_) i
  refine Fin.cases formationRow32 (fun i => ?_) i
  refine Fin.cases formationRow33 (fun i => ?_) i
  refine Fin.cases formationRow34 (fun i => ?_) i
  refine Fin.cases formationRow35 (fun i => ?_) i
  refine Fin.cases formationRow36 (fun i => ?_) i
  refine Fin.cases formationRow37 (fun i => ?_) i
  refine Fin.cases formationRow38 (fun i => ?_) i
  refine Fin.cases formationRow39 (fun i => ?_) i
  refine Fin.cases formationRow40 (fun i => ?_) i
  refine Fin.cases formationRow41 (fun i => ?_) i
  refine Fin.cases formationRow42 (fun i => ?_) i
  refine Fin.cases formationRow43 (fun i => ?_) i
  refine Fin.cases formationRow44 (fun i => ?_) i
  refine Fin.cases formationRow45 (fun i => ?_) i
  refine Fin.cases formationRow46 (fun i => ?_) i
  refine Fin.cases formationRow47 (fun i => ?_) i
  refine Fin.cases formationRow48 (fun i => ?_) i
  refine Fin.cases formationRow49 (fun i => ?_) i
  refine Fin.cases formationRow50 (fun i => ?_) i
  refine Fin.cases formationRow51 (fun i => ?_) i
  refine Fin.cases formationRow52 (fun i => ?_) i
  refine Fin.cases formationRow53 (fun i => ?_) i
  refine Fin.cases formationRow54 (fun i => ?_) i
  refine Fin.cases formationRow55 (fun i => ?_) i
  refine Fin.cases formationRow56 (fun i => ?_) i
  refine Fin.cases formationRow57 (fun i => ?_) i
  refine Fin.cases formationRow58 (fun i => ?_) i
  refine Fin.cases formationRow59 (fun i => ?_) i
  refine Fin.cases formationRow60 (fun i => ?_) i
  refine Fin.cases formationRow61 (fun i => ?_) i
  refine Fin.cases formationRow62 (fun i => ?_) i
  refine Fin.cases formationRow63 (fun i => ?_) i
  refine Fin.cases formationRow64 (fun i => ?_) i
  refine Fin.cases formationRow65 (fun i => ?_) i
  refine Fin.cases formationRow66 (fun i => ?_) i
  refine Fin.cases formationRow67 (fun i => ?_) i
  refine Fin.cases formationRow68 (fun i => ?_) i
  refine Fin.cases formationRow69 (fun i => ?_) i
  refine Fin.cases formationRow70 (fun i => ?_) i
  refine Fin.cases formationRow71 (fun i => ?_) i
  refine Fin.cases formationRow72 (fun i => ?_) i
  refine Fin.cases formationRow73 (fun i => ?_) i
  refine Fin.cases formationRow74 (fun i => ?_) i
  refine Fin.cases formationRow75 (fun i => ?_) i
  refine Fin.cases formationRow76 (fun i => ?_) i
  refine Fin.cases formationRow77 (fun i => ?_) i
  refine Fin.cases formationRow78 (fun i => ?_) i
  refine Fin.cases formationRow79 (fun i => ?_) i
  refine Fin.cases formationRow80 (fun i => ?_) i
  refine Fin.cases formationRow81 (fun i => ?_) i
  refine Fin.cases formationRow82 (fun i => ?_) i
  refine Fin.cases formationRow83 (fun i => ?_) i
  exact i.elim0

/-- Every remaining local formation, including every star mask, has a deficient
new interior vertex, a concrete forbidden cycle, or a port-preserving graph
isomorphism to a catalogue template. -/
theorem remaining_formations_classified (i : Fin 84) (m : Fin 8) :
    let f := remainingFormation i
    let s := f.graphData m
    (f.tetra = true ∧ s.graph.degree (Fin.ofNat (s.orderMinusOne+1) 3) < 3) ∨
    (s.graph.HasCycleOfLen 4 ∨ s.graph.HasCycleOfLen 8 ∨ s.graph.HasCycleOfLen 16) ∨
      ∃ j, PortIsomorphic s (template j) := by
  let f := remainingFormation i
  let s := f.graphData m
  let w := (transitionWitnesses[i.val]!)[m.val]!
  have good : acceptFormation f m w = true := formationRows i m
  cases e : w with
  | deficit =>
    rw [e] at good
    obtain ⟨ht,low⟩ := Bool.and_eq_true_iff.mp good
    exact Or.inl ⟨ht,of_decide_eq_true low⟩
  | cycle vs =>
    rw [e] at good
    obtain ⟨lengths,cyc⟩ := Bool.and_eq_true_iff.mp good
    have h := Counterexample.checkCycle_sound cyc
    rw [List.length_map] at h
    right
    left
    rcases of_decide_eq_true lengths with l | l | l
    · exact Or.inl (l ▸ h)
    · exact Or.inr (Or.inl (l ▸ h))
    · exact Or.inr (Or.inr (l ▸ h))
  | isomorph j a b =>
    rw [e] at good
    exact Or.inr (Or.inr ⟨j,isoCheck_sound good⟩)

end Catalogue

namespace Catalogue

private def routeTables : List (List (List (List Nat))) := [
  [[[0,3,1]],[],[[0,3,2]],[],[[1,3,2]],[]],
  [[[0,3,1],[0,3,4,1]],[],[[0,3,4,2]],[[0,3,1,4,2]],[[1,4,2],[1,3,4,2]],[]],
  [[[0,3,4,1],[0,3,5,4,1]],[],[[0,3,5,2],[0,3,4,5,2]],[],[[1,4,5,2],[1,4,3,5,2]],[]],
  [[[0,6,3,1],[0,6,3,4,1],[0,5,6,3,4,1]],[[0,5,2,4,1],[0,6,5,2,4,1],[0,6,5,2,4,3,1]],[[0,5,2],[0,6,5,2],[0,6,3,4,2],[0,5,6,3,4,2]],[[0,6,3,1,4,2],[0,5,6,3,1,4,2]],[[1,4,2],[1,3,4,2],[1,3,6,5,2],[1,4,3,6,5,2]],[[1,3,6,0,5,2],[1,4,3,6,0,5,2]]],
  [[[0,7,3,4,1],[0,7,3,5,4,1],[0,6,7,3,5,4,1]],[[0,6,2,5,4,1],[0,7,6,2,5,4,1],[0,7,6,2,5,3,4,1]],[[0,6,2],[0,7,6,2],[0,7,3,5,2],[0,7,3,4,5,2],[0,6,7,3,4,5,2]],[],[[1,4,5,2],[1,4,3,5,2],[1,4,3,7,6,2],[1,4,5,3,7,6,2]],[[1,4,3,7,0,6,2],[1,4,5,3,7,0,6,2]]],
  [[[0,3,1],[0,4,5,1],[0,4,6,5,1]],[[0,4,6,2,3,1],[0,4,5,6,2,3,1]],[[0,3,2],[0,4,6,2],[0,4,5,6,2]],[[0,4,5,1,3,2],[0,4,6,5,1,3,2]],[[1,3,2],[1,5,6,2],[1,5,4,6,2]],[[1,5,4,0,3,2],[1,5,6,4,0,3,2]]],
  [[[0,6,8,3,4,1],[0,6,8,3,5,4,1],[0,6,7,8,3,5,4,1]],[[0,6,7,2,5,4,1],[0,6,8,7,2,5,4,1],[0,6,8,7,2,5,3,4,1]],[[0,6,7,2],[0,6,8,7,2],[0,6,8,3,5,2],[0,6,8,3,4,5,2],[0,6,7,8,3,4,5,2]],[],[[1,4,5,2],[1,4,3,5,2],[1,4,3,8,7,2],[1,4,5,3,8,7,2],[1,4,5,3,8,6,7,2]],[]],
  [[[0,3,6,1],[0,3,6,7,1],[0,3,5,4,7,1],[0,3,5,4,7,6,1]],[[0,3,5,2,4,7,1],[0,3,5,2,4,7,6,1]],[[0,3,5,2],[0,3,5,4,2],[0,3,6,7,4,2],[0,3,6,7,4,5,2]],[[0,3,6,1,7,4,2],[0,3,6,1,7,4,5,2]],[[1,7,4,2],[1,7,4,5,2],[1,7,6,3,5,2],[1,7,6,3,5,4,2]],[]],
  [[[0,3,7,1],[0,3,7,8,1],[0,3,6,4,8,1],[0,3,6,5,4,8,1],[0,3,6,5,4,8,7,1]],[],[[0,3,6,5,2],[0,3,6,4,5,2],[0,3,7,8,4,5,2],[0,3,7,8,4,6,5,2]],[[0,3,7,1,8,4,5,2],[0,3,7,1,8,4,6,5,2]],[[1,8,4,5,2],[1,8,4,6,5,2],[1,8,7,3,6,5,2],[1,8,7,3,6,4,5,2]],[]],
  [[[0,3,4,1],[0,3,7,5,1],[0,3,7,6,5,1]],[[0,3,7,6,2,4,1],[0,3,7,5,6,2,4,1]],[[0,3,4,2],[0,3,7,6,2],[0,3,7,5,6,2]],[[0,3,7,5,1,4,2],[0,3,7,6,5,1,4,2]],[[1,4,2],[1,5,6,2],[1,5,7,6,2],[1,5,7,3,4,2],[1,5,6,7,3,4,2]],[]],
  [[[0,3,8,7,1],[0,3,8,9,7,1],[0,3,6,4,9,7,1],[0,3,6,5,4,9,7,1],[0,3,6,5,4,9,8,7,1]],[],[[0,3,6,5,2],[0,3,6,4,5,2],[0,3,8,9,4,5,2],[0,3,8,9,4,6,5,2],[0,3,8,7,9,4,6,5,2]],[],[[1,7,9,4,5,2],[1,7,9,4,6,5,2],[1,7,9,8,3,6,5,2],[1,7,9,8,3,6,4,5,2]],[]],
  [[[0,11,10,3,7,1],[0,11,10,3,8,7,1],[0,13,14,9,10,3,7,1],[0,13,14,9,11,10,3,7,1],[0,13,14,9,11,10,3,8,7,1],[0,13,14,9,11,10,3,8,4,6,1],[0,13,14,9,11,10,3,8,4,5,6,1],[0,13,14,9,11,10,3,7,8,4,5,6,1],[0,13,12,14,9,11,10,3,7,8,4,5,6,1]],[[0,13,12,2,5,6,1],[0,13,14,12,2,5,6,1],[0,13,14,12,2,5,4,6,1],[0,13,14,12,2,5,4,8,7,1],[0,13,14,12,2,5,6,4,8,7,1],[0,13,14,12,2,5,6,4,8,3,7,1],[0,11,10,9,14,13,12,2,5,4,8,7,1],[0,11,10,9,14,13,12,2,5,6,4,8,7,1],[0,11,10,9,14,13,12,2,5,6,4,8,3,7,1]],[[0,13,12,2],[0,13,14,12,2],[0,11,9,14,12,2],[0,11,10,9,14,12,2],[0,11,10,9,14,13,12,2],[0,11,10,3,8,4,6,5,2],[0,13,14,9,10,3,8,4,5,2],[0,13,14,9,11,10,3,8,4,5,2],[0,13,14,9,11,10,3,8,4,6,5,2],[0,13,14,9,11,10,3,7,8,4,6,5,2],[0,13,12,14,9,11,10,3,7,8,4,6,5,2]],[[0,11,10,3,7,1,6,5,2],[0,11,10,3,8,7,1,6,5,2],[0,13,14,9,10,3,7,1,6,5,2],[0,13,14,9,11,10,3,7,1,6,5,2],[0,13,14,9,11,10,3,8,7,1,6,5,2],[0,13,14,9,11,10,3,8,7,1,6,4,5,2],[0,13,12,14,9,11,10,3,8,7,1,6,4,5,2]],[[1,6,5,2],[1,6,4,5,2],[1,7,8,4,5,2],[1,7,8,4,6,5,2],[1,7,3,10,9,14,12,2],[1,7,8,3,10,9,14,12,2],[1,7,8,3,10,11,9,14,12,2],[1,7,8,3,10,11,9,14,13,12,2],[1,6,5,4,8,7,3,10,9,14,12,2],[1,6,5,4,8,7,3,10,11,9,14,12,2],[1,6,5,4,8,7,3,10,11,9,14,13,12,2]],[[1,7,3,10,11,0,13,12,2],[1,7,8,3,10,11,0,13,12,2],[1,7,8,3,10,11,0,13,14,12,2],[1,7,8,3,10,9,11,0,13,14,12,2],[1,6,5,4,8,7,3,10,11,0,13,12,2],[1,6,5,4,8,7,3,10,11,0,13,14,12,2],[1,6,5,4,8,7,3,10,9,11,0,13,14,12,2]]],
  [[[0,10,14,3,5,6,1],[0,10,14,15,3,5,6,1],[0,10,14,15,3,5,4,6,1],[0,10,14,15,3,5,4,9,8,1],[0,10,14,15,3,5,6,4,9,8,1],[0,10,14,15,3,5,6,4,9,7,8,1],[0,10,13,12,11,15,14,3,5,4,9,8,1],[0,10,13,12,11,15,14,3,5,6,4,9,8,1],[0,10,13,12,11,15,14,3,5,6,4,9,7,8,1]],[[0,10,13,12,2,7,8,1],[0,10,13,12,2,7,9,8,1],[0,10,14,15,11,12,2,7,8,1],[0,10,14,15,11,13,12,2,7,8,1],[0,10,14,15,11,13,12,2,7,9,8,1],[0,10,14,15,11,13,12,2,7,9,4,6,1],[0,10,14,15,11,13,12,2,7,9,4,5,6,1],[0,10,14,15,11,13,12,2,7,8,9,4,5,6,1],[0,10,14,3,15,11,13,12,2,7,8,9,4,5,6,1]],[[0,10,13,12,2],[0,10,13,11,12,2],[0,10,14,15,11,12,2],[0,10,14,15,11,13,12,2],[0,10,14,3,15,11,13,12,2],[0,10,14,15,3,5,4,9,7,2],[0,10,14,15,3,5,6,4,9,7,2],[0,10,14,15,3,5,6,4,9,8,7,2],[0,10,13,12,11,15,14,3,5,4,9,7,2],[0,10,13,12,11,15,14,3,5,6,4,9,7,2],[0,10,13,12,11,15,14,3,5,6,4,9,8,7,2]],[[0,10,14,3,5,6,1,8,7,2],[0,10,14,15,3,5,6,1,8,7,2],[0,10,14,15,3,5,6,1,8,9,7,2],[0,10,14,15,3,5,4,6,1,8,9,7,2],[0,10,13,12,11,15,14,3,5,6,1,8,7,2],[0,10,13,12,11,15,14,3,5,6,1,8,9,7,2],[0,10,13,12,11,15,14,3,5,4,6,1,8,9,7,2]],[[1,8,7,2],[1,8,9,7,2],[1,6,4,9,7,2],[1,6,5,4,9,7,2],[1,6,5,4,9,8,7,2],[1,6,5,3,15,11,13,12,2],[1,8,9,4,5,3,15,11,12,2],[1,8,9,4,6,5,3,15,11,12,2],[1,8,9,4,6,5,3,15,11,13,12,2],[1,8,9,4,6,5,3,15,14,10,13,12,2],[1,8,9,4,6,5,3,15,14,10,13,11,12,2],[1,8,7,9,4,6,5,3,15,14,10,13,11,12,2]],[]],
  [[[0,3,5,4,1],[0,3,7,8,4,1],[0,3,7,6,8,4,1]],[[0,3,7,6,2,5,4,1],[0,3,7,8,6,2,5,4,1]],[[0,3,5,2],[0,3,7,6,2],[0,3,7,8,6,2],[0,3,7,8,4,5,2],[0,3,7,6,8,4,5,2]],[],[[1,4,5,2],[1,4,8,6,2],[1,4,8,7,6,2],[1,4,8,7,3,5,2],[1,4,8,6,7,3,5,2]],[]],
  [[[0,10,13,12,3,8,4,1],[0,10,13,12,3,9,8,4,1],[0,10,15,16,11,12,3,8,4,1],[0,10,15,16,11,13,12,3,8,4,1],[0,10,15,16,11,13,12,3,9,8,4,1],[0,10,15,16,11,13,12,3,9,5,7,4,1],[0,10,15,16,11,13,12,3,9,5,6,7,4,1],[0,10,15,16,11,13,12,3,8,9,5,6,7,4,1],[0,10,15,14,16,11,13,12,3,8,9,5,6,7,4,1]],[[0,10,15,14,2,6,7,4,1],[0,10,15,16,14,2,6,7,4,1],[0,10,15,16,14,2,6,5,7,4,1],[0,10,15,16,14,2,6,5,9,8,4,1],[0,10,15,16,14,2,6,7,5,9,8,4,1],[0,10,15,16,14,2,6,7,5,9,3,8,4,1],[0,10,13,12,11,16,15,14,2,6,5,9,8,4,1],[0,10,13,12,11,16,15,14,2,6,7,5,9,8,4,1]],[[0,10,15,14,2],[0,10,15,16,14,2],[0,10,13,11,16,14,2],[0,10,13,12,11,16,14,2],[0,10,13,12,11,16,15,14,2],[0,10,13,12,3,9,5,7,6,2],[0,10,15,16,11,12,3,9,5,6,2],[0,10,15,16,11,13,12,3,9,5,6,2],[0,10,15,16,11,13,12,3,9,5,7,6,2],[0,10,15,16,11,13,12,3,9,8,4,7,6,2],[0,10,15,16,11,13,12,3,9,8,4,7,5,6,2],[0,10,15,14,16,11,13,12,3,9,8,4,7,5,6,2]],[],[[1,4,7,6,2],[1,4,7,5,6,2],[1,4,8,9,5,6,2],[1,4,8,9,5,7,6,2],[1,4,8,3,12,11,16,14,2],[1,4,8,9,3,12,11,16,14,2],[1,4,8,9,3,12,13,11,16,14,2],[1,4,8,9,3,12,13,11,16,15,14,2],[1,4,8,9,3,12,11,13,10,15,16,14,2],[1,4,7,6,5,9,8,3,12,13,11,16,14,2],[1,4,7,6,5,9,8,3,12,13,11,16,15,14,2],[1,4,7,6,5,9,8,3,12,11,13,10,15,16,14,2]],[]],
  [[[0,3,13,14,1],[0,3,13,15,14,1],[0,3,13,15,10,12,1],[0,3,13,15,10,11,12,1],[0,3,13,14,15,10,11,12,1],[0,3,6,7,5,9,4,11,12,1],[0,3,6,7,5,9,8,4,11,12,1],[0,3,6,7,5,9,8,4,11,10,12,1],[0,3,6,7,5,9,8,4,11,10,15,14,1],[0,3,6,7,5,9,8,4,11,12,10,15,14,1],[0,3,6,7,5,9,8,4,11,12,10,15,13,14,1]],[[0,3,6,7,2,8,4,11,12,1],[0,3,6,7,2,8,9,4,11,12,1],[0,3,6,7,2,8,9,4,11,10,12,1],[0,3,6,7,2,8,9,4,11,10,15,14,1],[0,3,6,7,2,8,9,4,11,12,10,15,14,1],[0,3,6,7,2,8,9,4,11,12,10,15,13,14,1],[0,3,6,5,7,2,8,9,4,11,12,10,15,13,14,1]],[[0,3,6,7,2],[0,3,6,5,7,2],[0,3,6,5,9,8,2],[0,3,6,7,5,9,8,2],[0,3,13,15,10,11,4,8,2],[0,3,13,15,10,12,11,4,8,2],[0,3,13,15,10,12,11,4,9,8,2],[0,3,13,15,10,12,11,4,9,5,7,2],[0,3,13,15,10,12,11,4,9,5,6,7,2],[0,3,13,15,10,12,11,4,8,9,5,6,7,2],[0,3,13,14,15,10,12,11,4,8,9,5,6,7,2]],[[0,3,13,14,1,12,11,4,8,2],[0,3,13,15,14,1,12,11,4,8,2],[0,3,13,15,14,1,12,11,4,9,8,2],[0,3,13,15,14,1,12,11,4,9,5,7,2],[0,3,13,15,14,1,12,11,4,9,5,6,7,2],[0,3,13,15,14,1,12,11,4,8,9,5,6,7,2],[0,3,13,15,14,1,12,10,11,4,8,9,5,6,7,2]],[[1,12,11,4,8,2],[1,14,13,3,6,7,2],[1,14,15,13,3,6,7,2],[1,14,15,13,3,6,5,7,2],[1,14,15,13,3,6,5,9,8,2],[1,14,15,13,3,6,7,5,9,8,2],[1,14,15,13,3,6,7,5,9,4,8,2],[1,14,15,10,12,11,4,8,9,5,6,7,2],[1,14,13,15,10,12,11,4,8,9,5,6,7,2],[1,12,11,10,15,14,13,3,6,7,5,9,4,8,2]],[]],
  [[[0,3,13,14,11,1],[0,3,13,12,14,11,1],[0,3,13,12,16,15,11,1],[0,3,13,14,12,16,15,11,1],[0,3,13,14,12,16,4,15,11,1],[0,3,8,10,5,7,6,4,15,11,1],[0,3,8,10,5,7,6,4,16,15,11,1],[0,3,8,10,5,7,6,4,16,12,14,11,1],[0,3,8,10,5,7,6,4,16,12,13,14,11,1],[0,3,8,10,5,7,6,4,15,16,12,13,14,11,1],[0,3,8,9,10,5,7,6,4,15,16,12,13,14,11,1]],[[0,3,8,9,2,7,6,4,15,11,1],[0,3,8,10,9,2,7,6,4,15,11,1],[0,3,8,10,9,2,7,6,4,16,15,11,1],[0,3,8,10,9,2,7,6,4,16,12,14,11,1],[0,3,8,10,9,2,7,6,4,16,12,13,14,11,1],[0,3,8,10,9,2,7,6,4,15,16,12,13,14,11,1]],[[0,3,8,9,2],[0,3,8,10,9,2],[0,3,8,10,5,7,2],[0,3,8,10,5,6,7,2],[0,3,13,12,16,4,6,7,2],[0,3,13,14,12,16,4,6,7,2],[0,3,13,14,12,16,15,4,6,7,2],[0,3,13,14,12,16,15,4,6,5,7,2],[0,3,13,14,12,16,15,4,6,5,10,9,2],[0,3,13,14,12,16,15,4,6,7,5,10,9,2],[0,3,13,14,12,16,15,4,6,7,5,10,8,9,2],[0,3,13,12,14,11,15,16,4,6,7,5,10,8,9,2]],[],[[1,11,15,4,6,7,2],[1,11,15,16,4,6,7,2],[1,11,15,16,4,6,5,7,2],[1,11,15,16,12,13,3,8,9,2],[1,11,15,16,12,14,13,3,8,9,2],[1,11,15,16,12,14,13,3,8,10,9,2],[1,11,15,16,12,14,13,3,8,10,5,7,2],[1,11,15,16,12,14,13,3,8,10,5,6,7,2],[1,11,15,16,12,14,13,3,8,9,10,5,6,7,2],[1,11,15,4,16,12,14,13,3,8,9,10,5,6,7,2]],[]],
  [[[0,3,6,4,1],[0,3,7,8,4,1],[0,3,7,9,8,4,1],[0,3,7,9,5,6,4,1],[0,3,7,8,9,5,6,4,1]],[],[[0,3,6,5,2],[0,3,7,9,5,2],[0,3,7,8,9,5,2],[0,3,7,8,4,6,5,2],[0,3,7,9,8,4,6,5,2]],[],[[1,4,6,5,2],[1,4,8,9,5,2],[1,4,8,7,9,5,2],[1,4,8,7,3,6,5,2],[1,4,8,9,7,3,6,5,2]],[]],
  [[[0,3,15,16,11,1],[0,3,15,17,16,11,1],[0,3,15,17,12,14,11,1],[0,3,15,17,12,13,14,11,1],[0,3,15,16,17,12,13,14,11,1],[0,3,7,8,6,10,4,13,14,11,1],[0,3,7,8,6,10,9,4,13,14,11,1],[0,3,7,8,6,10,9,4,13,12,14,11,1],[0,3,7,8,6,10,9,4,13,12,17,16,11,1],[0,3,7,8,6,10,9,4,13,14,12,17,16,11,1],[0,3,7,8,6,10,9,4,13,14,12,17,15,16,11,1]],[],[[0,3,7,8,5,2],[0,3,7,6,8,5,2],[0,3,7,6,10,9,5,2],[0,3,7,8,6,10,9,5,2],[0,3,15,17,12,13,4,9,5,2],[0,3,15,17,12,14,13,4,9,5,2],[0,3,15,17,16,11,14,13,4,9,5,2],[0,3,15,17,16,11,14,13,4,10,9,5,2],[0,3,15,17,16,11,14,13,4,10,6,8,5,2],[0,3,15,17,16,11,14,13,4,10,6,7,8,5,2],[0,3,15,17,16,11,14,13,4,9,10,6,7,8,5,2]],[],[[1,11,14,13,4,9,5,2],[1,11,16,15,3,7,8,5,2],[1,11,16,17,15,3,7,8,5,2],[1,11,16,17,15,3,7,6,8,5,2],[1,11,16,17,15,3,7,6,10,9,5,2],[1,11,16,17,15,3,7,8,6,10,9,5,2],[1,11,16,17,15,3,7,8,6,10,4,9,5,2],[1,11,16,17,12,14,13,4,9,10,6,7,8,5,2],[1,11,16,15,17,12,14,13,4,9,10,6,7,8,5,2]],[]]]

def ends (q : Fin 3) : Nat × Nat :=
  if q=0 then (0,1) else if q=1 then (0,2) else (1,2)

private def third (q : Fin 3) : Nat := 3-(ends q).1-(ends q).2

private def routes (i : Fin 19) (q : Fin 3) (uses : Bool) : List (List Nat) :=
  (routeTables[i.val]!)[2*q.val+uses.toNat]!

/-- Lengths of certified simple terminal paths for a boundary pair. The flag
records whether the remaining boundary vertex is visited. -/
def pathOptions (i : Fin 19) (q : Fin 3) (uses : Bool) : List Nat :=
  (routes i q uses).map (fun vs => vs.length-1)

def atPort (i : Fin 19) (v : Nat) := Fin.ofNat ((template i).orderMinusOne+1) v

private def routeOK (i : Fin 19) (q : Fin 3) (uses : Bool) (vs : List Nat) : Bool :=
  let xs := vs.map (atPort i)
  let d := vs.length-1
  let a := atPort i (ends q).1
  let atIdx := fun (t : Nat) => xs[t]?.getD a
  decide (0<d ∧ xs.length=d+1 ∧ xs.Nodup ∧ atIdx 0 = a ∧ atIdx d = atPort i (ends q).2 ∧
    xs.contains (atPort i (third q)) = uses ∧
    ∀ j : Fin d, (template i).graph.adj (atIdx j.val) (atIdx (j.val+1)) = true)

private theorem routeOK_sound {i : Fin 19} {q : Fin 3} {uses : Bool} {vs : List Nat}
    (h : routeOK i q uses vs = true) :
    ∃ P : BoundedPath (template i).graph (atPort i (ends q).1) (atPort i (ends q).2) (vs.length-1),
      0 < vs.length-1 ∧ (uses = false → ∀ j, j ≤ vs.length-1 → P.vertex j ≠ atPort i (third q)) := by
  let xs := vs.map (atPort i)
  let d := vs.length-1
  let a := atPort i (ends q).1
  let atIdx := fun (t : Nat) => xs[t]?.getD a
  obtain ⟨pos,len,nd,src,dst,marker,step⟩ := of_decide_eq_true h
  change xs.length=d+1 at len
  have read (j : Nat) (hj : j≤d) : atIdx j = xs[j]'(by omega) := by
    simp [atIdx, List.getElem?_eq_getElem (show j<xs.length by omega)]
  let P : BoundedPath (template i).graph a (atPort i (ends q).2) d := {
    vertex := atIdx, source := src, target := dst
    injectiveOn := by
      intro s t hs ht eq
      rw [read s hs,read t ht] at eq
      exact nd.getElem_inj.mp eq
    step := fun j hj => step ⟨j,hj⟩ }
  refine ⟨P,pos,?_⟩
  intro no j hj eq
  change atIdx j = atPort i (third q) at eq
  rw [read j hj] at eq
  have mem : atPort i (third q) ∈ xs := eq ▸ List.getElem_mem (by omega : j<xs.length)
  have yes := List.contains_iff_mem.mpr mem
  change xs.contains (atPort i (third q)) = uses at marker
  rw [yes,no] at marker
  contradiction

private def certifiedRoutes (i : Fin 19) (q : Fin 3) (uses : Bool) : Bool :=
  (routes i q uses).all (routeOK i q uses)

private theorem routeRow0 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 0 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow1 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 1 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow2 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 2 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow3 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 3 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow4 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 4 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow5 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 5 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow6 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 6 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow7 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 7 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow8 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 8 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow9 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 9 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow10 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 10 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow11 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 11 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow12 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 12 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow13 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 13 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow14 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 14 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow15 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 15 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow16 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 16 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow17 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 17 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0
private theorem routeRow18 : ∀ (q : Fin 3) (uses : Bool), certifiedRoutes 18 q uses = true := by
  refine Fin.cases (by decide) (fun q => ?_)
  refine Fin.cases (by decide) (fun q => ?_) q
  refine Fin.cases (by decide) (fun q => ?_) q
  exact q.elim0

private theorem certifiedRouteRows : ∀ (i : Fin 19) (q : Fin 3) (uses : Bool), certifiedRoutes i q uses = true := by
  refine Fin.cases routeRow0 (fun i => ?_)
  refine Fin.cases routeRow1 (fun i => ?_) i
  refine Fin.cases routeRow2 (fun i => ?_) i
  refine Fin.cases routeRow3 (fun i => ?_) i
  refine Fin.cases routeRow4 (fun i => ?_) i
  refine Fin.cases routeRow5 (fun i => ?_) i
  refine Fin.cases routeRow6 (fun i => ?_) i
  refine Fin.cases routeRow7 (fun i => ?_) i
  refine Fin.cases routeRow8 (fun i => ?_) i
  refine Fin.cases routeRow9 (fun i => ?_) i
  refine Fin.cases routeRow10 (fun i => ?_) i
  refine Fin.cases routeRow11 (fun i => ?_) i
  refine Fin.cases routeRow12 (fun i => ?_) i
  refine Fin.cases routeRow13 (fun i => ?_) i
  refine Fin.cases routeRow14 (fun i => ?_) i
  refine Fin.cases routeRow15 (fun i => ?_) i
  refine Fin.cases routeRow16 (fun i => ?_) i
  refine Fin.cases routeRow17 (fun i => ?_) i
  refine Fin.cases routeRow18 (fun i => ?_) i
  exact i.elim0

/-- All terminal options in the shared-pair rejection test have an actual
vertex-simple path in the indicated template, with the marked avoidance data. -/
theorem pathOptions_sound {i : Fin 19} {q : Fin 3} {uses : Bool} {d : Nat} (h : d ∈ pathOptions i q uses) :
    ∃ P : BoundedPath (template i).graph (atPort i (ends q).1) (atPort i (ends q).2) d,
      0 < d ∧ (uses = false → ∀ j, j ≤ d → P.vertex j ≠ atPort i (third q)) := by
  obtain ⟨vs,mem,rfl⟩ := List.mem_map.mp h
  exact routeOK_sound (List.all_eq_true.mp (certifiedRouteRows i q uses) vs mem)

end Catalogue

/-- Two path options on a common pair give a real simple cycle provided the
two routes cannot both use the same third boundary vertex. -/
theorem cycle_of_shared_terminal_paths {a b s t : Fin n} {d e : Nat}
    (P : BoundedPath G a b d) (Q : BoundedPath G a b e) (dp : 0<d) (ep : 0<e) (long : 3≤d+e)
    (separator : ∀ i j, i≤d → j≤e → P.vertex i = Q.vertex j →
      P.vertex i = a ∨ P.vertex i = b ∨ (P.vertex i = s ∧ Q.vertex j = t))
    (avoid : s ≠ t ∨ (∀ i, i≤d → P.vertex i ≠ s) ∨ (∀ j, j≤e → Q.vertex j ≠ t)) :
    G.HasCycleOfLen (d+e) := by
  apply cycle_of_disjoint_paths P Q ?_ dp ep long
  intro i j ip id jp je eq
  rcases separator i j (by omega) (by omega) eq with start | finish | ⟨ps,qt⟩
  · have := P.injectiveOn (Nat.le_of_lt id) (Nat.zero_le d) (start.trans P.source.symm)
    omega
  · have := P.injectiveOn (Nat.le_of_lt id) (Nat.le_refl d) (finish.trans P.target.symm)
    omega
  · rcases avoid with ne | off | off
    · exact ne (ps.symm.trans (eq.trans qt))
    · exact off i (by omega) ps
    · exact off j (by omega) qt

namespace Catalogue

private def types : List (List Nat × List Nat) := [
  ([2],[]),
  ([2,3],[]),
  ([2,3,4],[5,6]),
  ([2,3,4,5],[5,6]),
  ([2,3,4,5,6],[]),
  ([3],[4]),
  ([3,4],[]),
  ([3,4,5],[4,5,6]),
  ([3,4,5],[6,7]),
  ([3,4,5,6],[]),
  ([3,4,5,6],[6,7]),
  ([3,4,5,6,7],[]),
  ([3,4,5,6,7,8,9,10,11,12,13],[8,9,10,11,12,13,14]),
  ([3,4,5,6,7,8,9,10,11,12,13,14],[]),
  ([4,5,6],[5,6,7]),
  ([4,5,6],[7,8]),
  ([4,5,6,7],[]),
  ([4,5,6,7],[7,8]),
  ([4,5,6,7,8],[]),
  ([4,5,6,7,8,9,10,11,12,13,14],[9,10,11,12,13,14,15]),
  ([4,5,6,7,8,9,10,11,12,13,14,15],[]),
  ([5,6,7],[6,7,8]),
  ([5,6,7,8],[]),
  ([5,6,7,8,9,10,11,12,13],[6,7,8,9,10,11,12,13,14]),
  ([5,6,7,8,9,10,11,12,13,14],[]),
  ([5,6,7,8,9,10,11,12,13,14,15],[]),
  ([5,6,7,8,9,10,11,12,13,14,15],[10,11,12,13,14,15]),
  ([6,7,8,9,10,11,12,13,14],[7,8,9,10,11,12,13,14,15]),
  ([6,7,8,9,10,11,12,13,14,15],[]),
  ([7,8,9,10,11,12,13,14,15],[]),
  ([7,8,9,10,11,12,13,14,15],[8,9,10,11,12,13,14,15])]

private def canonicalTypes : List (List (Fin 31)) := [
[0,0,0],[1,5,1],[6,6,6],[7,3,3],[14,4,10],[2,2,2],[21,11,11],[10,10,9],[11,17,16],[8,8,4],[18,18,22],[23,12,12],[27,19,13],[15,11,11],[30,20,20],[19,19,24],[26,20,28],[18,18,18],[25,25,29]]

private def actualType (i : Fin 19) (q : Fin 3) : Fin 31 := (canonicalTypes[i.val]!)[q.val]!

private def typeLengths (a : Fin 31) (used : Bool) : List Nat :=
  let p := types[a.val]!
  if used then p.2 else p.1

private theorem typeRows : ∀ (i : Fin 19) (q : Fin 3) (b : Bool),
    typeLengths (actualType i q) b = pathOptions i q b := by
  refine Fin.cases (by decide) (fun i => ?_)
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  exact i.elim0

private def reversePairs : List (List (Fin 3)) := [
[0,1,2],[0,1,2],[1,0,2],[0,2,1],[0,1,2],[0,1,2],[1,0,2],[1,2,0],[0,1,2],[1,0,2],[0,2,1],[1,2,0],[2,0,1],[2,1,0],[0,1,2],[0,1,2],[1,0,2],[1,2,0],[0,1,2],[0,2,1],[2,0,1],[0,1,2],[1,0,2],[0,2,1],[1,2,0],[2,0,1],[2,1,0],[0,1,2],[0,2,1],[2,0,1],[0,1,2],[0,2,1],[2,0,1],[0,1,2],[1,0,2],[1,2,0],[0,1,2],[1,0,2],[0,2,1],[1,2,0],[2,0,1],[2,1,0],[0,1,2],[1,0,2],[1,2,0],[0,1,2],[1,0,2],[1,2,0],[0,1,2],[0,2,1],[2,0,1],[0,1,2],[1,0,2],[0,2,1],[1,2,0],[2,0,1],[2,1,0],[0,1,2],[0,1,2],[0,2,1],[2,0,1]]

def owner (a : Fin 61) : Fin 19 := (orientations[a.val]!).1
def originPair (a : Fin 61) (q : Fin 3) : Fin 3 := (reversePairs[a.val]!)[q.val]!
def aliasType (a : Fin 61) (q : Fin 3) := actualType (owner a) (originPair a q)

private def permPort (a : Fin 61) (v : Nat) : Nat := (orientations[a.val]!).2[v]!

/-- The oriented table sends each pair of original endpoints to the indicated
pair of bag positions, in one of the two possible orders. -/
private theorem portLabels : ∀ (a : Fin 61) (q : Fin 3),
    let p := ends (originPair a q)
    let r := ends q
    permPort a (third (originPair a q)) = third q ∧
      ((permPort a p.1 = r.1 ∧ permPort a p.2 = r.2) ∨
       (permPort a p.1 = r.2 ∧ permPort a p.2 = r.1)) := by
  refine Fin.cases (by decide) (fun a => ?_)
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  exact a.elim0

private def blockedTypes : List (List Nat) := [[2147483551,2147483551,2147483647,2147483647,2147483647,2147483644,2147483644,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2141192191,2147483647,2141192191,2147483647,2147483647,2147483647,2147483647,2147401727,2147401727,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647],[2147483551,2147483551,2147483647,2147483647,2147483647,2147483612,2147483644,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2141192191,2145386495,2141192191,2145386495,2147483647,2147483647,2147483647,2145140735,2147401727,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647]]
private def clashWitnesses : List (List (List Nat)) := [[
  [18,18,18,18,18,0,0,594,594,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,0,0,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,564,52,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,37,52,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,37,52,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [0,0,579,67,67,820,308,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [0,0,52,67,67,564,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [278,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [278,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,0,0,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,888,376,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,0,0,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,888,376,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,632,120,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,105,120,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,105,120,180,180,180,180,180,180,180,180],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,0,888,0,888,376,165,165,888,376,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,0,632,0,632,120,165,165,632,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,22,22,22,22,45,60,75,75,90,90,105,150,150,90,90,105,105,120,150,150,105,120,150,150,150,150,150,150,150,150],
  [22,22,22,22,22,45,60,75,75,90,90,105,150,150,90,90,105,105,120,150,150,105,120,150,150,150,150,150,150,150,150],
  [30,45,60,75,90,45,60,75,75,90,90,105,135,135,90,90,105,105,120,135,135,105,120,135,135,135,135,135,135,135,135],
  [30,45,60,75,90,45,60,75,75,90,90,105,135,135,90,90,105,105,120,135,135,105,120,135,135,135,135,135,135,135,135]],[
  [18,18,18,18,18,0,0,594,594,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,0,0,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,564,52,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,37,52,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [18,18,18,18,18,37,52,67,67,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,210,210],
  [0,0,579,67,67,0,308,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [0,0,52,67,67,564,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [278,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [278,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,67,67,37,52,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,195,195,195,195],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,0,0,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,0,376,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,0,0,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,0,376,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,632,120,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,105,120,180,180,180,180,180,180,180,180],
  [22,37,52,52,52,37,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,105,120,180,180,180,180,180,180,180,180],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,0,0,0,0,376,165,165,0,376,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,0,632,0,632,120,165,165,632,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,37,37,37,37,37,37,37,37,37,37,37,37,37,90,90,105,105,120,165,165,105,120,165,165,165,165,165,165,165,165],
  [22,22,22,22,22,45,60,75,75,90,90,105,150,150,90,90,105,105,120,150,150,105,120,150,150,150,150,150,150,150,150],
  [22,22,22,22,22,45,60,75,75,90,90,105,150,150,90,90,105,105,120,150,150,105,120,150,150,150,150,150,150,150,150],
  [30,45,60,75,90,45,60,75,75,90,90,105,135,135,90,90,105,105,120,135,135,105,120,135,135,135,135,135,135,135,135],
  [30,45,60,75,90,45,60,75,75,90,90,105,135,135,90,90,105,105,120,135,135,105,120,135,135,135,135,135,135,135,135]]]

def clash (same : Bool) (a b : Fin 31) : Bool :=
  ((blockedTypes[same.toNat]!)[a.val]!).testBit b.val

private def witnessOK (same : Bool) (a b : Fin 31) : Bool :=
  let v := (((clashWitnesses[same.toNat]!)[a.val]!)[b.val]!)-1
  let d := v%16+1
  let e := v/16%16+1
  let f := v.testBit 8
  let g := v.testBit 9
  !clash same a b || decide (d ∈ typeLengths a f ∧ e ∈ typeLengths b g ∧
    (d+e=4 ∨ d+e=8 ∨ d+e=16) ∧ (same=false ∨ f=false ∨ g=false))

private theorem clashRow0 : ∀ (b : Fin 31) (s : Bool), witnessOK s 0 b = true := by decide
private theorem clashRow1 : ∀ (b : Fin 31) (s : Bool), witnessOK s 1 b = true := by decide
private theorem clashRow2 : ∀ (b : Fin 31) (s : Bool), witnessOK s 2 b = true := by decide
private theorem clashRow3 : ∀ (b : Fin 31) (s : Bool), witnessOK s 3 b = true := by decide
private theorem clashRow4 : ∀ (b : Fin 31) (s : Bool), witnessOK s 4 b = true := by decide
private theorem clashRow5 : ∀ (b : Fin 31) (s : Bool), witnessOK s 5 b = true := by decide
private theorem clashRow6 : ∀ (b : Fin 31) (s : Bool), witnessOK s 6 b = true := by decide
private theorem clashRow7 : ∀ (b : Fin 31) (s : Bool), witnessOK s 7 b = true := by decide
private theorem clashRow8 : ∀ (b : Fin 31) (s : Bool), witnessOK s 8 b = true := by decide
private theorem clashRow9 : ∀ (b : Fin 31) (s : Bool), witnessOK s 9 b = true := by decide
private theorem clashRow10 : ∀ (b : Fin 31) (s : Bool), witnessOK s 10 b = true := by decide
private theorem clashRow11 : ∀ (b : Fin 31) (s : Bool), witnessOK s 11 b = true := by decide
private theorem clashRow12 : ∀ (b : Fin 31) (s : Bool), witnessOK s 12 b = true := by decide
private theorem clashRow13 : ∀ (b : Fin 31) (s : Bool), witnessOK s 13 b = true := by decide
private theorem clashRow14 : ∀ (b : Fin 31) (s : Bool), witnessOK s 14 b = true := by decide
private theorem clashRow15 : ∀ (b : Fin 31) (s : Bool), witnessOK s 15 b = true := by decide
private theorem clashRow16 : ∀ (b : Fin 31) (s : Bool), witnessOK s 16 b = true := by decide
private theorem clashRow17 : ∀ (b : Fin 31) (s : Bool), witnessOK s 17 b = true := by decide
private theorem clashRow18 : ∀ (b : Fin 31) (s : Bool), witnessOK s 18 b = true := by decide
private theorem clashRow19 : ∀ (b : Fin 31) (s : Bool), witnessOK s 19 b = true := by decide
private theorem clashRow20 : ∀ (b : Fin 31) (s : Bool), witnessOK s 20 b = true := by decide
private theorem clashRow21 : ∀ (b : Fin 31) (s : Bool), witnessOK s 21 b = true := by decide
private theorem clashRow22 : ∀ (b : Fin 31) (s : Bool), witnessOK s 22 b = true := by decide
private theorem clashRow23 : ∀ (b : Fin 31) (s : Bool), witnessOK s 23 b = true := by decide
private theorem clashRow24 : ∀ (b : Fin 31) (s : Bool), witnessOK s 24 b = true := by decide
private theorem clashRow25 : ∀ (b : Fin 31) (s : Bool), witnessOK s 25 b = true := by decide
private theorem clashRow26 : ∀ (b : Fin 31) (s : Bool), witnessOK s 26 b = true := by decide
private theorem clashRow27 : ∀ (b : Fin 31) (s : Bool), witnessOK s 27 b = true := by decide
private theorem clashRow28 : ∀ (b : Fin 31) (s : Bool), witnessOK s 28 b = true := by decide
private theorem clashRow29 : ∀ (b : Fin 31) (s : Bool), witnessOK s 29 b = true := by decide
private theorem clashRow30 : ∀ (b : Fin 31) (s : Bool), witnessOK s 30 b = true := by decide

private theorem clashChecks : ∀ (a b : Fin 31) (s : Bool), witnessOK s a b = true := by
  refine Fin.cases clashRow0 (fun a => ?_)
  refine Fin.cases clashRow1 (fun a => ?_) a
  refine Fin.cases clashRow2 (fun a => ?_) a
  refine Fin.cases clashRow3 (fun a => ?_) a
  refine Fin.cases clashRow4 (fun a => ?_) a
  refine Fin.cases clashRow5 (fun a => ?_) a
  refine Fin.cases clashRow6 (fun a => ?_) a
  refine Fin.cases clashRow7 (fun a => ?_) a
  refine Fin.cases clashRow8 (fun a => ?_) a
  refine Fin.cases clashRow9 (fun a => ?_) a
  refine Fin.cases clashRow10 (fun a => ?_) a
  refine Fin.cases clashRow11 (fun a => ?_) a
  refine Fin.cases clashRow12 (fun a => ?_) a
  refine Fin.cases clashRow13 (fun a => ?_) a
  refine Fin.cases clashRow14 (fun a => ?_) a
  refine Fin.cases clashRow15 (fun a => ?_) a
  refine Fin.cases clashRow16 (fun a => ?_) a
  refine Fin.cases clashRow17 (fun a => ?_) a
  refine Fin.cases clashRow18 (fun a => ?_) a
  refine Fin.cases clashRow19 (fun a => ?_) a
  refine Fin.cases clashRow20 (fun a => ?_) a
  refine Fin.cases clashRow21 (fun a => ?_) a
  refine Fin.cases clashRow22 (fun a => ?_) a
  refine Fin.cases clashRow23 (fun a => ?_) a
  refine Fin.cases clashRow24 (fun a => ?_) a
  refine Fin.cases clashRow25 (fun a => ?_) a
  refine Fin.cases clashRow26 (fun a => ?_) a
  refine Fin.cases clashRow27 (fun a => ?_) a
  refine Fin.cases clashRow28 (fun a => ?_) a
  refine Fin.cases clashRow29 (fun a => ?_) a
  refine Fin.cases clashRow30 (fun a => ?_) a
  exact a.elim0

/-- A flagged incompatibility supplies two positive, realized path options
summing to a forbidden length. For coincident third terminals at least one
of the two paths avoids that terminal. -/
theorem clash_has_paths {s : Bool} {a b : Fin 61} {q r : Fin 3}
    (h : clash s (aliasType a q) (aliasType b r) = true) :
    ∃ f g d e, d ∈ pathOptions (owner a) (originPair a q) f ∧
      e ∈ pathOptions (owner b) (originPair b r) g ∧
      (d+e=4 ∨ d+e=8 ∨ d+e=16) ∧ (s=false ∨ f=false ∨ g=false) := by
  have cert := clashChecks (aliasType a q) (aliasType b r) s
  simp only [witnessOK,h,Bool.not_true,Bool.false_or,decide_eq_true_eq] at cert
  obtain ⟨left,right,allowed,compatible⟩ := cert
  simp only [aliasType,typeRows] at left right
  exact ⟨_,_,_,_,left,right,allowed,compatible⟩

/-- Shared pair of tetrahedron faces 123/023, 123/013, or 023/013. Parallel
children instead share all three terminals and can use any one of their pairs. -/
def pairClash (layout : Fin 4) (a b : Fin 61) : Bool :=
  if layout=0 then ([0,1,2] : List (Fin 3)).any (fun q => clash true (aliasType a q) (aliasType b q))
  else if layout=1 then clash false (aliasType a 2) (aliasType b 2)
  else if layout=2 then clash false (aliasType a 1) (aliasType b 2)
  else clash false (aliasType a 1) (aliasType b 1)

private def prefixes : List (Fin 61 × Fin 61) := [(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(11,17),(11,30),(13,17),(13,30),(17,21),(17,22),(21,30),(22,30)]

def hasForm (t : Bool) (children : List Nat) : Prop :=
  ∃ i : Fin 84, (remainingFormation i).tetra = t ∧ (remainingFormation i).children = children

private instance instHasForm (t : Bool) (children : List Nat) : Decidable (hasForm t children) :=
  inferInstanceAs (Decidable (∃ i : Fin 84, (remainingFormation i).tetra = t ∧ (remainingFormation i).children = children))

private def pairCovered (a b : Fin 61) : Prop := (owner a).val ≤ (owner b).val →
  (pairClash 0 a b = false → hasForm false [a.val,b.val]) ∧
  (pairClash 1 a b = false → hasForm true [a.val,b.val] ∧ (a,b) ∈ prefixes)

private instance instPairCovered (a b : Fin 61) : Decidable (pairCovered a b) := by unfold pairCovered; infer_instance

section
set_option maxRecDepth 4000

private theorem pairRow0 : ∀ b : Fin 61, pairCovered 0 b := by decide
private theorem pairRow1 : ∀ b : Fin 61, pairCovered 1 b := by decide
private theorem pairRow2 : ∀ b : Fin 61, pairCovered 2 b := by decide
private theorem pairRow3 : ∀ b : Fin 61, pairCovered 3 b := by decide
private theorem pairRow4 : ∀ b : Fin 61, pairCovered 4 b := by decide
private theorem pairRow5 : ∀ b : Fin 61, pairCovered 5 b := by decide
private theorem pairRow6 : ∀ b : Fin 61, pairCovered 6 b := by decide
private theorem pairRow7 : ∀ b : Fin 61, pairCovered 7 b := by decide
private theorem pairRow8 : ∀ b : Fin 61, pairCovered 8 b := by decide
private theorem pairRow9 : ∀ b : Fin 61, pairCovered 9 b := by decide
private theorem pairRow10 : ∀ b : Fin 61, pairCovered 10 b := by decide
private theorem pairRow11 : ∀ b : Fin 61, pairCovered 11 b := by decide
private theorem pairRow12 : ∀ b : Fin 61, pairCovered 12 b := by decide
private theorem pairRow13 : ∀ b : Fin 61, pairCovered 13 b := by decide
private theorem pairRow14 : ∀ b : Fin 61, pairCovered 14 b := by decide
private theorem pairRow15 : ∀ b : Fin 61, pairCovered 15 b := by decide
private theorem pairRow16 : ∀ b : Fin 61, pairCovered 16 b := by decide
private theorem pairRow17 : ∀ b : Fin 61, pairCovered 17 b := by decide
private theorem pairRow18 : ∀ b : Fin 61, pairCovered 18 b := by decide
private theorem pairRow19 : ∀ b : Fin 61, pairCovered 19 b := by decide
private theorem pairRow20 : ∀ b : Fin 61, pairCovered 20 b := by decide
private theorem pairRow21 : ∀ b : Fin 61, pairCovered 21 b := by decide
private theorem pairRow22 : ∀ b : Fin 61, pairCovered 22 b := by decide
private theorem pairRow23 : ∀ b : Fin 61, pairCovered 23 b := by decide
private theorem pairRow24 : ∀ b : Fin 61, pairCovered 24 b := by decide
private theorem pairRow25 : ∀ b : Fin 61, pairCovered 25 b := by decide
private theorem pairRow26 : ∀ b : Fin 61, pairCovered 26 b := by decide
private theorem pairRow27 : ∀ b : Fin 61, pairCovered 27 b := by decide
private theorem pairRow28 : ∀ b : Fin 61, pairCovered 28 b := by decide
private theorem pairRow29 : ∀ b : Fin 61, pairCovered 29 b := by decide
private theorem pairRow30 : ∀ b : Fin 61, pairCovered 30 b := by decide
private theorem pairRow31 : ∀ b : Fin 61, pairCovered 31 b := by decide
private theorem pairRow32 : ∀ b : Fin 61, pairCovered 32 b := by decide
private theorem pairRow33 : ∀ b : Fin 61, pairCovered 33 b := by decide
private theorem pairRow34 : ∀ b : Fin 61, pairCovered 34 b := by decide
private theorem pairRow35 : ∀ b : Fin 61, pairCovered 35 b := by decide
private theorem pairRow36 : ∀ b : Fin 61, pairCovered 36 b := by decide
private theorem pairRow37 : ∀ b : Fin 61, pairCovered 37 b := by decide
private theorem pairRow38 : ∀ b : Fin 61, pairCovered 38 b := by decide
private theorem pairRow39 : ∀ b : Fin 61, pairCovered 39 b := by decide
private theorem pairRow40 : ∀ b : Fin 61, pairCovered 40 b := by decide
private theorem pairRow41 : ∀ b : Fin 61, pairCovered 41 b := by decide
private theorem pairRow42 : ∀ b : Fin 61, pairCovered 42 b := by decide
private theorem pairRow43 : ∀ b : Fin 61, pairCovered 43 b := by decide
private theorem pairRow44 : ∀ b : Fin 61, pairCovered 44 b := by decide
private theorem pairRow45 : ∀ b : Fin 61, pairCovered 45 b := by decide
private theorem pairRow46 : ∀ b : Fin 61, pairCovered 46 b := by decide
private theorem pairRow47 : ∀ b : Fin 61, pairCovered 47 b := by decide
private theorem pairRow48 : ∀ b : Fin 61, pairCovered 48 b := by decide
private theorem pairRow49 : ∀ b : Fin 61, pairCovered 49 b := by decide
private theorem pairRow50 : ∀ b : Fin 61, pairCovered 50 b := by decide
private theorem pairRow51 : ∀ b : Fin 61, pairCovered 51 b := by decide
private theorem pairRow52 : ∀ b : Fin 61, pairCovered 52 b := by decide
private theorem pairRow53 : ∀ b : Fin 61, pairCovered 53 b := by decide
private theorem pairRow54 : ∀ b : Fin 61, pairCovered 54 b := by decide
private theorem pairRow55 : ∀ b : Fin 61, pairCovered 55 b := by decide
private theorem pairRow56 : ∀ b : Fin 61, pairCovered 56 b := by decide
private theorem pairRow57 : ∀ b : Fin 61, pairCovered 57 b := by decide
private theorem pairRow58 : ∀ b : Fin 61, pairCovered 58 b := by decide
private theorem pairRow59 : ∀ b : Fin 61, pairCovered 59 b := by decide
private theorem pairRow60 : ∀ b : Fin 61, pairCovered 60 b := by decide

private theorem pairCoverage : ∀ a b : Fin 61, pairCovered a b := by
  refine Fin.cases pairRow0 (fun a => ?_)
  refine Fin.cases pairRow1 (fun a => ?_) a
  refine Fin.cases pairRow2 (fun a => ?_) a
  refine Fin.cases pairRow3 (fun a => ?_) a
  refine Fin.cases pairRow4 (fun a => ?_) a
  refine Fin.cases pairRow5 (fun a => ?_) a
  refine Fin.cases pairRow6 (fun a => ?_) a
  refine Fin.cases pairRow7 (fun a => ?_) a
  refine Fin.cases pairRow8 (fun a => ?_) a
  refine Fin.cases pairRow9 (fun a => ?_) a
  refine Fin.cases pairRow10 (fun a => ?_) a
  refine Fin.cases pairRow11 (fun a => ?_) a
  refine Fin.cases pairRow12 (fun a => ?_) a
  refine Fin.cases pairRow13 (fun a => ?_) a
  refine Fin.cases pairRow14 (fun a => ?_) a
  refine Fin.cases pairRow15 (fun a => ?_) a
  refine Fin.cases pairRow16 (fun a => ?_) a
  refine Fin.cases pairRow17 (fun a => ?_) a
  refine Fin.cases pairRow18 (fun a => ?_) a
  refine Fin.cases pairRow19 (fun a => ?_) a
  refine Fin.cases pairRow20 (fun a => ?_) a
  refine Fin.cases pairRow21 (fun a => ?_) a
  refine Fin.cases pairRow22 (fun a => ?_) a
  refine Fin.cases pairRow23 (fun a => ?_) a
  refine Fin.cases pairRow24 (fun a => ?_) a
  refine Fin.cases pairRow25 (fun a => ?_) a
  refine Fin.cases pairRow26 (fun a => ?_) a
  refine Fin.cases pairRow27 (fun a => ?_) a
  refine Fin.cases pairRow28 (fun a => ?_) a
  refine Fin.cases pairRow29 (fun a => ?_) a
  refine Fin.cases pairRow30 (fun a => ?_) a
  refine Fin.cases pairRow31 (fun a => ?_) a
  refine Fin.cases pairRow32 (fun a => ?_) a
  refine Fin.cases pairRow33 (fun a => ?_) a
  refine Fin.cases pairRow34 (fun a => ?_) a
  refine Fin.cases pairRow35 (fun a => ?_) a
  refine Fin.cases pairRow36 (fun a => ?_) a
  refine Fin.cases pairRow37 (fun a => ?_) a
  refine Fin.cases pairRow38 (fun a => ?_) a
  refine Fin.cases pairRow39 (fun a => ?_) a
  refine Fin.cases pairRow40 (fun a => ?_) a
  refine Fin.cases pairRow41 (fun a => ?_) a
  refine Fin.cases pairRow42 (fun a => ?_) a
  refine Fin.cases pairRow43 (fun a => ?_) a
  refine Fin.cases pairRow44 (fun a => ?_) a
  refine Fin.cases pairRow45 (fun a => ?_) a
  refine Fin.cases pairRow46 (fun a => ?_) a
  refine Fin.cases pairRow47 (fun a => ?_) a
  refine Fin.cases pairRow48 (fun a => ?_) a
  refine Fin.cases pairRow49 (fun a => ?_) a
  refine Fin.cases pairRow50 (fun a => ?_) a
  refine Fin.cases pairRow51 (fun a => ?_) a
  refine Fin.cases pairRow52 (fun a => ?_) a
  refine Fin.cases pairRow53 (fun a => ?_) a
  refine Fin.cases pairRow54 (fun a => ?_) a
  refine Fin.cases pairRow55 (fun a => ?_) a
  refine Fin.cases pairRow56 (fun a => ?_) a
  refine Fin.cases pairRow57 (fun a => ?_) a
  refine Fin.cases pairRow58 (fun a => ?_) a
  refine Fin.cases pairRow59 (fun a => ?_) a
  refine Fin.cases pairRow60 (fun a => ?_) a
  exact a.elim0

private theorem unaryCoverage : ∀ (a : Fin 61), hasForm true [a.val] := by
  refine Fin.cases (by decide) (fun a => ?_)
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  refine Fin.cases (by decide) (fun a => ?_) a
  exact a.elim0

private theorem tripleCoverage : ∀ i : Fin 16, ∀ c : Fin 61,
    let (a,b) := prefixes[i.val]!
    (owner b).val ≤ (owner c).val → pairClash 2 a c = false → pairClash 3 b c = false →
    hasForm true [a.val,b.val,c.val] := by
  refine Fin.cases (by decide) (fun i => ?_)
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  refine Fin.cases (by decide) (fun i => ?_) i
  exact i.elim0

/-- Completeness of the finite formation table for canonical inputs. Every
three-child tuple has a flagged shared pair or occurs in the checked table. -/
theorem complete_ternary_formations (a b c : Fin 61)
    (sortedAB : (owner a).val ≤ (owner b).val) (sortedBC : (owner b).val ≤ (owner c).val)
    (ab : pairClash 1 a b = false) (ac : pairClash 2 a c = false) (bc : pairClash 3 b c = false) :
    hasForm true [a.val,b.val,c.val] := by
  have h := ((pairCoverage a b sortedAB).2 ab).2
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
  let i : Fin 16 := ⟨j,by exact hj⟩
  have atRow : prefixes[i.val]! = (a,b) := (getElem!_pos prefixes j hj).trans eq
  have row := tripleCoverage i c
  rw [atRow] at row
  exact row sortedBC ac bc

theorem complete_binary_formations (a b : Fin 61) (sorted : (owner a).val ≤ (owner b).val) :
    (pairClash 0 a b = false → hasForm false [a.val,b.val]) ∧
    (pairClash 1 a b = false → hasForm true [a.val,b.val]) :=
  ⟨(pairCoverage a b sorted).1,fun h => ((pairCoverage a b sorted).2 h).1⟩

theorem complete_unary_formations (a : Fin 61) : hasForm true [a.val] := unaryCoverage a

theorem complete_empty_formation : hasForm true [] := by decide

end

end Catalogue

namespace Catalogue

/-- An edge-preserving embedding of a template in an ambient graph. -/
structure Embedded (t : Template) (H : SimpleGraphFin n) where
  vertex : Fin (t.orderMinusOne+1) → Fin n
  injective : Function.Injective vertex
  edge : ∀ x y, t.graph.adj x y = true → H.adj (vertex x) (vertex y) = true

private def embedRoute {t : Template} (L : Embedded t G) {a b : Fin (t.orderMinusOne+1)} {d}
    (P : BoundedPath t.graph a b d) : BoundedPath G (L.vertex a) (L.vertex b) d where
  vertex i := L.vertex (P.vertex i)
  source := congrArg L.vertex P.source
  target := congrArg L.vertex P.target
  injectiveOn := fun {_ _} hi hj eq => P.injectiveOn hi hj (L.injective eq)
  step := fun i hi => L.edge _ _ (P.step i hi)

private theorem cycle_with_orientation {a b c z s t : Fin n} {d e : Nat}
    (P : BoundedPath G a b d) (Q : BoundedPath G c z e) (dp : 0<d) (ep : 0<e) (long : 3≤d+e)
    (align : (c=a ∧ z=b) ∨ (c=b ∧ z=a))
    (sep : ∀ i j, i≤d → j≤e → P.vertex i = Q.vertex j →
      P.vertex i = a ∨ P.vertex i = b ∨ (P.vertex i = s ∧ Q.vertex j = t))
    (avoid : s ≠ t ∨ (∀ i, i≤d → P.vertex i ≠ s) ∨ (∀ j, j≤e → Q.vertex j ≠ t)) :
    G.HasCycleOfLen (d+e) := by
  rcases align with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact cycle_of_shared_terminal_paths P Q dp ep long sep avoid
  · apply cycle_of_shared_terminal_paths P Q.reverse dp ep long
    · exact fun i j hi _ h => sep i (e-j) hi (Nat.sub_le _ _) h
    · rcases avoid with ne | left | right
      · exact Or.inl ne
      · exact Or.inr (Or.inl left)
      · exact Or.inr (Or.inr (fun j _ => right (e-j) (Nat.sub_le _ _)))

/-- A positive table clash between two embedded children forces a real simple
cycle in the ambient graph. The hypotheses only describe coincident ports and
disjoint interiors. They permit either orientation of the shared pair. -/
theorem clash_forces_cycle {same : Bool} {a b : Fin 61} {q r : Fin 3}
    (L : Embedded (template (owner a)) G) (R : Embedded (template (owner b)) G)
    (h : clash same (aliasType a q) (aliasType b r) = true)
    (align : let A := fun v => L.vertex (atPort (owner a) v)
             let B := fun v => R.vertex (atPort (owner b) v)
             let p := ends (originPair a q)
             let z := ends (originPair b r)
             (B z.1 = A p.1 ∧ B z.2 = A p.2) ∨ (B z.1 = A p.2 ∧ B z.2 = A p.1))
    (cross : ∀ u v, L.vertex u = R.vertex v →
      u = atPort (owner a) (ends (originPair a q)).1 ∨
      u = atPort (owner a) (ends (originPair a q)).2 ∨
      (u = atPort (owner a) (third (originPair a q)) ∧ v = atPort (owner b) (third (originPair b r))))
    (separate : same=false → L.vertex (atPort (owner a) (third (originPair a q))) ≠
      R.vertex (atPort (owner b) (third (originPair b r)))) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 := by
  obtain ⟨f,g,d,e,ld,re,lengths,flags⟩ := clash_has_paths h
  obtain ⟨P,dp,lf⟩ := pathOptions_sound ld
  obtain ⟨Q,ep,rg⟩ := pathOptions_sound re
  have c := cycle_with_orientation (embedRoute L P) (embedRoute R Q) dp ep (by omega) align
    (s:=L.vertex (atPort (owner a) (third (originPair a q))))
    (t:=R.vertex (atPort (owner b) (third (originPair b r)))) (by
      intro i j _ _ eq
      rcases cross _ _ eq with left | right | ⟨c,d⟩
      · exact Or.inl (congrArg L.vertex left)
      · exact Or.inr (Or.inl (congrArg L.vertex right))
      · exact Or.inr (Or.inr ⟨congrArg L.vertex c,congrArg R.vertex d⟩)) (by
      rcases flags with diff | off | off
      · exact Or.inl (separate diff)
      · exact Or.inr (Or.inl (fun i hi eq => lf off i hi (L.injective eq)))
      · exact Or.inr (Or.inr (fun j hj eq => rg off j hj (R.injective eq))))
  rcases lengths with eq | eq | eq
  · exact Or.inl (eq ▸ c)
  · exact Or.inr (Or.inl (eq ▸ c))
  · exact Or.inr (Or.inr (eq ▸ c))

end Catalogue

namespace Catalogue

def permutations : List (List Nat) := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def permuted (i : Fin 19) (p : Fin 6) : Template :=
  let t := template i
  let v := permutations[p.val]!
  ⟨t.orderMinusOne,mapEdges (fun x => if x<3 then v[x]! else x) t.edges⟩

private def orientationCertificates : List (List (Fin 61 × List Nat × List Nat)) := [
  [(0,[0,1,2,3],[0,1,2,3]),(0,[0,1,2,3],[0,1,2,3]),(0,[0,1,2,3],[0,1,2,3]),(0,[0,1,2,3],[0,1,2,3]),(0,[0,1,2,3],[0,1,2,3]),(0,[0,1,2,3],[0,1,2,3])],
  [(1,[0,1,2,3,4],[0,1,2,3,4]),(2,[0,1,2,3,4],[0,1,2,3,4]),(3,[0,1,2,3,4],[0,1,2,3,4]),(2,[0,1,2,4,3],[0,1,2,4,3]),(3,[0,1,2,4,3],[0,1,2,4,3]),(1,[0,1,2,4,3],[0,1,2,4,3])],
  [(4,[0,1,2,3,4,5],[0,1,2,3,4,5]),(4,[0,1,2,3,5,4],[0,1,2,3,5,4]),(4,[0,1,2,4,3,5],[0,1,2,4,3,5]),(4,[0,1,2,4,5,3],[0,1,2,5,3,4]),(4,[0,1,2,5,3,4],[0,1,2,4,5,3]),(4,[0,1,2,5,4,3],[0,1,2,5,4,3])],
  [(5,[0,1,2,3,4,5,6],[0,1,2,3,4,5,6]),(6,[0,1,2,3,4,5,6],[0,1,2,3,4,5,6]),(5,[0,1,2,6,5,4,3],[0,1,2,6,5,4,3]),(7,[0,1,2,3,4,5,6],[0,1,2,3,4,5,6]),(6,[0,1,2,6,5,4,3],[0,1,2,6,5,4,3]),(7,[0,1,2,6,5,4,3],[0,1,2,6,5,4,3])],
  [(8,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(9,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(10,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(11,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(12,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(13,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7])],
  [(14,[0,1,2,3,4,5,6],[0,1,2,3,4,5,6]),(14,[0,1,2,3,4,6,5],[0,1,2,3,4,6,5]),(14,[0,1,2,3,5,4,6],[0,1,2,3,5,4,6]),(14,[0,1,2,3,5,6,4],[0,1,2,3,6,4,5]),(14,[0,1,2,3,6,4,5],[0,1,2,3,5,6,4]),(14,[0,1,2,3,6,5,4],[0,1,2,3,6,5,4])],
  [(15,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(16,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(15,[0,1,2,8,6,7,4,5,3],[0,1,2,8,6,7,4,5,3]),(17,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(16,[0,1,2,8,6,7,4,5,3],[0,1,2,8,6,7,4,5,3]),(17,[0,1,2,8,6,7,4,5,3],[0,1,2,8,6,7,4,5,3])],
  [(18,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(18,[0,1,2,3,7,6,5,4],[0,1,2,3,7,6,5,4]),(19,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(19,[0,1,2,3,7,6,5,4],[0,1,2,3,7,6,5,4]),(20,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(20,[0,1,2,3,7,6,5,4],[0,1,2,3,7,6,5,4])],
  [(21,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(22,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(23,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(24,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(25,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(26,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8])],
  [(27,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(27,[0,1,2,3,4,6,5,7],[0,1,2,3,4,6,5,7]),(28,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(28,[0,1,2,3,4,6,5,7],[0,1,2,3,4,6,5,7]),(29,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]),(29,[0,1,2,3,4,6,5,7],[0,1,2,3,4,6,5,7])],
  [(30,[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9]),(30,[0,1,2,3,9,7,8,5,6,4],[0,1,2,3,9,7,8,5,6,4]),(31,[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9]),(31,[0,1,2,3,9,7,8,5,6,4],[0,1,2,3,9,7,8,5,6,4]),(32,[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9]),(32,[0,1,2,3,9,7,8,5,6,4],[0,1,2,3,9,7,8,5,6,4])],
  [(33,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]),(34,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]),(33,[0,1,2,10,14,12,13,11,9,8,3,7,5,6,4],[0,1,2,10,14,12,13,11,9,8,3,7,5,6,4]),(35,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]),(34,[0,1,2,10,14,12,13,11,9,8,3,7,5,6,4],[0,1,2,10,14,12,13,11,9,8,3,7,5,6,4]),(35,[0,1,2,10,14,12,13,11,9,8,3,7,5,6,4],[0,1,2,10,14,12,13,11,9,8,3,7,5,6,4])],
  [(36,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(37,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(38,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(39,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(40,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(41,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])],
  [(42,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(43,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(42,[0,1,2,4,3,5,6,8,7],[0,1,2,4,3,5,6,8,7]),(44,[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8]),(43,[0,1,2,4,3,5,6,8,7],[0,1,2,4,3,5,6,8,7]),(44,[0,1,2,4,3,5,6,8,7],[0,1,2,4,3,5,6,8,7])],
  [(45,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(46,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(45,[0,1,2,12,10,16,14,15,13,11,4,9,3,8,6,7,5],[0,1,2,12,10,16,14,15,13,11,4,9,3,8,6,7,5]),(47,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(46,[0,1,2,12,10,16,14,15,13,11,4,9,3,8,6,7,5],[0,1,2,12,10,16,14,15,13,11,4,9,3,8,6,7,5]),(47,[0,1,2,12,10,16,14,15,13,11,4,9,3,8,6,7,5],[0,1,2,12,10,16,14,15,13,11,4,9,3,8,6,7,5])],
  [(48,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(48,[0,1,2,3,11,15,13,14,12,10,9,4,8,6,7,5],[0,1,2,3,11,15,13,14,12,10,9,4,8,6,7,5]),(49,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(49,[0,1,2,3,11,15,13,14,12,10,9,4,8,6,7,5],[0,1,2,3,11,15,13,14,12,10,9,4,8,6,7,5]),(50,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),(50,[0,1,2,3,11,15,13,14,12,10,9,4,8,6,7,5],[0,1,2,3,11,15,13,14,12,10,9,4,8,6,7,5])],
  [(51,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(52,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(53,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(54,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(55,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]),(56,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16])],
  [(57,[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9]),(57,[0,1,2,3,5,4,6,7,9,8],[0,1,2,3,5,4,6,7,9,8]),(57,[0,1,2,4,3,5,6,8,7,9],[0,1,2,4,3,5,6,8,7,9]),(57,[0,1,2,4,5,3,6,8,9,7],[0,1,2,5,3,4,6,9,7,8]),(57,[0,1,2,5,3,4,6,9,7,8],[0,1,2,4,5,3,6,8,9,7]),(57,[0,1,2,5,4,3,6,9,8,7],[0,1,2,5,4,3,6,9,8,7])],
  [(58,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]),(58,[0,1,2,3,13,11,17,15,16,14,12,5,10,4,9,7,8,6],[0,1,2,3,13,11,17,15,16,14,12,5,10,4,9,7,8,6]),(59,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]),(59,[0,1,2,3,13,11,17,15,16,14,12,5,10,4,9,7,8,6],[0,1,2,3,13,11,17,15,16,14,12,5,10,4,9,7,8,6]),(60,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]),(60,[0,1,2,3,13,11,17,15,16,14,12,5,10,4,9,7,8,6],[0,1,2,3,13,11,17,15,16,14,12,5,10,4,9,7,8,6])]]

private def orbitCheck (i : Fin 19) (p : Fin 6) : Bool :=
  let (j,f,g) := (orientationCertificates[i.val]!)[p.val]!
  let s := permuted i p
  let t := oriented j.val
  decide (owner j = i) && isoCheck s t f g &&
    decide (∀ x : Fin 3, (applyMap f t.orderMinusOne x.val).val = x.val)

private theorem orbitRow0 : ∀ p : Fin 6, orbitCheck 0 p = true := by decide
private theorem orbitRow1 : ∀ p : Fin 6, orbitCheck 1 p = true := by decide
private theorem orbitRow2 : ∀ p : Fin 6, orbitCheck 2 p = true := by decide
private theorem orbitRow3 : ∀ p : Fin 6, orbitCheck 3 p = true := by decide
private theorem orbitRow4 : ∀ p : Fin 6, orbitCheck 4 p = true := by decide
private theorem orbitRow5 : ∀ p : Fin 6, orbitCheck 5 p = true := by decide
private theorem orbitRow6 : ∀ p : Fin 6, orbitCheck 6 p = true := by decide
private theorem orbitRow7 : ∀ p : Fin 6, orbitCheck 7 p = true := by decide
private theorem orbitRow8 : ∀ p : Fin 6, orbitCheck 8 p = true := by decide
private theorem orbitRow9 : ∀ p : Fin 6, orbitCheck 9 p = true := by decide
private theorem orbitRow10 : ∀ p : Fin 6, orbitCheck 10 p = true := by decide
private theorem orbitRow11 : ∀ p : Fin 6, orbitCheck 11 p = true := by decide
private theorem orbitRow12 : ∀ p : Fin 6, orbitCheck 12 p = true := by decide
private theorem orbitRow13 : ∀ p : Fin 6, orbitCheck 13 p = true := by decide
private theorem orbitRow14 : ∀ p : Fin 6, orbitCheck 14 p = true := by decide
private theorem orbitRow15 : ∀ p : Fin 6, orbitCheck 15 p = true := by decide
private theorem orbitRow16 : ∀ p : Fin 6, orbitCheck 16 p = true := by decide
private theorem orbitRow17 : ∀ p : Fin 6, orbitCheck 17 p = true := by decide
private theorem orbitRow18 : ∀ p : Fin 6, orbitCheck 18 p = true := by decide

private theorem orbitChecks : ∀ (i : Fin 19) (p : Fin 6), orbitCheck i p = true := by
  refine Fin.cases orbitRow0 (fun i => ?_)
  refine Fin.cases orbitRow1 (fun i => ?_) i
  refine Fin.cases orbitRow2 (fun i => ?_) i
  refine Fin.cases orbitRow3 (fun i => ?_) i
  refine Fin.cases orbitRow4 (fun i => ?_) i
  refine Fin.cases orbitRow5 (fun i => ?_) i
  refine Fin.cases orbitRow6 (fun i => ?_) i
  refine Fin.cases orbitRow7 (fun i => ?_) i
  refine Fin.cases orbitRow8 (fun i => ?_) i
  refine Fin.cases orbitRow9 (fun i => ?_) i
  refine Fin.cases orbitRow10 (fun i => ?_) i
  refine Fin.cases orbitRow11 (fun i => ?_) i
  refine Fin.cases orbitRow12 (fun i => ?_) i
  refine Fin.cases orbitRow13 (fun i => ?_) i
  refine Fin.cases orbitRow14 (fun i => ?_) i
  refine Fin.cases orbitRow15 (fun i => ?_) i
  refine Fin.cases orbitRow16 (fun i => ?_) i
  refine Fin.cases orbitRow17 (fun i => ?_) i
  refine Fin.cases orbitRow18 (fun i => ?_) i
  exact i.elim0

/-- Isomorphism fixing each of the three boundary labels individually. -/
def LabelIsomorphic (s t : Template) : Prop :=
  ∃ (f : Fin (s.orderMinusOne+1) → Fin (t.orderMinusOne+1))
    (g : Fin (t.orderMinusOne+1) → Fin (s.orderMinusOne+1)),
    (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    (∀ x, x.val < 3 → (f x).val = x.val) ∧ (∀ x y, s.graph.adj x y = t.graph.adj (f x) (f y))

/-- For every permutation of each template the 61-orientation table contains
an isomorphic representative that preserves all three individual port labels. -/
theorem orientation_normalization (i : Fin 19) (p : Fin 6) :
    ∃ j : Fin 61, owner j = i ∧ LabelIsomorphic (permuted i p) (oriented j.val) := by
  let entry := (orientationCertificates[i.val]!)[p.val]!
  let s := permuted i p
  let t := oriented entry.1.val
  let F (x : Fin (s.orderMinusOne+1)) := applyMap entry.2.1 t.orderMinusOne x.val
  let R (x : Fin (t.orderMinusOne+1)) := applyMap entry.2.2 s.orderMinusOne x.val
  have h := orbitChecks i p
  simp only [orbitCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨own,ok⟩,fixed⟩ := h
  simp only [isoCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨left,right⟩,fwd⟩,back⟩ := ok
  refine ⟨entry.1,own,F,R,fun x => (left x).1,right,fun x hx => fixed ⟨x.val,hx⟩,?_⟩
  intro x y
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact coversEdges_sound fwd
  · intro edge
    have rev := coversEdges_sound back edge
    change s.graph.adj (R (F x)) (R (F y)) = true at rev
    simpa only [show R (F x) = x from (left x).1,show R (F y) = y from (left y).1] using rev

theorem rotations_exhaustive (f : Fin 3 → Fin 3) (injective : Function.Injective f) :
    ∃ p : Fin 6, permutations[p.val]! = [(f 0).val,(f 1).val,(f 2).val] := by
  have cases3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∃ p : Fin 6, permutations[p.val]! = [a.val,b.val,c.val] := by decide
  exact cases3 _ _ _ (fun h => (by decide : (0:Fin 3) ≠ 1) (injective h))
    (fun h => (by decide : (0:Fin 3) ≠ 2) (injective h))
    (fun h => (by decide : (1:Fin 3) ≠ 2) (injective h))

end Catalogue

/-- A complete sequential peeling schedule. Each chosen vertex has residual
degree at most two, and every frontier along the schedule respects the width. -/
def LegalPeeling (H : SimpleGraphFin n) (width : Nat) :
    (removed schedule : List (Fin n)) → Prop
  | removed, [] => ∀ x : Fin n, x ∈ removed
  | removed, x::tail => x ∈ Round4Search.peelingFrontier H removed ∧
      (Round4Search.peelingFrontier H removed).length ≤ width ∧ LegalPeeling H width (x::removed) tail

theorem h7_exact_peeling_width :
    LegalPeeling Round4Search.h7 4 [] [0,1,2,3,4,5,6] ∧
      ¬ ∃ order, LegalPeeling Round4Search.h7 3 [] order := by
  constructor
  · simp only [LegalPeeling]
    decide
  · rintro ⟨order,legal⟩
    cases order with
    | nil => exact (by simpa only [LegalPeeling,List.not_mem_nil] using legal (0 : Fin 7))
    | cons a tail =>
      obtain ⟨first,_,rest⟩ := legal
      have forced : ∀ a : Fin 7, a ∈ Round4Search.peelingFrontier Round4Search.h7 [] →
        (Round4Search.peelingFrontier Round4Search.h7 [a]).length = 4 := by decide
      cases tail with
      | nil =>
        have h₀ : (0 : Fin 7) = a := by simpa using rest (0 : Fin 7)
        have h₁ : (1 : Fin 7) = a := by simpa using rest (1 : Fin 7)
        exact (by decide : (0 : Fin 7) ≠ 1) (h₀.trans h₁.symm)
      | cons b tail =>
        have bound := rest.2.1
        have eq := forced a first
        omega

/-- The sharp small width-four remainder is internally free of all dyadic cycles. -/
theorem h7_internal_dyadic_free : ¬ ∃ k, Round4Search.h7.HasCycleOfLen (2^k) := by
  rintro ⟨k,cycle⟩
  have order := Counterexample.cycleLength_le_order cycle
  have length := cycle.choose
  have small : k≤2 := by
    by_cases large : 3≤k
    · have h := Nat.pow_le_pow_right (by decide : 0<2) large
      change 8 ≤ 2^k at h
      omega
    · omega
  have eq : k=2 := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | h
    · contradiction
    · contradiction
    · exact h
  subst k
  apply no_cycle_of_branch_checks (neighbors Round4Search.h7) (fun v w adj => mem_neighbors.mpr adj)
    (L:=4) (by decide) ?_ cycle
  exact (by decide : ∀ r : Fin 7, ∀ v ∈ neighbors Round4Search.h7 r,
    closesBranch (neighbors Round4Search.h7) r v [v,r] 2 = false)

end ErdosGyarfas.Round5Search

-- Audit of declarations, including finite certificate rows and constructors.
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate
#print axioms ErdosGyarfas.Round5Search.edge_ne
#print axioms ErdosGyarfas.Round5Search.mem_neighbors
#print axioms ErdosGyarfas.Round5Search.near_len
#print axioms ErdosGyarfas.Round5Search.other_mem
#print axioms ErdosGyarfas.Round5Search.two_others
#print axioms ErdosGyarfas.Round5Search.overlap_of_three
#print axioms ErdosGyarfas.Round5Search.least_with_rank
#print axioms ErdosGyarfas.Round5Search.triangle_of_edges
#print axioms ErdosGyarfas.Round5Search.triangle_or_square_of_width_three
#print axioms ErdosGyarfas.Round5Search.minDegree_le_width
#print axioms ErdosGyarfas.Round5Search.closesBranch
#print axioms ErdosGyarfas.Round5Search.branch_of_ordering
#print axioms ErdosGyarfas.Round5Search.no_cycle_of_branch_checks
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.IsParent
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.Ascends
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.parent_exists
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.parent_unique
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.parent_bag
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.ascends_trans
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.ascends_monotone
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.later_is_ancestor
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.ancestors_comparable
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.edge_comparable
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.forward_boundary
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.subtree_boundary
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.child_incomparable
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.sibling_regions_disjoint
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.sibling_regions_nonadjacent
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.three_boundary_child
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template
#print axioms ErdosGyarfas.Round5Search.Catalogue.templates
#print axioms ErdosGyarfas.Round5Search.Catalogue.template
#print axioms ErdosGyarfas.Round5Search.Catalogue.unsignedGraph
#print axioms ErdosGyarfas.Round5Search.Catalogue.finished
#print axioms ErdosGyarfas.Round5Search.Catalogue.RootWitness
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootWitnesses
#print axioms ErdosGyarfas.Round5Search.Catalogue.accepts
#print axioms ErdosGyarfas.Round5Search.Catalogue.accepts_sound
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootCheck
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow0
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow1
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow2
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow3
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow4
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow5
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow6
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow7
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow8
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow9
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow10
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow11
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow12
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow13
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow14
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow15
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow16
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow17
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootRow18
#print axioms ErdosGyarfas.Round5Search.Catalogue.rootChecks
#print axioms ErdosGyarfas.Round5Search.Catalogue.finished_has_four_eight_or_sixteen
#print axioms ErdosGyarfas.Round5Search.Catalogue.orientations
#print axioms ErdosGyarfas.Round5Search.Catalogue.mapEdges
#print axioms ErdosGyarfas.Round5Search.Catalogue.oriented
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation
#print axioms ErdosGyarfas.Round5Search.Catalogue.gluedEdges
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation.graphData
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template.graph
#print axioms ErdosGyarfas.Round5Search.Catalogue.applyMap
#print axioms ErdosGyarfas.Round5Search.Catalogue.coversEdges
#print axioms ErdosGyarfas.Round5Search.Catalogue.coversEdges_sound
#print axioms ErdosGyarfas.Round5Search.Catalogue.PortIsomorphic
#print axioms ErdosGyarfas.Round5Search.Catalogue.isoCheck
#print axioms ErdosGyarfas.Round5Search.Catalogue.isoCheck_sound
#print axioms ErdosGyarfas.Round5Search.Catalogue.TransitionWitness
#print axioms ErdosGyarfas.Round5Search.Catalogue.acceptFormation
#print axioms ErdosGyarfas.Round5Search.Catalogue.forms
#print axioms ErdosGyarfas.Round5Search.Catalogue.remainingFormation
#print axioms ErdosGyarfas.Round5Search.Catalogue.transitionWitnesses
#print axioms ErdosGyarfas.Round5Search.Catalogue.rowCheck
#print axioms ErdosGyarfas.Round5Search.Catalogue.eightCases
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow0
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow1
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow2
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow3
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow4
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow5
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow6
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow7
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow8
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow9
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow10
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow11
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow12
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow13
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow14
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow15
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow16
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow17
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow18
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow19
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow20
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow21
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow22
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow23
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow24
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow25
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow26
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow27
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow28
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow29
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow30
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow31
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow32
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow33
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow34
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow35
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow36
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow37
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow38
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow39
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow40
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow41
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow42
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow43
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow44
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow45
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow46
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow47
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow48
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow49
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow50
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow51
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow52
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow53
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow54
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow55
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow56
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow57
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow58
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow59
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow60
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow61
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow62
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow63
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow64
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow65
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow66
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow67
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow68
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow69
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow70
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow71
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow72
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow73
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow74
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow75
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow76
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow77
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow78
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow79
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow80
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow81
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow82
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRow83
#print axioms ErdosGyarfas.Round5Search.Catalogue.formationRows
#print axioms ErdosGyarfas.Round5Search.Catalogue.remaining_formations_classified
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeTables
#print axioms ErdosGyarfas.Round5Search.Catalogue.ends
#print axioms ErdosGyarfas.Round5Search.Catalogue.third
#print axioms ErdosGyarfas.Round5Search.Catalogue.routes
#print axioms ErdosGyarfas.Round5Search.Catalogue.pathOptions
#print axioms ErdosGyarfas.Round5Search.Catalogue.atPort
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeOK
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeOK_sound
#print axioms ErdosGyarfas.Round5Search.Catalogue.certifiedRoutes
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow0
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow1
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow2
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow3
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow4
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow5
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow6
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow7
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow8
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow9
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow10
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow11
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow12
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow13
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow14
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow15
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow16
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow17
#print axioms ErdosGyarfas.Round5Search.Catalogue.routeRow18
#print axioms ErdosGyarfas.Round5Search.Catalogue.certifiedRouteRows
#print axioms ErdosGyarfas.Round5Search.Catalogue.pathOptions_sound
#print axioms ErdosGyarfas.Round5Search.cycle_of_shared_terminal_paths
#print axioms ErdosGyarfas.Round5Search.Catalogue.types
#print axioms ErdosGyarfas.Round5Search.Catalogue.canonicalTypes
#print axioms ErdosGyarfas.Round5Search.Catalogue.actualType
#print axioms ErdosGyarfas.Round5Search.Catalogue.typeLengths
#print axioms ErdosGyarfas.Round5Search.Catalogue.typeRows
#print axioms ErdosGyarfas.Round5Search.Catalogue.reversePairs
#print axioms ErdosGyarfas.Round5Search.Catalogue.owner
#print axioms ErdosGyarfas.Round5Search.Catalogue.originPair
#print axioms ErdosGyarfas.Round5Search.Catalogue.aliasType
#print axioms ErdosGyarfas.Round5Search.Catalogue.permPort
#print axioms ErdosGyarfas.Round5Search.Catalogue.portLabels
#print axioms ErdosGyarfas.Round5Search.Catalogue.blockedTypes
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashWitnesses
#print axioms ErdosGyarfas.Round5Search.Catalogue.clash
#print axioms ErdosGyarfas.Round5Search.Catalogue.witnessOK
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow0
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow1
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow2
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow3
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow4
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow5
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow6
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow7
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow8
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow9
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow10
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow11
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow12
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow13
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow14
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow15
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow16
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow17
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow18
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow19
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow20
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow21
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow22
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow23
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow24
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow25
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow26
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow27
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow28
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow29
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashRow30
#print axioms ErdosGyarfas.Round5Search.Catalogue.clashChecks
#print axioms ErdosGyarfas.Round5Search.Catalogue.clash_has_paths
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairClash
#print axioms ErdosGyarfas.Round5Search.Catalogue.prefixes
#print axioms ErdosGyarfas.Round5Search.Catalogue.hasForm
#print axioms ErdosGyarfas.Round5Search.Catalogue.instHasForm
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairCovered
#print axioms ErdosGyarfas.Round5Search.Catalogue.instPairCovered
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow0
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow1
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow2
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow3
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow4
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow5
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow6
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow7
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow8
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow9
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow10
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow11
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow12
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow13
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow14
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow15
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow16
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow17
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow18
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow19
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow20
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow21
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow22
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow23
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow24
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow25
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow26
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow27
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow28
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow29
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow30
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow31
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow32
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow33
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow34
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow35
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow36
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow37
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow38
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow39
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow40
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow41
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow42
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow43
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow44
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow45
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow46
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow47
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow48
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow49
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow50
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow51
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow52
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow53
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow54
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow55
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow56
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow57
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow58
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow59
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairRow60
#print axioms ErdosGyarfas.Round5Search.Catalogue.pairCoverage
#print axioms ErdosGyarfas.Round5Search.Catalogue.unaryCoverage
#print axioms ErdosGyarfas.Round5Search.Catalogue.tripleCoverage
#print axioms ErdosGyarfas.Round5Search.Catalogue.complete_ternary_formations
#print axioms ErdosGyarfas.Round5Search.Catalogue.complete_binary_formations
#print axioms ErdosGyarfas.Round5Search.Catalogue.complete_unary_formations
#print axioms ErdosGyarfas.Round5Search.Catalogue.complete_empty_formation
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded
#print axioms ErdosGyarfas.Round5Search.Catalogue.embedRoute
#print axioms ErdosGyarfas.Round5Search.Catalogue.cycle_with_orientation
#print axioms ErdosGyarfas.Round5Search.Catalogue.clash_forces_cycle
#print axioms ErdosGyarfas.Round5Search.Catalogue.permutations
#print axioms ErdosGyarfas.Round5Search.Catalogue.permuted
#print axioms ErdosGyarfas.Round5Search.Catalogue.orientationCertificates
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitCheck
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow0
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow1
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow2
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow3
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow4
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow5
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow6
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow7
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow8
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow9
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow10
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow11
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow12
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow13
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow14
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow15
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow16
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow17
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitRow18
#print axioms ErdosGyarfas.Round5Search.Catalogue.orbitChecks
#print axioms ErdosGyarfas.Round5Search.Catalogue.LabelIsomorphic
#print axioms ErdosGyarfas.Round5Search.Catalogue.orientation_normalization
#print axioms ErdosGyarfas.Round5Search.Catalogue.rotations_exhaustive
#print axioms ErdosGyarfas.Round5Search.LegalPeeling
#print axioms ErdosGyarfas.Round5Search.h7_exact_peeling_width
#print axioms ErdosGyarfas.Round5Search.h7_internal_dyadic_free
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.mk
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.rank
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.distinguish
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.later
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.increasing
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.covers
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.clique
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.width
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.rec
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.recOn
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.casesOn
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.Ascends.refl
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.Ascends.next
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.Ascends.rec
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.Ascends.recOn
#print axioms ErdosGyarfas.Round5Search.EliminationCertificate.Ascends.casesOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template.mk
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template.orderMinusOne
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template.edges
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template.rec
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template.recOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.Template.casesOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded.mk
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded.vertex
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded.injective
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded.edge
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded.rec
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded.recOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.Embedded.casesOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation.mk
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation.tetra
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation.children
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation.rec
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation.recOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.Formation.casesOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.RootWitness.low
#print axioms ErdosGyarfas.Round5Search.Catalogue.RootWitness.cycle
#print axioms ErdosGyarfas.Round5Search.Catalogue.RootWitness.rec
#print axioms ErdosGyarfas.Round5Search.Catalogue.RootWitness.recOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.RootWitness.casesOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.TransitionWitness.deficit
#print axioms ErdosGyarfas.Round5Search.Catalogue.TransitionWitness.cycle
#print axioms ErdosGyarfas.Round5Search.Catalogue.TransitionWitness.isomorph
#print axioms ErdosGyarfas.Round5Search.Catalogue.TransitionWitness.rec
#print axioms ErdosGyarfas.Round5Search.Catalogue.TransitionWitness.recOn
#print axioms ErdosGyarfas.Round5Search.Catalogue.TransitionWitness.casesOn
