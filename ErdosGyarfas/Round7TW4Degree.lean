import ErdosGyarfas.Round5Proof

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour

open Structural Round5Proof.Elimination

private theorem two_counts {α} (xs : List α) (p q : α → Bool) :
    xs.countP p + xs.countP q ≤ xs.length + xs.countP (fun x => p x && q x) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at * <;> omega

private theorem one_common {n} {G : SimpleGraphFin n} (no4 : ¬G.HasCycleOfLen 4)
    {a b : Fin n} (different : a ≠ b) (xs : List (Fin n)) (nd : xs.Nodup) :
    xs.countP (fun z => G.adj a z && G.adj b z) ≤ 1 := by
  let ys := xs.filter (fun z => G.adj a z && G.adj b z)
  rw [List.countP_eq_length_filter]
  change ys.length ≤ 1
  apply Nat.le_of_not_gt
  intro long
  have uniq : ys.Nodup := nd.filter _
  have edges (i : Fin ys.length) : G.adj a (ys.get i) = true ∧ G.adj b (ys.get i) = true :=
    Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.get_mem ys i)).2
  let i : Fin ys.length := ⟨0,by omega⟩
  let j : Fin ys.length := ⟨1,by omega⟩
  have eq := common_neighbor_unique_of_no_four no4 different
    (edges i).1 (edges i).2 (edges j).1 (edges j).2
  have contra := uniq.getElem_inj.mp eq
  change (0:Nat)=1 at contra
  contradiction

private theorem degree_inside {n} (G : SimpleGraphFin n) (a skip : Fin n) (bag : List (Fin n))
    (incl : ∀ z, G.adj a z = true → z ≠ skip → z ∈ bag) :
    G.degree a ≤ bag.countP (G.adj a) + 1 := by
  let ys := (List.finRange n).erase skip
  have eq := (List.perm_cons_erase (List.mem_finRange skip)).countP_eq (p := G.adj a)
  change G.degree a = (skip::ys).countP (G.adj a) at eq
  have subset : ys.filter (G.adj a) ⊆ bag.filter (G.adj a) := by
    intro z hz
    obtain ⟨h,e⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨incl z e (fun same => (List.nodup_finRange n).not_mem_erase (same ▸ h)),e⟩
  have size := List.Nodup.length_le_of_subset (((List.nodup_finRange n).erase skip).filter _) subset
  rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter] at size
  change ys.countP (G.adj a) ≤ bag.countP (G.adj a) at size
  simp only [List.countP_cons] at eq
  split at eq <;> omega

/-- In a square-free graph the later bag at the first edge of the order must
accommodate two neighbor sets that overlap in at most one vertex. -/
theorem degree_bound_of_square_free {n w d} (G : SimpleGraphFin n) (hn : 0 < n)
    (minimum : ∀ a, d ≤ G.degree a) (order : EliminationOrder G w) (no4 : ¬G.HasCycleOfLen 4) :
    2*d ≤ w+3 := by
  classical
  by_cases zero : d=0
  · simp [zero]
  obtain ⟨K,r,rinj,sub,cap,clique⟩ := order
  let eligible (x : Fin n) := ∃ y : Fin n, G.adj y x=true ∧ (r y).val < (r x).val
  let candidates := (List.finRange n).filter (fun x => decide (eligible x))
  have mem (x : Fin n) : x ∈ candidates ↔ eligible x := by simp [candidates]
  have different {u v} (e : G.adj u v=true) : (r u).val ≠ (r v).val := by
    intro eq
    have uv := rinj (Fin.ext eq)
    simp [uv,G.loopless] at e
  have nonempty : candidates ≠ [] := by
    let a : Fin n := ⟨0,hn⟩
    have positive := minimum a
    have size : (neighbors G a).length=G.degree a := List.countP_eq_length_filter.symm
    let b := (neighbors G a)[0]'(by omega)
    have e := (List.mem_filter.mp (show b ∈ neighbors G a from List.getElem_mem ..)).2
    have ne := different e
    have he : a ∈ candidates ∨ b ∈ candidates := by
      by_cases h : (r b).val < (r a).val
      · exact .inl ((mem a).mpr ⟨b,(G.symm _ _).trans e,h⟩)
      · exact .inr ((mem b).mpr ⟨a,e,by omega⟩)
    rintro empty
    simp [empty] at he
  let x := candidates.minOn (fun a => (r a).val) nonempty
  obtain ⟨y,yx,early⟩ := (mem x).mp (List.minOn_mem ..)
  have first {v} (ok : eligible v) : (r x).val ≤ (r v).val :=
    List.apply_minOn_le_of_mem (f := fun a => (r a).val) ((mem v).mpr ok)
  let bag := later K r x
  have nd : bag.Nodup := (List.nodup_finRange n).filter _
  have earlier {u} (ux : G.adj u x=true) (low : (r u).val < (r x).val)
      (z : Fin n) (uz : G.adj u z=true) (nz : z ≠ x) : z ∈ bag := by
    have uzne := different uz
    have forward : (r u).val < (r z).val := by
      apply Classical.byContradiction
      intro h
      have := first (v:=u) ⟨z,(G.symm _ _).trans uz,by omega⟩
      omega
    have bound := first (v:=z) ⟨u,uz,forward⟩
    have zx : (r z).val ≠ (r x).val := fun h => nz (rinj (Fin.ext h))
    exact mem_later.mpr ⟨clique u x z (mem_later.mpr ⟨sub _ _ ux,low⟩)
      (mem_later.mpr ⟨sub _ _ uz,forward⟩) nz.symm,by omega⟩
  have ydeg := degree_inside G y x bag (earlier yx early)
  have finish {b} (ne : y ≠ b) (bdeg : G.degree b ≤ bag.countP (G.adj b)+1) : 2*d ≤ w+3 := by
    have := one_common no4 ne bag nd
    have := two_counts bag (G.adj y) (G.adj b)
    have hcap : bag.length ≤ w := cap x
    have hy := minimum y
    have hb := minimum b
    omega
  by_cases other : ∃ z, G.adj z x=true ∧ (r z).val < (r x).val ∧ y ≠ z
  · obtain ⟨z,e,h,ne⟩ := other
    exact finish ne (degree_inside G z x bag (earlier e h))
  · apply finish (b:=x) (fun same => by simp [same] at early)
    apply degree_inside G x y bag
    intro z e ne
    have unequal := different e
    by_cases before : (r z).val < (r x).val
    · exact False.elim (other ⟨z,(G.symm _ _).trans e,before,ne.symm⟩)
    · exact mem_later.mpr ⟨sub _ _ e,by omega⟩

/-- Degree four already forces a square throughout treewidth four. -/
theorem four_of_min_degree_four {n} (G : SimpleGraphFin n) (hn : 0<n)
    (minimum : ∀ a, 4 ≤ G.degree a) (order : EliminationOrder G 4) : G.HasCycleOfLen 4 := by
  apply Classical.byContradiction
  intro no4
  have := degree_bound_of_square_free G hn minimum order no4
  omega

/-- A graph of minimum degree at least three with a vertex cover of size at
most four contains a square, independently of its order or the cover degrees. -/
theorem four_of_vertex_cover_le_four {n} (G : SimpleGraphFin n) (hn : 0<n) (minimum : ∀ v, 3≤G.degree v)
    (cover : List (Fin n)) (small : cover.length≤4)
    (meets : ∀ u v, G.adj u v=true → u∈cover ∨ v∈cover) : G.HasCycleOfLen 4 := by
  apply Classical.byContradiction
  intro no4
  have large := twice_degree_lt_order_of_no_four G ⟨0,hn⟩ no4 minimum
  have d := minimum ⟨0,hn⟩
  have outside : ∃ u : Fin n, u∉cover := by
    apply Classical.byContradiction
    intro none
    have sub : List.finRange n ⊆ cover := fun j _ => Classical.byContradiction (fun h => none ⟨j,h⟩)
    have size := (List.nodup_finRange n).length_le_of_subset sub
    simp only [List.length_finRange] at size; omega
  obtain ⟨a,ha⟩ := outside
  have another : ∃ b : Fin n, b∉cover ∧ a≠b := by
    apply Classical.byContradiction
    intro none
    have sub : List.finRange n ⊆ a::cover := by
      intro j _
      by_cases h : j∈cover
      · exact List.mem_cons_of_mem _ h
      · exact List.mem_cons.mpr (.inl (Classical.byContradiction (fun ne => none ⟨j,h,Ne.symm ne⟩)))
    have size := (List.nodup_finRange n).length_le_of_subset sub
    simp only [List.length_finRange,List.length_cons] at size; omega
  obtain ⟨b,hb,ne⟩ := another
  let bag := (List.finRange n).filter (fun z => decide (z∈cover))
  have nd : bag.Nodup := (List.nodup_finRange n).filter _
  have inc : bag ⊆ cover := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have width := nd.length_le_of_subset inc
  have inside (z : Fin n) (out : z∉cover) : G.degree z ≤ bag.countP (G.adj z) := by
    have sub : (List.finRange n).filter (G.adj z) ⊆ bag.filter (G.adj z) := by
      intro j hj
      obtain ⟨_,e⟩ := List.mem_filter.mp hj
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ((meets z j e).resolve_left out)⟩,e⟩
    simpa only [SimpleGraphFin.degree,List.countP_eq_length_filter] using
      List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter (G.adj z)) sub
  have a3 := minimum a
  have b3 := minimum b
  have aWithin := inside a ha
  have bWithin := inside b hb
  have common := one_common no4 ne bag nd
  have total := two_counts bag (G.adj a) (G.adj b)
  omega

end ErdosGyarfas.Round7Proof.WidthFour
