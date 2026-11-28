import ErdosGyarfas.Problem

/-! Structural reductions for the Erdős–Gyárfás conjecture on finite simple graphs. -/

/-! ## Edge deletion and lexicographic minimality -/

namespace ErdosGyarfas.Structural

variable {n : Nat}

/-- Delete the unordered pair of vertices `u,v`. -/
def eraseEdge (G : SimpleGraphFin n) (u v : Fin n) : SimpleGraphFin n where
  adj x y := if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else G.adj x y
  symm x y := by
    have h : ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↔
        ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by grind
    simp only [h, G.symm x y]
  loopless x := by simp [G.loopless]

/-- Edge inclusion transports the original injective cyclic ordering. -/
theorem hasCycleOfLen_mono {H G : SimpleGraphFin n}
    (h : ∀ x y, H.adj x y = true → G.adj x y = true) {L : Nat}
    (c : H.HasCycleOfLen L) : G.HasCycleOfLen L := by
  obtain ⟨hlen, w, hinj, hedges⟩ := c
  exact ⟨hlen, w, hinj, fun i => h _ _ (hedges i)⟩

theorem eraseEdge_adj_imp (G : SimpleGraphFin n) (u v x y : Fin n)
    (h : (eraseEdge G u v).adj x y = true) : G.adj x y = true := by
  simp only [eraseEdge] at h
  split at h <;> simp_all

theorem hasCycleOfLen_of_eraseEdge (G : SimpleGraphFin n) (u v : Fin n) {L : Nat} :
    (eraseEdge G u v).HasCycleOfLen L → G.HasCycleOfLen L :=
  hasCycleOfLen_mono (eraseEdge_adj_imp G u v)

private theorem count_removed {α : Type} [DecidableEq α] (p q : α → Bool)
    (v : α) (hp : p v = true) (hq : q v = false) (h : ∀ w, w ≠ v → p w = q w)
    (xs : List α) : xs.countP q + xs.count v = xs.countP p := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a = v
    · subst a
      simp [hq, hp]
      omega
    · have hh := h a ha
      simp only [List.countP_cons, List.count_cons, hh, beq_iff_eq, ha, ite_false]
      omega

theorem degree_eraseEdge_left (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) :
    (eraseEdge G u v).degree u + 1 = G.degree u := by
  have hne : u ≠ v := by
    rintro rfl
    simp [G.loopless] at huv
  have h := count_removed (G.adj u) ((eraseEdge G u v).adj u) v huv
    (by simp [eraseEdge]) (fun w hw => by simp [eraseEdge, hw, hne]) (List.finRange n)
  simpa [SimpleGraphFin.degree, (List.nodup_finRange n).count_of_mem (List.mem_finRange v)] using h

theorem degree_eraseEdge_right (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) :
    (eraseEdge G u v).degree v + 1 = G.degree v := by
  have hvu : G.adj v u = true := (G.symm v u).trans huv
  have hne : v ≠ u := by
    rintro rfl
    simp [G.loopless] at huv
  have h := count_removed (G.adj v) ((eraseEdge G u v).adj v) u hvu
    (by simp [eraseEdge]) (fun w hw => by simp [eraseEdge, hw, hne]) (List.finRange n)
  simpa [SimpleGraphFin.degree, (List.nodup_finRange n).count_of_mem (List.mem_finRange u)] using h

theorem degree_eraseEdge_other (G : SimpleGraphFin n) (u v w : Fin n)
    (hu : w ≠ u) (hv : w ≠ v) : (eraseEdge G u v).degree w = G.degree w := by
  simp [SimpleGraphFin.degree, eraseEdge, hu, hv]

theorem minDegree_eraseEdge (G : SimpleGraphFin n) (u v : Fin n) (huv : G.adj u v = true)
    (hmin : ∀ w, 3 ≤ G.degree w) (hu : 4 ≤ G.degree u) (hv : 4 ≤ G.degree v) :
    ∀ w, 3 ≤ (eraseEdge G u v).degree w := by
  intro w
  by_cases h₁ : w = u
  · subst w
    have := degree_eraseEdge_left G u v huv
    omega
  by_cases h₂ : w = v
  · subst w
    have := degree_eraseEdge_right G u v huv
    omega
  rw [degree_eraseEdge_other G u v w h₁ h₂]
  exact hmin w

/-- The number of undirected edges, counted by half the degree sum. -/
def edgeCount (G : SimpleGraphFin n) : Nat := ((List.finRange n).map G.degree).sum / 2

private theorem eraseEdge_degree_sum (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (xs : List (Fin n)) :
    (xs.map (eraseEdge G u v).degree).sum + xs.count u + xs.count v =
      (xs.map G.degree).sum := by
  have hne : u ≠ v := by
    rintro rfl
    simp [G.loopless] at huv
  induction xs with
  | nil => simp
  | cons w xs ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq]
    by_cases hu : w = u
    · subst w
      have := degree_eraseEdge_left G u v huv
      simp only [hne, ite_true, ite_false]
      omega
    by_cases hv : w = v
    · subst w
      have := degree_eraseEdge_right G u v huv
      simp only [hu, ite_true, ite_false]
      omega
    rw [degree_eraseEdge_other G u v w hu hv]
    simp only [hu, hv, ite_false]
    omega

theorem edgeCount_eraseEdge_add_one (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) : edgeCount (eraseEdge G u v) + 1 = edgeCount G := by
  have h := eraseEdge_degree_sum G u v huv (List.finRange n)
  rw [(List.nodup_finRange n).count_of_mem (List.mem_finRange u),
      (List.nodup_finRange n).count_of_mem (List.mem_finRange v)] at h
  unfold edgeCount
  omega

theorem edgeCount_eraseEdge_lt (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) : edgeCount (eraseEdge G u v) < edgeCount G := by
  have := edgeCount_eraseEdge_add_one G u v huv
  omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- A counterexample to the pinned finite-graph statement. -/
structure Counterexample {n : Nat} (G : SimpleGraphFin n) : Prop where
  nonempty : 0 < n
  minDegree : ∀ v, 3 ≤ G.degree v
  noPower : ¬ ∃ k : Nat, G.HasCycleOfLen (2 ^ k)

/-- Minimize order first and undirected edge count second. -/
structure MinimalCounterexample {n : Nat} (G : SimpleGraphFin n) : Prop
    extends Counterexample G where
  leastOrder : ∀ {m} {H : SimpleGraphFin m}, Counterexample H → n ≤ m
  leastEdges : ∀ {H : SimpleGraphFin n}, Counterexample H → edgeCount G ≤ edgeCount H

private theorem leastWitness (P : Nat → Prop) (hex : ∃ t, P t) :
    ∃ t, P t ∧ ∀ s, P s → t ≤ s := by
  classical
  obtain ⟨t, ht⟩ := hex
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hs : ∃ s, s < t ∧ P s
    · obtain ⟨s, hst, hP⟩ := hs
      exact ih s hst hP
    · exact ⟨t, ht, fun s hP => Nat.le_of_not_gt (fun hst => hs ⟨s, hst, hP⟩)⟩

theorem exists_minimalCounterexample (h : ¬ ErdosGyarfasConjecture) :
    ∃ n, ∃ G : SimpleGraphFin n, MinimalCounterexample G := by
  classical
  have hgraphs : ∃ n, ∃ G : SimpleGraphFin n, Counterexample G := by
    apply Classical.byContradiction
    intro hnone
    apply h
    intro n G hn hdeg
    exact Classical.byContradiction (fun hc => hnone ⟨n, G, ⟨hn, hdeg, hc⟩⟩)
  obtain ⟨n, hn, horder⟩ := leastWitness _ hgraphs
  have hcounts : ∃ e, ∃ G : SimpleGraphFin n, Counterexample G ∧ edgeCount G = e := by
    obtain ⟨G, hG⟩ := hn
    exact ⟨_, G, hG, rfl⟩
  obtain ⟨e, ⟨G, hG, he⟩, hsize⟩ := leastWitness _ hcounts
  exact ⟨n, G, { toCounterexample := hG, leastOrder := fun hH => horder _ ⟨_, hH⟩,
                 leastEdges := fun hH => he ▸ hsize _ ⟨_, hH, rfl⟩ }⟩

theorem MinimalCounterexample.smaller_hasPower {n} {G : SimpleGraphFin n}
    (hG : MinimalCounterexample G) (m : Nat) (hlt : m < n) (H : SimpleGraphFin m)
    (hm : 0 < m) (hmin : ∀ u, 3 ≤ H.degree u) : ∃ k : Nat, H.HasCycleOfLen (2 ^ k) :=
  Classical.byContradiction fun hc => by
    have := hG.leastOrder (H := H) ⟨hm, hmin, hc⟩
    omega

theorem cubic_endpoint_of_least_edges {n} {G : SimpleGraphFin n}
    (hG : Counterexample G)
    (least : ∀ {H : SimpleGraphFin n}, Counterexample H → edgeCount G ≤ edgeCount H)
    {u v : Fin n} (huv : G.adj u v = true) :
    G.degree u = 3 ∨ G.degree v = 3 := by
  by_cases hu : G.degree u = 3
  · exact Or.inl hu
  apply Or.inr
  apply Classical.byContradiction
  intro hv
  have hdu := hG.minDegree u
  have hdv := hG.minDegree v
  have smaller : Counterexample (eraseEdge G u v) :=
    ⟨hG.nonempty, minDegree_eraseEdge G u v huv hG.minDegree (by omega) (by omega),
      fun ⟨k, c⟩ => hG.noPower ⟨k, hasCycleOfLen_of_eraseEdge G u v c⟩⟩
  exact (Nat.not_le_of_gt (edgeCount_eraseEdge_lt G u v huv)) (least smaller)

theorem MinimalCounterexample.cubic_endpoint {n} {G : SimpleGraphFin n}
    (hG : MinimalCounterexample G) {u v : Fin n} (huv : G.adj u v = true) :
    G.degree u = 3 ∨ G.degree v = 3 := cubic_endpoint_of_least_edges hG.toCounterexample hG.leastEdges huv

theorem MinimalCounterexample.high_independent {n} {G : SimpleGraphFin n}
    (hG : MinimalCounterexample G) {u v : Fin n}
    (hu : 4 ≤ G.degree u) (hv : 4 ≤ G.degree v) : G.adj u v = false := by
  cases h : G.adj u v with
  | false => rfl
  | true =>
    rcases hG.cubic_endpoint h with h' | h' <;> omega

end ErdosGyarfas.Structural

/-! ## Induced subgraphs, cubic incidences and peeling -/

namespace ErdosGyarfas.Structural

/-- Pull back adjacency along a list of vertices, indexed by its positions. -/
def inducedOnList {n : Nat} (G : SimpleGraphFin n) (xs : List (Fin n)) :
    SimpleGraphFin xs.length where
  adj i j := G.adj (xs.get i) (xs.get j)
  symm i j := G.symm (xs.get i) (xs.get j)
  loopless i := G.loopless (xs.get i)

theorem degree_inducedOnList {n : Nat} (G : SimpleGraphFin n) (xs : List (Fin n))
    (i : Fin xs.length) :
    (inducedOnList G xs).degree i = xs.countP (G.adj (xs.get i)) := by
  have he : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [List.get_eq_getElem]
  change (List.finRange xs.length).countP ((G.adj (xs.get i)) ∘ xs.get) = _
  rw [← List.countP_map, he]

theorem lift_inducedOnList_cycle {n L : Nat} (G : SimpleGraphFin n)
    (xs : List (Fin n)) (hn : xs.Nodup) (hc : (inducedOnList G xs).HasCycleOfLen L) :
    G.HasCycleOfLen L := by
  obtain ⟨hl, c, hi, ha⟩ := hc
  refine ⟨hl, xs.get ∘ c, ?_, ha⟩
  intro i j he
  apply hi
  apply Fin.ext
  exact hn.getElem_inj.mp he

/-- Every proper nonempty induced subgraph has a vertex of internal degree at most two. -/
theorem proper_induced_has_low_degree {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k))
    (xs : List (Fin n)) (hn : xs.Nodup) (hpos : 0 < xs.length) (hlt : xs.length < n) :
    ∃ i : Fin xs.length, xs.countP (G.adj (xs.get i)) ≤ 2 := by
  apply Classical.byContradiction
  intro hf
  have hd (i : Fin xs.length) : 3 ≤ (inducedOnList G xs).degree i := by
    rw [degree_inducedOnList]
    have h : ¬xs.countP (G.adj (xs.get i)) ≤ 2 := fun hi => hf ⟨i, hi⟩
    omega
  obtain ⟨k, hk⟩ := hsmall _ hlt _ hpos hd
  exact hno ⟨k, lift_inducedOnList_cycle _ _ hn hk⟩

/-- In a minimum-order counterexample, the cubic vertices meet every open neighborhood. -/
theorem exists_cubic_neighbor_of_minimal_order {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k))
    (hdeg : ∀ u, 3 ≤ G.degree u) (v : Fin n) :
    ∃ u, G.adj v u = true ∧ G.degree u = 3 := by
  let xs := (List.finRange n).erase v
  have he : xs.length = n - 1 := by simp [xs]
  have hv := hdeg v
  have hb : G.degree v ≤ n := by
    simpa [SimpleGraphFin.degree] using
      (List.countP_le_length (p := G.adj v) (l := List.finRange n))
  obtain ⟨i, hi⟩ := proper_induced_has_low_degree G hsmall hno xs
    ((List.nodup_finRange n).erase v) (by omega) (by omega)
  let u := xs.get i
  have hp := (List.perm_cons_erase (List.mem_finRange v)).countP_eq (p := G.adj u)
  change G.degree u = (v :: xs).countP (G.adj u) at hp
  rw [List.countP_cons] at hp
  have hm := hdeg u
  change xs.countP (G.adj u) ≤ 2 at hi
  cases hadj : G.adj u v with
  | false => simp [hadj] at hp; omega
  | true =>
    refine ⟨u, (G.symm v u).trans hadj, ?_⟩
    simp [hadj] at hp
    omega


/-- Cubic and noncubic vertices, in the order of their labels. -/
def cubicVertices {n : Nat} (G : SimpleGraphFin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (G.degree v = 3))

def noncubicVertices {n : Nat} (G : SimpleGraphFin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => !decide (G.degree v = 3))

/-- Count incidences oriented from the first list to the second. -/
def incidences {n : Nat} (G : SimpleGraphFin n) (xs ys : List (Fin n)) : Nat :=
  (xs.map fun x => ys.countP (G.adj x)).sum

private theorem incidences_cons_right {n : Nat} (G : SimpleGraphFin n)
    (xs : List (Fin n)) (y : Fin n) (ys : List (Fin n)) :
    incidences G xs (y :: ys) = xs.countP (G.adj y) + incidences G xs ys := by
  induction xs with
  | nil => simp [incidences]
  | cons x xs ih =>
    change (y :: ys).countP (G.adj x) + incidences G xs (y :: ys) =
      (x :: xs).countP (G.adj y) + (ys.countP (G.adj x) + incidences G xs ys)
    rw [List.countP_cons, List.countP_cons, ih, G.symm x y]
    omega

theorem incidences_symm {n : Nat} (G : SimpleGraphFin n) (xs ys : List (Fin n)) :
    incidences G xs ys = incidences G ys xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change 0 = [].countP (G.adj y) + incidences G ys []
      change 0 = incidences G ys [] at ih
      simpa only [List.countP_nil, Nat.zero_add] using ih
  | cons x xs ih =>
    rw [incidences_cons_right]
    change ys.countP (G.adj x) + incidences G xs ys = _
    rw [ih]

private theorem sum_map_bounds {α : Type} (xs : List α) (f : α → Nat) (lo hi : Nat)
    (h : ∀ x ∈ xs, lo ≤ f x ∧ f x ≤ hi) :
    lo * xs.length ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ hi * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hl, hu⟩ := h x (by simp)
    obtain ⟨hl', hu'⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem degree_split_cubic {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    G.degree v = (cubicVertices G).countP (G.adj v) +
      (noncubicVertices G).countP (G.adj v) :=
  List.countP_eq_countP_filter_add _ _ _

/-- Every incidence at a noncubic vertex goes to a cubic vertex, which has at most
two such incidences because it also needs a cubic neighbor. -/
theorem noncubic_degree_sum_bounds {n : Nat} (G : SimpleGraphFin n)
    (hdeg : ∀ u, 3 ≤ G.degree u)
    (htouch : ∀ u v, G.adj u v = true → G.degree u = 3 ∨ G.degree v = 3)
    (hneigh : ∀ v, ∃ u, G.adj v u = true ∧ G.degree u = 3) :
    4 * (noncubicVertices G).length ≤ ((noncubicVertices G).map G.degree).sum ∧
    ((noncubicVertices G).map G.degree).sum ≤ 2 * (cubicVertices G).length := by
  have hm {v} : v ∈ noncubicVertices G ↔ G.degree v ≠ 3 := by simp [noncubicVertices]
  have hc {v} : v ∈ cubicVertices G ↔ G.degree v = 3 := by simp [cubicVertices]
  have hb (u : Fin n) : G.degree u ≤ n := by
    simpa [SimpleGraphFin.degree] using
      (List.countP_le_length (p := G.adj u) (l := List.finRange n))
  have hex (v : Fin n) (hv : v ∈ noncubicVertices G) :
      G.degree v = (cubicVertices G).countP (G.adj v) := by
    have hh : (noncubicVertices G).countP (G.adj v) = 0 := by
      apply List.countP_eq_zero.mpr
      intro u hu hadj
      exact (htouch v u hadj).elim (hm.mp hv) (hm.mp hu)
    simpa [hh] using degree_split_cubic G v
  have hu (v : Fin n) (hv : v ∈ cubicVertices G) :
      (noncubicVertices G).countP (G.adj v) ≤ 2 := by
    obtain ⟨u, ha, he⟩ := hneigh v
    have hp : 0 < (cubicVertices G).countP (G.adj v) :=
      List.countP_pos_iff.mpr ⟨u, hc.mpr he, ha⟩
    have := degree_split_cubic G v
    have := hc.mp hv
    omega
  constructor
  · apply (sum_map_bounds _ _ 4 n ?_).1
    intro v hv
    have := hm.mp hv
    have := hdeg v
    exact ⟨by omega, hb v⟩
  · calc
      _ = incidences G (noncubicVertices G) (cubicVertices G) := by
        unfold incidences
        rw [List.map_congr_left hex]
      _ = incidences G (cubicVertices G) (noncubicVertices G) := incidences_symm ..
      _ ≤ _ := (sum_map_bounds _ _ 0 2 (fun v hv => ⟨Nat.zero_le _, hu v hv⟩)).2

theorem two_thirds_cubic_of_local_constraints {n : Nat} (G : SimpleGraphFin n)
    (hdeg : ∀ u, 3 ≤ G.degree u)
    (htouch : ∀ u v, G.adj u v = true → G.degree u = 3 ∨ G.degree v = 3)
    (hneigh : ∀ v, ∃ u, G.adj v u = true ∧ G.degree u = 3) :
    2 * n ≤ 3 * (cubicVertices G).length := by
  have hs := (List.filter_append_perm (fun v => decide (G.degree v = 3))
    (List.finRange n)).length_eq
  have hn : (cubicVertices G).length + (noncubicVertices G).length = n := by
    simpa [cubicVertices, noncubicVertices] using hs
  obtain ⟨hl, hu⟩ := noncubic_degree_sum_bounds G hdeg htouch hneigh
  omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- Deleting two distinct vertices leaves a cubic vertex touched by the pair, or a
degree-four common neighbor. The witness always lies outside the deleted pair. -/
theorem pair_boundary_of_minimal_order {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k))
    (hdeg : ∀ u, 3 ≤ G.degree u) {a b : Fin n} (hab : a ≠ b) :
    ∃ u, u ≠ a ∧ u ≠ b ∧
      ((G.degree u = 3 ∧ (G.adj u a = true ∨ G.adj u b = true)) ∨
       (G.degree u = 4 ∧ G.adj u a = true ∧ G.adj u b = true)) := by
  let vs := List.finRange n
  let rest := vs.erase a
  let xs := rest.erase b
  have hv : vs.Nodup := List.nodup_finRange n
  have hr : rest.Nodup := hv.erase a
  have hb : b ∈ rest := hv.mem_erase_iff.mpr ⟨Ne.symm hab, List.mem_finRange b⟩
  have hlen : xs.length = n - 2 := by
    simp [xs, hb, rest, vs, Nat.sub_sub]
  have hmin := hdeg a
  have hmax : G.degree a ≤ n := by
    simpa [SimpleGraphFin.degree] using
      (List.countP_le_length (p := G.adj a) (l := List.finRange n))
  obtain ⟨i, hi⟩ := proper_induced_has_low_degree G hsmall hno xs
    (hr.erase b) (by omega) (by omega)
  let u := xs.get i
  have hux : u ∈ xs := List.get_mem ..
  obtain ⟨hub, hur⟩ := hr.mem_erase_iff.mp hux
  have hua := (hv.mem_erase_iff.mp hur).1
  have hp := (List.perm_cons_erase (List.mem_finRange a)).countP_eq (p := G.adj u)
  have hq := (List.perm_cons_erase hb).countP_eq (p := G.adj u)
  change G.degree u = (a :: rest).countP (G.adj u) at hp
  change rest.countP (G.adj u) = (b :: xs).countP (G.adj u) at hq
  rw [List.countP_cons, hq, List.countP_cons] at hp
  change xs.countP (G.adj u) ≤ 2 at hi
  have hm := hdeg u
  refine ⟨u, hua, hub, ?_⟩
  cases ha : G.adj u a <;> cases hb' : G.adj u b <;>
    simp [ha, hb'] at hp ⊢ <;> omega

/-- If the pair has no cubic neighbor outside it, it must close a triangle with
a degree-four vertex whenever its two vertices are adjacent. -/
theorem common_four_neighbor_of_pair_without_external_cubic {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k))
    (hdeg : ∀ u, 3 ≤ G.degree u) {a b : Fin n} (hab : a ≠ b)
    (hpair : ∀ u, u ≠ a → u ≠ b → G.degree u = 3 →
      G.adj u a = false ∧ G.adj u b = false) :
    ∃ u, u ≠ a ∧ u ≠ b ∧ G.degree u = 4 ∧ G.adj u a = true ∧ G.adj u b = true := by
  obtain ⟨u, hua, hub, h | h⟩ := pair_boundary_of_minimal_order G hsmall hno hdeg hab
  · obtain ⟨ha, hb⟩ := hpair u hua hub h.1
    rcases h.2 with hadj | hadj <;> simp_all
  · exact ⟨u, hua, hub, h⟩

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- Erasing a vertex removes twice its internal degree from the oriented incidences. -/
theorem incidences_erase_vertex {n : Nat} (G : SimpleGraphFin n) (xs : List (Fin n))
    {a : Fin n} (ha : a ∈ xs) :
    incidences G xs xs = 2 * xs.countP (G.adj a) + incidences G (xs.erase a) (xs.erase a) := by
  let ys := xs.erase a
  have hp : xs.Perm (a :: ys) := List.perm_cons_erase ha
  have hl (vs : List (Fin n)) : incidences G xs vs = incidences G (a :: ys) vs :=
    (hp.map (fun x => vs.countP (G.adj x))).sum_nat
  have hr := (incidences_symm G (a :: ys) xs).trans (hl (a :: ys))
  have hc : xs.countP (G.adj a) = ys.countP (G.adj a) := by
    simpa [List.countP_cons, G.loopless] using hp.countP_eq (G.adj a)
  have hs := incidences_symm G ys (a :: ys)
  change incidences G ys (a :: ys) = ys.countP (G.adj a) + incidences G ys ys at hs
  rw [hl xs, hr]
  change (a :: ys).countP (G.adj a) + incidences G ys (a :: ys) =
    2 * xs.countP (G.adj a) + incidences G ys ys
  rw [hs, hc]
  simp [G.loopless]
  omega

/-- A simple 2-degenerate graph with at least two vertices has at most
`2 * m - 3` edges, measured here by the sum of its degrees. -/
theorem incidences_le_of_two_degenerate {m : Nat} (F : SimpleGraphFin m)
    (hlow : ∀ xs : List (Fin m), xs.Nodup → 0 < xs.length →
      ∃ i : Fin xs.length, xs.countP (F.adj (xs.get i)) ≤ 2)
    (hm : 2 ≤ m) : ((List.finRange m).map F.degree).sum ≤ 4 * m - 6 := by
  suffices h : ∀ k, ∀ xs : List (Fin m), xs.length = k → xs.Nodup →
      2 ≤ k → incidences F xs xs ≤ 4 * k - 6 by
    exact h _ _ List.length_finRange (List.nodup_finRange m) hm
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro xs hx hn htwo
    by_cases hbase : k = 1
    · subst k
      obtain ⟨x, y, hxy⟩ : ∃ x y, xs = [x,y] :=
        ⟨_, _, List.eq_getElem_of_length_eq_two xs hx⟩
      subst xs
      cases h : F.adj x y <;> simp [incidences, List.countP_cons, F.loopless, F.symm y x, h]
    · obtain ⟨i, hi⟩ := hlow xs hn (by omega)
      let a := xs.get i
      have ha : a ∈ xs := List.get_mem ..
      have hl : (xs.erase a).length = k := by simp [List.length_erase_of_mem ha, hx]
      have hi' := ih _ hl (hn.erase a) (by omega)
      have he := incidences_erase_vertex F xs ha
      change xs.countP (F.adj a) ≤ 2 at hi
      omega


private theorem sum_le_length_add_twos {α : Type} (xs : List α) (f : α → Nat)
    (hf : ∀ v ∈ xs, f v ≤ 2) :
    (xs.map f).sum ≤ xs.length + (xs.filter (fun v => decide (f v = 2))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hf x (by simp)
    have hs := ih (fun v hv => hf v (by simp [hv]))
    by_cases he : f x = 2 <;> simp [he] <;> omega

/-- Bound the total degree demanded by noncubic vertices by the number of cubic
vertices plus the number of cubic vertices with two noncubic neighbors. -/
theorem high_count_le_cubic_add_two_neighbor_count {n : Nat} (G : SimpleGraphFin n)
    (hdeg : ∀ u, 3 ≤ G.degree u)
    (htouch : ∀ u v, G.adj u v = true → G.degree u = 3 ∨ G.degree v = 3)
    (hneigh : ∀ v, ∃ u, G.adj v u = true ∧ G.degree u = 3) :
    4 * (noncubicVertices G).length ≤ (cubicVertices G).length +
      ((cubicVertices G).filter (fun v =>
        decide ((noncubicVertices G).countP (G.adj v) = 2))).length := by
  have hm {v} : v ∈ noncubicVertices G ↔ G.degree v ≠ 3 := by simp [noncubicVertices]
  have hc {v} : v ∈ cubicVertices G ↔ G.degree v = 3 := by simp [cubicVertices]
  have hex (v : Fin n) (hv : v ∈ noncubicVertices G) :
      G.degree v = (cubicVertices G).countP (G.adj v) := by
    have hh : (noncubicVertices G).countP (G.adj v) = 0 := by
      apply List.countP_eq_zero.mpr
      intro u hu hadj
      exact (htouch v u hadj).elim (hm.mp hv) (hm.mp hu)
    simpa [hh] using degree_split_cubic G v
  have hu (v : Fin n) (hv : v ∈ cubicVertices G) :
      (noncubicVertices G).countP (G.adj v) ≤ 2 := by
    obtain ⟨u, ha, he⟩ := hneigh v
    have hp : 0 < (cubicVertices G).countP (G.adj v) :=
      List.countP_pos_iff.mpr ⟨u, hc.mpr he, ha⟩
    have := degree_split_cubic G v
    have := hc.mp hv
    omega
  calc
    _ ≤ ((noncubicVertices G).map G.degree).sum :=
      (noncubic_degree_sum_bounds G hdeg htouch hneigh).1
    _ = incidences G (noncubicVertices G) (cubicVertices G) := by
      unfold incidences
      rw [List.map_congr_left hex]
    _ = incidences G (cubicVertices G) (noncubicVertices G) := incidences_symm ..
    _ ≤ _ := sum_le_length_add_twos _ _ hu

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

theorem degree_sum_inducedOnList {m : Nat} (G : SimpleGraphFin m) (xs : List (Fin m)) :
    ((List.finRange xs.length).map (inducedOnList G xs).degree).sum = incidences G xs xs := by
  let f := fun x => xs.countP (G.adj x)
  have hmap : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [List.get_eq_getElem]
  calc
    _ = ((List.finRange xs.length).map (f ∘ xs.get)).sum :=
      congrArg List.sum (List.map_congr_left (fun i _ => degree_inducedOnList G xs i))
    _ = _ := by rw [← List.map_map, hmap]; rfl

/-- Peeling to `t` vertices charges at most four oriented incidences per removed
vertex, preserving the absence of four-cycles on the remaining induced graph. -/
theorem degree_sum_bound_from_c4free_base {m t B : Nat} (F : SimpleGraphFin m)
    (hlow : ∀ xs : List (Fin m), xs.Nodup → 0 < xs.length →
      ∃ i : Fin xs.length, xs.countP (F.adj (xs.get i)) ≤ 2)
    (h4 : ¬ F.HasCycleOfLen 4) (hm : t ≤ m)
    (hbase : ∀ A : SimpleGraphFin t, (¬ A.HasCycleOfLen 4) →
      ((List.finRange t).map A.degree).sum ≤ B) :
    ((List.finRange m).map F.degree).sum ≤ B + 4 * (m - t) := by
  suffices h : ∀ k, ∀ xs : List (Fin m), xs.length = t + k → xs.Nodup →
      incidences F xs xs ≤ B + 4 * k by
    exact h (m-t) (List.finRange m) (by simp; omega) (List.nodup_finRange m)
  intro k
  induction k with
  | zero =>
    intro xs hx hn
    simp only [Nat.add_zero] at hx
    subst t
    have ha : ¬ (inducedOnList F xs).HasCycleOfLen 4 :=
      fun hc => h4 (lift_inducedOnList_cycle F xs hn hc)
    simpa only [degree_sum_inducedOnList, Nat.mul_zero, Nat.add_zero] using
      hbase (inducedOnList F xs) ha
  | succ k ih =>
    intro xs hx hn
    obtain ⟨i, hi⟩ := hlow xs hn (by omega)
    let a := xs.get i
    have ha : a ∈ xs := List.get_mem ..
    have hl : (xs.erase a).length = t + k := by simp [List.length_erase_of_mem ha, hx]
    have small := ih _ hl (hn.erase a)
    have he := incidences_erase_vertex F xs ha
    change xs.countP (F.adj a) ≤ 2 at hi
    omega

end ErdosGyarfas.Structural

/-! ## Simple paths, rotations and chords -/

namespace ErdosGyarfas.Structural

/-- A simple path of `l` edges, indexed on `0, ..., l`. Values beyond `l` are irrelevant. -/
structure BoundedPath {n : Nat} (G : SimpleGraphFin n) (x y : Fin n) (l : Nat) where
  vertex : Nat → Fin n
  source : vertex 0 = x
  target : vertex l = y
  injectiveOn : ∀ ⦃i j⦄, i ≤ l → j ≤ l → vertex i = vertex j → i = j
  step : ∀ i, i < l → G.adj (vertex i) (vertex (i + 1)) = true

/-- The interiors of two paths with common endpoints have no vertex in common. -/
def InternallyDisjoint {n a b : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y a) (Q : BoundedPath G x y b) : Prop :=
  ∀ i j, 0 < i → i < a → 0 < j → j < b → P.vertex i ≠ Q.vertex j

/-- A closed traversal which visits distinct vertices before its final step is a simple cycle. -/
theorem cycle_of_closed_traversal {n m : Nat} {G : SimpleGraphFin n} (hm : 3 ≤ m)
    (v : Nat → Fin n) (hclose : v m = v 0)
    (hinj : ∀ ⦃i j⦄, i < m → j < m → v i = v j → i = j)
    (hstep : ∀ i, i < m → G.adj (v i) (v (i + 1)) = true) : G.HasCycleOfLen m := by
  refine ⟨hm, fun i => v i.val, fun i j h => Fin.ext (hinj i.isLt j.isLt h), ?_⟩
  intro i
  change G.adj (v i.val) (v ((i.val + 1) % m)) = true
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    exact hstep i.val i.isLt
  · have eq : i.val + 1 = m := by omega
    simpa only [eq, Nat.mod_self, hclose] using hstep i.val i.isLt

private theorem path_halves_disjoint {n a b : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    {P : BoundedPath G x y a} {Q : BoundedPath G x y b} (hd : InternallyDisjoint P Q)
    {i j : Nat} (hi : i < a) (hj : 0 < j) (hjb : j ≤ b) : P.vertex i ≠ Q.vertex j := by
  intro eq
  by_cases h0 : i = 0
  · subst i
    have h := Q.injectiveOn (Nat.zero_le b) hjb (Q.source.trans (P.source.symm.trans eq))
    omega
  by_cases hb : j = b
  · subst j
    have h := P.injectiveOn (Nat.le_of_lt hi) (Nat.le_refl a) (eq.trans (Q.target.trans P.target.symm))
    omega
  exact hd i j (by omega) hi hj (by omega) eq

/-- Traverse `P` from `x` to `y`, then `Q` in reverse. -/
theorem cycle_of_disjoint_paths {n a b : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y a) (Q : BoundedPath G x y b) (hd : InternallyDisjoint P Q)
    (ha : 0 < a) (hb : 0 < b) (hs : 3 ≤ a + b) : G.HasCycleOfLen (a + b) := by
  let v := fun i => if i < a then P.vertex i else Q.vertex (a + b - i)
  apply cycle_of_closed_traversal hs v
  · have h : ¬ a + b < a := by omega
    simp [v, h, ha, Q.source, P.source]
  · intro i j hi hj heq
    change (if i < a then P.vertex i else Q.vertex (a + b - i)) =
      (if j < a then P.vertex j else Q.vertex (a + b - j)) at heq
    split at heq <;> split at heq
    · exact P.injectiveOn (by omega) (by omega) heq
    · exact False.elim (path_halves_disjoint hd (by omega) (by omega) (by omega) heq)
    · exact False.elim (path_halves_disjoint hd (by omega) (by omega) (by omega) heq.symm)
    · have h := Q.injectiveOn (by omega) (by omega) heq
      omega
  · intro i hi
    by_cases h : i + 1 < a
    · have h' : i < a := by omega
      simpa [v, h, h'] using P.step i h'
    by_cases he : i + 1 = a
    · have h' : i < a := by omega
      have edge := P.step i h'
      simpa [v, h', he, P.target, Q.target] using edge
    · have h' : ¬ i < a := by omega
      have hq : a + b - (i + 1) < b := by omega
      have ht : a + b - (i + 1) + 1 = a + b - i := by omega
      simp only [v, ite_eq_right h, ite_eq_right h']
      rw [G.symm]
      simpa only [ht] using Q.step (a + b - (i + 1)) hq

/-- The three pair sums in a theta are all cycle lengths. -/
theorem theta_cycle_lengths {n a b c : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y a) (Q : BoundedPath G x y b) (R : BoundedPath G x y c)
    (hpq : InternallyDisjoint P Q) (hpr : InternallyDisjoint P R) (hqr : InternallyDisjoint Q R)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : 3 ≤ a+b) (hac : 3 ≤ a+c) (hbc : 3 ≤ b+c) :
    G.HasCycleOfLen (a+b) ∧ G.HasCycleOfLen (a+c) ∧ G.HasCycleOfLen (b+c) :=
  ⟨cycle_of_disjoint_paths P Q hpq ha hb hab, cycle_of_disjoint_paths P R hpr ha hc hac,
   cycle_of_disjoint_paths Q R hqr hb hc hbc⟩

/-- A contiguous portion of a simple path, again viewed as a simple path. -/
def BoundedPath.segment {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) (i d : Nat) (h : i + d ≤ l) :
    BoundedPath G (P.vertex i) (P.vertex (i+d)) d where
  vertex t := P.vertex (i+t)
  source := by simp
  target := rfl
  injectiveOn := by
    intro s t hs ht heq
    have he := P.injectiveOn (by omega) (by omega) heq
    omega
  step := by
    intro t ht
    simpa [Nat.add_assoc] using P.step (i+t) (by omega)

/-- Closing a segment by an edge from its last vertex to its first gives length `d+1`. -/
theorem cycle_of_path_chord {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) {i d : Nat} (hseg : i + d ≤ l) (hd : 2 ≤ d)
    (hchord : G.adj (P.vertex (i+d)) (P.vertex i) = true) : G.HasCycleOfLen (d+1) := by
  let v := fun t => if t ≤ d then P.vertex (i+t) else P.vertex i
  apply cycle_of_closed_traversal (by omega) v
  · simp [v, show ¬ d+1 ≤ d by omega]
  · intro s t hs ht eq
    simp only [v, ite_eq_left (show s ≤ d by omega), ite_eq_left (show t ≤ d by omega)] at eq
    have e := P.injectiveOn (by omega) (by omega) eq
    omega
  · intro t ht
    have htd : t ≤ d := by omega
    by_cases h : t + 1 ≤ d
    · simpa [v, htd, h, Nat.add_assoc] using P.step (i+t) (by omega)
    · have e : t = d := by omega
      subst t
      simpa [v, show ¬ d+1 ≤ d by omega] using hchord

/-- Two neighbors of a vertex outside a path segment produce a cycle of length `d+2`. -/
theorem cycle_of_path_fan {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) (z : Fin n) {i d : Nat} (hseg : i + d ≤ l) (hd : 0 < d)
    (hout : ∀ t, t ≤ d → P.vertex (i+t) ≠ z)
    (hz₀ : G.adj z (P.vertex i) = true) (hz₁ : G.adj (P.vertex (i+d)) z = true) :
    G.HasCycleOfLen (d+2) := by
  let v := fun t => if t ≤ d then P.vertex (i+t) else if t = d+1 then z else P.vertex i
  apply cycle_of_closed_traversal (by omega) v
  · simp [v, show ¬ d+2 ≤ d by omega]
  · intro s t hs ht eq
    change (if s ≤ d then P.vertex (i+s) else if s = d+1 then z else P.vertex i) =
      (if t ≤ d then P.vertex (i+t) else if t = d+1 then z else P.vertex i) at eq
    split at eq <;> split at eq
    · have e := P.injectiveOn (by omega) (by omega) eq
      omega
    · have ht' : t = d+1 := by omega
      simp only [ite_eq_left ht'] at eq
      exact False.elim (hout s (by omega) eq)
    · split at eq
      · exact False.elim (hout t (by omega) eq.symm)
      · omega
    · omega
  · intro t ht
    by_cases h : t < d
    · simpa [v, show t ≤ d by omega, show t+1 ≤ d by omega, Nat.add_assoc] using P.step (i+t) (by omega)
    by_cases e : t = d
    · subst t
      simpa [v, show ¬ d+1 ≤ d by omega] using hz₁
    · have e' : t = d+1 := by omega
      subst t
      simpa [v, show ¬ d+1 ≤ d by omega, show ¬ d+1+1 ≤ d by omega] using hz₀

/-- Any two earlier neighbors of a path endpoint force a cycle at their index gap plus two. -/
theorem cycle_of_endpoint_neighbor_gap {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) {i d : Nat} (hend : i+d < l) (hd : 0 < d)
    (h₀ : G.adj y (P.vertex i) = true) (h₁ : G.adj y (P.vertex (i+d)) = true) :
    G.HasCycleOfLen (d+2) := by
  apply cycle_of_path_fan P y (Nat.le_of_lt hend) hd ?_ h₀ (by simpa only [G.symm y] using h₁)
  intro t ht eq
  have h := P.injectiveOn (by omega) (Nat.le_refl l) (eq.trans P.target.symm)
  omega


/-- The Pósa rotation at `p` leaves the prefix through `p` fixed, crosses the chord
from the pivot to the old endpoint, then traverses the remaining suffix backwards. -/
def BoundedPath.rotate {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) (p : Nat) (hp : p+1 < l) (hedge : G.adj (P.vertex p) y = true) :
    BoundedPath G x (P.vertex (p+1)) l where
  vertex t := P.vertex (if t ≤ p then t else l+p+1-t)
  source := by simpa using P.source
  target := by simp [show ¬ l ≤ p by omega, show l+p+1-l = p+1 by omega]
  injectiveOn := by
    intro s t hs ht heq
    have bound (j : Nat) (hj : j ≤ l) : (if j ≤ p then j else l+p+1-j) ≤ l := by
      split <;> omega
    have eq := P.injectiveOn (bound s hs) (bound t ht) heq
    split at eq <;> split at eq <;> omega
  step := by
    intro t ht
    by_cases h : t < p
    · simp only [ite_eq_left (show t ≤ p by omega), ite_eq_left (show t+1 ≤ p by omega)]
      exact P.step t ht
    by_cases e : t = p
    · subst t
      simpa [show ¬ p+1 ≤ p by omega, show l+p+1-(p+1) = l by omega, P.target] using hedge
    · have hi : l+p+1-(t+1) < l := by omega
      have e₁ : l+p+1-(t+1)+1 = l+p+1-t := by omega
      simp only [ite_eq_right (show ¬ t ≤ p by omega), ite_eq_right (show ¬ t+1 ≤ p by omega)]
      rw [G.symm]
      simpa only [e₁] using P.step (l+p+1-(t+1)) hi

/-- Extend an endpoint to an as yet unused neighbor. -/
def BoundedPath.extend {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) (z : Fin n) (hedge : G.adj y z = true)
    (hfresh : ∀ t, t ≤ l → P.vertex t ≠ z) : BoundedPath G x z (l+1) where
  vertex t := if t ≤ l then P.vertex t else z
  source := by simpa using P.source
  target := by simp [show ¬ l+1 ≤ l by omega]
  injectiveOn := by
    intro s t hs ht heq
    split at heq <;> split at heq
    · exact P.injectiveOn (by omega) (by omega) heq
    · exact False.elim (hfresh s (by omega) heq)
    · exact False.elim (hfresh t (by omega) heq.symm)
    · omega
  step := by
    intro t ht
    have h : t ≤ l := by omega
    by_cases h' : t+1 ≤ l
    · simp only [ite_eq_left h, ite_eq_left h']
      exact P.step t (by omega)
    · have eq : t = l := by omega
      subst t
      simpa [show ¬ l+1 ≤ l by omega, P.target] using hedge

/-- A path of maximum length in the graph. -/
def IsLongestPath {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (_ : BoundedPath G x y l) : Prop :=
  ∀ {l' : Nat} {x' y' : Fin n}, BoundedPath G x' y' l' → l' ≤ l

/-- Every neighbor of a maximum path's endpoint occurs on the path. -/
theorem longest_endpoint_neighbors_on_path {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) (hmax : IsLongestPath P) (z : Fin n) (hedge : G.adj y z = true) :
    ∃ t, t < l ∧ P.vertex t = z := by
  apply Classical.byContradiction
  intro h
  have hfresh (t : Nat) (ht : t ≤ l) : P.vertex t ≠ z := by
    intro eq
    by_cases lt : t < l
    · exact h ⟨t, lt, eq⟩
    · have et : t = l := by omega
      have ey : y = z := P.target.symm.trans (et ▸ eq)
      simp [← ey, G.loopless] at hedge
  have hh := hmax (P.extend z hedge hfresh)
  omega

/-- A rotation preserves the length, so every rotated path again has maximum length. -/
theorem longest_rotate {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) (hmax : IsLongestPath P) (p : Nat) (hp : p+1 < l)
    (hedge : G.adj (P.vertex p) y = true) : IsLongestPath (P.rotate p hp hedge) := hmax

/-- A path uses `l+1` distinct vertices. -/
theorem BoundedPath.order_bound {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) : l+1 ≤ n := by
  let f : Fin (l+1) → Fin n := fun t => P.vertex t.val
  have hi : Function.Injective f := by
    intro i j h
    exact Fin.ext (P.injectiveOn (by omega) (by omega) h)
  have hd : ((List.finRange (l+1)).map f).Nodup :=
    (List.nodup_finRange (l+1)).map f (fun _ _ ne eq => ne (hi eq))
  have h := hd.length_le_of_subset (l₂ := List.finRange n) (fun z _ => List.mem_finRange z)
  simpa using h

private theorem longest_from_path {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) : ∃ L x' y', ∃ Q : BoundedPath G x' y' L, IsLongestPath Q := by
  classical
  by_cases hm : IsLongestPath P
  · exact ⟨l, x, y, P, hm⟩
  · have hmore : ∃ L x' y', ∃ Q : BoundedPath G x' y' L, l < L := by
      apply Classical.byContradiction
      intro h
      apply hm
      intro L x' y' Q
      by_cases hL : L ≤ l
      · exact hL
      · exact False.elim (h ⟨L, x', y', Q, by omega⟩)
    obtain ⟨L, x', y', Q, hL⟩ := hmore
    have hbound := Q.order_bound
    exact longest_from_path Q
termination_by n-l
decreasing_by omega

/-- In a nonempty finite graph a longest path exists, including when the graph is edgeless. -/
theorem exists_longest_path {n : Nat} (G : SimpleGraphFin n) (hn : 0 < n) :
    ∃ l x y, ∃ P : BoundedPath G x y l, IsLongestPath P := by
  let x : Fin n := ⟨0, hn⟩
  let P : BoundedPath G x x 0 := {
    vertex := fun _ => x, source := rfl, target := rfl,
    injectiveOn := by intros; omega, step := by intros; omega }
  exact longest_from_path P


/-- Reverse the order of a path's vertices. -/
def BoundedPath.reverse {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) : BoundedPath G y x l where
  vertex t := P.vertex (l-t)
  source := by simpa using P.target
  target := by simpa using P.source
  injectiveOn := by
    intro s t hs ht eq
    have e := P.injectiveOn (Nat.sub_le _ _) (Nat.sub_le _ _) eq
    omega
  step := by
    intro t ht
    have hl : l-(t+1) < l := by omega
    have e : l-(t+1)+1 = l-t := by omega
    rw [G.symm]
    simpa only [e] using P.step (l-(t+1)) hl

/-- Joining the opposite ends of two vertex-disjoint paths by edges makes a cycle. -/
theorem cycle_of_linked_paths {n a b : Nat} {G : SimpleGraphFin n} {x y z w : Fin n}
    (P : BoundedPath G x y a) (Q : BoundedPath G z w b)
    (hdis : ∀ i j, i ≤ a → j ≤ b → P.vertex i ≠ Q.vertex j)
    (hyz : G.adj y z = true) (hwx : G.adj w x = true) (hm : 3 ≤ a+b+2) :
    G.HasCycleOfLen (a+b+2) := by
  let v := fun t => if t ≤ a then P.vertex t else if t ≤ a+b+1 then Q.vertex (t-(a+1)) else x
  apply cycle_of_closed_traversal hm v
  · simp [v, show ¬ a+b+2 ≤ a by omega, show ¬ a+b+2 ≤ a+b+1 by omega, P.source]
  · intro s t hs ht eq
    simp only [v, ite_eq_left (show s ≤ a+b+1 by omega), ite_eq_left (show t ≤ a+b+1 by omega)] at eq
    split at eq <;> split at eq
    · exact P.injectiveOn (by omega) (by omega) eq
    · exact False.elim (hdis _ _ (by omega) (by omega) eq)
    · exact False.elim (hdis _ _ (by omega) (by omega) eq.symm)
    · have he := Q.injectiveOn (by omega) (by omega) eq
      omega
  · intro t ht
    by_cases ht₁ : t < a
    · simp only [v, ite_eq_left (show t ≤ a by omega), ite_eq_left (show t+1 ≤ a by omega)]
      exact P.step t ht₁
    by_cases ht₂ : t = a
    · subst t
      simpa [v, show ¬ a+1 ≤ a by omega, show a+1 ≤ a+b+1 by omega, Q.source, P.target] using hyz
    by_cases ht₃ : t < a+b+1
    · simp only [v, ite_eq_right (show ¬ t ≤ a by omega), ite_eq_right (show ¬ t+1 ≤ a by omega),
        ite_eq_left (show t ≤ a+b+1 by omega), ite_eq_left (show t+1 ≤ a+b+1 by omega)]
      simpa only [show t-(a+1)+1 = t+1-(a+1) by omega] using Q.step (t-(a+1)) (by omega)
    · have e : t = a+b+1 := by omega
      subst t
      simpa [v, show ¬ a+b+1 ≤ a by omega, show ¬ a+b+1+1 ≤ a by omega,
        show ¬ a+b+1+1 ≤ a+b+1 by omega, show a+b+1-(a+1) = b by omega, Q.target] using hwx

/-- For ordered endpoints `i < i+a < j < j+b`, the crossing chords
`i -- j` and `i+a -- j+b` close the two outer segments into a cycle. -/
theorem cycle_of_interlaced_chords {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) {i j a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hsep : i+a < j) (hend : j+b ≤ l)
    (h₀ : G.adj (P.vertex j) (P.vertex i) = true)
    (h₁ : G.adj (P.vertex (i+a)) (P.vertex (j+b)) = true) : G.HasCycleOfLen (a+b+2) := by
  apply cycle_of_linked_paths (P.segment i a (by omega)) (P.segment j b hend).reverse ?_ h₁ h₀ (by omega)
  intro s t hs ht eq
  change P.vertex (i+s) = P.vertex (j+(b-t)) at eq
  have e := P.injectiveOn (by omega) (by omega) eq
  omega

/-- Nested chords on the same ordered endpoints also close the outer segments. -/
theorem cycle_of_nested_chords {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) {i j a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hsep : i+a < j) (hend : j+b ≤ l)
    (h₀ : G.adj (P.vertex (j+b)) (P.vertex i) = true)
    (h₁ : G.adj (P.vertex (i+a)) (P.vertex j) = true) : G.HasCycleOfLen (a+b+2) := by
  apply cycle_of_linked_paths (P.segment i a (by omega)) (P.segment j b hend) ?_ h₁ h₀ (by omega)
  intro s t hs ht eq
  change P.vertex (i+s) = P.vertex (j+t) at eq
  have e := P.injectiveOn (by omega) (by omega) eq
  omega

end ErdosGyarfas.Structural

/-! ## Compatible detours and cycle-length intervals -/

namespace ErdosGyarfas.Structural

/-- A walk lists each departing vertex and leaves its final vertex implicit. -/
inductive SegmentWalk {n : Nat} (G : SimpleGraphFin n) :
    Fin n → List (Fin n) → Fin n → Prop where
  | nil (v) : SegmentWalk G v [] v
  | step {u v w vs} (edge : G.adj u v = true) (tail : SegmentWalk G v vs w) :
      SegmentWalk G u (u :: vs) w

variable {n : Nat} {G : SimpleGraphFin n} {u v w : Fin n} {vs ws : List (Fin n)}

theorem SegmentWalk.append (p : SegmentWalk G u vs v) (q : SegmentWalk G v ws w) :
    SegmentWalk G u (vs ++ ws) w := by
  induction p with
  | nil => exact q
  | step e _ ih => exact .step e (ih q)

private theorem SegmentWalk.first (p : SegmentWalk G u vs v) : vs[0]?.getD v = u := by
  cases p <;> rfl

private theorem SegmentWalk.edgeAt (p : SegmentWalk G u vs v) (i : Nat) (hi : i < vs.length) :
    G.adj (vs[i]?.getD v) (vs[i+1]?.getD v) = true := by
  induction p generalizing i with
  | nil => simp at hi
  | step e tail ih =>
    cases i with
    | zero => simpa [tail.first] using e
    | succ i => exact ih i (by simpa using hi)

theorem SegmentWalk.toCycle (p : SegmentWalk G u vs u) (hd : vs.Nodup) (hl : 3 ≤ vs.length) :
    G.HasCycleOfLen vs.length := by
  refine ⟨hl, fun i => vs[i.val], fun i j eq => Fin.ext (hd.getElem_inj.mp eq), ?_⟩
  intro i
  have hmod : (i.val+1) % vs.length < vs.length := Nat.mod_lt _ (by omega)
  change G.adj vs[i.val] vs[(i.val+1) % vs.length] = true
  have step := p.edgeAt i.val i.isLt
  by_cases h : i.val+1 < vs.length
  · simpa [Nat.mod_eq_of_lt h, List.getElem?_eq_getElem, i.isLt, h] using step
  · have e : i.val+1 = vs.length := by omega
    have hz : 0 < vs.length := by omega
    have first : vs[0] = u := by simpa [List.getElem?_eq_getElem hz] using p.first
    simpa [e, i.isLt, Nat.mod_self, first] using step

/-- A cyclic chain can choose either route in each segment. Both departure lists embed
in one local list; global duplicate-freeness will ensure every selection is simple. -/
inductive RouteChain {n : Nat} (G : SimpleGraphFin n) :
    Fin n → Fin n → Nat → List Nat → List (Fin n) → Prop where
  | nil (u : Fin n) : RouteChain G u u 0 [] []
  | cons {u v w : Fin n} {s l pool rest : List (Fin n)} {base gain : Nat} {gains : List Nat}
      (short : SegmentWalk G u s v) (long : SegmentWalk G u l v)
      (shortSub : s.Sublist pool) (longSub : l.Sublist pool)
      (lengths : l.length = s.length + gain)
      (tail : RouteChain G v w base gains rest) :
      RouteChain G u w (s.length + base) (gain :: gains) (pool ++ rest)

/-- Exactly the surpluses obtained by selecting a sublist of the detour gains. -/
inductive GainSum : List Nat → Nat → Prop where
  | nil : GainSum [] 0
  | skip {g ds d} : GainSum ds d → GainSum (g :: ds) d
  | take {g ds d} : GainSum ds d → GainSum (g :: ds) (g+d)

theorem RouteChain.realize {base d : Nat} {gains pool}
    (chain : RouteChain G u v base gains pool) (choice : GainSum gains d) :
    ∃ vs, SegmentWalk G u vs v ∧ vs.Sublist pool ∧ vs.length = base+d := by
  induction chain generalizing d with
  | nil => cases choice; exact ⟨[], .nil _, .slnil, rfl⟩
  | cons short long hs hl hlen tail ih =>
    cases choice with
    | skip next =>
      obtain ⟨vs, pv, hvs, hsize⟩ := ih next
      exact ⟨_, short.append pv, hs.append hvs, by simp [hsize, Nat.add_assoc]⟩
    | take next =>
      obtain ⟨vs, pv, hvs, hsize⟩ := ih next
      exact ⟨_, long.append pv, hl.append hvs, by simp only [List.length_append, hlen, hsize]; omega⟩

theorem RouteChain.hasCycle {base d : Nat} {gains pool}
    (chain : RouteChain G u u base gains pool) (hd : pool.Nodup)
    (choice : GainSum gains d) (hl : 3 ≤ base+d) : G.HasCycleOfLen (base+d) := by
  obtain ⟨vs, walk, hsub, hlen⟩ := chain.realize choice
  rw [← hlen] at hl ⊢
  exact walk.toCycle (hd.sublist hsub) hl

/-- Each gain is at most one plus the sum of the subsequent gains. -/
def GaplessGains : List Nat → Prop
  | [] => True
  | g :: gs => g ≤ gs.sum + 1 ∧ GaplessGains gs

theorem GaplessGains.realize {gains : List Nat} (hg : GaplessGains gains)
    {d : Nat} (hd : d ≤ gains.sum) : GainSum gains d := by
  induction gains generalizing d with
  | nil =>
    have e : d = 0 := by simpa using hd
    cases e
    exact .nil
  | cons g gs ih =>
    obtain ⟨hg, htail⟩ := hg
    simp only [List.sum_cons] at hd
    by_cases ht : d ≤ gs.sum
    · exact .skip (ih htail ht)
    · have eq : d = g + (d - g) := by omega
      exact eq ▸ GainSum.take (ih htail (show d - g ≤ gs.sum by omega))

/-- A family of independent alternative routes covers every length in this interval. -/
theorem RouteChain.interval {base L : Nat} {gains pool}
    (chain : RouteChain G u u base gains pool) (hd : pool.Nodup) (hg : GaplessGains gains)
    (hmin : 3 ≤ L) (hlo : base ≤ L) (hhi : L ≤ base+gains.sum) : G.HasCycleOfLen L := by
  have eq : base + (L-base) = L := by omega
  exact eq ▸ chain.hasCycle hd (hg.realize (d := L-base) (by omega)) (by omega)

theorem RouteChain.hasPower {base k : Nat} {gains pool}
    (chain : RouteChain G u u base gains pool) (hd : pool.Nodup) (hg : GaplessGains gains)
    (hk : 3 ≤ 2^k) (hlo : base ≤ 2^k) (hhi : 2^k ≤ base+gains.sum) :
    ∃ j : Nat, G.HasCycleOfLen (2^j) := ⟨k, chain.interval hd hg hk hlo hhi⟩

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- Departure vertices and private triangle tips, in cyclic order starting at index i. -/
def triangleSlots {α : Type} (vertex tip : Nat → α) (i : Nat) : Nat → List α
  | 0 => []
  | r+1 => vertex i :: tip i :: triangleSlots vertex tip (i+1) r

private theorem chain_of_triangles {n m : Nat} {G : SimpleGraphFin n}
    (vertex tip : Nat → Fin n)
    (edges : ∀ j, j < m → G.adj (vertex j) (vertex (j+1)) = true ∧
      G.adj (vertex j) (tip j) = true ∧ G.adj (tip j) (vertex (j+1)) = true)
    (i r : Nat) (h : i+r ≤ m) : RouteChain G (vertex i) (vertex (i+r)) r (List.replicate r 1)
      (triangleSlots vertex tip i r) := by
  induction r generalizing i with
  | zero => simpa [triangleSlots] using (RouteChain.nil (G := G) (vertex i))
  | succ r ih =>
    obtain ⟨e, f, g⟩ := edges i (by omega)
    have p : SegmentWalk G (vertex i) [vertex i] (vertex (i+1)) := .step e (.nil _)
    have q : SegmentWalk G (vertex i) [vertex i,tip i] (vertex (i+1)) := .step f (.step g (.nil _))
    have es : [vertex i].Sublist [vertex i,tip i] := by simp
    have tail := ih (i+1) (by omega)
    have next := RouteChain.cons (gain := 1) p q es (List.Sublist.refl _) rfl tail
    simpa [triangleSlots, List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next

private theorem unit_gains_gapless (r : Nat) : GaplessGains (List.replicate r 1) := by
  induction r with
  | zero => trivial
  | succ r ih => simpa [List.replicate_succ, GaplessGains] using ih

/-- A ring with a private triangular detour across each of its edges contains a
cycle of every integral length from m to 2m, including a power of two. -/
theorem cycles_of_triangle_ring {n m : Nat} {G : SimpleGraphFin n}
    (hm : 3 ≤ m) (vertex tip : Nat → Fin n) (close : vertex m = vertex 0)
    (distinct : (triangleSlots vertex tip 0 m).Nodup)
    (edges : ∀ j, j < m → G.adj (vertex j) (vertex (j+1)) = true ∧
      G.adj (vertex j) (tip j) = true ∧ G.adj (tip j) (vertex (j+1)) = true) :
    (∀ L, m ≤ L → L ≤ 2*m → G.HasCycleOfLen L) ∧ ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  have chain := chain_of_triangles vertex tip edges 0 m (by omega)
  simp only [Nat.zero_add, close] at chain
  have covered (L : Nat) (lo : m ≤ L) (hi : L ≤ 2*m) : G.HasCycleOfLen L := by
    apply chain.interval distinct (unit_gains_gapless m) (by omega) lo
    simpa [List.sum_replicate_nat, Nat.two_mul] using hi
  refine ⟨covered, m.log2 + 1, covered _ (Nat.le_of_lt Nat.lt_log2_self) ?_⟩
  have := Nat.log2_self_le (show m ≠ 0 by omega)
  rw [Nat.pow_succ]
  omega

end ErdosGyarfas.Structural

/-! ## Squares and two-step neighborhoods -/

namespace ErdosGyarfas.Structural

variable {n : Nat} {G : SimpleGraphFin n}

private theorem adj_ne {a b : Fin n} (h : G.adj a b = true) : a ≠ b := by
  rintro rfl
  simp [G.loopless] at h

/-- The two common neighbors construct a four-cycle, even if extra chords are present. -/
theorem four_cycle_of_common_neighbors {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.adj a x = true) (hbx : G.adj b x = true)
    (hay : G.adj a y = true) (hby : G.adj b y = true) : G.HasCycleOfLen 4 := by
  have p : SegmentWalk G a [a,x,b,y] a :=
    .step hax (.step ((G.symm x b).trans hbx) (.step hby (.step ((G.symm y a).trans hay) (.nil _))))
  exact p.toCycle (by simp [hab, hxy, adj_ne hax, adj_ne hay, (adj_ne hbx).symm, adj_ne hby]) (by change 3 ≤ 4; decide)

theorem common_neighbor_unique_of_no_four (h4 : ¬ G.HasCycleOfLen 4) {a b x y : Fin n}
    (hab : a ≠ b) (hax : G.adj a x = true) (hbx : G.adj b x = true)
    (hay : G.adj a y = true) (hby : G.adj b y = true) : x = y :=
  Classical.byContradiction fun hxy => h4 (four_cycle_of_common_neighbors hab hxy hax hbx hay hby)

/-- Two triangles with a common edge give a dyadic cycle. -/
theorem hasPower_of_diamond {a b x y : Fin n} (hab : G.adj a b = true) (hxy : x ≠ y)
    (hax : G.adj a x = true) (hbx : G.adj b x = true)
    (hay : G.adj a y = true) (hby : G.adj b y = true) :
    ∃ k : Nat, G.HasCycleOfLen (2^k) :=
  ⟨2, four_cycle_of_common_neighbors (adj_ne hab) hxy hax hbx hay hby⟩

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

def neighbors {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (G.adj v)

private theorem sum_map_le_on {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- In the absence of a square, each vertex other than the root terminates at most
one non-returning two-step walk from the root. Endpoints may also be neighbors. -/
theorem two_step_neighborhood_bound {n : Nat} (G : SimpleGraphFin n) (v : Fin n)
    (h4 : ¬ G.HasCycleOfLen 4) :
    ((neighbors G v).map (fun x => G.degree x - 1)).sum ≤ n - 1 := by
  let xs := neighbors G v
  let ys := (List.finRange n).erase v
  have fromNeighbor (x : Fin n) (hx : x ∈ xs) :
      G.degree x - 1 = ys.countP (G.adj x) := by
    have hvx : G.adj v x = true := (List.mem_filter.mp hx).2
    have hxv := (G.symm x v).trans hvx
    have hp := (List.perm_cons_erase (List.mem_finRange v)).countP_eq (p := G.adj x)
    change G.degree x = (v :: ys).countP (G.adj x) at hp
    simp [hxv] at hp
    omega
  have toEndpoint (y : Fin n) (hy : y ∈ ys) : xs.countP (G.adj y) ≤ 1 := by
    have hne : v ≠ y := by
      rintro rfl
      exact (List.nodup_finRange n).not_mem_erase hy
    rw [List.countP_eq_length_filter]
    let zs := xs.filter (G.adj y)
    change zs.length ≤ 1
    apply Nat.le_of_not_gt
    intro hs
    have hn : zs.Nodup := ((List.nodup_finRange n).filter _).filter _
    let a := zs[0]'(by omega)
    let b := zs[1]'(by omega)
    have mem (z : Fin n) (hz : z ∈ zs) : G.adj v z = true ∧ G.adj y z = true := by
      have hz' := List.mem_filter.mp hz
      exact ⟨(List.mem_filter.mp hz'.1).2, hz'.2⟩
    obtain ⟨hva, hya⟩ := mem a (List.getElem_mem ..)
    obtain ⟨hvb, hyb⟩ := mem b (List.getElem_mem ..)
    have he := common_neighbor_unique_of_no_four h4 hne hva hya hvb hyb
    exact (by decide : (0 : Nat) ≠ 1) (hn.getElem_inj.mp he)
  have hlen : ys.length = n-1 := by simp [ys]
  calc
    _ = incidences G xs ys := congrArg List.sum (List.map_congr_left fromNeighbor)
    _ = incidences G ys xs := incidences_symm ..
    _ ≤ (ys.map fun _ => 1).sum := sum_map_le_on _ _ _ toEndpoint
    _ = n-1 := by
      rw [List.map_const', List.sum_replicate_nat, Nat.mul_one, hlen]

theorem twice_degree_lt_order_of_no_four {n : Nat} (G : SimpleGraphFin n) (v : Fin n)
    (h4 : ¬ G.HasCycleOfLen 4) (hmin : ∀ x, 3 ≤ G.degree x) : 2 * G.degree v < n := by
  have hl := sum_map_le_on (neighbors G v) (fun _ => 2) (fun x => G.degree x - 1)
    (fun x _ => by have := hmin x; omega)
  have hlen : (neighbors G v).length = G.degree v :=
    List.countP_eq_length_filter.symm
  rw [List.map_const', List.sum_replicate_nat, hlen] at hl
  have hu := two_step_neighborhood_bound G v h4
  have := v.isLt
  omega

end ErdosGyarfas.Structural

/-! ## Subdivision and the auxiliary graph on high-degree vertices -/

namespace ErdosGyarfas.Structural

/-- A copy of the uniform one-subdivision of `H` in `G`.
Midpoints are supplied for the edges of `H`, independently of any nonedges. -/
structure SubdivisionEmbedding {m n : Nat} (H : SimpleGraphFin m) (G : SimpleGraphFin n) where
  branch : Fin m → Fin n
  branch_injective : Function.Injective branch
  middle : (u v : Fin m) → H.adj u v = true → Fin n
  middle_symm : ∀ u v h, middle u v h = middle v u ((H.symm v u).trans h)
  left_adj : ∀ u v h, G.adj (branch u) (middle u v h) = true
  right_adj : ∀ u v h, G.adj (middle u v h) (branch v) = true
  disjoint : ∀ x u v h, branch x ≠ middle u v h
  private_middle : ∀ u v a b h h', middle u v h = middle a b h' →
    (u = a ∧ v = b) ∨ (u = b ∧ v = a)

namespace SubdivisionEmbedding

private def cyclicNext {L : Nat} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cyclicNext_val {L : Nat} (i : Fin L) :
    (cyclicNext i).val = if i.val + 1 < L then i.val + 1 else 0 := by
  by_cases h : i.val + 1 < L
  · simp [cyclicNext, h, Nat.mod_eq_of_lt]
  · have he : i.val + 1 = L := by omega
    simp [cyclicNext, he]

private theorem cyclicNext_twice_ne {L : Nat} (hlen : 3 ≤ L) (i : Fin L) :
    cyclicNext (cyclicNext i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cyclicNext_val] at hv
  split at hv <;> split at hv <;> omega

private def halfIndex {L : Nat} (i : Fin (2 * L)) : Fin L :=
  ⟨i.val / 2, by omega⟩

private theorem halfIndex_next_even {L : Nat} (i : Fin (2 * L)) (hi : i.val % 2 = 0) :
    halfIndex (cyclicNext i) = halfIndex i ∧ (cyclicNext i).val % 2 = 1 := by
  have hs : i.val + 1 < 2 * L := by omega
  constructor
  · apply Fin.ext
    simp only [halfIndex, cyclicNext_val, hs, ite_true]
    omega
  · simp only [cyclicNext_val, hs, ite_true]
    omega

private theorem halfIndex_next_odd {L : Nat} (i : Fin (2 * L)) (hi : i.val % 2 ≠ 0) :
    halfIndex (cyclicNext i) = cyclicNext (halfIndex i) ∧ (cyclicNext i).val % 2 = 0 := by
  constructor
  · apply Fin.ext
    simp only [halfIndex, cyclicNext_val]
    split <;> split <;> omega
  · simp only [cyclicNext_val]
    split <;> omega

variable {m n L : Nat} {H : SimpleGraphFin m} {G : SimpleGraphFin n}

/-- Traverse a cycle of `H` by alternating branch vertices with edge midpoints in `G`. -/
theorem liftCycle (s : SubdivisionEmbedding H G) (hc : H.HasCycleOfLen L) :
    G.HasCycleOfLen (2 * L) := by
  obtain ⟨hlen, c, inj, hadj⟩ := hc
  let mid (i : Fin L) := s.middle (c i) (c (cyclicNext i)) (hadj i)
  have mid_inj : Function.Injective mid := by
    intro i j e
    rcases s.private_middle _ _ _ _ _ _ e with same | rev
    · exact inj same.1
    · have h₁ := inj rev.1
      have h₂ := inj rev.2
      exact ((cyclicNext_twice_ne hlen i) (by rw [h₂, ← h₁])).elim
  let w (i : Fin (2 * L)) :=
    if i.val % 2 = 0 then s.branch (c (halfIndex i)) else mid (halfIndex i)
  refine ⟨by omega, w, ?_, ?_⟩
  · intro i j e
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [w, hi, hj, ite_true] at e
      have hhalf := congrArg Fin.val (inj (s.branch_injective e))
      simp only [halfIndex] at hhalf
      apply Fin.ext
      omega
    · simp only [w, hi, hj, ite_true, ite_false] at e
      exact (s.disjoint _ _ _ _ e).elim
    · simp only [w, hi, hj, ite_true, ite_false] at e
      exact (s.disjoint _ _ _ _ e.symm).elim
    · simp only [w, hi, hj, ite_false] at e
      have hhalf := congrArg Fin.val (mid_inj e)
      simp only [halfIndex] at hhalf
      apply Fin.ext
      omega
  · intro i
    change G.adj (w i) (w (cyclicNext i)) = true
    by_cases hi : i.val % 2 = 0
    · obtain ⟨heq, hpar⟩ := halfIndex_next_even i hi
      simp only [w, hi, hpar, heq, ite_true, ite_false, Nat.reduceEqDiff]
      exact s.left_adj _ _ _
    · obtain ⟨heq, hpar⟩ := halfIndex_next_odd i hi
      simp only [w, hi, hpar, heq, ite_true, ite_false]
      exact s.right_adj _ _ _

theorem liftPowerOfTwoCycle (s : SubdivisionEmbedding H G) {k : Nat}
    (hc : H.HasCycleOfLen (2 ^ k)) : G.HasCycleOfLen (2 ^ (k + 1)) := by
  simpa only [Nat.pow_succ, Nat.mul_comm 2] using s.liftCycle hc

/-- An injective, adjacency-preserving map restricts a subdivision to any subgraph. -/
def restrict (s : SubdivisionEmbedding H G) {r : Nat} {J : SimpleGraphFin r}
    (f : Fin r → Fin m) (hf : Function.Injective f)
    (hmap : ∀ x y, J.adj x y = true → H.adj (f x) (f y) = true) :
    SubdivisionEmbedding J G where
  branch x := s.branch (f x)
  branch_injective _ _ h := hf (s.branch_injective h)
  middle x y h := s.middle (f x) (f y) (hmap x y h)
  middle_symm x y h := s.middle_symm (f x) (f y) (hmap x y h)
  left_adj x y h := s.left_adj _ _ (hmap x y h)
  right_adj x y h := s.right_adj _ _ (hmap x y h)
  disjoint x u v h := s.disjoint (f x) _ _ (hmap u v h)
  private_middle _ _ _ _ _ _ h := by
    rcases s.private_middle _ _ _ _ _ _ h with hs | hr
    · exact Or.inl ⟨hf hs.1, hf hs.2⟩
    · exact Or.inr ⟨hf hr.1, hf hr.2⟩

/-- A single used midpoint is an extra vertex outside all branch vertices. -/
theorem base_order_lt_of_edge (s : SubdivisionEmbedding H G) {u v : Fin m}
    (h : H.adj u v = true) : m < n := by
  let xs := (List.finRange m).map s.branch
  have hd : xs.Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange m).imp fun hne e => hne (s.branch_injective e))
  have hn : s.middle u v h ∉ xs := by
    intro hm
    obtain ⟨x, _, he⟩ := List.mem_map.mp hm
    exact s.disjoint x u v h he
  have hsub : s.middle u v h :: xs ⊆ List.finRange n := fun {_} _ => List.mem_finRange _
  have hlen := (List.nodup_cons.mpr ⟨hn, hd⟩).length_le_of_subset hsub
  simp [xs] at hlen
  omega

/-- If all smaller positive orders satisfy the degree-three implication,
a uniform subdivision in a dyadic-cycle-free graph has a degree-at-most-two
vertex in its base whenever the base is nonempty. -/
theorem exists_degree_lt_three (s : SubdivisionEmbedding H G) (hm : 0 < m)
    (hsmall : ∀ (r : Nat), r < n → ∀ J : SimpleGraphFin r, 0 < r →
      (∀ z, 3 ≤ J.degree z) → ∃ k, J.HasCycleOfLen (2 ^ k))
    (hfree : ∀ k, ¬ G.HasCycleOfLen (2 ^ k)) :
    ∃ z, H.degree z < 3 := by
  apply Classical.byContradiction
  intro hnone
  have hmin : ∀ z, 3 ≤ H.degree z := fun z => by
    exact Nat.le_of_not_lt (fun hz => hnone ⟨z, hz⟩)
  let x : Fin m := ⟨0, hm⟩
  have hpos : 0 < H.degree x := Nat.lt_of_lt_of_le (by decide : 0 < 3) (hmin x)
  obtain ⟨y, _, hxy⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨k, hc⟩ := hsmall m (s.base_order_lt_of_edge hxy) H hm hmin
  exact hfree (k+1) (s.liftPowerOfTwoCycle hc)

/-- Two-degeneracy of the base: every nonempty subgraph contains a vertex of degree at most two. -/
theorem base_two_degenerate (s : SubdivisionEmbedding H G)
    (hsmall : ∀ (r : Nat), r < n → ∀ J : SimpleGraphFin r, 0 < r →
      (∀ z, 3 ≤ J.degree z) → ∃ k, J.HasCycleOfLen (2 ^ k))
    (hfree : ∀ k, ¬ G.HasCycleOfLen (2 ^ k))
    {r : Nat} (J : SimpleGraphFin r) (hr : 0 < r) (f : Fin r → Fin m)
    (hf : Function.Injective f)
    (hmap : ∀ x y, J.adj x y = true → H.adj (f x) (f y) = true) :
    ∃ z, J.degree z < 3 :=
  (s.restrict f hf hmap).exists_degree_lt_three hr hsmall hfree

end SubdivisionEmbedding
end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- Distinct branch vertices have at most one common neighbor. -/
def UniqueCommon {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∀ {a b x y}, a ≠ b → G.adj a x = true → G.adj b x = true →
    G.adj a y = true → G.adj b y = true → x = y

/-- A family of distinct two-edge paths indexed by their midpoint, with
all midpoints outside the set of branch vertices. -/
structure TwoEdgeLinks {n : Nat} (G : SimpleGraphFin n) (h t : Nat) where
  branch : Fin h → Fin n
  branch_inj : Function.Injective branch
  center : Fin t → Fin n
  center_inj : Function.Injective center
  disjoint : ∀ i z, branch i ≠ center z
  first : Fin t → Fin h
  second : Fin t → Fin h
  distinct : ∀ z, first z ≠ second z
  first_adj : ∀ z, G.adj (branch (first z)) (center z) = true
  second_adj : ∀ z, G.adj (branch (second z)) (center z) = true

namespace TwoEdgeLinks

variable {n h t : Nat} {G : SimpleGraphFin n} (p : TwoEdgeLinks G h t)

private def Connects (z : Fin t) (i j : Fin h) : Prop :=
  (p.first z = i ∧ p.second z = j) ∨ (p.first z = j ∧ p.second z = i)

private theorem connects_symm {z : Fin t} {i j : Fin h} :
    p.Connects z i j ↔ p.Connects z j i := or_comm

private theorem connects_adj {z : Fin t} {i j : Fin h} (hp : p.Connects z i j) :
    G.adj (p.branch i) (p.center z) = true ∧ G.adj (p.branch j) (p.center z) = true := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p.first_adj z, p.second_adj z⟩
  · exact ⟨p.second_adj z, p.first_adj z⟩

private theorem center_unique (hu : UniqueCommon G) {z w : Fin t} {i j : Fin h}
    (hp : p.Connects z i j) (hq : p.Connects w i j) : z = w := by
  have hij : i ≠ j := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p.distinct z
    · exact (p.distinct z).symm
  exact p.center_inj (hu (fun e => hij (p.branch_inj e))
    (p.connects_adj hp).1 (p.connects_adj hp).2 (p.connects_adj hq).1 (p.connects_adj hq).2)

/-- Join two branches whenever one of the supplied paths links them. -/
noncomputable def graph : SimpleGraphFin h := by
  classical
  exact {
    adj := fun i j => decide (∃ z, p.Connects z i j)
    symm := by
      intro i j
      simp only [p.connects_symm (i := i) (j := j)]
    loopless := by
      intro i
      apply decide_eq_false
      rintro ⟨z, ⟨h₁, h₂⟩ | ⟨h₁,h₂⟩⟩ <;> exact p.distinct z (h₁.trans h₂.symm)
  }

private theorem graph_adj {i j : Fin h} :
    p.graph.adj i j = true ↔ ∃ z, p.Connects z i j := by
  classical
  simp [graph]

noncomputable def subdivision (hu : UniqueCommon G) : SubdivisionEmbedding p.graph G := by
  classical
  let pick {i j} (e : p.graph.adj i j = true) := (p.graph_adj.mp e).choose
  have valid {i j} (e : p.graph.adj i j = true) : p.Connects (pick e) i j :=
    (p.graph_adj.mp e).choose_spec
  exact {
    branch := p.branch
    branch_injective := p.branch_inj
    middle := fun _ _ e => p.center (pick e)
    middle_symm := by
      intro i j e
      exact congrArg p.center (p.center_unique hu (valid e) (p.connects_symm.mpr (valid ((p.graph.symm j i).trans e))))
    left_adj := fun _ _ e => (p.connects_adj (valid e)).1
    right_adj := fun _ _ e => (G.symm _ _).trans (p.connects_adj (valid e)).2
    disjoint := fun i _ _ e => p.disjoint i (pick e)
    private_middle := by
      intro i j a b e f he
      have hp := valid e
      have hq := valid f
      rw [← p.center_inj he] at hq
      unfold Connects at hp hq
      grind
  }

/-- Each midpoint contributes two distinct directed edges to the auxiliary graph. -/
theorem two_mul_links_le_degree_sum (hu : UniqueCommon G) :
    2 * t ≤ ((List.finRange h).map p.graph.degree).sum := by
  let f (z : Fin t) := (p.first z, p.second z)
  let g (z : Fin t) := (p.second z, p.first z)
  have hpair {i j : Fin h} {z : Fin t} (he : f z = (i,j) ∨ g z = (i,j)) :
      p.Connects z i j := by
    rcases he with h | h
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
  have hf : Function.Injective f := fun _ _ e =>
    p.center_unique hu (hpair (Or.inl e)) (hpair (Or.inl rfl))
  have hg : Function.Injective g := fun _ _ e =>
    p.center_unique hu (hpair (Or.inr e)) (hpair (Or.inr rfl))
  let vs := List.finRange t
  let xs := vs.map f ++ vs.map g
  have hnd : xs.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ((List.nodup_finRange t).imp (fun h e => h (hf e))),
      List.pairwise_map.mpr ((List.nodup_finRange t).imp (fun h e => h (hg e))), ?_⟩
    intro a ha b hb e
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
    have he := p.center_unique hu (hpair (Or.inl e)) (hpair (Or.inr rfl))
    subst w
    exact p.distinct z (congrArg Prod.fst e)
  let arcs := (List.finRange h).flatMap fun i =>
    ((List.finRange h).filter (p.graph.adj i)).map fun j => (i,j)
  have hs : xs ⊆ arcs := by
    intro a ha
    rcases a with ⟨i,j⟩
    have he : ∃ z, p.Connects z i j := by
      rcases List.mem_append.mp ha with hf | hg
      · obtain ⟨z, _, e⟩ := List.mem_map.mp hf
        exact ⟨z, hpair (.inl e)⟩
      · obtain ⟨z, _, e⟩ := List.mem_map.mp hg
        exact ⟨z, hpair (.inr e)⟩
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, p.graph_adj.mpr he⟩, rfl⟩⟩
  have bound := hnd.length_le_of_subset hs
  change 2 * t ≤ ((List.finRange h).map fun i => (List.finRange h).countP (p.graph.adj i)).sum
  simpa [xs, vs, arcs, List.countP_eq_length_filter, Nat.two_mul] using bound

end TwoEdgeLinks

/-- Cubic vertices whose two noncubic neighbors bound a link in the auxiliary graph. -/
def twoHighCubicVertices {n : Nat} (G : SimpleGraphFin n) : List (Fin n) :=
  (cubicVertices G).filter fun x => decide ((noncubicVertices G).countP (G.adj x) = 2)

private def highNeighborIndices {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    List (Fin (noncubicVertices G).length) :=
  (List.finRange _).filter fun i => G.adj v ((noncubicVertices G).get i)

private theorem length_highNeighborIndices {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    (highNeighborIndices G v).length = (noncubicVertices G).countP (G.adj v) := by
  let vs := noncubicVertices G
  have he : (List.finRange vs.length).map vs.get = vs := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [List.get_eq_getElem]
  change ((List.finRange vs.length).filter ((G.adj v) ∘ vs.get)).length = _
  rw [← List.countP_eq_length_filter, ← List.countP_map, he]

/-- The actual family of links through cubic vertices with two high neighbors. -/
def highVertexLinks {n : Nat} (G : SimpleGraphFin n) :
    TwoEdgeLinks G (noncubicVertices G).length (twoHighCubicVertices G).length := by
  let highs := noncubicVertices G
  let mids := twoHighCubicVertices G
  have hhigh : highs.Nodup := (List.nodup_finRange n).filter _
  have hmid : mids.Nodup :=
    ((List.nodup_finRange n).filter (fun x => decide (G.degree x = 3))).filter _
  let nb (z : Fin mids.length) := highNeighborIndices G (mids.get z)
  have nblen (z : Fin mids.length) : (nb z).length = 2 := by
    have hm : mids.get z ∈ twoHighCubicVertices G := List.get_mem _ _
    exact (length_highNeighborIndices G _).trans (of_decide_eq_true (List.mem_filter.mp hm).2)
  let idx (z : Fin mids.length) (b : Fin 2) : Fin (nb z).length :=
    ⟨b.val, by rw [nblen]; exact b.isLt⟩
  let get (z : Fin mids.length) (b : Fin 2) := (nb z).get (idx z b)
  have adj (z : Fin mids.length) (b : Fin 2) : G.adj (highs.get (get z b)) (mids.get z) = true := by
    have hm : get z b ∈ highNeighborIndices G (mids.get z) := List.get_mem _ _
    exact (G.symm _ _).trans (List.mem_filter.mp hm).2
  exact {
    branch := highs.get
    branch_inj := fun _ _ e => Fin.ext (hhigh.getElem_inj.mp e)
    center := mids.get
    center_inj := fun _ _ e => Fin.ext (hmid.getElem_inj.mp e)
    disjoint := by
      intro i z e
      have hi : highs.get i ∈ noncubicVertices G := List.get_mem _ _
      have hz : mids.get z ∈ twoHighCubicVertices G := List.get_mem _ _
      have hhighdeg : G.degree (highs.get i) ≠ 3 := by simpa [noncubicVertices] using hi
      have hmiddeg : G.degree (mids.get z) = 3 := by
        simpa [cubicVertices] using (List.mem_filter.mp hz).1
      exact hhighdeg (e ▸ hmiddeg)
    first := fun z => get z 0
    second := fun z => get z 1
    distinct := by
      intro z e
      have hn : (nb z).Nodup := (List.nodup_finRange _).filter _
      have h := hn.getElem_inj.mp e
      exact (by decide : (0 : Nat) ≠ 1) h
    first_adj := fun z => adj z 0
    second_adj := fun z => adj z 1
  }

/-- When there are at least two noncubic vertices, the two-degenerate auxiliary
graph improves the cubic count by three over twice the noncubic count. -/
theorem two_thirds_cubic_add_three_of_two_high {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ r, r < n → ∀ J : SimpleGraphFin r, 0 < r →
      (∀ u, 3 ≤ J.degree u) → ∃ k, J.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k))
    (hdeg : ∀ u, 3 ≤ G.degree u)
    (htouch : ∀ u v, G.adj u v = true → G.degree u = 3 ∨ G.degree v = 3)
    (hh : 2 ≤ (noncubicVertices G).length) :
    2 * n + 3 ≤ 3 * (cubicVertices G).length := by
  let p := highVertexLinks G
  let F := p.graph
  have h4 : ¬ G.HasCycleOfLen 4 := fun hc => hno ⟨2, hc⟩
  have unique : UniqueCommon G := fun hab hax hbx hay hby =>
    common_neighbor_unique_of_no_four h4 hab hax hbx hay hby
  have hfree (k) (hc : G.HasCycleOfLen (2^k)) : False := hno ⟨k, hc⟩
  have low (xs : List (Fin (noncubicVertices G).length)) (hd : xs.Nodup)
      (hp : 0 < xs.length) : ∃ i : Fin xs.length, xs.countP (F.adj (xs.get i)) ≤ 2 := by
    obtain ⟨i, hi⟩ := (p.subdivision unique).base_two_degenerate hsmall hfree
      (inducedOnList F xs) hp xs.get (fun _ _ e => Fin.ext (hd.getElem_inj.mp e))
      (fun _ _ h => h)
    rw [degree_inducedOnList] at hi
    exact ⟨i, by omega⟩
  have hedge := incidences_le_of_two_degenerate F low hh
  have hlinks := p.two_mul_links_le_degree_sum unique
  change 2 * (twoHighCubicVertices G).length ≤ ((List.finRange _).map F.degree).sum at hlinks
  have hc := high_count_le_cubic_add_two_neighbor_count G hdeg htouch
    (exists_cubic_neighbor_of_minimal_order G hsmall hno hdeg)
  change 4 * (noncubicVertices G).length ≤
    (cubicVertices G).length + (twoHighCubicVertices G).length at hc
  have hs := (List.filter_append_perm (fun v => decide (G.degree v = 3))
    (List.finRange n)).length_eq
  have hn : (cubicVertices G).length + (noncubicVertices G).length = n := by
    simpa [cubicVertices, noncubicVertices] using hs
  omega

end ErdosGyarfas.Structural

/-! ## Finite square-free cores and extremal consequences -/

namespace ErdosGyarfas.Structural

private def coreAdj {n : Nat} (G : SimpleGraphFin n) (i j : Fin n) : Bool :=
  if i < j then G.adj i j else G.adj j i

private theorem coreAdj_eq {n : Nat} (G : SimpleGraphFin n) (i j : Fin n) :
    coreAdj G i j = G.adj i j := by
  unfold coreAdj
  split
  · rfl
  · exact G.symm j i

private def fourClause (x y z w : Bool) : Bool := !(x && y && z && w)

private theorem verified_four_clause {n : Nat} (G : SimpleGraphFin n) (h : ¬ G.HasCycleOfLen 4)
    (a b c d : Fin n) (hd : [a,b,c,d].Nodup) :
    fourClause (coreAdj G a b) (coreAdj G b c) (coreAdj G c d) (coreAdj G d a) = true := by
  simp only [coreAdj_eq]
  cases hab : G.adj a b <;> cases hbc : G.adj b c <;> cases hcd : G.adj c d <;>
    cases hda : G.adj d a <;> try rfl
  apply False.elim
  apply h
  let p : Fin 4 → Fin n := [a,b,c,d].get
  refine ⟨by decide, p, ?_, ?_⟩
  · intro i j eq
    exact Fin.ext (hd.getElem_inj.mp eq)
  · intro i
    have cover : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
    rcases cover i with rfl | rfl | rfl | rfl
    · exact hab
    · exact hbc
    · exact hcd
    · exact hda

-- These three orderings exhaust the undirected four-cycles on four fixed vertices.
private def quadClause (ab ac ad bc bd cd : Bool) : Bool :=
  fourClause ab bc cd ad && (fourClause ab bd cd ac && fourClause ac bc bd ad)

private theorem verified_quad_clause {n : Nat} (G : SimpleGraphFin n) (hf : ¬ G.HasCycleOfLen 4)
    (a b c d : Fin n) (hd : [a,b,c,d].Nodup) :
    quadClause (coreAdj G a b) (coreAdj G a c) (coreAdj G a d)
      (coreAdj G b c) (coreAdj G b d) (coreAdj G c d) = true := by
  have hsym (i j : Fin n) : coreAdj G i j = coreAdj G j i := by simp only [coreAdj_eq, G.symm i j]
  have h₁ := verified_four_clause G hf a b c d hd
  have h₂ := verified_four_clause G hf a b d c (by simp_all [List.nodup_cons]; grind)
  have h₃ := verified_four_clause G hf a c b d (by simp_all [List.nodup_cons]; grind)
  simp only [quadClause, Bool.and_eq_true]
  exact ⟨by simpa only [hsym d a] using h₁,
    by simpa only [hsym d c, hsym c a] using h₂,
    by simpa only [hsym c b, hsym d a] using h₃⟩

-- One clause per four-element vertex set; its three cyclic orderings are handled together.
private def fourClauses (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  [quadClause e01 e02 e03 e12 e13 e23].all id

-- Exhaust the unordered edge bits with reduction in the Lean kernel.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
private theorem fourCoreCertificate : ∀ e01 e02 e03 e12 e13 e23 : Bool,
    fourClauses e01 e02 e03 e12 e13 e23 = true →
    e01.toNat + e02.toNat + e03.toNat + e12.toNat + e13.toNat + e23.toNat ≤ 4 := by decide

/-- A four-cycle-free graph of order 4 has degree sum at most 8. -/
theorem four_vertex_c4free_degree_sum (G : SimpleGraphFin 4) (hf : ¬ G.HasCycleOfLen 4) :
    ((List.finRange 4).map G.degree).sum ≤ 8 := by
  have valid : fourClauses
      (G.adj 0 1) (G.adj 0 2) (G.adj 0 3) (G.adj 1 2) (G.adj 1 3)
      (G.adj 2 3) = true := by
    simp only [fourClauses, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    exact verified_quad_clause G hf 0 1 2 3 (by decide)
  have cap := fourCoreCertificate
    (G.adj 0 1) (G.adj 0 2) (G.adj 0 3) (G.adj 1 2) (G.adj 1 3)
    (G.adj 2 3) valid
  have verts : List.finRange 4 = [0, 1, 2, 3] := by decide
  simp only [SimpleGraphFin.degree, verts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.countP_cons, List.countP_nil, G.loopless, Bool.false_eq_true, ite_false,
    Nat.zero_add, Nat.add_zero]
  simp only [G.symm 1 0, G.symm 2 0, G.symm 3 0, G.symm 2 1, G.symm 3 1,
    G.symm 3 2]
  have flag (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  simp only [flag]
  omega

-- One clause per four-element vertex set; its three cyclic orderings are handled together.
private def sixClauses (e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  [quadClause e01 e02 e03 e12 e13 e23,
   quadClause e01 e02 e04 e12 e14 e24,
   quadClause e01 e02 e05 e12 e15 e25,
   quadClause e01 e03 e04 e13 e14 e34,
   quadClause e01 e03 e05 e13 e15 e35,
   quadClause e01 e04 e05 e14 e15 e45,
   quadClause e02 e03 e04 e23 e24 e34,
   quadClause e02 e03 e05 e23 e25 e35,
   quadClause e02 e04 e05 e24 e25 e45,
   quadClause e03 e04 e05 e34 e35 e45,
   quadClause e12 e13 e14 e23 e24 e34,
   quadClause e12 e13 e15 e23 e25 e35,
   quadClause e12 e14 e15 e24 e25 e45,
   quadClause e13 e14 e15 e34 e35 e45,
   quadClause e23 e24 e25 e34 e35 e45].all id

-- Exhaust the unordered edge bits with reduction in the Lean kernel.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem sixCoreCertificate : ∀ e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool,
    sixClauses e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 = true →
    e01.toNat + e02.toNat + e03.toNat + e04.toNat + e05.toNat + e12.toNat +
      e13.toNat + e14.toNat + e15.toNat + e23.toNat + e24.toNat + e25.toNat +
      e34.toNat + e35.toNat + e45.toNat ≤ 7 := by decide

/-- A four-cycle-free graph of order 6 has degree sum at most 14. -/
theorem six_vertex_c4free_degree_sum (G : SimpleGraphFin 6) (hf : ¬ G.HasCycleOfLen 4) :
    ((List.finRange 6).map G.degree).sum ≤ 14 := by
  have valid : sixClauses
      (G.adj 0 1) (G.adj 0 2) (G.adj 0 3) (G.adj 0 4) (G.adj 0 5)
      (G.adj 1 2) (G.adj 1 3) (G.adj 1 4) (G.adj 1 5) (G.adj 2 3)
      (G.adj 2 4) (G.adj 2 5) (G.adj 3 4) (G.adj 3 5) (G.adj 4 5) = true := by
    simp only [sixClauses, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true]
    exact ⟨verified_quad_clause G hf 0 1 2 3 (by decide),
      verified_quad_clause G hf 0 1 2 4 (by decide),
      verified_quad_clause G hf 0 1 2 5 (by decide),
      verified_quad_clause G hf 0 1 3 4 (by decide),
      verified_quad_clause G hf 0 1 3 5 (by decide),
      verified_quad_clause G hf 0 1 4 5 (by decide),
      verified_quad_clause G hf 0 2 3 4 (by decide),
      verified_quad_clause G hf 0 2 3 5 (by decide),
      verified_quad_clause G hf 0 2 4 5 (by decide),
      verified_quad_clause G hf 0 3 4 5 (by decide),
      verified_quad_clause G hf 1 2 3 4 (by decide),
      verified_quad_clause G hf 1 2 3 5 (by decide),
      verified_quad_clause G hf 1 2 4 5 (by decide),
      verified_quad_clause G hf 1 3 4 5 (by decide),
      verified_quad_clause G hf 2 3 4 5 (by decide)⟩
  have cap := sixCoreCertificate
    (G.adj 0 1) (G.adj 0 2) (G.adj 0 3) (G.adj 0 4) (G.adj 0 5)
    (G.adj 1 2) (G.adj 1 3) (G.adj 1 4) (G.adj 1 5) (G.adj 2 3)
    (G.adj 2 4) (G.adj 2 5) (G.adj 3 4) (G.adj 3 5) (G.adj 4 5) valid
  have verts : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  simp only [SimpleGraphFin.degree, verts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.countP_cons, List.countP_nil, G.loopless, Bool.false_eq_true, ite_false,
    Nat.zero_add, Nat.add_zero]
  simp only [G.symm 1 0, G.symm 2 0, G.symm 3 0, G.symm 4 0, G.symm 5 0,
    G.symm 2 1, G.symm 3 1, G.symm 4 1, G.symm 5 1, G.symm 3 2,
    G.symm 4 2, G.symm 5 2, G.symm 4 3, G.symm 5 3, G.symm 5 4]
  have flag (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  simp only [flag]
  omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

variable {m n : Nat} {G : SimpleGraphFin n}

theorem hasCycleOfLen_of_embedding {H : SimpleGraphFin m} (f : Fin m → Fin n)
    (hinj : Function.Injective f) (hedge : ∀ i j, H.adj i j = true → G.adj (f i) (f j) = true)
    {L : Nat} (h : H.HasCycleOfLen L) : G.HasCycleOfLen L := by
  obtain ⟨hl, c, hi, ha⟩ := h
  exact ⟨hl, f ∘ c, hinj.comp hi, fun i => hedge _ _ (ha i)⟩

theorem MinimalCounterexample.embedded_two_degenerate (hG : MinimalCounterexample G)
    {H : SimpleGraphFin m} (hlt : m < n) (f : Fin m → Fin n) (hinj : Function.Injective f)
    (hedge : ∀ i j, H.adj i j = true → G.adj (f i) (f j) = true)
    (xs : List (Fin m)) (hd : xs.Nodup) (hpos : 0 < xs.length) :
    ∃ i : Fin xs.length, xs.countP (H.adj (xs.get i)) ≤ 2 := by
  apply Classical.byContradiction
  intro hnone
  have hlen : xs.length ≤ m := by
    simpa using hd.length_le_of_subset (l₂ := List.finRange m) (fun _ _ => List.mem_finRange _)
  have hmin (i : Fin xs.length) : 3 ≤ (inducedOnList H xs).degree i := by
    rw [degree_inducedOnList]
    have h : ¬ xs.countP (H.adj (xs.get i)) ≤ 2 := fun hc => hnone ⟨i,hc⟩
    omega
  obtain ⟨k, hc⟩ := hG.smaller_hasPower xs.length (by omega) _ hpos hmin
  exact hG.noPower ⟨k, hasCycleOfLen_of_embedding f hinj hedge (lift_inducedOnList_cycle _ _ hd hc)⟩

theorem Counterexample.no_four (hG : Counterexample G) : ¬ G.HasCycleOfLen 4 :=
  fun hc => hG.noPower ⟨2,hc⟩

theorem Counterexample.seven_le_order (hG : Counterexample G) : 7 ≤ n := by
  let v : Fin n := ⟨0, hG.nonempty⟩
  have hd := twice_degree_lt_order_of_no_four G v hG.no_four hG.minDegree
  have := hG.minDegree v
  omega

theorem MinimalCounterexample.cubic_neighbor (hG : MinimalCounterexample G) (v : Fin n) :
    ∃ u, G.adj v u = true ∧ G.degree u = 3 :=
  exists_cubic_neighbor_of_minimal_order G hG.smaller_hasPower hG.noPower hG.minDegree v

theorem cubic_noncubic_length (G : SimpleGraphFin n) :
    (cubicVertices G).length + (noncubicVertices G).length = n := by
  simpa [cubicVertices, noncubicVertices] using
    (List.filter_append_perm (fun v => decide (G.degree v = 3)) (List.finRange n)).length_eq

theorem MinimalCounterexample.cubic_count (hG : MinimalCounterexample G) :
    2*n + 3 ≤ 3*(cubicVertices G).length := by
  by_cases hh : 2 ≤ (noncubicVertices G).length
  · exact two_thirds_cubic_add_three_of_two_high G hG.smaller_hasPower hG.noPower
      hG.minDegree (fun _ _ => hG.cubic_endpoint) hh
  have := cubic_noncubic_length G
  have := hG.seven_le_order
  omega

/-- Each cubic vertex contributes its number of high neighbors, which is zero, one or two. -/
private theorem zero_two_count_identity {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ 2) :
    xs.length + (xs.filter (fun x => decide (f x = 2))).length =
      (xs.map f).sum + (xs.filter (fun x => decide (f x = 0))).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hs := ih (fun z hz => h z (by simp [hz]))
    have cases : f a = 0 ∨ f a = 1 ∨ f a = 2 := by omega
    rcases cases with e | e | e <;> simp [e] <;> omega

/-- Cubic vertices with no high neighbor all contribute a unit of surplus to the density bound. -/
def zeroHighCubicVertices (G : SimpleGraphFin n) : List (Fin n) :=
  (cubicVertices G).filter (fun x => decide ((noncubicVertices G).countP (G.adj x) = 0))

theorem MinimalCounterexample.cubic_incidence_balance (hG : MinimalCounterexample G) :
    (cubicVertices G).length + (twoHighCubicVertices G).length =
      ((noncubicVertices G).map G.degree).sum + (zeroHighCubicVertices G).length := by
  let L := cubicVertices G
  let H := noncubicVertices G
  have degreeAtHigh (x : Fin n) (hx : x ∈ H) : G.degree x = L.countP (G.adj x) := by
    have hu : H.countP (G.adj x) = 0 := by
      apply List.countP_eq_zero.mpr
      intro u hu hadj
      have h₁ : G.degree x ≠ 3 := by simpa [H, noncubicVertices] using hx
      have h₂ : G.degree u ≠ 3 := by simpa [H, noncubicVertices] using hu
      exact (hG.cubic_endpoint hadj).elim h₁ h₂
    simpa [H,L] using (degree_split_cubic G x).trans (show L.countP (G.adj x) +
      H.countP (G.adj x) = L.countP (G.adj x) by rw [hu, Nat.add_zero])
  have bound (x : Fin n) (hx : x ∈ L) : H.countP (G.adj x) ≤ 2 := by
    obtain ⟨u, hu, hdu⟩ := hG.cubic_neighbor x
    have hp : 0 < L.countP (G.adj x) :=
      List.countP_pos_iff.mpr ⟨u, by simpa [L,cubicVertices] using hdu, hu⟩
    have he := degree_split_cubic G x
    have hdx : G.degree x = 3 := by simpa [L,cubicVertices] using hx
    change G.degree x = L.countP (G.adj x) + H.countP (G.adj x) at he
    omega
  have hs : (H.map G.degree).sum = incidences G L H :=
    (congrArg List.sum (List.map_congr_left degreeAtHigh)).trans (incidences_symm G H L)
  change L.length + (L.filter (fun x => decide (H.countP (G.adj x) = 2))).length =
    (H.map G.degree).sum + (L.filter (fun x => decide (H.countP (G.adj x) = 0))).length
  rw [hs]
  exact zero_two_count_identity _ _ bound

/-- Any square-free extremal bound on a small core gives an incidence bound on all
cubic vertices with two high neighbors in a minimal counterexample. -/
theorem MinimalCounterexample.two_high_bound_from_base (hG : MinimalCounterexample G)
    {t B : Nat} (ht : t ≤ (noncubicVertices G).length)
    (base : ∀ A : SimpleGraphFin t, (¬ A.HasCycleOfLen 4) →
      ((List.finRange t).map A.degree).sum ≤ B) :
    2*(twoHighCubicVertices G).length ≤ B + 4*((noncubicVertices G).length-t) := by
  let p := highVertexLinks G
  let F := p.graph
  have hu : UniqueCommon G := fun hab hax hbx hay hby =>
    common_neighbor_unique_of_no_four hG.no_four hab hax hbx hay hby
  let s := p.subdivision hu
  have hf : ¬ F.HasCycleOfLen 4 := fun hc => hG.noPower ⟨3, s.liftCycle hc⟩
  have low (xs : List (Fin (noncubicVertices G).length)) (hd : xs.Nodup) (hp : 0 < xs.length) :
      ∃ i : Fin xs.length, xs.countP (F.adj (xs.get i)) ≤ 2 := by
    obtain ⟨i, hi⟩ := s.base_two_degenerate hG.smaller_hasPower (fun k hc => hG.noPower ⟨k,hc⟩)
      (inducedOnList F xs) hp xs.get (fun _ _ e => Fin.ext (hd.getElem_inj.mp e)) (fun _ _ h => h)
    rw [degree_inducedOnList] at hi
    exact ⟨i, by omega⟩
  exact Nat.le_trans (p.two_mul_links_le_degree_sum hu) (degree_sum_bound_from_c4free_base F low hf ht base)

theorem MinimalCounterexample.cubic_count_of_four_high (hG : MinimalCounterexample G)
    (hh : 4 ≤ (noncubicVertices G).length) : 2*n + 4 ≤ 3*(cubicVertices G).length := by
  have h := hG.two_high_bound_from_base hh four_vertex_c4free_degree_sum
  have hb := hG.cubic_incidence_balance
  have hd := (noncubic_degree_sum_bounds G hG.minDegree (fun _ _ => hG.cubic_endpoint)
    hG.cubic_neighbor).1
  have := cubic_noncubic_length G
  omega

/-- With at least six high vertices, both their excess degrees and fully cubic
neighborhoods strengthen the additive improvement from three to five. -/
theorem MinimalCounterexample.cubic_surplus_of_six_high (hG : MinimalCounterexample G)
    (hh : 6 ≤ (noncubicVertices G).length) :
    ((noncubicVertices G).map G.degree).sum + (zeroHighCubicVertices G).length + 5 ≤
      (cubicVertices G).length + 2*(noncubicVertices G).length := by
  have h := hG.two_high_bound_from_base hh six_vertex_c4free_degree_sum
  have hb := hG.cubic_incidence_balance
  omega

theorem MinimalCounterexample.cubic_count_of_six_high (hG : MinimalCounterexample G)
    (hh : 6 ≤ (noncubicVertices G).length) : 2*n + 5 ≤ 3*(cubicVertices G).length := by
  have h := hG.cubic_surplus_of_six_high hh
  have hd := (noncubic_degree_sum_bounds G hG.minDegree (fun _ _ => hG.cubic_endpoint)
    hG.cubic_neighbor).1
  have := cubic_noncubic_length G
  omega

/-- At order twenty or above the six-high refinement also covers the small-high case
by counting vertices, so it holds uniformly across all degree sequences. -/
theorem MinimalCounterexample.cubic_count_of_twenty_le (hG : MinimalCounterexample G)
    (hn : 20 ≤ n) : 2*n + 5 ≤ 3*(cubicVertices G).length := by
  by_cases hh : 6 ≤ (noncubicVertices G).length
  · exact hG.cubic_count_of_six_high hh
  have := cubic_noncubic_length G
  omega

/-- Peel the proper induced graph remaining after removing a cubic vertex down to six
vertices. Its square-free six-vertex core has at most seven edges. -/
theorem MinimalCounterexample.edge_bound (hG : MinimalCounterexample G) :
    edgeCount G + 4 ≤ 2*n := by
  obtain ⟨v, _, hdv⟩ := hG.cubic_neighbor ⟨0,hG.nonempty⟩
  let all := List.finRange n
  let xs := all.erase v
  let F := inducedOnList G xs
  have hv : v ∈ all := List.mem_finRange _
  have hlen : xs.length = n-1 := by simp [xs, all]
  have hnd : xs.Nodup := (List.nodup_finRange n).erase v
  have hc : ¬ F.HasCycleOfLen 4 := fun c => hG.no_four (lift_inducedOnList_cycle G xs hnd c)
  have hn := hG.seven_le_order
  have low := hG.embedded_two_degenerate (H := F) (by omega) xs.get
    (fun _ _ e => Fin.ext (hnd.getElem_inj.mp e)) (fun _ _ h => h)
  have hb := degree_sum_bound_from_c4free_base F low hc (show 6 ≤ xs.length by omega)
    six_vertex_c4free_degree_sum
  rw [degree_sum_inducedOnList] at hb
  have he := incidences_erase_vertex G all hv
  change incidences G all all = 2 * G.degree v + incidences G xs xs at he
  change incidences G all all / 2 + 4 ≤ 2*n
  omega

end ErdosGyarfas.Structural

/-! ## Connectivity, contraction and cycles through a prescribed edge -/

namespace ErdosGyarfas.Structural

/-- A deletion set must remove all but at most two neighbors of some surviving vertex. -/
theorem exists_boundary_witness_of_minimal_order {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (deleted : Fin n → Bool)
    (hin : ∃ v, deleted v = true) (hout : ∃ v, deleted v = false) :
    ∃ u, deleted u = false ∧
      G.degree u ≤ ((List.finRange n).filter deleted).countP (G.adj u) + 2 := by
  let kept := (List.finRange n).filter (fun v => !deleted v)
  obtain ⟨v, hv⟩ := hin
  obtain ⟨w, hw⟩ := hout
  have hpos : 0 < kept.length :=
    List.length_filter_pos_iff.mpr ⟨w, List.mem_finRange _, by simp [hw]⟩
  have hlt : kept.length < n := by
    have h : kept.length < (List.finRange n).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨v, List.mem_finRange _, by simp [hv]⟩
    simpa using h
  obtain ⟨i, hi⟩ := proper_induced_has_low_degree G hsmall hno kept
    ((List.nodup_finRange n).filter _) hpos hlt
  let u := kept.get i
  have hu : u ∈ kept := List.get_mem ..
  have hd : G.degree u = ((List.finRange n).filter deleted).countP (G.adj u) +
      kept.countP (G.adj u) := List.countP_eq_countP_filter_add _ _ _
  change kept.countP (G.adj u) ≤ 2 at hi
  exact ⟨u, by simpa [kept] using hu, by omega⟩

/-- Apply the boundary witness to a set closed under taking external cubic neighbors.
In particular this applies to any proper component of the cubic-vertex subgraph. -/
theorem high_attachment_of_cubic_closed_set {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ u, 3 ≤ G.degree u)
    (deleted : Fin n → Bool) (hin : ∃ v, deleted v = true) (hout : ∃ v, deleted v = false)
    (hclosed : ∀ v u, deleted v = true → G.adj v u = true → G.degree u = 3 → deleted u = true) :
    ∃ u, deleted u = false ∧ 4 ≤ G.degree u ∧
      G.degree u ≤ ((List.finRange n).filter deleted).countP (G.adj u) + 2 := by
  obtain ⟨u, hu, h⟩ := exists_boundary_witness_of_minimal_order G hsmall hno deleted hin hout
  have hm := hdeg u
  have hp : 0 < ((List.finRange n).filter deleted).countP (G.adj u) := by omega
  obtain ⟨v, hv, hadj⟩ := List.countP_pos_iff.mp hp
  have hne : G.degree u ≠ 3 := by
    intro he
    have := hclosed v u (List.mem_filter.mp hv).2 ((G.symm v u).trans hadj) he
    simp_all
  exact ⟨u, hu, by omega, h⟩

/-- Every ordered pair of vertices is joined by a walk in a minimum-order counterexample. -/
theorem walk_connected_of_minimal_order {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ u, 3 ≤ G.degree u)
    (a b : Fin n) : ∃ xs, SegmentWalk G a xs b := by
  classical
  let reach (u : Fin n) := decide (∃ xs, SegmentWalk G a xs u)
  have hin : reach a = true := decide_eq_true ⟨[], .nil a⟩
  apply Classical.byContradiction
  intro hf
  have hout : reach b = false := decide_eq_false hf
  obtain ⟨u, hu, h⟩ := exists_boundary_witness_of_minimal_order G hsmall hno reach
    ⟨a, hin⟩ ⟨b, hout⟩
  have hm := hdeg u
  have hp : 0 < ((List.finRange n).filter reach).countP (G.adj u) := by omega
  obtain ⟨v, hv, hadj⟩ := List.countP_pos_iff.mp hp
  obtain ⟨xs, p⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
  have q : SegmentWalk G v [v] u := .step ((G.symm v u).trans hadj) (.nil u)
  have ht : reach u = true := decide_eq_true ⟨xs ++ [v], p.append q⟩
  simp_all


private theorem boundary_degree_at_single_attachment {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ u, 3 ≤ G.degree u)
    (side : Fin n → Bool) (a : Fin n) (ha : side a = false)
    (hin : ∃ x, side x = true)
    (honly : ∀ x y, side x = true → side y = false → G.adj x y = true → y = a) :
    G.degree a ≤ ((List.finRange n).filter side).countP (G.adj a) + 2 := by
  obtain ⟨u, hu, h⟩ := exists_boundary_witness_of_minimal_order G hsmall hno side hin ⟨a,ha⟩
  have hm := hdeg u
  have hp : 0 < ((List.finRange n).filter side).countP (G.adj u) := by omega
  obtain ⟨v, hv, hadj⟩ := List.countP_pos_iff.mp hp
  have he := honly v u (List.mem_filter.mp hv).2 hu ((G.symm v u).trans hadj)
  exact he ▸ h

/-- In a separation with a single common vertex, each side supplies it with at
most two neighbors. In particular a separator of this form has degree at most four. -/
theorem cut_vertex_degree_bound {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ u, 3 ≤ G.degree u)
    (side : Fin n → Bool) (a : Fin n) (ha : side a = false)
    (hin : ∃ x, side x = true) (hout : ∃ y, y ≠ a ∧ side y = false)
    (honly : ∀ x y, side x = true → side y = false → G.adj x y = true → y = a) :
    ((List.finRange n).filter side).countP (G.adj a) ≤ 2 ∧
    ((List.finRange n).filter (fun v => !side v)).countP (G.adj a) ≤ 2 ∧ G.degree a ≤ 4 := by
  let other (x : Fin n) := (!side x) && decide (x ≠ a)
  obtain ⟨b, hba, hb⟩ := hout
  have h₁ := boundary_degree_at_single_attachment G hsmall hno hdeg side a ha hin honly
  have h₂ := boundary_degree_at_single_attachment G hsmall hno hdeg other a (by simp [other])
    ⟨b, by simp [other, hb, hba]⟩ (by
      intro x y hx hy hxy
      change (!side x && decide (x ≠ a)) = true at hx
      by_cases he : y = a
      · exact he
      · have hs : side y = true := by
          cases hh : side y <;> simp_all [other]
        have h := honly y x hs (by simpa using (Bool.and_eq_true_iff.mp hx).1)
          ((G.symm y x).trans hxy)
        have h' : x ≠ a := of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2
        contradiction)
  have he : ((List.finRange n).filter other).countP (G.adj a) =
      ((List.finRange n).filter (fun v => !side v)).countP (G.adj a) := by
    rw [List.countP_filter, List.countP_filter]
    apply List.countP_congr
    intro v _
    by_cases hv : v = a
    · subst v; simp [G.loopless]
    · simp [other, hv]
  rw [he] at h₂
  have hsplit : G.degree a = ((List.finRange n).filter side).countP (G.adj a) +
      ((List.finRange n).filter (fun v => !side v)).countP (G.adj a) :=
    List.countP_eq_countP_filter_add _ _ _
  omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

def contractVerts {n : Nat} (v : Fin n) : List (Fin n) := (List.finRange n).erase v

/-- Merge `v` into `u`, omitting loops. Only surviving vertices are queried. -/
def contractAdj {n : Nat} (G : SimpleGraphFin n) (u v x y : Fin n) : Bool :=
  if x = y then false else
    G.adj x y || ((decide (x = u) && G.adj v y) || (decide (y = u) && G.adj x v))

def contractEdge {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) :
    SimpleGraphFin (contractVerts v).length where
  adj i j := contractAdj G u v ((contractVerts v).get i) ((contractVerts v).get j)
  symm i j := by
    let x := (contractVerts v).get i
    let y := (contractVerts v).get j
    change contractAdj G u v x y = contractAdj G u v y x
    by_cases e : x = y
    · rw [e]
    · simp only [contractAdj, ite_eq_right e, ite_eq_right (Ne.symm e), G.symm x y, G.symm x v, G.symm v y,
        Bool.or_assoc, Bool.or_comm]
  loopless i := by simp [contractAdj]

theorem degree_contractEdge_eq_countP {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (i : Fin (contractVerts v).length) :
    (contractEdge G u v).degree i =
      (contractVerts v).countP (contractAdj G u v ((contractVerts v).get i)) := by
  let xs := contractVerts v
  have he : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [List.get_eq_getElem]
  change (List.finRange xs.length).countP ((contractAdj G u v (xs.get i)) ∘ xs.get) = _
  rw [← List.countP_map, he]


private theorem countP_disjoint_union {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = false) :
    xs.countP (fun x => p x || q x) = xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hs := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, hs] at * <;> omega

/-- Contracting an edge on no triangle preserves the degree of every untouched vertex.
At the merged vertex the two original degrees add, with two incidences removed. -/
theorem degree_contractEdge_of_no_triangle {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true)
    (htri : ∀ w, G.adj u w = true → G.adj v w = false)
    (i : Fin (contractVerts v).length) :
    let x := (contractVerts v).get i
    if x = u then (contractEdge G u v).degree i + 2 = G.degree u + G.degree v
    else (contractEdge G u v).degree i = G.degree x := by
  let vs := List.finRange n
  let kept := contractVerts v
  let rest := kept.erase u
  let x := kept.get i
  have hne : u ≠ v := by rintro rfl; simp [G.loopless] at huv
  have hv : vs.Nodup := List.nodup_finRange n
  have hu : u ∈ kept := hv.mem_erase_iff.mpr ⟨hne, List.mem_finRange _⟩
  have hk : kept.Nodup := hv.erase v
  have hyne {y : Fin n} (hy : y ∈ rest) : y ≠ u := (hk.mem_erase_iff.mp hy).1
  have hkept (p : Fin n → Bool) :
      kept.countP p = rest.countP p + (if p u then 1 else 0) := by
    simpa only [List.countP_cons] using (List.perm_cons_erase hu).countP_eq p
  have horig (z : Fin n) : G.degree z =
      rest.countP (G.adj z) + (if G.adj z u then 1 else 0) + (if G.adj z v then 1 else 0) := by
    have hp := (List.perm_cons_erase (List.mem_finRange v)).countP_eq (G.adj z)
    change G.degree z = (v :: kept).countP (G.adj z) at hp
    rwa [List.countP_cons, hkept] at hp
  have hcont := degree_contractEdge_eq_countP G u v i
  change (contractEdge G u v).degree i = kept.countP (contractAdj G u v x) at hcont
  rw [hkept] at hcont
  change if x = u then _ else _
  split
  next e =>
    rw [e] at hcont
    have he : rest.countP (contractAdj G u v u) =
        rest.countP (fun y => G.adj u y || G.adj v y) := by
      apply List.countP_congr
      intro y hy
      simp [contractAdj, hyne hy, Ne.symm (hyne hy)]
    rw [he, countP_disjoint_union rest _ _ (fun w _ => htri w)] at hcont
    have hloop : contractAdj G u v u u = false := by simp [contractAdj]
    have hau := horig u
    have hav := horig v
    have hvu := (G.symm v u).trans huv
    simp only [G.loopless, huv, hvu, hloop, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at hcont hau hav
    omega
  next hx =>
    change (contractEdge G u v).degree i = G.degree x
    have he : rest.countP (contractAdj G u v x) = rest.countP (G.adj x) := by
      apply List.countP_congr
      intro y hy
      by_cases hxy : x = y
      · rw [hxy]; simp [contractAdj, G.loopless]
      · simp [contractAdj, hxy, hx, hyne hy]
    have hlast : contractAdj G u v x u = (G.adj x u || G.adj x v) := by simp [contractAdj, hx]
    rw [he, hlast] at hcont
    have h := horig x
    have hd (ha : G.adj x u = true) : G.adj x v = false :=
      (G.symm x v).trans (htri x ((G.symm u x).trans ha))
    cases ha : G.adj x u <;> cases hb : G.adj x v <;>
      simp [ha,hb] at hcont h hd <;> omega

theorem minDegree_contractEdge_of_no_triangle {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : G.adj u v = true) (htri : ∀ w, G.adj u w = true → G.adj v w = false)
    (hdeg : ∀ w, 3 ≤ G.degree w) : ∀ i, 3 ≤ (contractEdge G u v).degree i := by
  intro i
  have h := degree_contractEdge_of_no_triangle G u v huv htri i
  dsimp only at h
  split at h
  · have := hdeg u
    have := hdeg v
    omega
  · rw [h]; exact hdeg _

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- A simple cycle with the specified edge at the seam of its cyclic ordering. -/
def HasEdgeCycle {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) (L : Nat) : Prop :=
  ∃ h : 3 ≤ L, ∃ c : Fin L → Fin n, Function.Injective c ∧
    (∀ i : Fin L, G.adj (c i) (c ⟨(i.val+1)%L, Nat.mod_lt _ (by omega)⟩) = true) ∧
    ((c ⟨0, by omega⟩ = u ∧ c ⟨L-1, by omega⟩ = v) ∨
     (c ⟨0, by omega⟩ = v ∧ c ⟨L-1, by omega⟩ = u))

theorem HasEdgeCycle.hasCycle {n L : Nat} {G : SimpleGraphFin n} {u v : Fin n}
    (h : HasEdgeCycle G u v L) : G.HasCycleOfLen L := by
  obtain ⟨hl, c, hi, ha, _⟩ := h
  exact ⟨hl, c, hi, ha⟩

namespace EdgeContraction

def next {L : Nat} (i : Fin L) : Fin L :=
  ⟨(i.val+1)%L, Nat.mod_lt _ i.pos⟩

theorem next_val {L : Nat} (i : Fin L) :
    (next i).val = if i.val+1 < L then i.val+1 else 0 := by
  by_cases h : i.val+1 < L
  · simp [next, h, Nat.mod_eq_of_lt]
  · have he : i.val+1=L := by omega
    simp [next, he]

private def shift {L : Nat} (a i : Fin L) : Fin L :=
  ⟨if a.val+i.val < L then a.val+i.val else a.val+i.val-L, by split <;> omega⟩

private theorem shift_inj {L : Nat} (a : Fin L) : Function.Injective (shift a) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [shift] at he
  split at he <;> split at he <;> apply Fin.ext <;> omega

private theorem shift_next {L : Nat} (a i : Fin L) : shift a (next i) = next (shift a i) := by
  apply Fin.ext
  simp only [shift, next_val]
  grind

/-- Rotate an injective cyclic ordering to put any designated position first. -/
theorem rotate_to_first {n L : Nat} (F : SimpleGraphFin n) (a : Fin L)
    (f : Fin L → Fin n) (hf : Function.Injective f)
    (he : ∀ i, F.adj (f i) (f (next i)) = true) :
    ∃ g : Fin L → Fin n, Function.Injective g ∧
      (∀ i, F.adj (g i) (g (next i)) = true) ∧ g ⟨0,a.pos⟩ = f a := by
  refine ⟨fun i => f (shift a i), fun _ _ e => shift_inj a (hf e), ?_, ?_⟩
  · intro i
    change F.adj (f (shift a i)) (f (shift a (next i))) = true
    rw [shift_next]
    exact he _
  · apply congrArg f
    apply Fin.ext
    simp [shift, a.isLt]

/-- Close the path on positions 1 through L-1 at a single extra vertex. -/
private theorem close_same {n L : Nat} {G : SimpleGraphFin n}
    (hl : 3 ≤ L) (p : Fin L → Fin n) (hp : Function.Injective p)
    (interior : ∀ i, 0 < i.val → i.val+1 < L → G.adj (p i) (p (next i)) = true)
    (q : Fin n) (outside : ∀ i : Fin L, 0 < i.val → p i ≠ q)
    (atFirst : G.adj q (p ⟨1, by omega⟩) = true)
    (atLast : G.adj (p ⟨L-1, by omega⟩) q = true) :
    G.HasCycleOfLen L := by
  let c (i : Fin L) := if i.val = 0 then q else p i
  refine ⟨hl, c, ?_, ?_⟩
  · intro i j e
    by_cases hi : i.val=0 <;> by_cases hj : j.val=0
    · exact Fin.ext (hi.trans hj.symm)
    · exact (outside j (by omega) (by simpa [c,hi,hj] using e.symm)).elim
    · exact (outside i (by omega) (by simpa [c,hi,hj] using e)).elim
    · exact hp (by simpa [c,hi,hj] using e)
  · intro i
    change G.adj (c i) (c (next i)) = true
    by_cases hi : i.val=0
    · have he : next i = (⟨1,by omega⟩ : Fin L) := Fin.ext (by simp [next_val, hi]; omega)
      simpa [c, hi, he] using atFirst
    by_cases hend : i.val+1 < L
    · have hn : (next i).val ≠ 0 := by simp [next_val, hend]
      simpa [c,hi,hn] using interior i (by omega) hend
    · have he : (next i).val = 0 := by simp [next_val,hend]
      have hx : i = (⟨L-1,by omega⟩ : Fin L) := Fin.ext (by change i.val = L - 1; omega)
      simpa [c, hi, he, ← hx] using atLast

/-- Insert both endpoints at the seam, with one new edge from last to first. -/
private theorem close_split {n L : Nat} {G : SimpleGraphFin n}
    (hl : 3 ≤ L) (p : Fin L → Fin n) (hp : Function.Injective p)
    (interior : ∀ i, 0 < i.val → i.val+1 < L → G.adj (p i) (p (next i)) = true)
    (q r : Fin n) (hne : q ≠ r)
    (outside : ∀ i : Fin L, 0 < i.val → p i ≠ q ∧ p i ≠ r)
    (atFirst : G.adj q (p ⟨1, by omega⟩) = true)
    (atLast : G.adj (p ⟨L-1, by omega⟩) r = true) (seam : G.adj r q = true) :
    HasEdgeCycle G q r (L+1) := by
  let c (i : Fin (L+1)) := if hi : i.val < L then
    if i.val = 0 then q else p ⟨i.val,hi⟩ else r
  refine ⟨by omega, c, ?_, ?_, Or.inl ⟨by simp [c]; omega, by simp [c]⟩⟩
  · intro i j e
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · simp only [c, dite_eq_left hi, dite_eq_left hj] at e
      by_cases hi0 : i.val=0 <;> by_cases hj0 : j.val=0
      · exact Fin.ext (hi0.trans hj0.symm)
      · simp only [ite_eq_left hi0, ite_eq_right hj0] at e
        exact ((outside ⟨_,hj⟩ (by change 0 < j.val; omega)).1 e.symm).elim
      · simp only [ite_eq_right hi0, ite_eq_left hj0] at e
        exact ((outside ⟨_,hi⟩ (by change 0 < i.val; omega)).1 e).elim
      · simp only [ite_eq_right hi0, ite_eq_right hj0] at e
        exact Fin.ext (congrArg (Fin.val (n := L)) (hp e))
    · simp only [c, dite_eq_left hi, dite_eq_right hj] at e
      by_cases hz : i.val=0
      · rw [ite_eq_left hz] at e
        exact (hne e).elim
      · rw [ite_eq_right hz] at e
        exact ((outside ⟨_,hi⟩ (by change 0 < i.val; omega)).2 e).elim
    · simp only [c, dite_eq_right hi, dite_eq_left hj] at e
      by_cases hz : j.val=0
      · rw [ite_eq_left hz] at e
        exact (hne e.symm).elim
      · rw [ite_eq_right hz] at e
        exact ((outside ⟨_,hj⟩ (by change 0 < j.val; omega)).2 e.symm).elim
    · apply Fin.ext
      omega
  · intro i
    change G.adj (c i) (c (next i)) = true
    by_cases hi : i.val < L
    · have hnext : (next i).val = i.val+1 := by simp [next_val, show i.val+1 < L+1 by omega]
      by_cases hi0 : i.val=0
      · have h1 : (next i).val = 1 := by omega
        simp only [c, dite_eq_left hi, ite_eq_left hi0, h1, dite_eq_left (show 1 < L by omega),
          Nat.one_ne_zero, ite_false]
        exact atFirst
      by_cases hi1 : i.val+1<L
      · have he : next (⟨i.val,hi⟩ : Fin L) = ⟨i.val+1,hi1⟩ := Fin.ext (by simp [next_val, hi1])
        simp only [c, dite_eq_left hi, ite_eq_right hi0, hnext, dite_eq_left hi1, Nat.succ_ne_zero, ite_false]
        rw [← he]
        exact interior ⟨i.val,hi⟩ (by change 0 < i.val; omega) hi1
      · have he : L-1 = i.val := by omega
        simp only [c, dite_eq_left hi, ite_eq_right hi0, hnext, dite_eq_right hi1]
        simpa only [he] using atLast
    · have hnext : (next i).val = 0 := by simp [next_val,show ¬i.val+1<L+1 by omega]
      simp only [c, dite_eq_right hi, hnext, dite_eq_left (show 0 < L by omega), ite_true]
      exact seam

private theorem unchanged_adj {n : Nat} {G : SimpleGraphFin n} {u v x y : Fin n}
    (hx : x ≠ u) (hy : y ≠ u) (h : contractAdj G u v x y = true) : G.adj x y = true := by
  by_cases e : x=y <;> simp_all [contractAdj]

/-- Uncontracting a cycle either preserves its length or inserts the contracted
edge, producing a cycle longer by one which contains that edge. -/
theorem lift_contracted_cycle {n L : Nat} {G : SimpleGraphFin n} {u v : Fin n}
    (huv : G.adj u v = true) (hc : (contractEdge G u v).HasCycleOfLen L) :
    G.HasCycleOfLen L ∨ HasEdgeCycle G u v (L+1) := by
  obtain ⟨hl, c, hinj, hedge⟩ := hc
  let xs := contractVerts v
  have nd : xs.Nodup := (List.nodup_finRange n).erase v
  have getInj : Function.Injective xs.get := fun _ _ e => Fin.ext (nd.getElem_inj.mp e)
  have not_v (i : Fin xs.length) : xs.get i ≠ v :=
    ((List.nodup_finRange n).mem_erase_iff.mp (List.get_mem xs i)).1
  have huvne : u ≠ v := by rintro rfl; simp [G.loopless] at huv
  by_cases hit : ∃ a, xs.get (c a) = u
  · obtain ⟨a, ha⟩ := hit
    obtain ⟨g, gi, ga, gz⟩ := rotate_to_first (contractEdge G u v) a c hinj hedge
    let p := xs.get ∘ g
    have pi : Function.Injective p := fun _ _ e => gi (getInj e)
    let z : Fin L := ⟨0,by omega⟩
    let first : Fin L := ⟨1,by omega⟩
    let last : Fin L := ⟨L-1,by omega⟩
    have pz : p z = u := (congrArg xs.get gz).trans ha
    have outside (i : Fin L) (hi : 0 < i.val) : p i ≠ u ∧ p i ≠ v := by
      refine ⟨fun e => ?_, not_v _⟩
      have he := congrArg Fin.val (pi (e.trans pz.symm))
      change i.val=0 at he
      omega
    have hadj (i : Fin L) : contractAdj G u v (p i) (p (next i)) = true := ga i
    have interior (i : Fin L) (hi : 0 < i.val) (hj : i.val+1 < L) :
        G.adj (p i) (p (next i)) = true := by
      apply unchanged_adj (outside i hi).1 _ (hadj i)
      exact (outside _ (by simp [next_val,hj])).1
    have nfirst := (outside first (by change 0 < 1; decide)).1
    have nlast := (outside last (by change 0 < L-1; omega)).1
    have hf := hadj z
    have ez : next z = first := Fin.ext (by simp [next_val,z,first]; omega)
    rw [ez,pz] at hf
    have hfirst : G.adj u (p first) = true ∨ G.adj v (p first) = true := by
      simpa [contractAdj,nfirst,nfirst.symm] using hf
    have he := hadj last
    have el : next last = z := Fin.ext (by simp [next_val,last,z]; omega)
    rw [el,pz] at he
    have hlast : G.adj (p last) u = true ∨ G.adj (p last) v = true := by
      simpa [contractAdj,nlast] using he
    rcases hfirst with hf | hf <;> rcases hlast with he | he
    · exact Or.inl (close_same hl p pi interior u (fun i hi => (outside i hi).1) hf he)
    · exact Or.inr (close_split hl p pi interior u v huvne outside hf he ((G.symm _ _).trans huv))
    · obtain ⟨hlen, f, fi, fa, ff⟩ := close_split hl p pi interior v u huvne.symm
        (fun i hi => (outside i hi).symm) hf he huv
      exact Or.inr ⟨hlen, f, fi, fa, ff.symm⟩
    · exact Or.inl (close_same hl p pi interior v (fun i hi => (outside i hi).2) hf he)
  · refine Or.inl ⟨hl, xs.get ∘ c, fun _ _ e => hinj (getInj e), ?_⟩
    intro i
    exact unchanged_adj (fun e => hit ⟨i,e⟩) (fun e => hit ⟨next i,e⟩) (hedge i)

private theorem triangle_edge_cycle {n : Nat} {G : SimpleGraphFin n} {u v x : Fin n}
    (huv : G.adj u v = true) (hu : G.adj u x = true) (hv : G.adj v x = true) :
    HasEdgeCycle G u v 3 := by
  have ne {a b : Fin n} (h : G.adj a b = true) : a ≠ b := by
    rintro rfl
    simp [G.loopless] at h
  let xs := [u,x,v]
  have nd : xs.Nodup := by simp [xs,ne hu,ne huv,(ne hv).symm]
  let c : Fin 3 → Fin n := xs.get
  refine ⟨by decide, c, fun _ _ e => Fin.ext (nd.getElem_inj.mp e), ?_, Or.inl ⟨rfl,rfl⟩⟩
  intro i
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by
    have h := i.isLt
    change i.val < 3 at h
    have t : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    exact t.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext)
  rcases cases3 with rfl | rfl | rfl
  · exact hu
  · exact (G.symm _ _).trans hv
  · exact (G.symm _ _).trans huv

/-- Every edge of a minimum-order counterexample lies on a cycle of length one
more than a power of two. A triangle supplies exponent one. -/
theorem edge_on_power_succ_cycle {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ w, 3 ≤ G.degree w)
    {u v : Fin n} (huv : G.adj u v = true) :
    ∃ k : Nat, HasEdgeCycle G u v (2 ^ k + 1) := by
  by_cases ht : ∃ x, G.adj u x = true ∧ G.adj v x = true
  · obtain ⟨x, hu, hv⟩ := ht
    exact ⟨1, triangle_edge_cycle huv hu hv⟩
  · have htri (w : Fin n) (hu : G.adj u w = true) : G.adj v w = false := by
      cases hv : G.adj v w
      · rfl
      · exact (ht ⟨w,hu,hv⟩).elim
    have hl : (contractVerts v).length = n-1 := by simp [contractVerts]
    have ne : u ≠ v := by rintro rfl; simp [G.loopless] at huv
    have hpos : 0 < (contractVerts v).length :=
      List.length_pos_of_mem ((List.nodup_finRange n).mem_erase_iff.mpr ⟨ne, List.mem_finRange _⟩)
    obtain ⟨k, hc⟩ := hsmall _ (by omega) (contractEdge G u v) hpos
      (minDegree_contractEdge_of_no_triangle G u v huv htri hdeg)
    rcases lift_contracted_cycle huv hc with hc | hc
    · exact (hno ⟨k,hc⟩).elim
    · exact ⟨k, hc⟩

end EdgeContraction
end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- If the distinguished cycle edge crosses a Boolean cut, the remainder of the
cycle supplies a second edge across the same cut, also oriented from true to false. -/
theorem HasEdgeCycle.another_crossing {n L : Nat} {G : SimpleGraphFin n} {u v : Fin n}
    (hc : HasEdgeCycle G u v L) (side : Fin n → Bool) (hu : side u = true)
    (hv : side v = false) :
    ∃ x y, side x = true ∧ side y = false ∧ G.adj x y = true ∧ ¬(x = u ∧ y = v) := by
  obtain ⟨hl,c,inj,adj,seam⟩ := hc
  let z : Fin L := ⟨0,by omega⟩
  let last : Fin L := ⟨L-1,by omega⟩
  have hends : side (c z) ≠ side (c last) := by
    rcases seam with hs | hs <;> change c z = _ ∧ c last = _ at hs <;> simp [hs.1,hs.2,hu,hv]
  have hit : ∃ i : Fin L, i.val+1<L ∧ side (c i) ≠ side (c (EdgeContraction.next i)) := by
    apply Classical.byContradiction
    intro hnone
    have const (t : Nat) (ht : t<L) : side (c ⟨t,ht⟩) = side (c z) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        let i : Fin L := ⟨t,by omega⟩
        have he : side (c i) = side (c (EdgeContraction.next i)) :=
          Classical.byContradiction fun h => hnone ⟨i,ht,h⟩
        have hx : EdgeContraction.next i = ⟨t+1,ht⟩ :=
          Fin.ext (by simp [EdgeContraction.next_val,i,ht])
        rw [hx] at he
        exact he.symm.trans (ih (by omega))
    exact hends (const (L-1) (by omega)).symm
  obtain ⟨i,hi,hside⟩ := hit
  let j := EdgeContraction.next i
  have hj : j.val = i.val + 1 := by simp [j,EdgeContraction.next_val,hi]
  have other : ¬ ((c i = c z ∧ c j = c last) ∨ (c i = c last ∧ c j = c z)) := by
    rintro (⟨e,f⟩ | ⟨e,f⟩)
    · have h₁ := congrArg Fin.val (inj e)
      have h₂ := congrArg Fin.val (inj f)
      change i.val=0 at h₁
      change j.val=L-1 at h₂
      omega
    · have h := congrArg Fin.val (inj f)
      change j.val=0 at h
      omega
  have sep : ¬ ((c i = u ∧ c j = v) ∨ (c i = v ∧ c j = u)) := by
    change (c z = u ∧ c last = v) ∨ (c z = v ∧ c last = u) at seam
    grind
  change side (c i) ≠ side (c j) at hside
  have e : G.adj (c i) (c j) = true := adj i
  cases a : side (c i) <;> cases b : side (c j) <;> simp_all only [not_true_eq_false,ne_eq]
  · exact ⟨c j,c i,b,a,(G.symm _ _).trans e,fun h => sep (.inr h.symm)⟩
  · exact ⟨c i,c j,a,b,e,fun h => sep (.inl h)⟩

/-- A nonempty edge cut of a minimum-order counterexample cannot consist of one edge. -/
theorem another_crossing_of_minimal_order {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ w, 3 ≤ G.degree w)
    (side : Fin n → Bool) {u v : Fin n} (hu : side u = true) (hv : side v = false)
    (huv : G.adj u v = true) :
    ∃ x y, side x = true ∧ side y = false ∧ G.adj x y = true ∧ ¬(x = u ∧ y = v) := by
  obtain ⟨_, hc⟩ := EdgeContraction.edge_on_power_succ_cycle G hsmall hno hdeg huv
  exact hc.another_crossing side hu hv

private theorem two_neighbors_on_attached_side {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ w, 3 ≤ G.degree w)
    (side : Fin n → Bool) (a : Fin n) (ha : side a = false)
    (hpos : 0 < ((List.finRange n).filter side).countP (G.adj a))
    (honly : ∀ x y, side x = true → side y = false → G.adj x y = true → y = a) :
    2 ≤ ((List.finRange n).filter side).countP (G.adj a) := by
  obtain ⟨x,hx,hax⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨y,b,hy,hb,hyb,hd⟩ := another_crossing_of_minimal_order G hsmall hno hdeg side
    (List.mem_filter.mp hx).2 ha ((G.symm _ _).trans hax)
  have he := honly y b hy hb hyb
  subst b
  have hxy : x ≠ y := fun e => hd ⟨e.symm,rfl⟩
  have hn : [x,y].Nodup := by simp [hxy]
  have hs : [x,y] ⊆ ((List.finRange n).filter side).filter (G.adj a) := by
    intro i hi
    rcases (by simpa using hi : i=x ∨ i=y) with rfl | rfl
    · exact List.mem_filter.mpr ⟨hx,hax⟩
    · exact List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨List.mem_finRange _,hy⟩,(G.symm _ _).trans hyb⟩
  simpa [List.countP_eq_length_filter] using hn.length_le_of_subset hs

/-- A vertex separating two nonempty sides in a minimum-order counterexample
has degree four, exactly two neighbors on each side. -/
theorem cut_vertex_two_on_each_side {n : Nat} (G : SimpleGraphFin n)
    (hsmall : ∀ m, m < n → ∀ H : SimpleGraphFin m, 0 < m →
      (∀ u, 3 ≤ H.degree u) → ∃ k, H.HasCycleOfLen (2 ^ k))
    (hno : ¬ ∃ k, G.HasCycleOfLen (2 ^ k)) (hdeg : ∀ w, 3 ≤ G.degree w)
    (side : Fin n → Bool) (a : Fin n) (ha : side a = false)
    (hin : ∃ x, side x = true) (hout : ∃ y, y ≠ a ∧ side y = false)
    (honly : ∀ x y, side x = true → side y = false → G.adj x y = true → y = a) :
    ((List.finRange n).filter side).countP (G.adj a) = 2 ∧
    ((List.finRange n).filter (fun v => !side v)).countP (G.adj a) = 2 ∧ G.degree a = 4 := by
  obtain ⟨upper₁,upper₂,_⟩ := cut_vertex_degree_bound G hsmall hno hdeg side a ha hin hout honly
  have he : G.degree a = ((List.finRange n).filter side).countP (G.adj a) +
      ((List.finRange n).filter (fun v => !side v)).countP (G.adj a) :=
    List.countP_eq_countP_filter_add _ _ _
  have hm := hdeg a
  have lower₁ := two_neighbors_on_attached_side G hsmall hno hdeg side a ha (by omega) honly
  let other (x : Fin n) := (!side x) && decide (x ≠ a)
  have eqcount : ((List.finRange n).filter other).countP (G.adj a) =
      ((List.finRange n).filter (fun v => !side v)).countP (G.adj a) := by
    rw [List.countP_filter,List.countP_filter]
    apply List.countP_congr
    intro x _
    by_cases hx : x=a
    · subst x; simp [G.loopless]
    · simp [other,hx]
  have lower₂ := two_neighbors_on_attached_side G hsmall hno hdeg other a (by simp [other])
    (by omega) (by
      intro x y hx hy hxy
      by_cases e : y = a
      · exact e
      · have sy : side y = true := by
          cases sy : side y <;> simp_all [other]
        have sx : side x = false := by simpa using (Bool.and_eq_true_iff.mp hx).1
        have xne : x ≠ a := of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2
        exact (xne (honly y x sy sx ((G.symm _ _).trans hxy))).elim)
  omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- Every edge changes the Boolean color. -/
def IsBipartite {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∃ color : Fin n → Bool, ∀ x y, G.adj x y = true → color y = !color x

theorem IsBipartite.cycle_even {n L : Nat} {G : SimpleGraphFin n} (hg : IsBipartite G)
    (cycle : G.HasCycleOfLen L) : L % 2 = 0 := by
  obtain ⟨color, hcolor⟩ := hg
  obtain ⟨hl, c, _, ha⟩ := cycle
  let f (i : Nat) := color (c ⟨i%L, Nat.mod_lt _ (by omega)⟩)
  have step (i : Nat) (hi : i < L) : f (i+1) = !(f i) := by
    have h := hcolor _ _ (ha ⟨i,hi⟩)
    simpa [f, Nat.mod_eq_of_lt hi] using h
  have ev (j : Nat) (hj : 2*j ≤ L) : f (2*j) = f 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he : 2*(j+1) = (2*j+1)+1 := by omega
      rw [he, step (2*j+1) (by omega), step (2*j) (by omega), Bool.not_not, ih (by omega)]
  apply Classical.byContradiction
  intro hodd
  have he : 2*(L/2)+1 = L := by omega
  have alt := step (2*(L/2)) (by omega)
  rw [ev _ (by omega), he] at alt
  have closed : f L = f 0 := by simp [f]
  rw [closed] at alt
  cases h : f 0 <;> simp [h] at alt

theorem MinimalCounterexample.nonbipartite {n : Nat} {G : SimpleGraphFin n}
    (hG : MinimalCounterexample G) : ¬ IsBipartite G := by
  intro coloring
  let v : Fin n := ⟨0,hG.nonempty⟩
  obtain ⟨u, huv, _⟩ := exists_cubic_neighbor_of_minimal_order G hG.smaller_hasPower
    hG.noPower hG.minDegree v
  obtain ⟨k, hcycle⟩ := EdgeContraction.edge_on_power_succ_cycle G hG.smaller_hasPower
    hG.noPower hG.minDegree huv
  have hc := hcycle.hasCycle
  have even := coloring.cycle_even hc
  cases k with
  | zero => have hl := hc.1; simp at hl
  | succ j => rw [Nat.pow_succ] at even; omega

/-- It suffices to settle the conjecture on the nonbipartite graphs. -/
theorem conjecture_iff_nonbipartite :
    ErdosGyarfasConjecture ↔
      ∀ n, ∀ G : SimpleGraphFin n, 0 < n → (∀ v, 3 ≤ G.degree v) → ¬ IsBipartite G →
        ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  constructor
  · intro h n G hn hd _
    exact h n G hn hd
  · intro h
    apply Classical.byContradiction
    intro hno
    obtain ⟨n,G,hG⟩ := exists_minimalCounterexample hno
    exact hG.noPower (h n G hG.nonempty hG.minDegree hG.nonbipartite)

end ErdosGyarfas.Structural

/-! ## Two-degenerate graphs and peeling -/

namespace ErdosGyarfas.Structural

/-- Every nonempty induced subgraph has a vertex of degree at most two. -/
def TwoDegenerate {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∀ xs : List (Fin n), xs.Nodup → 0 < xs.length →
    ∃ i : Fin xs.length, xs.countP (G.adj (xs.get i)) ≤ 2

/-- Insert the vertices from left to right, joining each to at most two earlier vertices. -/
inductive TwoOrder {n : Nat} (G : SimpleGraphFin n) : List (Fin n) → Prop where
  | nil : TwoOrder G []
  | snoc {xs v} (old : TwoOrder G xs) (bound : xs.countP (G.adj v) ≤ 2) :
    TwoOrder G (xs ++ [v])

theorem TwoDegenerate.orderSubset {n : Nat} {G : SimpleGraphFin n} (hd : TwoDegenerate G)
    (xs : List (Fin n)) (hn : xs.Nodup) : ∃ ys, ys.Perm xs ∧ TwoOrder G ys := by
  suffices useLen : ∀ k (ws : List (Fin n)), ws.length = k → ws.Nodup →
      ∃ ys, ys.Perm ws ∧ TwoOrder G ys from useLen _ xs rfl hn
  intro k
  induction k with
  | zero =>
    intro ws hl _
    obtain rfl : ws = [] := List.length_eq_zero_iff.mp hl
    exact ⟨[], List.Perm.refl _, .nil⟩
  | succ k ih =>
    intro ws hlen hnd
    obtain ⟨i, hi⟩ := hd ws hnd (by omega)
    let v := ws.get i
    have hm : v ∈ ws := List.get_mem ..
    obtain ⟨ys, hp, ho⟩ := ih (ws.erase v) (by simp [List.length_erase_of_mem hm, hlen]) (hnd.erase v)
    have he := List.perm_cons_erase hm
    have degree := he.countP_eq (G.adj v)
    simp [G.loopless] at degree
    have bound : ys.countP (G.adj v) ≤ 2 := by
      rw [hp.countP_eq, ← degree]
      exact hi
    exact ⟨ys ++ [v], (List.perm_append_comm.trans ((hp.cons v).trans he.symm)), .snoc ho bound⟩

theorem exists_twoOrder {n : Nat} {G : SimpleGraphFin n} (hd : TwoDegenerate G) :
    ∃ xs, xs.Perm (List.finRange n) ∧ TwoOrder G xs :=
  hd.orderSubset _ (List.nodup_finRange n)

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

theorem TwoDegenerate.induced {n : Nat} {G : SimpleGraphFin n} (deg : TwoDegenerate G)
    (xs : List (Fin n)) (distinct : xs.Nodup) : TwoDegenerate (inducedOnList G xs) := by
  intro ys hy hpos
  let zs := ys.map xs.get
  have hinj : Function.Injective xs.get := fun _ _ e => Fin.ext (distinct.getElem_inj.mp e)
  have hz : zs.Nodup := List.pairwise_map.mpr (hy.imp (fun ne eq => ne (hinj eq)))
  obtain ⟨i, hi⟩ := deg zs hz (by simpa [zs] using hpos)
  let j : Fin ys.length := ⟨i.val, by simpa [zs] using i.isLt⟩
  refine ⟨j, ?_⟩
  have e : zs.get i = xs.get (ys.get j) := by simp [zs, j, List.get_eq_getElem]
  rw [e] at hi
  simpa [zs, List.countP_map, inducedOnList, Function.comp_def] using hi

/-- Peeling preserves both forbidden lengths and degeneracy in the last t vertices. -/
theorem degree_sum_bound_from_c4c8free_base {m t B : Nat} (G : SimpleGraphFin m)
    (hd : TwoDegenerate G) (h4 : ¬ G.HasCycleOfLen 4) (h8 : ¬ G.HasCycleOfLen 8) (ht : t ≤ m)
    (base : ∀ H : SimpleGraphFin t, TwoDegenerate H → (¬ H.HasCycleOfLen 4) →
      (¬ H.HasCycleOfLen 8) → ((List.finRange t).map H.degree).sum ≤ B) :
    ((List.finRange m).map G.degree).sum ≤ B + 4*(m-t) := by
  suffices aux : ∀ k (xs : List (Fin m)), xs.length = t+k → xs.Nodup →
      incidences G xs xs ≤ B + 4*k by
    exact aux (m-t) (List.finRange m) (by simp; omega) (List.nodup_finRange m)
  intro k
  induction k with
  | zero =>
    intro xs he hx
    simp only [Nat.add_zero] at he
    subst t
    have bound := base (inducedOnList G xs) (hd.induced xs hx)
      (fun hc => h4 (lift_inducedOnList_cycle G xs hx hc))
      (fun hc => h8 (lift_inducedOnList_cycle G xs hx hc))
    simpa only [degree_sum_inducedOnList, Nat.mul_zero, Nat.add_zero] using bound
  | succ k ih =>
    intro xs he hx
    obtain ⟨i, hi⟩ := hd xs hx (by omega)
    let a := xs.get i
    have ha : a ∈ xs := List.get_mem .. 
    have hl : (xs.erase a).length = t+k := by simp [List.length_erase_of_mem ha, he]
    have small := ih _ hl (hx.erase a)
    have rem := incidences_erase_vertex G xs ha
    change xs.countP (G.adj a) ≤ 2 at hi
    omega

/-- The high-link graph inherits the four- and eight-cycle prohibitions through doubling. -/
theorem MinimalCounterexample.high_links_from_c4c8free_base {n t B : Nat} {G : SimpleGraphFin n}
    (hG : MinimalCounterexample G) (ht : t ≤ (noncubicVertices G).length)
    (base : ∀ H : SimpleGraphFin t, TwoDegenerate H → (¬ H.HasCycleOfLen 4) →
      (¬ H.HasCycleOfLen 8) → ((List.finRange t).map H.degree).sum ≤ B) :
    2*(twoHighCubicVertices G).length ≤ B + 4*((noncubicVertices G).length-t) := by
  let p := highVertexLinks G
  let F := p.graph
  have hu : UniqueCommon G := fun hab hax hbx hay hby =>
    common_neighbor_unique_of_no_four hG.no_four hab hax hbx hay hby
  let s := p.subdivision hu
  have hf4 : ¬ F.HasCycleOfLen 4 := fun c => hG.noPower ⟨3, s.liftCycle c⟩
  have hf8 : ¬ F.HasCycleOfLen 8 := fun c => hG.noPower ⟨4, s.liftCycle c⟩
  have low : TwoDegenerate F := by
    intro xs hx hp
    obtain ⟨i, hi⟩ := s.base_two_degenerate hG.smaller_hasPower (fun k hc => hG.noPower ⟨k,hc⟩)
      (inducedOnList F xs) hp xs.get (fun _ _ e => Fin.ext (hx.getElem_inj.mp e)) (fun _ _ h => h)
    rw [degree_inducedOnList] at hi
    exact ⟨i, by omega⟩
  exact Nat.le_trans (p.two_mul_links_le_degree_sum hu)
    (degree_sum_bound_from_c4c8free_base F low hf4 hf8 ht base)

/-- Deleting a distinguished vertex allows a dense host to be tested using a
two-degenerate remainder, independently of global minimality. -/
theorem smallCore_bound_after_vertex {n t B : Nat} (G : SimpleGraphFin n) (v : Fin n)
    (hd : TwoDegenerate (inducedOnList G ((List.finRange n).erase v)))
    (h4 : ¬ G.HasCycleOfLen 4) (h8 : ¬ G.HasCycleOfLen 8) (ht : t+1 ≤ n)
    (base : ∀ H : SimpleGraphFin t, TwoDegenerate H → (¬ H.HasCycleOfLen 4) →
      (¬ H.HasCycleOfLen 8) → ((List.finRange t).map H.degree).sum ≤ B) :
    ((List.finRange n).map G.degree).sum ≤ 2*G.degree v + B + 4*(n-1-t) := by
  let all := List.finRange n
  let xs := all.erase v
  let F := inducedOnList G xs
  have hv : v ∈ all := List.mem_finRange _
  have hl : xs.length = n-1 := by simp [xs, all]
  have hx : xs.Nodup := (List.nodup_finRange n).erase v
  have cap := degree_sum_bound_from_c4c8free_base F hd
    (fun c => h4 (lift_inducedOnList_cycle G xs hx c))
    (fun c => h8 (lift_inducedOnList_cycle G xs hx c))
    (show t ≤ xs.length by omega) base
  rw [degree_sum_inducedOnList, hl] at cap
  have he := incidences_erase_vertex G all hv
  change incidences G all all = 2 * G.degree v + incidences G xs xs at he
  change incidences G all all ≤ _
  omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- Interpret a cyclic vertex-list certificate directly in the pinned cycle predicate. -/
theorem hasCycleOfLen_of_vertexList {n : Nat} (G : SimpleGraphFin n) (vs : List (Fin n))
    (nd : vs.Nodup) (hl : 3 ≤ vs.length)
    (step : ∀ i : Fin vs.length, G.adj (vs.get i)
      (vs.get ⟨(i.val+1)%vs.length, Nat.mod_lt _ (by omega)⟩) = true) :
    G.HasCycleOfLen vs.length :=
  ⟨hl, vs.get, fun _ _ e => Fin.ext (nd.getElem_inj.mp e), step⟩

end ErdosGyarfas.Structural


/-! ## Nine-vertex square and octagon certificate -/

namespace ErdosGyarfas.Structural

/-- Upper-triangle count among the first six vertices of a nine-vertex ordering. -/
def nineInnerEdges {n : Nat} (G : SimpleGraphFin n) (p : Fin 9 → Fin n) : Nat :=
  ((List.finRange 6).map fun j => (List.finRange j.val).countP fun i =>
    G.adj (p ⟨i.val, by omega⟩) (p ⟨j.val, by omega⟩)).sum

/-- The indexed vertex has two distinct earlier neighbors. -/
def nineTwoEarlier {n : Nat} (G : SimpleGraphFin n) (p : Fin 9 → Fin n) (v : Fin 9) : Prop :=
  ∃ i j : Fin 9, i < j ∧ j < v ∧ G.adj (p i) (p v) = true ∧ G.adj (p j) (p v) = true

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural.NineCertificate

def baseWords : Array Nat := #[1259, 1269, 3441, 3875]

private def baseKeys : Nat := 0xfc09f80bf00fd10fa11f407e507c88f905f183e287c44f843f04be067a44f419e81bd02f950f231e44bc88f8e0f151e28bc50f682ec25d81bb01f588ea31d433a84f4e0e8e1d193a30f2c1e507c91790cf213e41bc81f8e0f189e2a3c467889f10de20fc387854f0a3e0e3c19781cf027de03b887702ee03db11b5436546c8cd915b1c362a6c52d685ac0f5236a2ad447a83b503e9c2d315a54b48d6913d1c5a2ab451e88ed10fa1cb42b683ad02f9e13382e686cc69989730b6607cb8996332aa651cca1b9393256648ec8e9919722b6447c879903f1e263c2c7838e331c36385c6a58d1b1a1e319c6278c37183e2e1c58b8b0f15562a3c51d8a1f13a6265c4ad891f11e623ac47388db11ae22ec457889f10ee21bc42f883f0c7618dc2ad854f08ee11bc22f843f072e0e3c15d82af053e08fc0ed81d7033e057be037a0af225d21ba237426e515c92b9157192e2a5c4cb6916c26d645a8ab499683ad06d958b25564a6c8d5919b1d162aac54d89ab13361b2c2e582eb03b5e42b88d6d0ad255952b0b5613ab3154d2a98d51caa3353c2a59549aa8e951c6a2e5459a86d506e9e853c8a7834e629c95391a6b14d329a4d319a6274c36983d29aa5274972926d21da437485e907d1e1a3a347268d551a9a33546668ba5171a2b9456689e513aa27344da89ad12ea257449e88ed11ba22f443e878d0e9a17542e6855d09ba0f941e683ad05d9f413d82790cea29cc93896711cda89ae134c6694ccb4996532b26554c7498e531b26354c3598572f825e44bc297512e8a5d0cb2996472ba25664aca95552a8e5474a8794d9293a5174a2b944f283e4f149d2939526aa4d4c99a933325ca4ad493a927324ae48dc8f491e523b247548bc917522e645b48b5915d22ae453c89d9137225e447c87c90f521da43747e08fa11f123b847648ec31cc6392c6f08da91b4a35946968ce9199632b46478c6d18d6313c6178bc917522e645ac8b3915d22b8c55c8ab314f229cc5358a3b13d227944ec89d512f225d44b6895d11f223d447988ed11d6237446b88cf117622dc457889f0f861e943cc86730c9e15d429784f9093e0d7419d82ed056e07ac0eb7c42f849f063d217a24f431e50bc927918f185e293c4c74d0e985d2c3a527498e919d22b96272c2e561ca939517298e519c7438e271c2e349c68b8cc718adac1b50b6986d24da31b4336836b48d685acc35926b18d625ac334f069c8d385a6934cc6992d30d97832e865c2cb4996632c56586cae195932b16546ca4d943b27864d8c9a5932b24d648ec8e5913b1e463c4c7858e931d16398c7258d631a9634cc6958ccb18d62e4c5c58b3316362b2c54d89cb12761e4c3c587630e961cac38d869b0cd6172c29d83cb0675e60bca1790af125e18bc15781ada85b42b6516c92d8c5b14b6156b82d615aa8b5496a62d4a5a86adc15b0ab5856a4ad315a32b435670acc9598ab235626ac1d53c2a5c54b4a9595272a475474a85d4f129e153a8a7494e8a9cc5394a6a94ce299a532ca6554c7297252e2a58d4ae295a52aca54d4a7293a522ea3c9478a8ea51c6a355469a8ba512ea1e942ba7a84f429e613c9278c4f0c9e1539c272c4e529c95386a7074d709a7134d26964d1c9a1d31e260f4bc897852ea25d24b9897292e4a5ac4b5296952ce259a4b2c96392c6a5744ab895692ab254e4a9694f1287a4f449d893a5272a4cd499692f1247a47c489e8f851e923cc46728c9d15d229744f8893d0d7219d42ec856d07aa0eb3e487c88f909f123e227c30f849ea23d427a50f491e913d187a28f321e613ca87948f261e4a3c926d90db09b5836a46d30da49b4636586ca4d931b2536326c34d741ae135a86b48d661aca358a6aa8d4e1a9a352c6a54d471a6c34d26994d2e1a5a34ac6938d269a2e343a6598cae195a32b26558ca7192e323a63b0c7518e931ca6354c6698ae313a61b8c2e97a22f425e60bc917912f185e18b9917312e4c5c8cb8c97132de05b84b6a16d22d985b28b6196b22d625a8cb4e169a2d2c5a4cb4716742cb85968b2b164e2c9658d8b0d95a62b385668acc95962b1c54d8a8d94f429e453c4a7194d3299652d8a4d947628b64f849e913cc26724c9c95d129724f8493c8d7119d22ec456c87a90eb1f503e887d08f921f223e307c28f701ec83d847a90f4c1e923d0c7990f311e583ca47928f231e263c347590eb11d543a8c74a8e931ce839b07348e651c9a392c71a8e2b1b5836a86d48da51b2a36346ba0d721ae2358c6a98d4b1a6a34ac65a8cab18ea31ac5f08bd217982ce45938aba152e29f052789ae133a25d84ad88f511d61f843e907cc0e721c9c35d06970cf8193c2d7059d0aec156c27a84eb

private def baseValues : Nat := 0xd43428cd035292a3140d58518c50388d0e2340e2a4b88503aa16621411a34468d039514e1140ec45a845046a931a1411d45464504ad17111415a8616850571189914163463445088d50d1b130354446b4b425063a92d41428e948715099b12c29418ab4c615119a92e21438a9486a505ab12c454286b4b8150e1a931a1446a9488ea2d0b1303a8c42b4b42c223a92d4a0a8e84872a298b12c2b088ab4c62a318a92e2a0b8a8486ac21ab12c4a8a82b4b82a2e0a931aa0c6a84195a4c89522b89942c88ad4611b210d69421d4d0e2850ae34352046b9462931d0b06c69a22548762458b221d51066c940e93150f35852066a8d622858aa12969c215508e92d5132c551086b8ba14621aa2c589182b8ba22660aa14c6a221d4585a8c85522569322c4c15a508ad2d51108e94b560463a121d89162c48754419b12c551086b4c742518a52e54138684b162460ad2e50938294c750519a1063a8b42548b1a688b222a7182ac842ea310753446a222b8d09c80aae51d054741c1ae26509521ca8a62c909594cd132c2b088ab8ba84622a621ab086ac9415950d0f35a1206a98d702898a612b29c40d4b12a2a0ae2ec09a829852e2850751632a340d418d50d19522c4da06c88aa3642b210b54445d4d113881ae3428e10ab9474851d2306b5184655094b4c53321c54266c8b0a5062ae2ea8198a8886a505ab22c454286b8bb106a1a25052d414bcd6a085aa235c42266884ad17111514b52045d458d18d115614342acc185292ab10615851ac4210d51518d650941ae2595050ab85843a8d4235942c22b89654a0aae06035a54871a438a9423a90d4a118e898a4d702e115a5488d655110ae15956046b8180ba8d41c6911aa888ea427282a3a274155c0780b54545c69113a818ea428e90a3a274855c23684342b0b1a1292ac0c685851b031a22506c6968c142b195a22c22c6968ca0ab18634293630b68d110b195a36046c618d50558c1e354856323650b08ae29954442b86650941ae29956046b8268c142b199a3282ac624e1143951938682e542654142ae1995282ab82688941b1a9a36046c62519144751939484e522688b08b1a9a34442c66519a0c7509474851d2222c69a22c48ae2650b122b51846c4ca1a708a92ea1188a94baa0662a12e851886a4cac2710a52ec41a8684ba22660a92ec09a8294cad0711a105ca8a6254895a4c8b205d891625488ea2d0b242c65a344cb42c223aa2d51108e98855c40bb2119a8c6154d81a8c8aa3507202ea94ac171507213b084ec94a1970d0b3531204e98d8c28d0a611d29460d4b82a2e0aa2e5093829856628585515c2a260d41715099952254d306c817544199542c2da14cc88d50d1b22d09418ea8b560463a22158d10ec84655119553604e306a8d423843aa52b21c548c84e5053b22e054386a8b9504e1a25282dc14acd4e0853a236342346884751519151595206554571189915622343a8c188a92ea1062a859a84190a506a8d858545662598850ea85642b08aa36162a35889662a0baa0620e93540fa58528662a9622a588a82969d214590ac22a8e66a118aa1990a506a8e66a819aa0933050a5664cca0a9589a8450ec466a1a0bb10a1a1a7488966a118aa159aa066a81819a8d6146981aac88aa507282e2a2ac17540781954565469813ac18aa508e90e2a2ac875423681941b135a06c22c4da508e90e2da80d0ec286a1143b115a8292ec086a1a0bb105aa2166c088ea05d881e3a88762236a9118b115aa6066c41662143aa1998a82ea8288874531a942c5115666a9819b1093b086a522888acd11a942e8315626a9118b1194ac87152205a9416a5416ac21a954298d9154c88ab2c2b22227432ac8b5050a3a62d4a0a8e88852b283b22147422ec8b8850e2a62e2a0b8a88468d11a353620e30a98d503883a652961c350d4a43705473546222e88d8988caa211aa4c6854568c81a3515a8616856068d15a30625453a4418b116a910644542a63598150e98985a1456a1591544298e668518a62991544298d85d095621599504e981885655303e9684a1a86a5c0aa621a0aca75031644542a6399b106a9824c894195a93360465628991457119a9484ec22668518a6261ac27508566c41aa6062a1974c0ba531284e1a98c2ad08681d29560c598150e98a665413a609421d10d6a88b14551993a60665426ac21ab08a068d15a31a620eb0a1a9503a83868a961d310da10d0ac2da540ea0e1da14c42c2d6a0343b0a5a8450ec44a620eb0a1e3a50761436a8318b0a5a9414ec046a5213b085ab016ac046ac21ab08623435446650d614358a2a437444652961c350a06a935a1081d45564420ad175110644a8aa235982a2e88985aa0d6a0591624688e668899a22991624688d665093a216175055981644a8aa2399b026a8868852d510be96a0a5a82a5c42a660a0ad1751114c8b0895a9334442566899a0d710a274855c22668899a2259b026a88586b41d4605982a2e88a665093a21a2a0b7442ba538294e0a98d0ad18281d4556445422b3056a88ba0d51893a44625468ab21d508a2a4374447a5462a2e0a9898aca8281aa4d684543435056688d61531894a43705468a961d310a9518a8b83684a4ab035a16146c0da6262b2a0e98d0ad1836a0a4bb025a8682ec406a8859b025a9414ec056a5213b081ab016ac056ac21ab08286a1a5a10a1c46a644288d1ad110a0c6aa21c6885aac851a0b8a941c688caad031a0b52845c688d1ad111a198a96146870aa9831a1952865468711a9911a1a32868c686a1a5a113446a222b4d0e2850ad34352046b4d81a8c8a935852066a4d622858a935a1206a94d8c28d0a535c0a26294d6a085aa135c4226684d8d08d1a10cca8a81d4c15a508ae0cd89181d4c0ea310ae544662343ca62c21caa29d1107298386a2e05532869c22a8a0ec214ae560663342caac4614a6318a8c62a83a626605528571032b8aa1c60caa563063541ccac2710a60e529380d4c742518a60ec29a80d433150a1753054d406b83354421755442e214bcc0d5111ae29894172a8a76045ca20e15438554ca13701aa28394152b8c615119aa5602e314acaae0654a20e95188554a163444ae2a88d912a958c88d52331d4146688cad0711a20e545384543b116a11560a941a9c582ac22a71a818e9113e10ab3428e8427452a39170509d8645ca0a7609c08d12a2c8c854585a5c28512a65ac852885a9d28482a66711144ad19c0a932a0c8c8a8d81a5c2a832a61ac88a981a9d2a086a62711a0cad09d0a186a0c9416a52135846506b51611b08ad46a223a446b8507452e2918c50d586850acd0e2918e82d5828c15458536c213b016a710344aca1c44512b4570a144a999d44482b468c1a8d8136c21ab086a710a4cac21c46832b4170aa0ca989d46086b429486a521a5d42186b08a8872831aa54c195307a888e911aa54c89532395a065681e568895a2355c222748958c88d52274a120a995d44482b4574a821a985d46086b410ca94189d432ac222755418e1153cc0ab302ae3027442ab8a70509ca629ca0a7288a11d08cae31a1446a98388d0e23532a0dc0a9958438c5472ac61a32883a8c62235284aca12b8c6a831aa22ac0da129958588cd4332a61c2a8838a92e2150ea859885583150a9718454d50639835442971a842ea10be10d51518e4589417629176045d828c234588b1c215129698ca1458995d2148296aaca128899a344516346705454a43233425606570d414a586b302aa06674c422a589c54852b22744462a43250ca9502d460743362a14c515386614342acc6a303a8467615310acc61543543864656133609c2151296a8c234588b6c283b0266710344aca5c44512b449510e50d1a541994b0ba8b1285199566085d42a8c0ea119a545894b43b0a0ec099e5650959435616233509d21482969750320aca6c2c2b10668c529580b5c35052962754222ac89c54152b04715214ac8652c295065754062ac11d3108a961754222ac85832a2a8718456952239836246871843a8d423aa119a8c0f458b087629174441d868c2a4d8831c22a328698caa0d8985d2228686aaca829898a3468363428c54558431c342528658cd4158585d3028a866acc42a858a354856322943465443250d19510d460acb162a14e8353824650d3161a155854b82a8c62a318d85292ab11615851ac46540b9432ba8b8295189564481d469510e50d1ea318a8c625610e3151ac298b0a63b0b42c458dc22a3286ab0a62c298a30a93620d9516252d09c42932b09711a0cad01d22286869750861ac25c34252866b0b42c458a31515610d9532254c89c54152b05715214ac81d3028a865754062ac1652d095161754222ac82911aa888da438a9423690d4a118dac28698832c05ab084dac446a8432c0cab102db0346c4432c0d1b110dac15288536b08ca222dac18a98136b0a1a620dac42aa80b6b111aa10d0d19418d54346c223555488e115acc41d10baa2a31435298c42b303aa2a3a0b5288a81d0ccaa3131444e98350d0a33554c0e2159c354c423353150d40e98a9584cca22a0acb12a8c4e8313a22a50d31298c55850ba254c622358c35292a3150d58518c5588550e9518684dd062910e50558e858545662aa80bac42b46b81956098a5462951701544a53652139416a8d03458ca23445163458ca145899ab444a2346444742363a168515a86622343a8c61a8374286aa10eb111d1b1868d8262a318a8c632151616a702344a8b65283942668d03458ca6344516344b110ec0d1ac40bb032b54b821558aa644a1c46b110ec0d1d531888d62aa10eb111a529894a6394b425458dd0548294d742320a8b5ca1172908ae10ab8119d8508e94272a21ca88a3a427604572941ca505d8118e9089582a560a6c642b184672941ca509d8888ea228e829d80a5ca8172a0472a21ca886564295845762063a811d8508e941762223a885886a2e85186869d222910ec2158eaa066b302d1ac461586858a8d62298a6266851701a8ca136521a9486a8d0a4d8c223468363418caa0d898ab460a6342444aca163a16a835a8246c0da161aa858acc4386a61d2a0988a92ea1162a859a846c419b0b0b54b120559aa660a5c4254c0e2159ac458b0b4394a0e5099ec650b1943aa162b310a322a3606a94a6252989c0a932a0db1162c2d0a3429363098d1a0d8d01d0628684d742861a8363a11761087610a3a11ab850ae1428ea21d8889ca42728458e941d85065611959089584656425ca4272846b1942c650a568895a228e845d8425ca8172a0572a21ca881d8428e845762063a816565095941762223a882981aac889a5852866269622a5889b086ac21a6b421a6308ac852885a6b40ca2329ac88a981a6b421a6309ae046b8422c60ab1829b1846c6422c611b1909ae02ab80a6b811ae10944571036391a1c60d8aaa306b501e1ac275086625293a0c617425588662c29aa0c511634458e4688d9162aa8c8ad42385d415660a1ad075182625453a4458b116a91154872035aac4c1b13075488e115aac4c8b1323b1a06c681ec688b1a23a9c22a708aa8c8ad42294b0a54199c14a5282d8cd415858ab508aa3228d50558c123548563218cd095819a52d095162705454a436c4c8b13228d50558c163548563207442a2a0b5d1118a90d9590a5611a3a5076142ae222b8889ca0a728298ea05d88123a88762218e909d811a565095942b1a22c6889ca11729098ea05d88163a88762207602a3a0a5d8118e90995a0656812568195a0595a2256886568895a20a5a1286a1698c2ad085a5c0aa6216b284a2265ad11288d16c2c2b1065ad406a8c12b302aa065ad406a8c16c642b1845ae206b8812b842ae045ae206b8816c681b1a04b1a06c681696a0a5a81a5c42a660698d0ad181aca8298986b460a6341acc42a8586b508aa321b0b42c4586b508aa320ae142b8506b888ae221b1942c6506b888ae220b1a22c6886c688b1a20

def packedAt (xs width i : Nat) : Nat := (xs >>> (width*i)) % (2^width)

private def lookupAux (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    let m := (lo+hi)/2
    let v := packedAt baseKeys 15 m
    if v = w then packedAt baseValues 38 m
    else if w < v then lookupAux w fuel lo m else lookupAux w fuel (m+1) hi

def lookupBase (w : Nat) : Nat := lookupAux w 11 0 900

def layer6 : Nat := 0xd00000000c00001562000001561000001651000001463200001643200000000b00001642000001634200000000a000016320000012610000000009000016150000015640000015631000000008000015610000016510000014632000000007000014610000000006000000005000000004000016310000016231000016240000016150000015640000000003000000002000015610000000001000014631000014621000014610000016410000013621000016321000016310000016231000016210000016140000015640000015630000015620000015610000000000000014630000014620000014610000016410000013620000013610000016320000012610000016230000016140

def layer7 : Nat := 0x12346751012347651000001764300001764200001765100001765000001756400000001900001572000001571000001751000001473200001743200000001800001742000001734215642371000001732000001271017234651000001715012436751000001674312437651000001763200001765100001765000000001700001756300001572000001571000001751000001473200001743215632471000001742000001734200000001600001732000001271017243651000001715000001675115167432000001764300001764215176432000001761000000001515732461000001572000001571000001751000001473200001743200001746100001742000001734200000001400001732000001271017234615000001715000001675100001674315167342000001763215176342000001761015742361000000001300001572000001571000001751000001473200001743200000001200001742000001734200001736100001732000001271017243615000001715000001675000001674200001673200001672000001671000001762016234751016243751000001572000001571000001751000001473200001743216234715000001742000001734216243715000001732000001271000001726000001715000000001100001674200001673200000001000001765100001765000001574000001573100001756200001571000001751000001473200000000f00001471000000000e00000000d00000000c00001731000001723100001724000001715015764231000001674200001673200001764200000000b00001764000001574000001573100000000a000015710000017510000014732000017462000014710174623150151372640151732640000017310000017231000017240000017150000016750000016740000000009000017642000016710000017640000015740000015731000000008000015710000017510000014732164723150000014710000017460164273150164237150000017310000017231000017240000017150142367510000016742000016732000017632000017631000000007000015740000015731000000006000015710000017510000014732151362740000014710174263150000017362151736240000017310000017231000017240000017150000016751000000005000016731000017632000017631000017610000015740000015731000000004000015710000017510000014732151632740000014710174236150151637240000017361000017310000017231000017240000017150157632140000000003156732140000017632000017631000017650000015740000017563000000002000015710175632140000014731000014721000014710000017410000013721000017321000017310000017231000017210000017140157623140000000001000016732156723140000017621000017650000015740000000000000017562000015710175623140000014731000014721000014710000017410000013721000017321000017310000017231000017210000017140000016750000016740156732140156723140000016710000017650000015740165732140165723140000015710000017560000014731000014721000014710000017410000013721000017321000017310000017231000017210000017140000016750000016740000016730000016720000016710000017650000015740000015730000015720000015710000017560000014730000014720000014710000017410000013720000013710000017320000012710000017230000017140

def layer8 : Nat := 0x17865124378510000017843124387510000018732000018751000018750123468510123486510000018643000018642000018651000018650000018564000018573000015820000015810000018510000014832000018432157324810000018420000018342156423810000018320000012810182346510000018150000017864000017851151784320000018743000018742151874320000018710123468510123486510000018643000018642000018651000018650000018564158324710000015820000015810000018510000014832000018432000018471000018420000018342156423810000018320000012810182346510000018150000017865123478510123487510000018743000018742000018751000018750124368510000016843124386510000018632000018651000018650000018574000018563000015820000015810000018510000014832000018432156324810000018420000018342157423810000018320000012810182436510000018150000017863000017851000017843151783420000018732151873420000018710124368510000016843124386510000018632000018651000018650158423710000018563000015820000015810000018510000014832000018432156324810000018420000018342000018371000018320000012810182436510000018150000017864123478510123487510000018743000018742000018751000018750000016851151684320000018643000018642151864320000018610000018574158324610000015820000015810000018510000014832000018432000018461000018420000018342157423810000018320000012810182347510000018150000017861000017851000017843151783420000018732151873420000018710000016851151684320000018643000018642151864320000018610158423710158324610000015820000015810000018510000014832000018432000018461000018420000018342000018371000018320000012810182346150000018150000017863124378510000017843124387510000018732000018751000018750000016851000016843151683420000018632151863420000018610158423610000018573000015820000015810000018510000014832000018432157324810000018420000018342000018361000018320000012810182437510000018150000017861000017851151784320000018743000018742151874320000018710000016851000016843151683420000018632151863420000018610158423610158324710000015820000015810000018510000014832000018432000018471000018420000018342000018361000018320000012810182436150000018150000017865000018765157842310142678310000018762000018751000018750000018675000016842000016832157682310000018651000018650000015840000015831000018562000015810000018510000014832148267510000014810184267510157628310157623810000018310000018231000018240000018150000017862000018765000017842000017832000018762151876240187623150158672310000016842000016832000018672000018651000018650000015840000015831000018562000015810000018510000014832148276510000014810184276510156728310156723810000018310000018231000018240000018150000017862158742310000017842000017832000018742156247810000018740147268510000016842000016832147286510000018651000018650000015840000015831000018562000015810000018510000014832000018472000014810184726510151382740151832740000018310000018231000018240000018150147862310000017850000017840178326510000018742000017810000018740174268510000016842000016832174286510000018651000018650000015840000015831000018562000015810000018510000014832174826510000014810000018470174283150174238150000018310000018231000018240000018150000017862142378510000017842000017832000018732000018731187326510158627310000016842000016832156827310000018651000018650000015840000015831000018562000015810000018510000014832151372840000014810184273150000018372156273810000018310000018231000018240000018150142687310000017851156248710000017831000018732000018731000018710158623710000016842000016832156823710000018651000018650000015840000015831000018562000015810000018510000014832151732840000014810184237150156283710000018371000018310000018231000018240000018150151786240000017851000018764000017831000018762151876240000018710158642310000016842000016832000018642000018671000018640000015840000015831158246710000015810000018510000014832000018462000014810184623150151382640151832640000018310000018231000018240000018150000017862146278510000017842000017832146287510000018751000018750158642310000016842000016832000018642157246810000018640000015840000015831000018572000015810000018510000014832000018462000014810184627510151382640151832640000018310000018231000018240000018150151378640142378510000018764151387640000018732000018731000018760000016850000016840000018673000018642000016810000018640000015840000015831167328510000015810000018510000014832164823150000014810000018460164283150151837640000018310000018231000018240000018150146872310164278510000017842000017832164287510000018751000018750000016850000016840168327510000018642000016810000018640000015840000015831000018572000015810000018510000014832164827510000014810000018460164283150164238150000018310000018231000018240000018150178623150000017850000017840000018763000018762000017810187623150142368510000016842000016832000018632000018631000018670000015840000015831176328510000015810000018510000014832151362840000014810184263150000018362151836240000018310000018231000018240000018150000017862158726310000017842000017832157826310000018751000018750142368510000016842000016832000018632000018631186327510000015840000015831000018572000015810000018510000014832151362840000014810184263150000018362157263810000018310000018231000018240000018150151368740158742310151367840000018763000018742000018761000018740000016851000018674000016831000018632000018631000018610000015840000015831158247610000015810000018510000014832151632840000014810184763150151638240000018361000018310000018231000018240000018150142786310158723610000017842000017832157823610000018751000018750000016851157248610000016831000018632000018631000018610000015840000015831000018572000015810000018510000014832151632840000014810184236150157283610000018361000018310000018231000018240000018150147863210000018765148763210000018763156782310000018741000018740158632140000018674147683210000018632000018631000018650000015840000018563147658210000015810185632140000014831000014821000014810000018410000013821000018321000018310000018231000018210000018140000017865158723140148756310000017832157823140000018721000018750158632140148657210156832140000018632000018631000018650000015840000018563000018572000015810185632140000014831000014821000014810000018410000013821000018321000018310000018231000018210000018140147862310000018765148762310156783210000018762000018741000018740158623140000018674000016832147682310000018621000018650000015840147658310000018562000015810185623140000014831000014821000014810000018410000013821000018321000018310000018231000018210000018140000017865158732140148756210157832140000018732000018731000018750158623140148657310000016832156823140000018621000018650000015840000018573000018562000015810185732140000014831000014821000014810000018410000013821000018321000018310000018231000018210000018140

def quadBank : List (Nat × Nat) := [(45,78352), (51,74512), (30,78112), (325,82448), (387,74768), (198,82208), (5125,86544), (6147,75024), (3078,86304), (593,82704), (649,78864), (216,82224), (9233,86800), (10249,79120), (3096,86320), (17537,87056), (18497,83216), (3264,86336), (610,82720), (778,78880), (360,82480), (9250,86816), (12298,79136), (5160,86576), (17666,87072), (20546,83232), (5440,86592), (17928,87088), (24648,83248), (9792,86848), (676,82721), (788,78881), (432,82481), (10276,86817), (12308,79137), (6192,86577), (18692,87073), (20612,83233), (6528,86593), (18960,87089), (24720,83249), (10880,86849), (21024,87090), (24864,83250), (13056,86850)]

end ErdosGyarfas.Structural.NineCertificate

namespace ErdosGyarfas.Structural.NineCertificate

abbrev Vertex := Fin 9
abbrev VPair := Vertex × Vertex

def slot (i j : Nat) : Nat :=
  let hi := max i j
  hi * (hi-1) / 2 + min i j

def wordAdj (w : Nat) (i j : Vertex) : Bool := (i != j) && w.testBit (slot i.val j.val)

def weight (w : Nat) : Nat := (List.range 15).countP w.testBit

def permVertex (z off : Nat) (i : Vertex) : Vertex :=
  if i.val < 6 then ⟨(z >>> (off+3*i.val)) % 8 % 6, by omega⟩ else i

def perm (z : Nat) := permVertex z 2
def inv (z : Nat) := permVertex z 20

def choices (v : Vertex) : List VPair :=
  (List.finRange 9).flatMap fun j => ((List.finRange 9).filter fun i => decide (i<j ∧ j<v)).map (·,j)

def codeCycle (c : Nat) : List Vertex :=
  (List.range (if c < 2^32 then 4 else 8)).map fun i =>
    ⟨(c >>> (4*i)) % 16 % 9, Nat.mod_lt _ (by decide)⟩

def validCycle (adj : Vertex → Vertex → Bool) (c : List Vertex) : Bool :=
  decide (c.length = 4 ∨ c.length = 8) && decide c.Nodup &&
  (List.finRange c.length).all fun i =>
    adj (c.get i) (c.get ⟨(i.val+1)%c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

end ErdosGyarfas.Structural.NineCertificate

namespace ErdosGyarfas.Structural.NineCertificate

def containsMask (w m : Nat) : Bool := (w &&& m) == m

def repWord (r : Nat) : Nat := baseWords[r]?.getD 0

def represents (w z : Nat) : Bool :=
  (List.finRange 9).all fun i =>
    perm z (inv z i) == i && inv z (perm z i) == i &&
    (List.finRange 9).all fun j =>
      !(wordAdj (repWord (z%4)) i j) || wordAdj w (perm z i) (perm z j)

def covered (w : Nat) : Bool :=
  (quadBank.any fun q => containsMask w q.1) || decide (weight w < 7) || represents w (lookupBase w)

/-- Divide the mask range into a balanced tree of reduction checks. -/
def checkRange (test : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => test lo
  | k+1 => checkRange test lo k && checkRange test (lo + 2^k) k

theorem checkRange_sound {test : Nat → Bool} {k lo i : Nat} (h : checkRange test lo k = true)
    (hl : lo ≤ i) (hr : i < lo+2^k) : test i = true := by
  induction k generalizing lo with
  | zero =>
    simp only [Nat.pow_zero] at hr
    have e : i = lo := by omega
    exact e ▸ h
  | succ k ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.pow_succ] at hr
    by_cases e : i < lo+2^k
    · exact ih ha hl e
    · exact ih hb (by omega) (by omega)

def linkAdj (v : Vertex) (q : VPair) (i j : Vertex) : Bool :=
  (i == v && (j == q.1 || j == q.2)) || (j == v && (i == q.1 || i == q.2))

def insertPair (adj : Vertex → Vertex → Bool) (v : Vertex) (q : VPair) (i j : Vertex) : Bool :=
  adj i j || linkAdj v q i j

def transition (table : Nat) (width tag : Nat) (q : VPair) : Nat :=
  packedAt table 36 (tag*width + slot q.1.val q.2.val)

def check8 (adj : Vertex → Vertex → Bool) (tag : Nat) : Bool :=
  (choices 8).all fun q =>
    validCycle (insertPair adj 8 q) (codeCycle (transition layer8 28 tag q))

def check7 (adj : Vertex → Vertex → Bool) (tag : Nat) : Bool :=
  (choices 7).all fun q =>
    let adj' := insertPair adj 7 q
    let out := transition layer7 21 tag q
    if out < 65536 then check8 adj' out else validCycle adj' (codeCycle out)

def check6 (r : Nat) : Bool :=
  (choices 6).all fun q =>
    let adj' := insertPair (wordAdj (repWord r)) 6 q
    let out := transition layer6 15 r q
    if out < 65536 then check7 adj' out else validCycle adj' (codeCycle out)

end ErdosGyarfas.Structural.NineCertificate

namespace ErdosGyarfas.Structural.NineCertificate

private theorem checkRange_merge {test : Nat → Bool} {lo k : Nat}
    (h1 : checkRange test lo k = true) (h2 : checkRange test (lo + 2^k) k = true) :
    checkRange test lo (k + 1) = true := by
  simp [checkRange, h1, h2]

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private theorem base_00 : checkRange covered 0 10 = true := by decide
private theorem base_01 : checkRange covered 1024 10 = true := by decide
private theorem base_02 : checkRange covered 2048 10 = true := by decide
private theorem base_03 : checkRange covered 3072 10 = true := by decide
private theorem base_04 : checkRange covered 4096 10 = true := by decide
private theorem base_05 : checkRange covered 5120 10 = true := by decide
private theorem base_06 : checkRange covered 6144 10 = true := by decide
private theorem base_07 : checkRange covered 7168 10 = true := by decide
private theorem base_08 : checkRange covered 8192 10 = true := by decide
private theorem base_09 : checkRange covered 9216 10 = true := by decide
private theorem base_10 : checkRange covered 10240 10 = true := by decide
private theorem base_11 : checkRange covered 11264 10 = true := by decide
private theorem base_12 : checkRange covered 12288 10 = true := by decide
private theorem base_13 : checkRange covered 13312 10 = true := by decide
private theorem base_14 : checkRange covered 14336 10 = true := by decide
private theorem base_15 : checkRange covered 15360 10 = true := by decide
private theorem base_16 : checkRange covered 16384 10 = true := by decide
private theorem base_17 : checkRange covered 17408 10 = true := by decide
private theorem base_18 : checkRange covered 18432 10 = true := by decide
private theorem base_19 : checkRange covered 19456 10 = true := by decide
private theorem base_20 : checkRange covered 20480 10 = true := by decide
private theorem base_21 : checkRange covered 21504 10 = true := by decide
private theorem base_22 : checkRange covered 22528 10 = true := by decide
private theorem base_23 : checkRange covered 23552 10 = true := by decide
private theorem base_24 : checkRange covered 24576 10 = true := by decide
private theorem base_25 : checkRange covered 25600 10 = true := by decide
private theorem base_26 : checkRange covered 26624 10 = true := by decide
private theorem base_27 : checkRange covered 27648 10 = true := by decide
private theorem base_28 : checkRange covered 28672 10 = true := by decide
private theorem base_29 : checkRange covered 29696 10 = true := by decide
private theorem base_30 : checkRange covered 30720 10 = true := by decide
private theorem base_31 : checkRange covered 31744 10 = true := by decide
private theorem ext_0 : check6 0 = true := by decide
private theorem ext_1 : check6 1 = true := by decide
private theorem ext_2 : check6 2 = true := by decide
private theorem ext_3 : check6 3 = true := by decide
end

theorem baseEnumeration : checkRange covered 0 15 = true :=
  checkRange_merge
    (checkRange_merge
      (checkRange_merge
        (checkRange_merge (checkRange_merge base_00 base_01) (checkRange_merge base_02 base_03))
        (checkRange_merge (checkRange_merge base_04 base_05) (checkRange_merge base_06 base_07)))
      (checkRange_merge
        (checkRange_merge (checkRange_merge base_08 base_09) (checkRange_merge base_10 base_11))
        (checkRange_merge (checkRange_merge base_12 base_13) (checkRange_merge base_14 base_15))))
    (checkRange_merge
      (checkRange_merge
        (checkRange_merge (checkRange_merge base_16 base_17) (checkRange_merge base_18 base_19))
        (checkRange_merge (checkRange_merge base_20 base_21) (checkRange_merge base_22 base_23)))
      (checkRange_merge
        (checkRange_merge (checkRange_merge base_24 base_25) (checkRange_merge base_26 base_27))
        (checkRange_merge (checkRange_merge base_28 base_29) (checkRange_merge base_30 base_31))))

theorem quadBankChecked :
    quadBank.all (fun q => validCycle (wordAdj q.1) (codeCycle q.2)) = true := by decide

theorem extensionEnumeration : ∀ r : Fin 4, check6 r.val = true := by
  intro r
  match r with
  | ⟨0, _⟩ => exact ext_0
  | ⟨1, _⟩ => exact ext_1
  | ⟨2, _⟩ => exact ext_2
  | ⟨3, _⟩ => exact ext_3

end ErdosGyarfas.Structural.NineCertificate

namespace ErdosGyarfas.Structural.NineCertificate

private abbrev Lift {n : Nat} (G : SimpleGraphFin n) (p : Vertex → Fin n)
    (adj : Vertex → Vertex → Bool) :=
  ∀ i j, adj i j = true → G.adj (p i) (p j) = true

private abbrev Both {n : Nat} (G : SimpleGraphFin n) (p : Vertex → Fin n) (v : Vertex) (q : VPair) :=
  G.adj (p q.1) (p v) = true ∧ G.adj (p q.2) (p v) = true

private theorem validCycle_sound {n : Nat} (G : SimpleGraphFin n) (p : Vertex → Fin n)
    (hp : Function.Injective p) {adj : Vertex → Vertex → Bool} (lift : Lift G p adj)
    {c : List Vertex} (hc : validCycle adj c = true) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  simp only [validCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hl, hd⟩, hstep⟩ := hc
  have hlen : 3 ≤ c.length := by omega
  have cyc : G.HasCycleOfLen c.length := by
    refine ⟨hlen, fun i => p (c.get i), ?_, ?_⟩
    · intro i j e
      exact Fin.ext (hd.getElem_inj.mp (hp e))
    · intro i
      exact lift _ _ (hstep i (List.mem_finRange i))
  rcases hl with h | h
  · exact Or.inl (h ▸ cyc)
  · exact Or.inr (h ▸ cyc)

private theorem lift_insert {n : Nat} (G : SimpleGraphFin n) {p : Vertex → Fin n}
    {adj : Vertex → Vertex → Bool} (hold : Lift G p adj) {v : Vertex} {q : VPair}
    (h : Both G p v q) : Lift G p (insertPair adj v q) := by
  intro i j e
  simp only [insertPair, linkAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  rcases e with he | ⟨rfl, (rfl | rfl)⟩ | ⟨rfl, (rfl | rfl)⟩
  · exact hold i j he
  · exact (G.symm _ _).trans h.1
  · exact (G.symm _ _).trans h.2
  · exact h.1
  · exact h.2

private theorem extension_sound (extCert : ∀ r : Fin 4, check6 r.val = true) {n : Nat} (G : SimpleGraphFin n) (p : Vertex → Fin n)
    (hp : Function.Injective p) (r : Fin 4) (lift : Lift G p (wordAdj (repWord r.val)))
    (h6 : ∃ q ∈ choices 6, Both G p 6 q) (h7 : ∃ q ∈ choices 7, Both G p 7 q)
    (h8 : ∃ q ∈ choices 8, Both G p 8 q) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  obtain ⟨q6, hm6, he6⟩ := h6
  obtain ⟨q7, hm7, he7⟩ := h7
  obtain ⟨q8, hm8, he8⟩ := h8
  have h := List.all_eq_true.mp (extCert r) q6 hm6
  have lift6 := lift_insert G lift he6
  dsimp only at h
  split at h
  · have h' := List.all_eq_true.mp h q7 hm7
    have lift7 := lift_insert G lift6 he7
    dsimp only at h'
    split at h'
    · have h'' := List.all_eq_true.mp h' q8 hm8
      exact validCycle_sound G p hp (lift_insert G lift7 he8) h''
    · exact validCycle_sound G p hp lift7 h'
  · exact validCycle_sound G p hp lift6 h

private theorem lift_submask {w m : Nat} (h : containsMask w m = true) (i j : Vertex)
    (he : wordAdj m i j = true) : wordAdj w i j = true := by
  have hh : w &&& m = m := beq_iff_eq.mp h
  have hbit := congrArg (fun t => Nat.testBit t (slot i.val j.val)) hh
  change (w &&& m).testBit _ = m.testBit _ at hbit
  simp only [Nat.testBit_and] at hbit
  simp only [wordAdj, Bool.and_eq_true] at he ⊢
  rw [he.2, Bool.and_true] at hbit
  exact ⟨he.1, hbit⟩

private theorem perm_fixed (z : Nat) {v : Vertex} (h : 6 ≤ v.val) : perm z v = v := by
  simp [perm, permVertex, Nat.not_lt.mpr h]

private theorem inv_earlier (z : Nat) {i v : Vertex} (hv : 6 ≤ v.val) (hi : i < v) :
    inv z i < v := by
  unfold inv permVertex
  split
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 6)) hv
  · exact hi

private theorem mem_choices {i j v : Vertex} (hi : i<j) (hj : j<v) : (i,j) ∈ choices v := by
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_finRange _, List.mem_map.mpr ⟨i, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hi,hj⟩⟩

private theorem reindex_choices {n : Nat} (G : SimpleGraphFin n) (p : Vertex → Fin n)
    (z : Nat) (rightInv : ∀ i, perm z (inv z i) = i) (v : Vertex) (hv : 6 ≤ v.val)
    (h : nineTwoEarlier G p v) : ∃ q ∈ choices v, Both G (p ∘ perm z) v q := by
  obtain ⟨i,j,hij,hj,hei,hej⟩ := h
  have hne : inv z i ≠ inv z j := by
    intro e
    have hh := congrArg (perm z) e
    simp only [rightInv] at hh
    exact (Fin.ne_of_lt hij) hh
  have h₁ := inv_earlier z hv (Fin.lt_trans hij hj)
  have h₂ := inv_earlier z hv hj
  by_cases e : inv z i < inv z j
  · exact ⟨_, mem_choices e h₂, by simpa [Both, Function.comp_def, rightInv, perm_fixed z hv] using And.intro hei hej⟩
  · have e' : inv z j < inv z i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt e)
        (fun eq => hne (Fin.ext eq.symm))
    exact ⟨_, mem_choices e' h₁, by simpa [Both, Function.comp_def, rightInv, perm_fixed z hv] using And.intro hej hei⟩

theorem force_from_word (baseCert : checkRange covered 0 15 = true)
    (squareCert : quadBank.all (fun q => validCycle (wordAdj q.1) (codeCycle q.2)) = true)
    (extCert : ∀ r : Fin 4, check6 r.val = true) {n : Nat} (G : SimpleGraphFin n) (p : Vertex → Fin n)
    (hp : Function.Injective p) {w : Nat} (hw : w < 32768) (large : 7 ≤ weight w)
    (lift : ∀ i j, wordAdj w i j = true → G.adj (p i) (p j) = true)
    (h6 : nineTwoEarlier G p 6) (h7 : nineTwoEarlier G p 7) (h8 : nineTwoEarlier G p 8) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  have checked : covered w = true := checkRange_sound baseCert (Nat.zero_le _) hw
  simp only [covered, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at checked
  rcases checked with (⟨q,hq,hm⟩ | hsmall) | cert
  · have hcy := List.all_eq_true.mp squareCert q hq
    exact validCycle_sound G p hp (fun i j e => lift i j (lift_submask hm i j e)) hcy
  · omega
  · let z := lookupBase w
    have hd (i : Vertex) := List.all_eq_true.mp cert i (List.mem_finRange i)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hd
    have hr (i : Vertex) : perm z (inv z i) = i := (hd i).1.1
    have hl (i : Vertex) : inv z (perm z i) = i := (hd i).1.2
    have hinj : Function.Injective (p ∘ perm z) := by
      intro a b h
      have e := congrArg (inv z) (hp h)
      simpa only [hl] using e
    let r : Fin 4 := ⟨z%4, Nat.mod_lt _ (by decide)⟩
    apply extension_sound extCert G (p ∘ perm z) hinj r ?_
      (reindex_choices G p z hr 6 (by decide) h6)
      (reindex_choices G p z hr 7 (by decide) h7)
      (reindex_choices G p z hr 8 (by decide) h8)
    intro i j he
    have h := (hd i).2 j (List.mem_finRange j)
    rcases h with bad | good
    · have he' : wordAdj (repWord (lookupBase w % 4)) i j = true := he
      simp [he'] at bad
    · exact lift _ _ good

end ErdosGyarfas.Structural.NineCertificate

namespace ErdosGyarfas.Structural.NineCertificate

private def innerPairs : List VPair :=
  (List.finRange 6).flatMap fun j => (List.finRange j.val).map fun i =>
    ((⟨i.val, by omega⟩ : Vertex), (⟨j.val, by omega⟩ : Vertex))

private theorem innerPair_slots : ∀ i j : Vertex, i ≠ j →
    innerPairs[slot i.val j.val]? = some (i,j) ∨
    innerPairs[slot i.val j.val]? = some (j,i) ∨
    innerPairs[slot i.val j.val]? = none := by decide

theorem exists_inner_word {n : Nat} (G : SimpleGraphFin n) (p : Fin 9 → Fin n) :
    ∃ w, w < 32768 ∧ weight w = nineInnerEdges G p ∧
      ∀ i j : Fin 9, wordAdj w i j = true → G.adj (p i) (p j) = true := by
  let flag (e : VPair) := G.adj (p e.1) (p e.2)
  let bits := innerPairs.map flag
  let bv := BitVec.ofBoolListLE bits
  have hl : bits.length = 15 := by
    change (innerPairs.map flag).length = 15
    rw [List.length_map]
    decide
  have hb (i : Nat) : bv.toNat.testBit i = bits.getD i false :=
    BitVec.getLsbD_ofBoolListLE
  have hread : (List.range 15).map (fun i => bits.getD i false) = bits := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  refine ⟨bv.toNat, ?_, ?_, ?_⟩
  · exact BitVec.toNat_lt_twoPow_of_le (x := bv) (show bits.length ≤ 15 by omega)
  · calc
      weight bv.toNat = (List.range 15).countP (fun i => bits.getD i false) := by
        unfold weight
        rw [show bv.toNat.testBit = (fun i => bits.getD i false) from funext hb]
      _ = bits.countP id := by
        conv => rhs; rw [← hread, List.countP_map]
        rfl
      _ = nineInnerEdges G p := by
        simp [bits, innerPairs, nineInnerEdges, List.countP_flatMap, Function.comp_def, flag]
  · intro i j h
    obtain ⟨hne, he⟩ := Bool.and_eq_true_iff.mp h
    have hn : i ≠ j := by simpa using hne
    rw [hb, List.getD_eq_getElem?_getD] at he
    change ((innerPairs.map flag)[slot i.val j.val]?).getD false = true at he
    rw [List.getElem?_map] at he
    rcases innerPair_slots i j hn with h | h | h
    · simpa [h,flag] using he
    · simpa [h,flag, G.symm (p j) (p i)] using he
    · simp [h] at he

end ErdosGyarfas.Structural.NineCertificate

namespace ErdosGyarfas.Structural

open NineCertificate in
/-- A seven-edge core on six ordered vertices cannot receive three successive two-neighbor
attachments without creating a four-cycle or an eight-cycle. -/
theorem nine_core_forces_cycle {n : Nat} (G : SimpleGraphFin n) (p : Fin 9 → Fin n)
    (hp : Function.Injective p) (large : 7 ≤ nineInnerEdges G p)
    (h6 : nineTwoEarlier G p 6) (h7 : nineTwoEarlier G p 7) (h8 : nineTwoEarlier G p 8) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  obtain ⟨w, limit, weightEq, lift⟩ := exists_inner_word G p
  exact force_from_word baseEnumeration quadBankChecked extensionEnumeration G p hp limit
    (weightEq ▸ large) lift h6 h7 h8

end ErdosGyarfas.Structural


/-! ## Ordered edge counts and the nine-vertex bounds -/

namespace ErdosGyarfas.Structural

private theorem incidences_perm_both {n : Nat} (G : SimpleGraphFin n) {xs ys : List (Fin n)}
    (p : xs.Perm ys) : incidences G xs xs = incidences G ys ys := by
  have left (zs : List (Fin n)) : incidences G xs zs = incidences G ys zs :=
    (p.map _).sum_nat
  exact (left xs).trans ((incidences_symm G ys xs).trans (left ys))

private theorem incidences_snoc {n : Nat} (G : SimpleGraphFin n) (xs : List (Fin n)) (v : Fin n) :
    incidences G (xs ++ [v]) (xs ++ [v]) = incidences G xs xs + 2 * xs.countP (G.adj v) := by
  rw [incidences_perm_both G (List.perm_append_singleton v xs)]
  change (v :: xs).countP (G.adj v) + incidences G xs (v :: xs) = _
  rw [incidences_symm G xs (v :: xs)]
  change (v :: xs).countP (G.adj v) + (xs.countP (G.adj v) + incidences G xs xs) = _
  simp [G.loopless]
  omega

private theorem TwoOrder.earlier_bound {n : Nat} {G : SimpleGraphFin n} {xs : List (Fin n)}
    (h : TwoOrder G xs) (i : Nat) (hi : i < xs.length) :
    (xs.take i).countP (G.adj xs[i]) ≤ 2 := by
  induction h with
  | nil => simp at hi
  | @snoc zs v old bound ih =>
    have he : i ≤ zs.length := by simp at hi; omega
    rw [List.take_append_of_le_length he]
    by_cases hs : i < zs.length
    · rw [List.getElem_append_left hs]
      exact ih hs
    · have ei : i = zs.length := by omega
      subst i
      simpa [List.getElem_append_right] using bound

private def orderPrefix {n : Nat} (p : Nat → Fin n) (k : Nat) := (List.range k).map p

private theorem orderPrefix_succ {n : Nat} (p : Nat → Fin n) (k : Nat) :
    orderPrefix p (k+1) = orderPrefix p k ++ [p k] := by simp [orderPrefix, List.range_succ]

private def backCount {n : Nat} (G : SimpleGraphFin n) (p : Nat → Fin n) (k : Nat) :=
  (orderPrefix p k).countP (G.adj (p k))

private theorem prefix_handshake {n : Nat} (G : SimpleGraphFin n) (p : Nat → Fin n) (k : Nat) :
    incidences G (orderPrefix p k) (orderPrefix p k) =
      2 * ((List.range k).map (backCount G p)).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orderPrefix_succ, incidences_snoc, ih, List.range_succ]
    simp [backCount, Nat.mul_add]

private theorem index_count_transport {n : Nat} (G : SimpleGraphFin n) (p : Nat → Fin n)
    (j : Fin 6) :
    (List.finRange j.val).countP (fun i => G.adj (p i.val) (p j.val)) = backCount G p j.val := by
  have he : (List.finRange j.val).map (fun i => p i.val) = orderPrefix p j.val := by
    apply List.ext_getElem <;> simp [orderPrefix]
  rw [backCount, ← he, List.countP_map]
  apply List.countP_congr
  intro i _
  rw [G.symm]
  rfl

private theorem six_edge_sum {n : Nat} (G : SimpleGraphFin n) (p : Nat → Fin n) :
    nineInnerEdges G (fun j => p j.val) = ((List.range 6).map (backCount G p)).sum := by
  unfold nineInnerEdges
  rw [List.map_congr_left (fun j _ => index_count_transport G p j)]
  rfl

private theorem two_earlier_of_count {n : Nat} (G : SimpleGraphFin n) (p : Nat → Fin n)
    (v : Fin 9) (hc : 2 ≤ backCount G p v.val) : nineTwoEarlier G (fun j => p j.val) v := by
  let candidates := (List.range v.val).filter (fun j => G.adj (p v.val) (p j))
  have hl : 2 ≤ candidates.length := by
    unfold backCount orderPrefix at hc
    rw [List.countP_map, List.countP_eq_length_filter] at hc
    exact hc
  have aux {j : Nat} (hj : j ∈ candidates) : j < v.val ∧ G.adj (p j) (p v.val) = true := by
    have hs := List.mem_filter.mp hj
    exact ⟨List.mem_range.mp hs.1, (G.symm _ _).trans hs.2⟩
  let a := candidates[0]'(by omega)
  let b := candidates[1]'(by omega)
  obtain ⟨ha,he⟩ := aux (j := a) (List.getElem_mem ..)
  obtain ⟨hb,hf⟩ := aux (j := b) (List.getElem_mem ..)
  have hd : candidates.Nodup := List.nodup_range.filter _
  have ne : a ≠ b := fun e => (by decide : (0:Nat) ≠ 1) (hd.getElem_inj.mp e)
  by_cases h : a < b
  · exact ⟨⟨a,by omega⟩, ⟨b,by omega⟩, h, hb, he, hf⟩
  · exact ⟨⟨b,by omega⟩, ⟨a,by omega⟩, show b < a by omega, ha, hf, he⟩

/-- At more than twelve edges, the degree constraints on the last three insertions
and the square-free bound on the first six are all forced to equality. -/
theorem ordered_nine_witness (G : SimpleGraphFin 9) (hd : TwoDegenerate G)
    (h4 : ¬ G.HasCycleOfLen 4) (large : 24 < ((List.finRange 9).map G.degree).sum) :
    ∃ p : Fin 9 → Fin 9, Function.Injective p ∧ 7 ≤ nineInnerEdges G p ∧
      nineTwoEarlier G p 6 ∧ nineTwoEarlier G p 7 ∧ nineTwoEarlier G p 8 := by
  obtain ⟨xs, hp, ho⟩ := exists_twoOrder hd
  have hl : xs.length = 9 := by simpa using hp.length_eq
  have distinct := hp.nodup_iff.mpr (List.nodup_finRange 9)
  let p (j : Nat) := xs[j]?.getD 0
  have takeEq (k : Nat) (hk : k ≤ 9) : orderPrefix p k = xs.take k := by
    apply List.ext_getElem
    · simp [orderPrefix, hl, Nat.min_eq_left hk]
    · intro i hi _
      have hil : i < xs.length := by
        have hik : i < k := by simpa [orderPrefix] using hi
        omega
      simp [p, orderPrefix, hil]
  have pinj : Function.Injective (fun j : Fin 9 => p j.val) := by
    intro i j eq
    have hi : i.val < xs.length := by omega
    have hj : j.val < xs.length := by omega
    simp [p, hi, hj] at eq
    exact Fin.ext (distinct.getElem_inj.mp eq)
  have prefix6 := takeEq 6 (by decide)
  let ys := orderPrefix p 6
  have hys : ys.length = 6 := by simp [ys,orderPrefix]
  have hy : ys.Nodup := by change (orderPrefix p 6).Nodup; rw [prefix6]; exact distinct.take
  have six (zs : List (Fin 9)) (hlen : zs.length = 6) (hnd : zs.Nodup) : incidences G zs zs ≤ 14 := by
    have bound {t} (H : SimpleGraphFin t) (hs : t = 6) (hf : ¬ H.HasCycleOfLen 4) :
        ((List.finRange t).map H.degree).sum ≤ 14 := by
      subst t
      exact six_vertex_c4free_degree_sum H hf
    simpa [degree_sum_inducedOnList] using bound (inducedOnList G zs) hlen
      (fun hc => h4 (lift_inducedOnList_cycle G zs hnd hc))
  have cap := six ys hys hy
  change incidences G (orderPrefix p 6) (orderPrefix p 6) ≤ 14 at cap
  rw [prefix_handshake] at cap
  have full := takeEq 9 (by decide)
  rw [List.take_of_length_le (Nat.le_of_eq hl)] at full
  have mass := incidences_perm_both G hp
  change incidences G xs xs = ((List.finRange 9).map G.degree).sum at mass
  rw [← full, prefix_handshake] at mass
  have range9 : List.range 9 = List.range 6 ++ [6,7,8] := by decide
  rw [range9] at mass
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at mass
  have capAt (j : Nat) (hj : j < 9) : backCount G p j ≤ 2 := by
    have hj' : j < xs.length := by omega
    simpa [backCount, takeEq j (by omega), p, hj'] using ho.earlier_bound j hj'
  have b6 := capAt 6 (by decide)
  have b7 := capAt 7 (by decide)
  have b8 := capAt 8 (by decide)
  refine ⟨_, pinj, ?_, two_earlier_of_count G p 6 ?_, two_earlier_of_count G p 7 ?_,
    two_earlier_of_count G p 8 ?_⟩
  · rw [six_edge_sum]; omega
  · change 2 ≤ backCount G p 6; omega
  · change 2 ≤ backCount G p 7; omega
  · change 2 ≤ backCount G p 8; omega

/-- A degeneracy ordering lists every edge exactly once, at its later endpoint. -/
theorem ordered_rows_witness {n : Nat} (G : SimpleGraphFin n) (hd : TwoDegenerate G)
    (hn : 0 < n) :
    ∃ (p : Fin n → Fin n) (rows : Fin n → List (Fin n)), Function.Injective p ∧
      (∀ v, (rows v).Nodup) ∧ (∀ v, (rows v).length ≤ 2) ∧
      (∀ v u, u ∈ rows v → u < v ∧ G.adj (p v) (p u) = true) ∧
      2 * ((List.finRange n).map (fun v => (rows v).length)).sum =
        ((List.finRange n).map G.degree).sum := by
  obtain ⟨xs, hp, ho⟩ := exists_twoOrder hd
  have hl : xs.length = n := by simpa using hp.length_eq
  have distinct := hp.nodup_iff.mpr (List.nodup_finRange n)
  let p (j : Nat) := xs[j]?.getD ⟨0,hn⟩
  have takeEq (k : Nat) (hk : k ≤ n) : orderPrefix p k = xs.take k := by
    apply List.ext_getElem
    · simp [orderPrefix, hl, Nat.min_eq_left hk]
    · intro i hi _
      have hik : i < k := by simpa [orderPrefix] using hi
      have hil : i < xs.length := by omega
      simp [p, orderPrefix, hil]
  let lift (v : Fin n) (i : Fin v.val) : Fin n := ⟨i.val, Nat.lt_trans i.isLt v.isLt⟩
  let earlierIndices (v : Fin n) := (List.finRange v.val).map (lift v)
  let rows (v : Fin n) := (earlierIndices v).filter fun u => G.adj (p v.val) (p u.val)
  have size (v : Fin n) : (rows v).length = backCount G p v.val := by
    have eqn : (earlierIndices v).map (fun i => p i.val) = orderPrefix p v.val := by
      apply List.ext_getElem <;> simp [earlierIndices, orderPrefix, lift]
    rw [backCount, ← eqn, List.countP_map, List.countP_eq_length_filter]
    rfl
  refine ⟨fun j => p j.val, rows, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j e
    have hi : i.val < xs.length := by omega
    have hj : j.val < xs.length := by omega
    simp [p, hi, hj] at e
    exact Fin.ext (distinct.getElem_inj.mp e)
  · intro v
    have nd : (earlierIndices v).Nodup := (List.nodup_finRange v.val).map (lift v)
      (fun _ _ h e => h (Fin.ext (congrArg (fun x : Fin n => x.val) e)))
    exact nd.filter _
  · intro v
    have h := ho.earlier_bound v.val (by omega)
    rw [size, backCount, takeEq v.val (by omega)]
    simpa [p, show v.val < xs.length by omega] using h
  · intro v u hu
    obtain ⟨hh, ha⟩ := List.mem_filter.mp hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    exact ⟨i.isLt, ha⟩
  · have full := takeEq n (by omega)
    rw [List.take_of_length_le (Nat.le_of_eq hl)] at full
    have h := incidences_perm_both G hp
    change incidences G xs xs = ((List.finRange n).map G.degree).sum at h
    rw [← full, prefix_handshake] at h
    rw [List.map_congr_left (fun j _ => size j)]
    have eqn : (List.finRange n).map (fun j => backCount G p j.val) =
        (List.range n).map (backCount G p) := by
      apply List.ext_getElem <;> simp
    rwa [eqn]

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- A square- and octagon-free two-degenerate graph on nine vertices has at most 12 edges. -/
theorem nine_vertex_c4c8free_degree_sum (G : SimpleGraphFin 9) (hd : TwoDegenerate G)
    (h4 : ¬ G.HasCycleOfLen 4) (h8 : ¬ G.HasCycleOfLen 8) :
    ((List.finRange 9).map G.degree).sum ≤ 24 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨p,hi,base,v6,v7,v8⟩ := ordered_nine_witness G hd h4 large
  exact (nine_core_forces_cycle G p hi base v6 v7 v8).elim h4 h8

theorem TwoDegenerate.edge_bound_of_no_four_eight {n : Nat} {G : SimpleGraphFin n}
    (hd : TwoDegenerate G) (hn : 9 ≤ n) (h4 : ¬ G.HasCycleOfLen 4) (h8 : ¬ G.HasCycleOfLen 8) :
    edgeCount G + 6 ≤ 2*n := by
  have cap := degree_sum_bound_from_c4c8free_base G hd h4 h8 hn nine_vertex_c4c8free_degree_sum
  unfold edgeCount
  omega

/-- A numerical cycle criterion for graphs in which deleting one vertex of degree
at most three leaves a two-degenerate graph. It also applies if the vertex has smaller degree. -/
theorem four_or_eight_of_edgeCount_ge {n : Nat} (G : SimpleGraphFin n) (hn : 10 ≤ n)
    (v : Fin n) (hv : G.degree v ≤ 3)
    (rem : TwoDegenerate (inducedOnList G ((List.finRange n).erase v)))
    (dense : 2*n ≤ edgeCount G+4) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  by_cases h4 : G.HasCycleOfLen 4
  · exact Or.inl h4
  apply Or.inr
  apply Classical.byContradiction
  intro h8
  have cap := smallCore_bound_after_vertex G v rem h4 h8 hn nine_vertex_c4c8free_degree_sum
  unfold edgeCount at dense
  omega

theorem hasPower_of_edgeCount_ge {n : Nat} (G : SimpleGraphFin n) (hn : 10 ≤ n)
    (v : Fin n) (hv : G.degree v ≤ 3)
    (rem : TwoDegenerate (inducedOnList G ((List.finRange n).erase v)))
    (dense : 2*n ≤ edgeCount G+4) : ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  rcases four_or_eight_of_edgeCount_ge G hn v hv rem dense with h | h
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

theorem MinimalCounterexample.edge_bound_of_ten_le {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hn : 10 ≤ n) : edgeCount G + 5 ≤ 2*n := by
  obtain ⟨v, _, hdv⟩ := hg.cubic_neighbor ⟨0,hg.nonempty⟩
  let xs := (List.finRange n).erase v
  have hl : xs.length = n-1 := by simp [xs]
  have hx : xs.Nodup := (List.nodup_finRange n).erase v
  have rem : TwoDegenerate (inducedOnList G xs) := hg.embedded_two_degenerate
    (H := inducedOnList G xs) (by omega) xs.get (fun _ _ e => Fin.ext (hx.getElem_inj.mp e))
    (fun _ _ h => h)
  apply Nat.le_of_not_gt
  intro big
  exact hg.noPower (hasPower_of_edgeCount_ge G hn v (by omega) rem (by omega))

theorem MinimalCounterexample.two_high_bound_of_nine_high {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hh : 9 ≤ (noncubicVertices G).length) :
    (twoHighCubicVertices G).length + 6 ≤ 2*(noncubicVertices G).length := by
  have := hg.high_links_from_c4c8free_base hh nine_vertex_c4c8free_degree_sum
  omega

theorem MinimalCounterexample.cubic_surplus_of_nine_high {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hh : 9 ≤ (noncubicVertices G).length) :
    ((noncubicVertices G).map G.degree).sum + (zeroHighCubicVertices G).length + 6 ≤
      (cubicVertices G).length + 2*(noncubicVertices G).length := by
  have := hg.two_high_bound_of_nine_high hh
  have := hg.cubic_incidence_balance
  omega

theorem MinimalCounterexample.cubic_count_of_thirty_le {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hn : 30 ≤ n) : 2*n+6 ≤ 3*(cubicVertices G).length := by
  have := cubic_noncubic_length G
  by_cases hh : 9 ≤ (noncubicVertices G).length
  · have := hg.cubic_surplus_of_nine_high hh
    have := (noncubic_degree_sum_bounds G hg.minDegree (fun _ _ => hg.cubic_endpoint) hg.cubic_neighbor).1
    omega
  · omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- Removing the hub leaves a matching, so a simple cycle cannot contain
three consecutive vertices different from the hub. -/
theorem cycle_length_le_three_of_hub_matching {n L : Nat} {G : SimpleGraphFin n}
    (hub : Fin n) (hmatch : ∀ a b c, a ≠ hub → b ≠ hub → c ≠ hub →
      G.adj b a = true → G.adj b c = true → a = c) (hc : G.HasCycleOfLen L) : L ≤ 3 := by
  apply Nat.le_of_not_gt
  intro hlong
  obtain ⟨_,c,ci,ce⟩ := hc
  have order : ∃ g : Fin L → Fin n, Function.Injective g ∧
      (∀ i, G.adj (g i) (g (EdgeContraction.next i)) = true) ∧
      (∀ i, 0 < i.val → g i ≠ hub) := by
    by_cases hit : ∃ a, c a = hub
    · obtain ⟨a,ha⟩ := hit
      obtain ⟨g,gi,ge,gz⟩ := EdgeContraction.rotate_to_first G a c ci ce
      refine ⟨g,gi,ge,fun i hi he => ?_⟩
      have e := congrArg Fin.val (gi (he.trans (gz.trans ha).symm))
      change i.val=0 at e
      omega
    · exact ⟨c,ci,ce,fun i _ he => hit ⟨i,he⟩⟩
  obtain ⟨g,gi,ge,off⟩ := order
  let a : Fin L := ⟨1,by omega⟩
  let b : Fin L := ⟨2,by omega⟩
  let d : Fin L := ⟨3,by omega⟩
  have ab : EdgeContraction.next a = b := Fin.ext (by simp [EdgeContraction.next_val,a,b]; omega)
  have bd : EdgeContraction.next b = d := Fin.ext (by simp [EdgeContraction.next_val,b,d]; omega)
  have h₁ := ge a
  have h₂ := ge b
  rw [ab] at h₁
  rw [bd] at h₂
  have h := gi (hmatch _ _ _ (off a (by decide : 0 < 1))
    (off b (by decide : 0 < 2)) (off d (by decide : 0 < 3)) ((G.symm _ _).trans h₁) h₂)
  exact (by decide : (1 : Nat) ≠ 3) (congrArg Fin.val h)

/-- Four triangles sharing one hub, with remaining edges 1--2, 3--4, 5--6 and 7--8. -/
def fourTriangleFan : SimpleGraphFin 9 where
  adj i j := decide (i ≠ j ∧ (i=0 ∨ j=0 ∨ j.val = (if i.val % 2 = 1 then i.val+1 else i.val-1)))
  symm := by decide
  loopless := by decide

/-- The twelve-edge, nine-vertex upper bound is attained. -/
theorem nine_vertex_bound_sharp :
    ∃ G : SimpleGraphFin 9, TwoDegenerate G ∧ ¬G.HasCycleOfLen 4 ∧
      ¬G.HasCycleOfLen 8 ∧ edgeCount G=12 := by
  let G := fourTriangleFan
  have degree (i : Fin 9) (hi : i≠0) : G.degree i = 2 := by
    exact (by decide : ∀ j : Fin 9, j≠0 → fourTriangleFan.degree j = 2) i hi
  have matching (a b c : Fin 9) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
      (hba : G.adj b a = true) (hbc : G.adj b c = true) : a = c := by
    simp only [G,fourTriangleFan,decide_eq_true_eq,ha,hb,hc,false_or] at hba hbc
    exact Fin.ext (hba.2.trans hbc.2.symm)
  have noLong (L : Nat) (hl : 3 < L) : ¬G.HasCycleOfLen L := fun hc =>
    Nat.not_le_of_gt hl (cycle_length_le_three_of_hub_matching (G := G) 0 matching hc)
  refine ⟨G,?_,noLong 4 (by decide),noLong 8 (by decide),by decide⟩
  intro xs nd hp
  let i : Fin xs.length := ⟨0,hp⟩
  by_cases hs : xs.length ≤ 2
  · exact ⟨i,Nat.le_trans List.countP_le_length hs⟩
  let j : Fin xs.length := ⟨1,by omega⟩
  have diff : xs.get i ≠ xs.get j := fun he =>
    (by decide : (0 : Nat) ≠ 1) (nd.getElem_inj.mp he)
  have witness : ∃ w : Fin xs.length, xs.get w ≠ 0 := by
    by_cases hi : xs.get i = 0
    · exact ⟨j,fun hj => diff (hi.trans hj.symm)⟩
    · exact ⟨i,hi⟩
  obtain ⟨w,hw⟩ := witness
  refine ⟨w,?_⟩
  have sub : xs.filter (G.adj (xs.get w)) ⊆ (List.finRange 9).filter (G.adj (xs.get w)) :=
    fun {_} hx => List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hx).2⟩
  have hn : (xs.filter (G.adj (xs.get w))).Nodup := nd.filter _
  have hb := hn.length_le_of_subset sub
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter] at hb
  exact Nat.le_trans hb (Nat.le_of_eq (degree _ hw))

end ErdosGyarfas.Structural


/-! ## Detours, contractions, and mixed triangle lifts -/

namespace ErdosGyarfas.Structural

/-- An explicit cyclic ordering lets a statement specify which vertices bound an arc. -/
structure CycleOrdering {n : Nat} (G : SimpleGraphFin n) (L : Nat) where
  length_ge : 3 ≤ L
  vertex : Fin L → Fin n
  injective : Function.Injective vertex
  step : ∀ i, G.adj (vertex i) (vertex (EdgeContraction.next i)) = true

namespace CycleOrdering

variable {n L : Nat} {G : SimpleGraphFin n} (C : CycleOrdering G L)

theorem exists_iff : Nonempty (CycleOrdering G L) ↔ G.HasCycleOfLen L := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.length_ge,c.vertex,c.injective,c.step⟩
  · rintro ⟨h,c,hi,he⟩
    exact ⟨⟨h,c,hi,he⟩⟩

/-- Periodic indexing, valid at any winding number. -/
def atPos (i : Nat) : Fin n :=
  C.vertex ⟨i % L, Nat.mod_lt _ (by have := C.length_ge; omega)⟩

theorem periodic (i : Nat) : C.atPos (i+L) = C.atPos i := by simp [atPos]

private theorem step_pos (i : Nat) : G.adj (C.atPos i) (C.atPos (i+1)) = true := by
  let t : Fin L := ⟨i%L,Nat.mod_lt _ (by have := C.length_ge; omega)⟩
  have he : (EdgeContraction.next t).val = (i+1)%L := Nat.mod_add_mod i L 1
  have he' : EdgeContraction.next t = ⟨(i+1)%L,Nat.mod_lt _ t.pos⟩ := Fin.ext he
  simpa only [atPos, ← he'] using C.step t

private theorem add_mod_window {b i j : Nat} (hi : i<L) (hj : j<L)
    (e : (b+i)%L = (b+j)%L) : i=j := by
  have hb : b%L < L := Nat.mod_lt _ (by omega)
  have splitAdd (t : Nat) (ht : t<L) :
      (b+t)%L = if b%L+t<L then b%L+t else b%L+t-L := by
    rw [← Nat.mod_add_mod]
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [splitAdd i hi,splitAdd j hj] at e
  split at e <;> split at e <;> omega

/-- The arc starting at index b and moving forward d edges. -/
def arc (b d : Nat) (hd : d<L) : BoundedPath G (C.atPos b) (C.atPos (b+d)) d where
  vertex t := C.atPos (b+t)
  source := by simp
  target := rfl
  injectiveOn := by
    intro i j hi hj he
    exact add_mod_window (b := b) (by omega) (by omega) (congrArg Fin.val (C.injective he))
  step i _ := by simpa [Nat.add_assoc] using C.step_pos (b+i)

/-- No interior vertex of an exterior ear belongs to the given cycle. -/
def Exterior {x y : Fin n} {r : Nat} (P : BoundedPath G x y r) : Prop :=
  ∀ i, 0 < i → i < r → ∀ j, P.vertex i ≠ C.atPos j

/-- Replacing an arc requires only disjointness from the interior of the retained
arc. The replacing path may revisit vertices strictly inside the discarded arc. -/
theorem replace_arc (b d r : Nat) (hd : 0<d) (hlt : d<L) (hr : 0<r)
    (P : BoundedPath G (C.atPos b) (C.atPos (b+d)) r)
    (avoid : ∀ i, 0<i → i<r → ∀ t, d<t → t<L → P.vertex i ≠ C.atPos (b+t))
    (hlen : 3 ≤ (L-d)+r) : G.HasCycleOfLen ((L-d)+r) := by
  let B := C.arc (b+d) (L-d) (by omega)
  have wrap : b+d+(L-d) = b+L := by omega
  have bend : C.atPos (b+d+(L-d)) = C.atPos b := by rw [wrap,C.periodic]
  let B' : BoundedPath G (C.atPos (b+d)) (C.atPos b) (L-d) :=
    { B with target := B.target.trans bend }
  let Q := P.reverse
  have disj : InternallyDisjoint B' Q := by
    intro i j hi hi' hj hj'
    change C.atPos (b+d+i) ≠ P.vertex (r-j)
    rw [Nat.add_assoc]
    exact (avoid (r-j) (by omega) (by omega) (d+i) (by omega) (by omega)).symm
  exact cycle_of_disjoint_paths B' Q disj (by omega) hr hlen

/-- The ear and either arc form simple cycles, whenever the respective length is at least three.
The two conclusions remain available separately when the ear duplicates a cycle edge. -/
theorem ear_lengths (b d r : Nat) (hd : 0<d) (hlt : d<L) (hr : 0<r)
    (P : BoundedPath G (C.atPos b) (C.atPos (b+d)) r) (ext : C.Exterior P) :
    (3 ≤ d+r → G.HasCycleOfLen (d+r)) ∧ (3 ≤ (L-d)+r → G.HasCycleOfLen ((L-d)+r)) := by
  let A := C.arc b d hlt
  constructor
  · exact fun hl => cycle_of_disjoint_paths A P
      (fun i j _ _ hj hj' e => ext j hj hj' (b+i) e.symm) hd hr hl
  · exact C.replace_arc b d r hd hlt hr P (fun i hi hi' t _ _ => ext i hi hi' (b+t))

/-- Exact forbidden distance tests for an exterior ear on a labeled cycle. -/
theorem exterior_avoids_dyadic (hfree : ¬ ∃ k, G.HasCycleOfLen (2^k))
    (b d r : Nat) (hd : 0<d) (hlt : d<L) (hr : 0<r)
    (P : BoundedPath G (C.atPos b) (C.atPos (b+d)) r) (ext : C.Exterior P)
    {j : Nat} (hj : 2 ≤ j) : d+r ≠ 2^j ∧ (L-d)+r ≠ 2^j := by
  have four : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h := C.ear_lengths b d r hd hlt hr P ext
  constructor
  · intro he
    exact hfree ⟨j, he ▸ h.1 (by omega)⟩
  · intro he
    exact hfree ⟨j, he ▸ h.2 (by omega)⟩

private def singleEdge {x y : Fin n} (h : G.adj x y = true) : BoundedPath G x y 1 where
  vertex i := if i=0 then x else y
  source := rfl
  target := rfl
  injectiveOn := by
    intro i j hi hj he
    have hn : x ≠ y := by rintro rfl; simp [G.loopless] at h
    by_cases h₁ : i=0 <;> by_cases h₂ : j=0 <;> simp_all <;> omega
  step i hi := by
    have : i=0 := by omega
    simpa [this] using h

theorem chord_avoids_dyadic (hfree : ¬ ∃ k, G.HasCycleOfLen (2^k)) (b d : Nat)
    (hd : 0<d) (hlt : d<L) (h : G.adj (C.atPos b) (C.atPos (b+d)) = true)
    {j : Nat} (hj : 2 ≤ j) : d+1 ≠ 2^j ∧ (L-d)+1 ≠ 2^j :=
  C.exterior_avoids_dyadic hfree b d 1 hd hlt (by decide) (singleEdge h)
    (fun i hi hj => by omega) hj

/-- Saving one edge on either arc of a power-plus-one cycle is impossible. -/
theorem no_saving_one_ear {k : Nat} (hk : 2 ≤ k) (C : CycleOrdering G (2^k+1))
    (hfree : ¬ ∃ k, G.HasCycleOfLen (2^k)) (b d : Nat) (hd : 2 ≤ d) (hlt : d<2^k+1)
    (P : BoundedPath G (C.atPos b) (C.atPos (b+d)) (d-1)) : ¬ C.Exterior P := by
  intro ext
  have h := (C.exterior_avoids_dyadic hfree b d (d-1) (by omega) hlt (by omega) P ext hk).2
  omega

/-- Every path saving one edge hits the interior of the retained arc, even when
its other interior vertices are permitted on the discarded arc. -/
theorem saving_one_hits_complement {k : Nat} (hk : 2 ≤ k) (C : CycleOrdering G (2^k+1))
    (hfree : ¬ ∃ k, G.HasCycleOfLen (2^k)) (b d : Nat) (hd : 2 ≤ d) (hlt : d<2^k+1)
    (P : BoundedPath G (C.atPos b) (C.atPos (b+d)) (d-1)) :
    ∃ i t, 0<i ∧ i<d-1 ∧ d<t ∧ t<2^k+1 ∧ P.vertex i = C.atPos (b+t) := by
  apply Classical.byContradiction
  intro nohit
  have hf : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hc := C.replace_arc b d (d-1) (by omega) hlt (by omega) P
    (fun i hi hi' t ht ht' he => nohit ⟨i,t,hi,hi',ht,ht',he⟩) (by omega)
  exact hfree ⟨k, (show 2^k+1-d+(d-1)=2^k by omega) ▸ hc⟩

/-- Three consecutive vertices of a power-plus-one cycle cannot span a triangle. -/
theorem no_span_two_chord {k : Nat} (hk : 2 ≤ k) (C : CycleOrdering G (2^k+1))
    (hfree : ¬ ∃ k, G.HasCycleOfLen (2^k)) (b : Nat) :
    G.adj (C.atPos b) (C.atPos (b+2)) = false := by
  have hf : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  cases e : G.adj (C.atPos b) (C.atPos (b+2))
  · rfl
  · have h := (C.chord_avoids_dyadic hfree b 2 (by decide) (by omega) e hk).2
    omega

end CycleOrdering
end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

namespace ClusterContraction

variable {n : Nat} (G : SimpleGraphFin n)

def outside (S : List (Fin n)) := (List.finRange n).filter (fun x => !S.contains x)

private theorem split_perm (S : List (Fin n)) (nd : S.Nodup) :
    (S ++ outside S).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange n)).mpr
  · intro x
    simp [outside,Classical.em]
  · apply List.pairwise_append.mpr
    refine ⟨nd,(List.nodup_finRange _).filter _,?_⟩
    rintro x hx y hy rfl
    simp [outside,hx] at hy

/-- Vertex zero represents the contracted set. Successor indices retain the
vertices of its complement in their original order. -/
def graph (S : List (Fin n)) : SimpleGraphFin ((outside S).length + 1) where
  adj := Fin.cases (Fin.cases false (fun j => S.any (G.adj ((outside S).get j))))
    (fun i => Fin.cases (S.any (G.adj ((outside S).get i)))
      (fun j => G.adj ((outside S).get i) ((outside S).get j)))
  symm i j := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> first | rfl | apply G.symm
  loopless i := by cases i using Fin.cases <;> first | rfl | apply G.loopless

private theorem count_map_indices {α : Type} (xs : List α) (p : α → Bool) :
    (List.finRange xs.length).countP (p ∘ xs.get) = xs.countP p := by
  have he : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.get_eq_getElem]
  rw [← List.countP_map,he]

theorem degree_root (S : List (Fin n)) :
    (graph G S).degree 0 = (outside S).countP (fun x => S.any (G.adj x)) := by
  unfold SimpleGraphFin.degree
  rw [List.finRange_succ,List.countP_cons,List.countP_map]
  change (List.finRange _).countP ((fun x => S.any (G.adj x)) ∘ (outside S).get) + 0 = _
  exact count_map_indices .. 

theorem degree_outside (S : List (Fin n)) (nd : S.Nodup) (i : Fin (outside S).length) :
    let x := (outside S).get i
    (graph G S).degree i.succ + S.countP (G.adj x) =
      G.degree x + (if S.any (G.adj x) then 1 else 0) := by
  intro x
  have hs := (split_perm S nd).countP_eq (G.adj x)
  change (S ++ outside S).countP (G.adj x) = G.degree x at hs
  rw [List.countP_append] at hs
  unfold SimpleGraphFin.degree
  rw [List.finRange_succ,List.countP_cons,List.countP_map]
  change (List.finRange _).countP ((G.adj x) ∘ (outside S).get) +
    (if S.any (G.adj x) then 1 else 0) + S.countP (G.adj x) =
      G.degree x + (if S.any (G.adj x) then 1 else 0)
  rw [count_map_indices]
  omega

private theorem any_iff_pos {α : Type} (S : List α) (p : α → Bool) :
    S.any p = true ↔ 0 < S.countP p := by rw [List.any_eq_true,List.countP_pos_iff]

private theorem any_indicator {α : Type} (S : List α) (p : α → Bool) (ht : S.countP p ≤ 1) :
    (if S.any p then 1 else 0) = S.countP p := by
  by_cases h : S.any p = true
  · have hp := (any_iff_pos S p).mp h
    rw [ite_eq_left h]
    omega
  · have hp : ¬ 0 < S.countP p := fun e => h ((any_iff_pos S p).mpr e)
    rw [ite_eq_right h]
    omega

/-- No outside degree is lost if each outside vertex has at most one neighbor in the cluster. -/
theorem degree_outside_of_unique (S : List (Fin n)) (nd : S.Nodup)
    (exclusive : ∀ x ∈ outside S, S.countP (G.adj x) ≤ 1) (i : Fin (outside S).length) :
    (graph G S).degree i.succ = G.degree ((outside S).get i) := by
  let x := (outside S).get i
  have hd := degree_outside G S nd i
  change (graph G S).degree i.succ + S.countP (G.adj x) =
    G.degree x + (if S.any (G.adj x) then 1 else 0) at hd
  have ht := exclusive x (List.get_mem _ _)
  rw [any_indicator S (G.adj x) ht] at hd
  exact Nat.add_right_cancel hd

/-- With private external neighbors the root degree equals the full number of
incidences from the contracted set to its complement. -/
theorem degree_root_of_unique (S : List (Fin n))
    (exclusive : ∀ x ∈ outside S, S.countP (G.adj x) ≤ 1) :
    (graph G S).degree 0 = incidences G S (outside S) := by
  rw [degree_root,incidences_symm]
  generalize he : outside S = xs at exclusive ⊢
  clear he
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := exclusive x (by simp)
    have ht := ih (fun y hy => exclusive y (by simp [hy]))
    change (x :: xs).countP (fun x => S.any (G.adj x)) =
      S.countP (G.adj x) + incidences G xs S
    rw [List.countP_cons,ht]
    exact (congrArg (incidences G xs S + ·) (any_indicator S (G.adj x) hx)).trans (Nat.add_comm ..)

/-- A three-vertex cluster with disjoint outside neighbor sets can be contracted
while preserving the minimum degree. Connectedness is only needed for lifting cycles. -/
theorem minDegree_three_vertex_cluster (S : List (Fin n)) (nd : S.Nodup) (hsize : S.length=3)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (exclusive : ∀ x ∈ outside S, S.countP (G.adj x) ≤ 1) :
    ∀ i, 3 ≤ (graph G S).degree i := by
  intro i
  cases i using Fin.cases with
  | succ j => rw [degree_outside_of_unique G S nd exclusive]; exact hdeg _
  | zero =>
    rw [degree_root_of_unique G S exclusive]
    have ext (u : Fin n) (hu : u ∈ S) : 0 < (outside S).countP (G.adj u) := by
      have hs := (split_perm S nd).countP_eq (G.adj u)
      change (S ++ outside S).countP (G.adj u) = G.degree u at hs
      rw [List.countP_append] at hs
      have hlt : S.countP (G.adj u) < S.length := by
        have h₁ : S.countP (G.adj u) ≤ S.length := List.countP_le_length
        have h₂ : S.countP (G.adj u) ≠ S.length := by
          intro hh
          have := List.countP_eq_length.mp hh u hu
          simp [G.loopless] at this
        omega
      have := hdeg u
      omega
    have bound (ys : List (Fin n)) (sub : ys ⊆ S) :
        ys.length ≤ incidences G ys (outside S) := by
      induction ys with
      | nil => simp [incidences]
      | cons x ys ih =>
        have hx := ext x (sub (by simp))
        have ht := ih (fun _ hy => sub (by simp [hy]))
        change ys.length+1 ≤ (outside S).countP (G.adj x) + incidences G ys (outside S)
        omega
    simpa [hsize] using bound S (fun _ h => h)

private theorem exclusive_triple {a b c : Fin n}
    (hab : ∀ x ∈ outside [a,b,c], G.adj x a = true → G.adj x b = true → False)
    (hbc : ∀ x ∈ outside [a,b,c], G.adj x b = true → G.adj x c = true → False)
    (hac : ∀ x ∈ outside [a,b,c], G.adj x a = true → G.adj x c = true → False) :
    ∀ x ∈ outside [a,b,c], [a,b,c].countP (G.adj x) ≤ 1 := by
  intro x hx
  have ab := hab x hx
  have bc := hbc x hx
  have ac := hac x hx
  cases xa : G.adj x a <;> cases xb : G.adj x b <;> cases xc : G.adj x c <;>
    simp_all

private theorem no_shared_external (h4 : ¬ G.HasCycleOfLen 4) {u v w x : Fin n}
    (hne : u ≠ v) (hx : x ≠ w) (hwu : G.adj w u = true) (hwv : G.adj w v = true)
    (hxu : G.adj x u = true) (hxv : G.adj x v = true) : False :=
  hx (common_neighbor_unique_of_no_four h4 hne ((G.symm _ _).trans hxu)
    ((G.symm _ _).trans hxv) ((G.symm _ _).trans hwu) ((G.symm _ _).trans hwv))

theorem unique_outside_of_triangle (h4 : ¬ G.HasCycleOfLen 4) {a b c : Fin n}
    (ab : G.adj a b = true) (bc : G.adj b c = true) (ca : G.adj c a = true) :
    ∀ x ∈ outside [a,b,c], [a,b,c].countP (G.adj x) ≤ 1 := by
  have ne {u v} (e : G.adj u v = true) : u ≠ v := by rintro rfl; simp [G.loopless] at e
  apply exclusive_triple G
  · intro x hx
    have ex : x ≠ c := by simp [outside] at hx; grind
    exact no_shared_external G h4 (ne ab) ex ca ((G.symm _ _).trans bc)
  · intro x hx
    have ex : x ≠ a := by simp [outside] at hx; grind
    exact no_shared_external G h4 (ne bc) ex ab ((G.symm _ _).trans ca)
  · intro x hx
    have ex : x ≠ b := by simp [outside] at hx; grind
    exact no_shared_external G h4 (ne ca).symm ex ((G.symm _ _).trans ab) bc

/-- For a two-edge path on no triangle at either edge, a square-free host
also has no outside vertex adjacent to both endpoints. -/
theorem unique_outside_of_triangle_free_path (h4 : ¬ G.HasCycleOfLen 4) {a b c : Fin n}
    (ac : a ≠ c) (ab : G.adj a b = true) (bc : G.adj b c = true)
    (freeAB : ∀ x, G.adj x a = true → G.adj x b = true → False)
    (freeBC : ∀ x, G.adj x b = true → G.adj x c = true → False) :
    ∀ x ∈ outside [a,b,c], [a,b,c].countP (G.adj x) ≤ 1 := by
  apply exclusive_triple G (fun x _ => freeAB x) (fun x _ => freeBC x)
  intro x hx
  have ex : x ≠ b := by simp [outside] at hx; grind
  exact no_shared_external G h4 ac ex ((G.symm _ _).trans ab) bc

/-- Minimum order forces a dyadic cycle after any eligible triple is contracted. -/
theorem contracted_three_has_power (hG : MinimalCounterexample G) (S : List (Fin n))
    (nd : S.Nodup) (hsize : S.length = 3) (exclusive : ∀ x ∈ outside S, S.countP (G.adj x) ≤ 1) :
    ∃ k, (graph G S).HasCycleOfLen (2^k) := by
  have hl := (split_perm S nd).length_eq
  simp only [List.length_append,List.length_finRange,hsize] at hl
  exact hG.smaller_hasPower _ (by omega) _ (Nat.zero_lt_succ _)
    (minDegree_three_vertex_cluster G S nd hsize hG.minDegree exclusive)

/-- The contracted cycle passes through the cluster between two ports. Its internal
list contains all the remaining cycle vertices, in order, outside the cluster. -/
structure Passage (S : List (Fin n)) (L : Nat) where
  entry : Fin n
  exitPort : Fin n
  entry_mem : entry ∈ S
  exit_mem : exitPort ∈ S
  inner : List (Fin n)
  length_eq : inner.length + 1 = L
  nodup : inner.Nodup
  exterior : ∀ x ∈ inner, x ∉ S
  walk : SegmentWalk G entry (entry :: inner) exitPort

private theorem final_walk {m : Nat} (f : Fin (m+1) → Fin n) (z : Fin n)
    (edges : ∀ i : Fin m, G.adj (f i.castSucc) (f i.succ) = true)
    (finalEdge : G.adj (f (Fin.last m)) z = true) :
    SegmentWalk G (f 0) ((List.finRange (m+1)).map f) z := by
  induction m with
  | zero =>
    simpa [List.finRange_succ] using (SegmentWalk.step finalEdge (.nil z))
  | succ m ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map]
    exact .step (edges 0) (ih (fun i => f i.succ) (fun i => edges i.succ) finalEdge)

/-- Lift the outside part of any quotient cycle. If it visits the merged vertex,
the entire interface it uses consists of its entry and exit ports. -/
theorem lift_or_passage (S : List (Fin n)) {L : Nat} (hc : (graph G S).HasCycleOfLen L) :
    G.HasCycleOfLen L ∨ Nonempty (Passage G S L) := by
  obtain ⟨hl,c,inj,edges⟩ := hc
  let vs := outside S
  have nd : vs.Nodup := (List.nodup_finRange n).filter _
  have vinj : Function.Injective vs.get := fun _ _ e => Fin.ext (nd.getElem_inj.mp e)
  by_cases hub : ∃ i, c i = 0
  · obtain ⟨m,rfl⟩ : ∃ m, L = m+1+1 := ⟨L-2, by omega⟩
    obtain ⟨base,hbase⟩ := hub
    obtain ⟨g,gi,ge,gstart⟩ := EdgeContraction.rotate_to_first (graph G S) base c inj edges
    have gz : g 0 = 0 := gstart.trans hbase
    have nonzero (i : Fin (m+1)) : g i.succ ≠ 0 :=
      fun he => i.succ_ne_zero (gi (he.trans gz.symm))
    let idx (i : Fin (m+1)) := (g i.succ).pred (nonzero i)
    let f := vs.get ∘ idx
    have succEq (i : Fin (m+1)) : (idx i).succ = g i.succ := Fin.succ_pred ..
    have fi : Function.Injective f := by
      intro i j e
      exact Fin.succ_inj.mp (gi ((succEq i).symm.trans ((congrArg Fin.succ (vinj e)).trans (succEq j))))
    have eStart : EdgeContraction.next (0 : Fin (m+1+1)) = (0 : Fin (m+1)).succ := by
      apply Fin.ext
      simp [EdgeContraction.next_val]
    have endStep : EdgeContraction.next (Fin.last m).succ = (0 : Fin (m+1+1)) := by
      apply Fin.ext
      simp [EdgeContraction.next_val]
    have entryAdj := ge 0
    have exitAdj := ge (Fin.last m).succ
    rw [eStart,gz,← succEq] at entryAdj
    rw [endStep,gz,← succEq] at exitAdj
    obtain ⟨a,ha,ea⟩ := List.any_eq_true.mp entryAdj
    obtain ⟨b,hb,eb⟩ := List.any_eq_true.mp exitAdj
    have pathEdges (i : Fin m) : G.adj (f i.castSucc) (f i.succ) = true := by
      have h := ge i.castSucc.succ
      have he : EdgeContraction.next i.castSucc.succ = i.succ.succ := by
        apply Fin.ext
        have hv := i.isLt
        simp [EdgeContraction.next_val,show i.val+1+1 < m+1+1 by omega]
      rw [he,←succEq,←succEq] at h
      exact h
    refine Or.inr ⟨⟨a,b,ha,hb,(List.finRange (m+1)).map f,by simp,
      List.pairwise_map.mpr ((List.nodup_finRange _).imp fun he e => he (fi e)),?_,?_⟩⟩
    · rintro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      have h : f i ∈ outside S := List.get_mem _ _
      simpa [outside] using h
    · exact .step ((G.symm _ _).trans ea) (final_walk G f b pathEdges eb)
  · let idx (i : Fin L) := (c i).pred (fun e => hub ⟨i,e⟩)
    have h (i : Fin L) : (idx i).succ = c i := Fin.succ_pred ..
    refine Or.inl ⟨hl,vs.get ∘ idx,?_,?_⟩
    · intro i j e
      exact inj ((h i).symm.trans ((congrArg Fin.succ (vinj e)).trans (h j)))
    · intro i
      have e := edges i
      rw [← h,← h] at e
      exact e

/-- Insert any short route inside the cluster into the exposed passage. -/
theorem Passage.close {S : List (Fin n)} {L : Nat} (p : Passage G S L)
    {ys : List (Fin n)} (route : SegmentWalk G p.exitPort ys p.entry)
    (hn : (p.entry :: ys).Nodup) (hi : ∀ x ∈ ys, x ∈ S) (hl : 3≤L+ys.length) :
    G.HasCycleOfLen (L+ys.length) := by
  have hd : ((p.entry :: p.inner) ++ ys).Nodup := by
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,List.pairwise_append.mpr ⟨p.nodup,(List.nodup_cons.mp hn).2,?_⟩⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact p.exterior _ h p.entry_mem
      · exact (List.nodup_cons.mp hn).1 h
    · rintro x hx y hy rfl
      exact p.exterior x hx (hi _ hy)
  have hlen : ((p.entry :: p.inner) ++ ys).length = L+ys.length := by
    simp only [List.length_append,List.length_cons,p.length_eq]
  exact hlen ▸ ((p.walk.append route).toCycle hd (by omega))

theorem Passage.close_same {S : List (Fin n)} {L : Nat} (p : Passage G S L)
    (hl : 3≤L) (e : p.exitPort = p.entry) : G.HasCycleOfLen L := by
  have route : SegmentWalk G p.exitPort [] p.entry := by rw [e]; exact .nil _
  exact p.close G route (by simp) (by simp) hl

theorem Passage.close_one {S : List (Fin n)} {L : Nat} (p : Passage G S L) (hl : 3≤L)
    (e : G.adj p.exitPort p.entry = true) : G.HasCycleOfLen (L+1) := by
  have ne : p.entry ≠ p.exitPort := by
    intro h
    rw [h,G.loopless] at e
    contradiction
  exact p.close G (.step e (.nil p.entry)) (by simp [ne])
    (by
      intro x hx
      obtain rfl : x = p.exitPort := by simpa using hx
      exact p.exit_mem)
    (by change 3 ≤ L+1; omega)

theorem Passage.close_two {S : List (Fin n)} {L : Nat} (p : Passage G S L) (hl : 3≤L)
    (ne : p.entry ≠ p.exitPort) (w : Fin n) (hw : w ∈ S)
    (e : G.adj p.exitPort w = true) (f : G.adj w p.entry = true) :
    G.HasCycleOfLen (L+2) := by
  have nw : p.entry ≠ w := by intro h; rw [h,G.loopless] at f; contradiction
  have np : p.exitPort ≠ w := by intro h; rw [h,G.loopless] at e; contradiction
  exact p.close G (.step e (.step f (.nil p.entry))) (by simp [ne,nw,np])
    (by intro x hx; rcases (by simpa using hx : x=p.exitPort ∨ x=w) with rfl | rfl
        · exact p.exit_mem
        · exact hw)
    (by change 3 ≤ L+2; omega)

/-- A quotient cycle through a triangle either survives at the same length or
has two simultaneous lifts using the same outside passage. -/
theorem triangle_lift {a b c : Fin n}
    (ab : G.adj a b = true) (bc : G.adj b c = true) (ca : G.adj c a = true)
    {L : Nat} (hc : (graph G [a,b,c]).HasCycleOfLen L) :
    G.HasCycleOfLen L ∨ (G.HasCycleOfLen (L+1) ∧ G.HasCycleOfLen (L+2)) := by
  rcases lift_or_passage G [a,b,c] hc with h | q
  · exact .inl h
  obtain ⟨p⟩ := q
  by_cases he : p.entry = p.exitPort
  · exact .inl (p.close_same G hc.choose he.symm)
  have revAB := (G.symm b a).trans ab
  have revBC := (G.symm c b).trans bc
  have revCA := (G.symm a c).trans ca
  have ports : G.adj p.exitPort p.entry = true ∧
      ∃ w ∈ [a,b,c], G.adj p.exitPort w = true ∧ G.adj w p.entry = true := by
    have e : p.entry=a ∨ p.entry=b ∨ p.entry=c := by simpa using p.entry_mem
    have f : p.exitPort=a ∨ p.exitPort=b ∨ p.exitPort=c := by simpa using p.exit_mem
    grind
  obtain ⟨adjPort,w,hw,entry,exitEdge⟩ := ports
  exact .inr ⟨p.close_one G hc.choose adjPort,p.close_two G hc.choose he w hw entry exitEdge⟩

/-- On a triangle in a minimal counterexample, contracting its three vertices
forces both one and two more than the same power of two. -/
theorem triangle_forces_power_plus_one_and_two (hG : MinimalCounterexample G) {a b c : Fin n}
    (ab : G.adj a b = true) (bc : G.adj b c = true) (ca : G.adj c a = true) :
    ∃ k, 2 ≤ k ∧ G.HasCycleOfLen (2^k+1) ∧ G.HasCycleOfLen (2^k+2) := by
  have ne {u v} (e : G.adj u v = true) : u ≠ v := by rintro rfl; simp [G.loopless] at e
  obtain ⟨k,hc⟩ := contracted_three_has_power G hG [a,b,c]
    (by simp [ne ab,ne bc,(ne ca).symm]) rfl (unique_outside_of_triangle G hG.no_four ab bc ca)
  have hk : 2 ≤ k := by
    have hl := hc.choose
    by_cases h : k=0 ∨ k=1
    · rcases h with rfl | rfl <;> contradiction
    · omega
  exact ⟨k,hk,(triangle_lift G ab bc ca hc).resolve_left (fun h => hG.noPower ⟨k,h⟩)⟩

/-- Uncontracting an induced two-edge path can use zero, one or two internal
edges, according to the pair of ports chosen by the outside cycle. -/
theorem path_lift {a b c : Fin n} (ab : G.adj a b = true) (bc : G.adj b c = true)
    {L : Nat} (hc : (graph G [a,b,c]).HasCycleOfLen L) :
    G.HasCycleOfLen L ∨ G.HasCycleOfLen (L+1) ∨ G.HasCycleOfLen (L+2) := by
  rcases lift_or_passage G [a,b,c] hc with h | q
  · exact .inl h
  obtain ⟨p⟩ := q
  by_cases he : p.entry=p.exitPort
  · exact .inl (p.close_same G hc.choose he.symm)
  have revAB := (G.symm b a).trans ab
  have revBC := (G.symm c b).trans bc
  have ports : G.adj p.exitPort p.entry = true ∨
      (G.adj p.exitPort b = true ∧ G.adj b p.entry = true) := by
    have e : p.entry=a ∨ p.entry=b ∨ p.entry=c := by simpa using p.entry_mem
    have f : p.exitPort=a ∨ p.exitPort=b ∨ p.exitPort=c := by simpa using p.exit_mem
    grind
  exact .inr (ports.imp (p.close_one G hc.choose) fun h =>
    p.close_two G hc.choose he b (by simp) h.1 h.2)

theorem path_forces_power_plus_one_or_two (hG : MinimalCounterexample G) {a b c : Fin n}
    (ac : a ≠ c) (ab : G.adj a b = true) (bc : G.adj b c = true)
    (freeAB : ∀ x, G.adj x a = true → G.adj x b = true → False)
    (freeBC : ∀ x, G.adj x b = true → G.adj x c = true → False) :
    ∃ k, G.HasCycleOfLen (2^k+1) ∨ G.HasCycleOfLen (2^k+2) := by
  have ne {u v} (e : G.adj u v = true) : u ≠ v := by rintro rfl; simp [G.loopless] at e
  obtain ⟨k,hc⟩ := contracted_three_has_power G hG [a,b,c] (by simp [ne ab,ne bc,ac]) rfl
    (unique_outside_of_triangle_free_path G hG.no_four ac ab bc freeAB freeBC)
  exact ⟨k,(path_lift G ab bc hc).resolve_left (fun h => hG.noPower ⟨k,h⟩)⟩

end ClusterContraction
end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

theorem HasEdgeCycle.common_neighbor_of_three {n : Nat} {G : SimpleGraphFin n} {u v : Fin n}
    (hc : HasEdgeCycle G u v 3) :
    ∃ w, G.adj u w = true ∧ G.adj v w = true := by
  obtain ⟨_,c,_,edge,seam⟩ := hc
  have a : G.adj (c 0) (c 1) = true := edge 0
  have b : G.adj (c 2) (c 1) = true := (G.symm _ _).trans (edge 1)
  change (c 0=u ∧ c 2=v) ∨ (c 0=v ∧ c 2=u) at seam
  rcases seam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨c 1,a,b⟩
  · exact ⟨c 1,b,a⟩

/-- An edge outside all triangles has a power-plus-one witness of length at least five. -/
theorem MinimalCounterexample.nontriangle_edge_cycle {n : Nat} {G : SimpleGraphFin n}
    (hG : MinimalCounterexample G) {u v : Fin n} (e : G.adj u v = true)
    (ht : ¬∃ w, G.adj u w = true ∧ G.adj v w = true) :
    ∃ k, 2 ≤ k ∧ HasEdgeCycle G u v (2^k+1) := by
  obtain ⟨k,hc⟩ := EdgeContraction.edge_on_power_succ_cycle G hG.smaller_hasPower hG.noPower
    hG.minDegree e
  have hz : k ≠ 0 := by
    rintro rfl
    have h : 3 ≤ 2 := hc.choose
    contradiction
  have ho : k ≠ 1 := by
    rintro rfl
    exact ht ((show HasEdgeCycle G u v 3 from hc).common_neighbor_of_three)
  exact ⟨k,by omega,hc⟩

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- A traversal of a quotient walk in the original graph. Each step records its
outgoing edge. An expanded triangle is entered at `u`, left at `exit`, and
also offers the route through its third vertex `tip`. The indices count all
quotient vertices and expanded triangles, and list all available departures. -/
inductive MixedTriangleWalk {n : Nat} (G : SimpleGraphFin n) :
    Fin n → Fin n → Nat → Nat → List (Fin n) → Prop where
  | nil (u : Fin n) : MixedTriangleWalk G u u 0 0 []
  | ordinary {u next last m t pool}
      (out : G.adj u next = true) (tail : MixedTriangleWalk G next last m t pool) :
      MixedTriangleWalk G u last (m+1) t (u :: pool)
  | triangle {u tip exit next last m t pool}
      (direct : G.adj u exit = true) (toTip : G.adj u tip = true)
      (fromTip : G.adj tip exit = true) (out : G.adj exit next = true)
      (tail : MixedTriangleWalk G next last m t pool) :
      MixedTriangleWalk G u last (m+1) (t+1) (u :: tip :: exit :: pool)

namespace MixedTriangleWalk

variable {n m t : Nat} {G : SimpleGraphFin n} {u v : Fin n} {pool : List (Fin n)}

theorem marked_le (p : MixedTriangleWalk G u v m t pool) : t ≤ m := by
  induction p <;> omega

private theorem routes (p : MixedTriangleWalk G u v m t pool) :
    ∃ gains, gains.sum = t ∧ GaplessGains gains ∧ RouteChain G u v (m+t) gains pool := by
  induction p with
  | nil => exact ⟨[],rfl,True.intro,.nil _⟩
  | @ordinary u next last m t pool out tail ih =>
    obtain ⟨gains,eq,hg,rest⟩ := ih
    have walk : SegmentWalk G u [u] next := .step out (.nil _)
    have chain := RouteChain.cons (gain := 0) walk walk (List.Sublist.refl _)
      (List.Sublist.refl _) rfl rest
    exact ⟨0::gains,by simp [eq],⟨Nat.zero_le _,hg⟩,by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using chain⟩
  | @triangle u tip exit next last m t pool direct toTip fromTip out tail ih =>
    obtain ⟨gains,eq,hg,rest⟩ := ih
    have short : SegmentWalk G u [u,exit] next := .step direct (.step out (.nil _))
    have long : SegmentWalk G u [u,tip,exit] next := .step toTip (.step fromTip (.step out (.nil _)))
    have sub : [u,exit].Sublist [u,tip,exit] :=
      List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
    have chain := RouteChain.cons (gain := 1) short long sub (List.Sublist.refl _) rfl rest
    refine ⟨1::gains,by simp [eq,Nat.add_comm],⟨by omega,hg⟩,?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using chain

/-- Every integer between the all-direct and all-detoured lift is attained on
the actual closed traversal. Duplicate-freeness keeps every lift simple. -/
theorem interval (p : MixedTriangleWalk G u u m t pool) (distinct : pool.Nodup)
    (hm : 3 ≤ m) {L : Nat} (lo : m+t ≤ L) (hi : L ≤ m+2*t) :
    G.HasCycleOfLen L := by
  obtain ⟨gains,total,gapless,chain⟩ := p.routes
  exact chain.interval distinct gapless (by omega) lo (by omega)

/-- A dyadic quotient cycle with at least half its vertices expanded contains
a lift of length twice the quotient length. -/
theorem doubled_dyadic {k : Nat} (p : MixedTriangleWalk G u u (2^k) t pool)
    (distinct : pool.Nodup) (hm : 3 ≤ 2^k) (half : 2^k ≤ 2*t) :
    G.HasCycleOfLen (2^(k+1)) := by
  have ht := p.marked_le
  rw [Nat.pow_succ]
  exact p.interval distinct hm (by omega) (by omega)

/-- In a dyadic-cycle-free host, every dyadic quotient cycle must visit at
least one expanded triangle and strictly fewer than half its vertices may
be expanded. -/
theorem sparse_on_dyadic {k : Nat} (p : MixedTriangleWalk G u u (2^k) t pool)
    (distinct : pool.Nodup) (hm : 3 ≤ 2^k) (noPower : ¬∃ j, G.HasCycleOfLen (2^j)) :
    0 < t ∧ 2*t < 2^k := by
  constructor
  · apply Nat.pos_of_ne_zero
    rintro rfl
    exact noPower ⟨k,p.interval distinct hm (by omega) (by omega)⟩
  · exact Nat.lt_of_not_ge (fun h => noPower ⟨k+1,p.doubled_dyadic distinct hm h⟩)

end MixedTriangleWalk
end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

private theorem two_products_le_squares (a b : Nat) : a*b+b*a ≤ a*a+b*b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d,rfl⟩ := Nat.le.dest h
    simp only [Nat.add_mul,Nat.mul_add]; omega
  · obtain ⟨d,rfl⟩ := Nat.le.dest h
    simp only [Nat.add_mul,Nat.mul_add]; omega

private theorem sum_products_le_squares (a : Nat) (xs : List Nat) :
    a*xs.sum + xs.sum*a ≤ xs.length*(a*a) + (xs.map fun x => x*x).sum := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have := two_products_le_squares a b
    simp only [List.sum_cons,List.length_cons,List.map_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

private theorem cauchy_degree_list (xs : List Nat) :
    xs.sum * xs.sum ≤ xs.length * (xs.map fun x => x*x).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := sum_products_le_squares a xs
    simp only [List.sum_cons,List.length_cons,List.map_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega

private theorem list_sum_add_map {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem list_sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map fun x => f x y).sum)).sum := by
  induction xs with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,list_sum_add_map]

private theorem sum_over_neighbors {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h,ih]

private theorem scalar_countP {α : Type} (xs : List α) (p : α → Bool) (v : Nat) :
    (xs.map (fun x => if p x then v else 0)).sum = xs.countP p * v := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h,ih,Nat.add_mul,Nat.add_comm]

private theorem degree_weighted_incidence {n : Nat} (G : SimpleGraphFin n) (f : Fin n → Nat) :
    ((List.finRange n).map (fun x => ((neighbors G x).map f).sum)).sum =
      ((List.finRange n).map (fun y => G.degree y * f y)).sum := by
  let xs := List.finRange n
  calc
    _ = (xs.map (fun x => (xs.map (fun y => if G.adj x y then f y else 0)).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      exact fun x _ => sum_over_neighbors xs _ _
    _ = (xs.map (fun y => (xs.map (fun x => if G.adj x y then f y else 0)).sum)).sum :=
      list_sum_comm .. 
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro y _
      have hf : (fun x => if G.adj x y then f y else 0) =
          (fun x => if G.adj y x then f y else 0) := funext (fun x => by rw [G.symm x y])
      rw [hf]
      exact scalar_countP xs (G.adj y) (f y)

private theorem sum_bounded_by_const {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Handshaking for the degree-sum definition of the number of undirected edges. -/
theorem degree_sum_eq_twice_edgeCount {n : Nat} (G : SimpleGraphFin n) :
    ((List.finRange n).map G.degree).sum = 2 * edgeCount G := by
  have even (xs : List (Fin n)) : ∃ k, incidences G xs xs = 2*k := by
    induction xs with
    | nil => exact ⟨0,rfl⟩
    | cons a xs ih =>
      obtain ⟨k,h⟩ := ih
      have he := incidences_erase_vertex G (a::xs) (List.mem_cons_self ..)
      simp only [List.erase_cons_head,h] at he
      exact ⟨(a::xs).countP (G.adj a)+k,by omega⟩
  obtain ⟨k,h⟩ := even (List.finRange n)
  change ((List.finRange n).map G.degree).sum = 2*k at h
  unfold edgeCount
  omega

/-- Reiman's square-free density bound, expressed using the integer degree sum D:
D squared is at most n times the sum of n(n-1) and D. -/
theorem square_free_degree_sum_bound {n : Nat} (G : SimpleGraphFin n) (h4 : ¬G.HasCycleOfLen 4) :
    let D := ((List.finRange n).map G.degree).sum
    D*D ≤ n*(n*(n-1)+D) := by
  let xs := List.finRange n
  have hwalk := sum_bounded_by_const xs (fun x => ((neighbors G x).map
    (fun y => G.degree y-1)).sum) (n-1) (fun x _ => two_step_neighborhood_bound G x h4)
  rw [degree_weighted_incidence G (fun y => G.degree y-1)] at hwalk
  have sq (x : Fin n) : G.degree x * G.degree x = G.degree x * (G.degree x-1) + G.degree x := by
    cases G.degree x <;> simp [Nat.mul_add]
  have total : (xs.map (fun x => G.degree x*G.degree x)).sum ≤ n*(n-1)+(xs.map G.degree).sum := by
    rw [List.map_congr_left (fun x _ => sq x),list_sum_add_map]
    exact Nat.add_le_add_right (by simpa [xs] using hwalk) _
  have hc := cauchy_degree_list (xs.map G.degree)
  simp only [List.length_map,List.map_map,Function.comp_def] at hc
  change (xs.map G.degree).sum * (xs.map G.degree).sum ≤ _
  exact Nat.le_trans hc (by simpa [xs] using Nat.mul_le_mul_left n total)

/-- An unconditional threshold that already forces a square, without a minimum-degree hypothesis. -/
theorem hasPower_of_edgeCount_reiman {n : Nat} (G : SimpleGraphFin n)
    (hdense : n*(n*(n-1)+2*edgeCount G) < (2*edgeCount G)*(2*edgeCount G)) :
    ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  refine ⟨2,Classical.byContradiction (fun h4 => ?_)⟩
  have h := square_free_degree_sum_bound G h4
  dsimp only at h
  rw [degree_sum_eq_twice_edgeCount G] at h
  exact Nat.not_lt_of_ge h hdense

end ErdosGyarfas.Structural


/-! ## Partial ladder matchings -/

namespace ErdosGyarfas.Structural

/-- Two parallel rungs on disjoint path segments. No matching outside the two
specified positions, and no maximality of the paths, is required. -/
theorem cycle_of_partial_matching {n s t : Nat} {G : SimpleGraphFin n} {u v x y : Fin n}
    (P : BoundedPath G u v s) (Q : BoundedPath G x y t) {i j a b : Nat}
    (hp : i+a ≤ s) (hq : j+b ≤ t) (hlen : 3 ≤ a+b+2)
    (apart : ∀ k l, k ≤ a → l ≤ b → P.vertex (i+k) ≠ Q.vertex (j+l))
    (rung₀ : G.adj (P.vertex i) (Q.vertex j) = true)
    (rung₁ : G.adj (P.vertex (i+a)) (Q.vertex (j+b)) = true) :
    G.HasCycleOfLen (a+b+2) := by
  apply cycle_of_linked_paths (P.segment i a hp) (Q.segment j b hq).reverse
    (fun k l hk hl => apart k (b-l) hk (by omega)) rung₁ ((G.symm _ _).trans rung₀) hlen

/-- A periodically spaced matching of odd stride realizes a dyadic cycle on long
enough parallel rails. First find a Mersenne number divisible by the stride. -/
theorem odd_stride_divides_mersenne (s : Nat) (odd : s%2 = 1) :
    ∃ a, 0 < a ∧ a ≤ s ∧ s ∣ (2^a-1) := by
  have pos : 0 < s := by omega
  let residues := (List.range (s+1)).map (fun j => 2^j % s)
  have collision : ∃ i j : Nat, i < j ∧ j ≤ s ∧ 2^i % s = 2^j % s := by
    apply Classical.byContradiction
    intro distinct
    have nd : residues.Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      have bound : j ≤ s := by simp [residues] at hj; omega
      intro he
      exact distinct ⟨i,j,lt,bound,by simpa [residues] using he⟩
    have incl : residues ⊆ List.range s := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact List.mem_range.mpr (Nat.mod_lt _ pos)
    have impossible := nd.length_le_of_subset incl
    simp [residues] at impossible
    omega
  obtain ⟨i,j,hij,hj,he⟩ := collision
  let a := j-i
  have hj' : j=i+a := by dsimp [a]; omega
  have hi' : 2^i % s ≤ 2^i := Nat.mod_le _ _
  have hx := Nat.dvd_sub_mod (n := s) (2^j)
  have hy := Nat.dvd_sub_mod (n := s) (2^i)
  rw [← he] at hx
  have hd := Nat.dvd_sub hx hy
  have sub : (2^j - 2^i%s) - (2^i-2^i%s) = 2^j-2^i := by omega
  rw [sub, hj', Nat.pow_add] at hd
  have hfactor : 2^i * (2^a-1) = 2^i * 2^a-2^i := by rw [Nat.mul_sub, Nat.mul_one]
  have cop : Nat.Coprime s 2 := by
    change Nat.gcd s 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, odd]
    simp
  refine ⟨a, by dsimp [a]; omega, by dsimp [a]; omega, ?_⟩
  exact (cop.pow_right i).dvd_of_dvd_mul_left (hfactor ▸ hd)

theorem odd_stride_ladder_hasPower {n length : Nat} {G : SimpleGraphFin n} {u v x y : Fin n}
    (P : BoundedPath G u v length) (Q : BoundedPath G x y length)
    (apart : ∀ i j, i ≤ length → j ≤ length → P.vertex i ≠ Q.vertex j)
    (s : Nat) (odd : s%2 = 1) (span : 2^s-1 ≤ length)
    (rungs : ∀ i, i ≤ length → s ∣ i → G.adj (P.vertex i) (Q.vertex i) = true) :
    ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  obtain ⟨a,apos,ale,div⟩ := odd_stride_divides_mersenne s odd
  let d := 2^a-1
  have hpow : 2^a ≤ 2^s := Nat.pow_le_pow_right (by decide) ale
  have dpos := Nat.one_lt_two_pow (show a ≠ 0 by omega)
  have hlen : d ≤ length := by dsimp [d]; omega
  have e : d+d+2 = 2^(a+1) := by rw [Nat.pow_succ]; dsimp [d]; omega
  refine ⟨a+1, e ▸ ?_⟩
  apply cycle_of_partial_matching P Q (i:=0) (j:=0) (a:=d) (b:=d)
    (by omega) (by omega) (by dsimp [d]; omega)
  · intro k l hk hl
    simpa using apart k l (by omega) (by omega)
  · exact rungs 0 (by omega) (Nat.dvd_zero _)
  · simpa using rungs d hlen div

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- A periodic ladder can close a dyadic rectangle precisely when the sum of the
two rail spacings is nonzero modulo four. The bound on k makes the positive
direction usable on finite segments. -/
theorem periodic_rectangle_criterion (g : Nat) :
    g % 4 ≠ 0 ↔ ∃ k r : Nat, 2 ≤ k ∧ k ≤ g+1 ∧ 0 < r ∧ g*r+2 = 2^k := by
  constructor
  · intro good
    have step (s : Nat) (hs : s%2 = 1) (which : g=s ∨ g=2*s) :
        ∃ k r : Nat, 2 ≤ k ∧ k ≤ g+1 ∧ 0 < r ∧ g*r+2 = 2^k := by
      obtain ⟨a, apos, ale, t, ht⟩ := odd_stride_divides_mersenne s hs
      have big := Nat.one_lt_two_pow (show a ≠ 0 by omega)
      have htpos : 0 < t := by
        apply Nat.pos_of_ne_zero
        intro z
        simp [z] at ht
        omega
      rcases which with e | e
      · refine ⟨a+1, 2*t, by omega, by omega, by omega, ?_⟩
        rw [e, show s*(2*t) = 2*(s*t) by grind, ← ht, Nat.pow_succ]
        omega
      · refine ⟨a+1, t, by omega, by omega, htpos, ?_⟩
        rw [e, Nat.mul_assoc, ← ht, Nat.pow_succ]
        omega
    by_cases h : g%2 = 1
    · exact step g h (.inl rfl)
    · exact step (g/2) (by omega) (.inr (by omega))
  · rintro ⟨k,r,hk,_,_,he⟩ bad
    have e : k = (k-2)+2 := by omega
    have dp : 4 ∣ 2^k := by
      refine ⟨2^(k-2), ?_⟩
      conv => lhs; rw [e, Nat.pow_add]
      simp [Nat.mul_comm]
    have dg : 4 ∣ g*r := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero bad) _
    omega

/-- The threshold depends solely on the two spacings. The rails may occur as
segments of larger paths or cyclic orderings, and the matching may stop at the
end of the segment. -/
theorem periodic_partial_matching_hasPower {n s t a b q : Nat}
    {G : SimpleGraphFin n} {u v x y : Fin n}
    (P : BoundedPath G u v s) (Q : BoundedPath G x y t)
    (apart : ∀ i j, i ≤ s → j ≤ t → P.vertex i ≠ Q.vertex j)
    (good : (a+b)%4 ≠ 0) (enough : 2^(a+b+1) ≤ (a+b)*q+2)
    (top : a*q ≤ s) (bottom : b*q ≤ t)
    (rungs : ∀ j, j ≤ q → G.adj (P.vertex (a*j)) (Q.vertex (b*j)) = true) :
    ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  obtain ⟨k,r,hk,hcap,_,he⟩ := (periodic_rectangle_criterion (a+b)).mp good
  have gp : 0 < a+b := by omega
  have powCap := Nat.pow_le_pow_right (n:=2) (by decide) hcap
  have hr : r ≤ q := Nat.le_of_mul_le_mul_left (by omega : (a+b)*r ≤ (a+b)*q) gp
  have eq : a*r+b*r+2=2^k := by simpa only [Nat.add_mul] using he
  have minLen := Nat.pow_le_pow_right (n:=2) (by decide) hk
  refine ⟨k, eq ▸ ?_⟩
  apply cycle_of_partial_matching P Q (i:=0) (j:=0) (a:=a*r) (b:=b*r)
  · simpa only [Nat.zero_add] using Nat.le_trans (Nat.mul_le_mul_left a hr) top
  · simpa only [Nat.zero_add] using Nat.le_trans (Nat.mul_le_mul_left b hr) bottom
  · change 4 ≤ 2^k at minLen
    omega
  · intro i j hi hj
    simp only [Nat.zero_add]
    exact apart i j (Nat.le_trans hi (Nat.le_trans (Nat.mul_le_mul_left a hr) top))
      (Nat.le_trans hj (Nat.le_trans (Nat.mul_le_mul_left b hr) bottom))
  · simpa using rungs 0 (Nat.zero_le _)
  · simpa using rungs r hr

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- A partial matching is sufficient: only four labels, their rungs and four rail
edges enter the proof. The two possible diagonal identifications give squares. -/
theorem local_matching_rectangle {n : Nat} (G : SimpleGraphFin n) {α : Type}
    (top bot : α → Fin n) (ti : Function.Injective top) (bi : Function.Injective bot)
    (apart : ∀ i j, top i ≠ bot j) (a b c d : α)
    (ab : G.adj (top a) (top b) = true) (cd : G.adj (top c) (top d) = true)
    (ac : G.adj (bot a) (bot c) = true) (bd : G.adj (bot b) (bot d) = true)
    (rung : ∀ i ∈ [a,b,c,d], G.adj (top i) (bot i) = true) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  have ne {x y : Fin n} (edge : G.adj x y = true) : x ≠ y := by
    rintro rfl
    simp [G.loopless] at edge
  have rev {x y : Fin n} (edge : G.adj x y = true) : G.adj y x = true := (G.symm _ _).trans edge
  have ra := rung a (by simp)
  have rb := rung b (by simp)
  have rc := rung c (by simp)
  have rd := rung d (by simp)
  have square (bottom : G.adj (bot b) (bot a) = true) : G.HasCycleOfLen 4 := by
    exact four_cycle_of_common_neighbors (a := top a) (b := bot b) (x := top b) (y := bot a)
      (apart _ _) (apart _ _) ab (rev rb) ra bottom
  by_cases same : b=c
  · exact .inl (square (same ▸ rev ac))
  by_cases close : d=a
  · exact .inl (square (close ▸ bd))
  have w : SegmentWalk G (top a)
      [top a,top b,bot b,bot d,top d,top c,bot c,bot a] (top a) :=
    .step ab (.step rb (.step bd (.step (rev rd) (.step (rev cd)
      (.step rc (.step (rev ac) (.step (rev ra) (.nil _))))))))
  have topEq (u v : α) : top u=top v ↔ u=v := ⟨fun e => ti e,congrArg top⟩
  have botEq (u v : α) : bot u=bot v ↔ u=v := ⟨fun e => bi e,congrArg bot⟩
  have ba : b ≠ a := fun e => ne ab (congrArg top e.symm)
  have ca : c ≠ a := fun e => ne ac (congrArg bot e.symm)
  have db : d ≠ b := fun e => ne bd (congrArg bot e.symm)
  have dc : d ≠ c := fun e => ne cd (congrArg top e.symm)
  exact .inr (w.toCycle (by
    simp [topEq, botEq, apart, fun i j => (apart j i).symm, ba, ba.symm, ca, ca.symm, dc,
      db.symm, same, close, Ne.symm close]) (by change 3 ≤ 8; decide))

end ErdosGyarfas.Structural


/-! ## Eleven-vertex square and octagon certificate -/

namespace ErdosGyarfas.Structural.ElevenCertificate

def stateCount : Nat → Nat
  | 0 => 0x1
  | 1 => 0x1
  | 2 => 0x2
  | 3 => 0x4
  | 4 => 0x6
  | 5 => 0xa
  | 6 => 0xf
  | 7 => 0x16
  | 8 => 0x1c
  | 9 => 0x21
  | 10 => 0xe
  | _ => 0

def stateWords : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x80000000000000
  | 3 => 0xe00000000000018000000000000100000000000000
  | 4 => 0x17000000000000260000000000005400000000000068000000000000900000000000018
  | 5 => 0xd7000000000001660000000000024c0000000000096800000000000cd0000000000015a000000000002a400000000000c60000000000012c00000000000158
  | 6 => 0x65980000000000a930000000000425a000000000052b4000000000095680000000000cad000000000029520000000000c63000000000014c60000000000192c00000000002a58000000000062b00000000000a56000000000012ac00000000001958
  | 7 => 0x30cb300000000031526000000000a4ab4000000004095680000000048cad0000000005195a000000000932b400000000314c6000000000a192c00000000123258000000000c54b00000000028a56000000000494ac0000000006295800000000244ab00000000028956000000000492ac0000000008a558000000000c4ab0000000001495600000000030cac00000000049958
  | 8 => 0x3062a4c000000054095680000001228cad0000000244995a0000000a2464b00000002418a960000000443152c00000006092958000000050c52b00000001228956000000060492ac0000000849255800000005124ab00000001222956000000048312ac00000008862558000000090c4ab00000000a18956000000011312ac00000004852558000000050a4ab00000000914956000000011292ac00000001852558000000110c32b0000000221265600000001224cac00000001849958
  | 9 => 0x14183152600000c02a04ab40000122218a96000004414314ac000006048a255800000c10924ab00000180a24956000002114492ac00000c0488a558000010310c4ab00000121218956000002224312ac00000882862558000004850c4ab00000300898956000001211312ac00000242852558000014048a4ab00000140914956000000a12292ac00000242252558000002844a4ab0000022061495600000420c292ac00000241852558000002830a4ab0000004461495600000244430cac00000822449958000011030932b0000021061265600000300c24cac00000441849958
  | 10 => 0x302114492ac000a0242852558001402848a4ab00014050914956000c01211292ac00101841852558001104830a4ab00021090614956000840a0c292ac00024141852558003002230a4ab0000904461495600044220c24cac00084441849958
  | _ => 0

def stateScores : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x20
  | 3 => 0x18820
  | 4 => 0x8318c42
  | 5 => 0xc5214a521084
  | 6 => 0x1cc639ce6318c6318c6
  | 7 => 0x1284a1294a108421084210842108
  | 8 => 0x5296b5294a5294a5294a5294a5294a5294a
  | 9 => 0xc6318c6318c6318c6318c6318c6318c6318c6318c
  | 10 => 0x1ce739ce739ce739ce
  | _ => 0

def transitionData : Nat → Nat
  | 0 => 0x2
  | 1 => 0x100000000001006000000000100000000001002
  | 2 => 0x210000000002100e00000000120000000001200a00000000102000000000210a00000000120000000001200600000000210000000002100a000000002010000000020106000000002100000000021006000000002100000000021002
  | 3 => 0x4c80500000000000000000004c84100000000000000000004c48100000001230000000012301600000001320000000021301600000001302000000020311600000001320000000021300e00000003201000000032011600000003210000000032101600000000000000000004c48100000003210000000032101200000002301000000023010a00000002310000000023100a00000002310000000023100200000003012000000030120a00000003210000000032100e00000003210000000032100a000000013200000000213002000000032100000000321006000000010230000000013202000000000000000000000000000000031020000000302102000000031200000000312002000000032100000000321002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x50c09000000000000000000050c85000000000000000000050c810000004321000000043210260000000000000000000508c100000000000000000005048100000013024000000031421a00000034210000000342102200000014032000000310421200000024310000000324101a000000243100000003241006000000402310000004120322000000000000000000050c85000000000000000000050c8100000043201000000432012200000043210000000432102200000000000000000005048100000024310000000324100a00000043210000000432101e00000021340000000124300a00000021304000000024310a000000000000000000000000000000000000000000050c09000000304120000002401312000000000000000000050c810000003401200000034012120000000000000000000508c100000034210000000342101200000013420000000231400600000014320000000321400600000034210000000342100e000000140230000003014206000000000000000000000000000000000000000000050c0900000040123000000401231200000043210000000432101a0000004321000000043210160000004321000000043210120000000000000000000504c100000013204000000032410a00000023410000000234100200000020143000000104230200000014023000000301420a00000000000000000000000000000004321000000321040200000042301000000423010e00000003214000000032140200000002341000000123040200000043210000000432100e00000002143000000103240200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043210000000432100a0000004320100000043201060000004321000000043210060000004320100000043201020000004321000000043210020000000000000000000504c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x5508d000000000000000000055049000000000000000000055085000000000000000000055081000000000000000000054c09000000000000000000054c85000000000000000000054c810000000000000000000549050000000000000000000548c100000000000000000005448100000134052000001340522a00000143025000000431522a00000354210000004352103a00000154032000004310522a00000145023000003401522a00000254310000004325101200000000000000000005508d00000000000000000005500900000000000000000005508500000000000000000005508100000541230000005412303a000000000000000000054c85000000000000000000054c8100000543210000005432103a00000000000000000005490100000000000000000005448100000241305000000425311e00000245310000003425101600000453210000004532103600000241350000001425301600000251304000004025311e00000000000000000000000000000000000000000005508d000005042310000053120436000000000000000000055085000000000000000000055081000005402310000054120336000000000000000000054c85000000000000000000054c8100000543201000005432013600000543210000005432103600000000000000000005448100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005500d0000000000000000000550090000000000000000000550c50000000000000000000550c1000000000000000000054c0900000450123000004501232a000000000000000000054d0100000142350000001423502600000453210000004532102a0000000000000000000544c100000543210000005432103200000153204000004032511e00000253410000004235100600000250143000004105230600000154023000004301521e00000000000000000000000000000000000000000005504d000004210530000015043226000004235010000025340126000000000000000000055081000000000000000000054c090000043210500000054321260000041235000000152340260000000000000000000549050000045321000000453210260000000000000000000544c100000134502000002340510e00000123450000001234500e00000154320000004321500e00000150234000004012530e00000145023000003401520e00000000000000000000000000000000000000000005500d000000000000000000055009000005234100000052341026000000000000000000055081000000000000000000054c0900000543210000005432102e00000543210000005432102a0000054321000000543210260000000000000000000549010000000000000000000544c100000134520000002341500600000153204000004032511a00000154320000004321500600000250143000004105230a00000145023000003401521600000000000000000000000000000034521000002341050a00000000000000000005500900000032541000002143050a00000000000000000005508100000054321000004321050a00000543210000005432102200000054123000004301250a00000052341000004123050a00000000000000000005490100000052143000004103250a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000543210000005432101e00000543210000005432101a0000000000000000000550c50000000000000000000550c1000000000000000000054d0900000453201000004532011600000453210000004532101600000453201000004532010e00000453210000004532100e0000000000000000000544c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005500d0000040321500000053214060000000000000000000550c50000000000000000000550c1000005432100000054321016000005432100000054321012000000000000000000054d0100000453201000004532010a0000045321000000453210060000000000000000000544c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005500d00000534120000005341200a00000534120000005341200e00000534120000005341200600000543210000005432100e00000543210000005432100a0000054321000000543210060000054321000000543210020000000000000000000549010000000000000000000544c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x5949100000000000000000005948d00000000000000000005944900000000000000000005948500000000000000000005948100000000000000000005908d000000000000000000059009000000000000000000059085000000000000000000059081000065432100000654321056000000000000000000058c85000000000000000000058c8100000000000000000005894500000000000000000005890100000000000000000005848100002541360000015426303600002451306000004526313600002546310000035426102e00004653210000054632105200002641350000051426303600002461305000040526313600000000000000000000000000000000000000000005949100000000000000000005948d00000000000000000005940900000000000000000005948500000000000000000005948100000000000000000005908d000065142300000653124052000000000000000000059085000000000000000000059081000065412300000654123052000000000000000000058c85000000000000000000058c8100006543210000065432105200000000000000000005894100000000000000000005848100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004203615000020635144a00000000000000000005950d00002653410000054236101e00002650143000054106231e00000000000000000005950100000000000000000005900d0000000000000000000590090000000000000000000590c50000000000000000000590c1000000000000000000058c0900004650123000054601234a000000000000000000058d0100002135460000013246501e00004653210000054632104a0000000000000000000584c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005123460000016234504200000000000000000005944d0000514326000001643250420000000000000000000594c50000000000000000000594c100000000000000000005900d000000000000000000059009000056234100000562341042000000000000000000059081000000000000000000058c09000000000000000000058d4500005643210000056432104e0000564321000005643210420000000000000000000589010000000000000000000584c100001360254000041052631a00001634520000052341601a00001463205000040532613200001654320000054321601a00001560234000045012631a00001645023000053401623200000000000000000000000000000000000000000005941100000000000000000005940d0000000000000000000594090000000000000000000594c50000000000000000000594c100000000000000000005900d00000000000000000005900900005623410000056234103e000000000000000000059081000000000000000000058c0900006543210000065432104e000000000000000000058d4100005643210000056432103e0000000000000000000589010000000000000000000584c100006543210000065432104a00002543610000025436101200001653204000054032613a00002563410000045236101200002560143000045106230a00001645023000053401623600000000000000000000000000000000000000000005949100000000000000000005944d00006345012000063450123e00006345012000063450124200000000000000000005948100000000000000000005900d000000000000000000059009000065432100000654321046000000000000000000059081000000000000000000058c0900006543210000065432104200006543210000065432103e0000000000000000000589450000000000000000000589010000000000000000000584c100002451063000014506321600001634520000052341601e00002154360000014326501600001654320000054321600e00002650143000054106232600001456023000034501620e00000000000000000000000000000436521000032541062a00000000000000000005944d00000456321000034521062a0000000000000000000594c500000456123000034501262a00000543612000025430162a00000000000000000005900900000541632000025410362a00000000000000000005908100000654321000054321062a000000000000000000058d4500000654123000054301262a00000561432000045210362a00000000000000000005890100000652143000054103262a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000594d100000000000000000005950d0000000000000000000595090000000000000000000594c50000000000000000000594c100000000000000000005914d00005643210000056432103a0000000000000000000590c50000000000000000000590c1000000000000000000058d0900004653201000054632013600004653210000054632103600002503461000015236040e00002503416000005236140e0000000000000000000584c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005949100000000000000000005950d00000000000000000005950900001304562000012350641600001304526000002351641600006543210000065432103a0000000000000000000591490000000000000000000590c50000000000000000000590c1000000000000000000058d090000465320100005463201320000465321000005463210320000150436200001532064160000150432600000532164160000000000000000000584c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000594d10000654321000006543210360000654321000006543210320000000000000000000594c50000000000000000000594c100000000000000000005900d00004603215000050632140e0000000000000000000590c50000000000000000000590c1000000000000000000058d4900005643210000056432102e000000000000000000058d0100004653201000054632012200004653210000054632100e0000000000000000000584c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000594d100000000000000000005944d00004063251000041632050a0000000000000000000594c50000000000000000000594c100000000000000000005900d00004603215000050632140a0000000000000000000590c50000000000000000000590c100006543210000065432102e000000000000000000058d45000000000000000000058d0100004563201000045632010a00004653210000054632100a0000000000000000000584c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005949100005023416000006234150e0000501432600000632145160000000000000000000594c50000000000000000000594c100000000000000000005900d000056341200000563412026000014320560000015436206000056341200000563412016000000000000000000058d4900005643210000056432102200005643210000056432100e0000564321000005643210060000000000000000000589010000000000000000000584c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006143250000061432502600000000000000000005944d0000132056400001205463020000000000000000000594c50000000000000000000594c100000000000000000005900d00006543210000065432102a00006543210000065432102600005634120000056341201a000065432100000654321022000000000000000000058d4500005643210000056432100a0000465320100005463201020000000000000000000589010000000000000000000584c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005941100000000000000000005940d00006543210000065432101e0000000000000000000594c50000000000000000000594c100000000000000000005900d00006543210000065432101a00006543210000065432101600006543210000065432101200006543210000065432100e00006543210000065432100a000000000000000000058d410000564321000005643210020000000000000000000589010000000000000000000584c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005949100000000000000000005944d00006345012000063450120200006354102000064350210200006354102000064350210600000000000000000005900d0000643502100006354102020000653412000006534120060000653412000006534120020000654321000006543210060000645320100006453201020000654321000006543210020000000000000000000589450000000000000000000589010000000000000000000584c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x5d89500000000000000000005d89100000000000000000005d88d00000000000000000005d8c900000000000000000005d88500000000000000000005d88100000000000000000005d49100000000000000000005d48d00000000000000000005d44900000000000000000005d48500000000000000000005d48100000000000000000005d08d00000000000000000005d00900000000000000000005d08500000000000000000005d08100000000000000000005cd8900000000000000000005cc8500000000000000000005cc8100000000000000000005c94500000000000000000005c90100000000000000000005c48100026547310000365427105a00025641370000156427305a00025461307000046527315a00027546310000635427105a00047653210000654732106e00025741360000516427305a00025471306000406527315a00000000000000000000000000000000000000000005d89500000000000000000005d89100000000000000000005d88d00000000000000000005d84900000000000000000005d88500000000000000000005d88100000000000000000005d49100000000000000000005d48d00000000000000000005d40900000000000000000005d48500000000000000000005d48100000000000000000005d08d00076534210000765342106e00000000000000000005d08500000000000000000005d08100076543210000765432106e00000000000000000005cc8500000000000000000005cc8100000000000000000005c98500000000000000000005c94100000000000000000005c48100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8d50000000000000005d84d409100000000000000000005d84d0000000000000005d84d410900000000000000000005d8c500000000000000000005d8c100000000000000000005d41100000000000000000005d40d00000000000000000005d40900000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00000000000000000005d0090000000000000005d0814d8500000000000000000005d08100000000000000000005cc0900000000000000000005cd8500000000000000000005cd410000000000000005c9014d8500000000000000000005c90100000000000000000005c4c100024560173000145607231600067543210000675432106a00026543710000265437101600014763205000540632715e00026573410000465237101600027560143000645107231600016745023000563401725e00000000000000000000000000071345260000713452606a00027543610000625437103a00000000000000000005d94d00027563410000645237103a00027560143000645107232200000000000000000005d94100000000000000000005d41100000000000000000005d40d00000000000000000005d40900000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00000000000000000005d00900021345670000123457603a00000000000000000005d08100000000000000000005cc0900076543210000765432106a00000000000000000005cd4100021365470000143257603a00000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d85500063705412000573260146200000000000000000005d84d00000000000000000005d90900063705412000573260146600000000000000000005d90100000000000000000005d49100000000000000000005d44d00067345012000673450126200067345012000673450126600000000000000000005d48100000000000000000005d00d00000000000000000005d00900000000000000000005d18500000000000000000005d08100000000000000000005cc0900067543210000675432106600067543210000675432106200000000000000000005c94500000000000000000005c90100000000000000000005c4c100024701563000512607344600027451063000614507324600016734520000562341702e00027154360000614327504600017654320000654321702e00027650143000654107235200017456023000634501722e00000000000000000000000000000000000000000005d8550000000000000005d8c5481100000000000000000005d84d00074560123000745601236600000000000000000005d8c500000000000000000005d8c100000000000000000005d49100000000000000000005d44d0000000000000005d458c1090000000000000005d4900d8500000000000000000005d48100000000000000000005d00d00000000000000000005d00900076543210000765432106600000000000000000005d08100000000000000000005cc0900000000000000000005cd850000000000000005cd85490100000000000000000005c94500000000000000000005c90100000000000000000005c4c100013760254000541062734a00025473601000426537014200016734520000562341704a00015473206000406532713200017654320000654321702a00015670234000456012732a00017456023000634501723200000000000000000000000000074162350000741623506200000000000000000005d81100000000000000000005d80d00000000000000000005d80900000000000000000005d8c500000000000000000005d8c100000000000000000005d49100000000000000000005d44d0000000000000005d44d81090000000000000005d49018c500000000000000000005d48100000000000000000005d00d00000000000000000005d00900076543210000765432106200000000000000000005d08100000000000000000005cc090000000000000005cd81094500000000000000000005cd8100000000000000000005c94500000000000000000005c90100000000000000000005c4c100013265470000143265703a00026451073000164507321a00016734520000562341703a00015273460000416235702600017654320000654321702600025760143000546107231a00017456023000634501723600000000000000000000000000000000000000000005d91500000000000000000005d8d100000000000000000005d90d00000000000000000005d90900000000000000000005d8c500000000000000000005d8c100000000000000000005d49100000000000000000005d50d00000000000000000005d50900025403761000216537042600025403716000206537142600000000000000000005d18d00000000000000000005d14900000000000000000005d0c500000000000000000005d0c100000000000000000005cd0900047653201000654732015e00047653210000654732105e00025703461000516237042600025703416000506237142600000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8d500000000000000000005d8d100000000000000000005d94d00000000000000000005d94900000000000000000005d8c500000000000000000005d8c100000000000000000005d4d100000000000000000005d58d00067543210000675432105e00000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00047603215000650732143600000000000000000005d0c500000000000000000005d0c100000000000000000005cd4900057643210000657432105a00000000000000000005cd0100025063471000146237051200047653210000654732103600000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d89500042603715000250736143200000000000000000005d94d00000000000000000005d94900013074562000412360753e00042653710000254736103200000000000000000005d4d100076543210000765432105e00000000000000000005d58900000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00047603215000650732143200000000000000000005d0c500000000000000000005d0c100000000000000000005cd4900057643210000657432105600000000000000000005cd0100015074362000416320753e00047653210000654732103200000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8d500000000000000000005d8d100076543210000765432105a00076543210000765432105600000000000000000005d8c500000000000000000005d8c100000000000000000005d4d100000000000000000005d44d00047063251000641732051200000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00047603215000650732141200000000000000000005d0c500000000000000000005d0c100000000000000000005cd8900000000000000000005cd4500000000000000000005cd0100047563201000645732011200047653210000654732101200000000000000000005c4c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8900c5500000000000000000005d89100062543710000275436104e00000000000000000005d9090000000000000005d8900d4500000000000000000005d90100065234170000176345204e00000000000000000005d44d0000000000000005d44c118900000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00000000000000000005d18900065734120000576341204e00056734120000567341201e00067543210000675432104e00000000000000000005cd4500057643210000657432101e0000000000000005c9900d4500000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d85500050732146000507143262a00000000000000000005d84d00000000000000000005d90900050641237000057412361a00000000000000000005d90100076543210000765432105200000000000000000005d44d00014326507000032654710a00000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00056734120000567341204e00000000000000000005d18500056734120000567341202a00014623507000052634710200000000000000000005cd4500057643210000657432101a00017620534000652014730200000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8d500000000000000000005d89100050623417000057234161200050714326000507321463e00000000000000000005d8c500000000000000000005d8c100041023567000012734650200000000000000000005d44d00047053261000614732050200000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00076543210000765432104e00041623507000052734610200056734120000567341203e00000000000000000005cd8900000000000000000005cd4500057643210000657432101200047653201000654732010200000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064073215000470632153a00000000000000000005d89100000000000000000005d94d00064073215000470632154a0000000000000005d89014c500000000000000000005d94100000000000000000005d41100000000000000000005d40d00000000000000000005d58900000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00067543210000675432104a0000000000000005d09940c500067543210000675432103a00067543210000675432102e00067543210000675432102200000000000000000005cd4100057643210000657432100a00000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072543610000725436104a00000000000000000005d89100062543710000275436102a00000000000000000005d9090000000000000005d89014c500000000000000000005d90100000000000000000005d41100000000000000000005d40d00076543210000765432104a00000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00000000000000000005d18900067543210000675432103e00056734120000567341201600067543210000675432102a00067543210000675432101e00000000000000000005cd410000000000000005c99014c500000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076543210000765432104600050732146000507143263200000000000000000005d84d00000000000000000005d90900076543210000765432104200000000000000000005d90100000000000000000005d41100000000000000000005d40d0000000000000005d40c590900000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00076543210000765432103e00000000000000000005d18500056734120000567341202600041732056000501743620e00067543210000675432101a00000000000000000005cd4100057643210000657432100600000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d81500000000000000000005d81100000000000000000005d80d00000000000000000005d90900075634120000756341203a00000000000000000005d90100000000000000000005d41100000000000000000005d40d00076543210000765432103a00000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00065734120000576341201600065734120000576341202600000000000000000005d18100067543210000675432102600067543210000675432101600000000000000000005cd410000000000000005c91814c500000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8d500000000000000000005d89100076543210000765432103600076543210000765432103200000000000000000005d8c500000000000000000005d8c100000000000000000005d41100000000000000000005d40d00076543210000765432102e00000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00076543210000765432102a00014732056000501643720e00076543210000765432102600000000000000000005cd8900067543210000675432101200000000000000000005cd4100057643210000657432100200000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8d500071543260000715432601a00000000000000000005d84d0000000000000005d84d410900000000000000000005d8c500000000000000000005d8c100000000000000000005d41100000000000000000005d40d00076543210000765432102200000000000000000005d4c500000000000000000005d4c100000000000000000005d00d00076543210000765432101e00076543210000765432101a00076543210000765432101600076543210000765432101200000000000000000005cd8500000000000000000005cd410000000000000005c9014d8500000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d89500000000000000000005d89100076102354000761023540e00076543210000765432100e00000000000000000005d8c500000000000000000005d8c100000000000000000005d49100000000000000000005d44d0006701234500067012345020006735410200067435021060000000000000005d44d890100000000000000000005d00d0006710235400067102354020000000000000005d00d894500067534120000675341200600000000000000000005cd8900067453201000674532010200067543210000675432100200000000000000000005c94500000000000000000005c90100000000000000000005c4c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076210543000762105430a00000000000000000005d81100000000000000000005d80d00076543210000765432100a00000000000000000005d8c500000000000000000005d8c100000000000000000005d49100000000000000000005d44d0000000000000005d44d81090000000000000005d49018c500076210543000762105430200000000000000000005d00d0000000000000005d018c5490007654321000076543210060000000000000005d0944d810007654321000076543210020000000000000005cd81094500000000000000000005cd8100000000000000000005c94500000000000000000005c90100000000000000000005c4c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 8 => 0x61c99000000000000000000061c95000000000000000000061c91000000000000000000061c8d000000000000000000061cc9000000000000000000061c85000000000000000000061c8100000000000000000006189500000000000000000006189100000000000000000006188d00000000000000000006184900000000000000000006188500000000000000000006188100000000000000000006149100000000000000000006148d00000000000000000006140900000000000000000006148500000000000000000006148100000000000000000006108d008765432100087654321082000000000000000000061085000000000000000000061081000000000000000000060dc9000000000000000000060c85000000000000000000060c81000000000000000000060985000000000000000000060941000000000000000000060481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002485601730061457082332000000000000000000061cd500000000000000061c4d4091000000000000000000061c4d00000000000000061c4d4109000000000000000000061cc5000000000000000000061cc100876543210008765432107e00268543710006275438103200000000000000000006194d00268573410006475238103200278560143006745108233200000000000000000006194100000000000000000006141100000000000000000006140d0000000000000000000614090000000000000000000614c50000000000000000000614c100000000000000000006100d000000000000000000061009000000000000000610814dc5000000000000000000061081000000000000000000060c09000000000000000000060dc5000000000000000000060d41000000000000000609014dc50000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c59000000000000000000061c5500000000000000061c58c091000000000000000000061c4d000000000000000000061d0900000000000000061d080d85000000000000000000061d01000000000000000000061855000000000000000618c5481100000000000000000006184d000000000000000618c5d0090000000000000000000618c50000000000000000000618c100000000000000000006149100000000000000000006144d00000000000000061458c109000000000000000614900d8500000000000000000006148100000000000000000006100d0000000000000000000610090000000000000000000611c5000000000000000000061081000000000000000000060c09000000000000000000060d8500000000000000060d85d0810000000000000000000609450000000000000000000609010000000000000000000604c100247801563005612708346e00183760254007541062837200287451063007614508326e00167834520005672341804e00185473206007406532815e00187654320007654321804e00185670234007456012835200178456023006734501825600000000000000000000000000000000000000061c549019000000000000000000061c5500000000000000061c4d8091000000000000000000061c4d000000000000000000061d0900000000000000061d0818c5000000000000000000061d01000000000000000618c11c5500000000000000000006181100000000000000000006180d0000000000000000000618090000000000000000000618c50000000000000000000618c100000000000000000006149100000000000000000006144d0000000000000006144d81090000000000000006149018c500000000000000000006148100000000000000000006100d0000000000000000000610090000000000000000000611c5000000000000000000061081000000000000000000060c0900000000000000060d810945000000000000000000060d810000000000000000000609450000000000000000000609010000000000000000000604c100246801573005162708343e00183265470007143265806200286451073007164508323e00167834520005672341804600185273460007416235804a00187654320007654321804600285760143007546108233a00178456023006734501825a000000000000000000000000000000000000000000061d59000000000000000000061cd5000000000000000000061cd1000000000000000000061d4d000000000000000000061d49000000000000000000061cc5000000000000000000061cc100000000000000000006189500000000000000061895cc1100000000000000000006194d00000000000000000006194900254063871002147638051a00000000000000061895cd010000000000000000000614d10000000000000000000615cd0000000000000000000615890000000000000000000614c50000000000000000000614c100000000000000000006100d0000000000000006100dd5890000000000000000000610c50000000000000000000610c1000000000000000000060d4900587643210007658432107a000000000000000000060d0100258063471006147238051a00000000000000060995cd010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061cd9000000000000000000061cd5000000000000000000061cd1000000000000000000061d8d000000000000000000061d89000000000000000000061cc5000000000000000000061cc10000000000000000000618d50000000000000000000618d10000000000000000000619cd00786543210007865432107a0000000000000000000618c50000000000000000000618c10000000000000000000614d100000000000000000006144d00487063251007641832052a0000000000000000000614c50000000000000000000614c100000000000000000006100d00487603215007650832142a0000000000000000000610c50000000000000000000610c1000000000000000000060d89000000000000000000060d45000000000000000000060d0100487563201007645832012a00487653210007654832102a0000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c99004270638510026418370526004276038150026508371426000000000000000000061d8d000000000000000000061d890042756380100264583701260042765381000265483710260000000000000000000618d50000000000000000000618d100876543210008765432107a0000000000000000000619c90000000000000000000618c50000000000000000000618c10000000000000000000614d100000000000000000006144d0048706325100764183205260000000000000000000614c50000000000000000000614c100000000000000000006100d0048760321500765083214260000000000000000000610c50000000000000000000610c1000000000000000000060d89000000000000000000060d45000000000000000000060d010048756320100764583201260048765321000765483210260000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061d1900507346218000638452173a005064371280003685412752000000000000000000061d4d000000000000000000061d09000000000000000000061d45000000000000000000061d0100000000000000000006185500580732146007508143265200000000000000000006184d00000000000000000006190900580641237007058412363a0000000000000000000619010000000000000000000615d100000000000000000006144d0017432650800073265481020000000000000000000614c50000000000000000000614c100000000000000000006100d005867341200075683412076000000000000000000061185005867341200075683412052001846235070070526348102000000000000000000060d4500587643210007658432103a0018762053400765201483020000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c9900000000000000061c900c55000000000000000000061c91008765432100087654321076000000000000000000061d0900000000000000061c900d45000000000000000000061d010000000000000000000618d500000000000000000006189100580623417007058234161e0056081432700507832146360000000000000000000618c50000000000000000000618c10000000000000006144d89d100000000000000000006144d0000000000000006144c11c90000000000000000000614c50000000000000000000614c100000000000000000006100d0000000000000000000611c9000000000000000611c98d45005678341200056783412036000000000000000000060d89000000000000000000060d4500587643210007658432101e000000000000000609d00d450000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c9900000000000000061c9900d5000000000000000000061c91000000000000000000061d4d00000000000000061d4c118900000000000000061c9900c5000000000000000000061d4100876543210008765432107200000000000000000006189100000000000000061909d40d0000000000000000000619090000000000000006189d40c500000000000000000006190100000000000000000006141100000000000000000006140d0000000000000000000615c90000000000000000000614c50000000000000000000614c100000000000000000006100d0000000000000000000611890000000000000006109d40c500000000000000061189d4c100687543210007685432104e006875432100076854321042000000000000000000060d410000000000000006099014c50000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000716345280001863452706e00617345280001683452703e000000000000000000061d91000000000000000000061d4d00000000000000061d84c109000000000000000000061d85000000000000000000061d410000000000000000000619d500580732146007508143265e00000000000000000006184d00000000000000000006190900786543210007865432106e00000000000000000006190100000000000000000006141100000000000000000006140d0000000000000006140c59090000000000000000000614c50000000000000000000614c100000000000000000006100d00786543210007865432106a00000000000000000006118500586734120007568341204a00000000000000060c15d90900687543210007685432103e000000000000000000060d4100000000000000060919d4c50000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c5900000000000000061c5900d5000000000000000000061d91000000000000000000061c4d00000000000000061d84c109000000000000000000061d8500850741236008507412366e00876543210008765432106e000000000000000619c4d41100000000000000000006184d0000000000000000000619090000000000000000000619c500000000000000000006190100000000000000000006141100000000000000000006140d0000000000000006140c59090000000000000000000614c50000000000000000000614c100000000000000000006100d0078654321000786543210660000000000000000000611850000000000000006119c4d4100560841237005078412361200000000000000060d4119c5000000000000000000060d410058764321000765843210120000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061d1900000000000000061d184c15000000000000000000061c9100401832657005021843670a000000000000000000061d0900000000000000061c9014c5000000000000000000061d0100876543210008765432106a00560832147005078143262600000000000000000006184d00000000000000000006190900876543210008765432106600000000000000000006190100000000000000000006141100000000000000000006140d0000000000000006140c59090000000000000000000614c50000000000000000000614c100000000000000000006100d0000000000000000000611c900000000000000000006118500567834120005678341201a00461832057005071843620a006875432100076854321036000000000000000000060d41000000000000000609d014c50000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000876543210008765432106200000000000000061c9180d5000000000000000000061c91000000000000000000061d4d00000000000000061d4c190900000000000000061c9180c5000000000000000000061d4100000000000000000006181500000000000000000006181100000000000000000006180d00000000000000000006190900000000000000061909d4c500000000000000000006190100000000000000000006141100000000000000000006140d0000000000000000000615c90000000000000000000614c50000000000000000000614c100000000000000000006100d00000000000000061180d5c90000000000000006109d40c5000000000000000000061181006875432100076854321046006875432100076854321032000000000000000000060d410000000000000006091814c50000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061cd9000000000000000000061cd500750823416005807234165a000000000000000000061d8d000000000000000000061d89000000000000000000061cc5000000000000000000061cc10000000000000000000618d50000000000000000000618910000000000000000000619cd000000000000000619cd41090000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d00786543210007865432105a0000000000000000000614c50000000000000000000614c100000000000000000006100d00000000000000061014dd8900560823417005078234160e00000000000000061099cd41000000000000000000060d8900687543210007685432102a000000000000000000060d4100587643210007658432100e0000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c9900000000000000061d8900d5000000000000000000061c91000000000000000000061d8d000000000000000000061d8900000000000000061d8900c500876543210008765432105e0000000000000000000618d5000000000000000000061891000000000000000619c9014d0000000000000000000619c90000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0078654321000786543210560000000000000000000614c50000000000000000000614c100000000000000000006100d00000000000000061014d9c90026384105700507146832120000000000000006109d8d41000000000000000000060d89006875432100076854321026000000000000000000060d4100587643210007658432100a0000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c99007460832150048607321546000000000000000000061c91000000000000000000061d4d00746083215004860732154e00000000000000061c9014c5000000000000000000061d410000000000000000000618d500000000000000000006189100876543210008765432105a0087654321000876543210560000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0000000000000000000615c90000000000000000000614c50000000000000000000614c100000000000000000006100d00786543210007865432104e0000000000000006109d40c5007865432100078654321046000000000000000000060d89006875432100076854321022000000000000000000060d410058764321000765843210020000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c9900000000000000061d098c15000000000000000000061c91008765432100087654321052000000000000000000061d0900000000000000061c9014c5000000000000000000061d010000000000000000000618d50000000000000000000618910000000000000006189d014d000000000000000618d411c90000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d00876543210008765432104e0000000000000000000614c50000000000000000000614c100000000000000000006100d0000000000000000000611c900164832057005071643820a000000000000000611c98d41000000000000000000060d8900687543210007685432101e000000000000000000060d41000000000000000609d014c50000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000876543210008765432104a000000000000000000061c15000000000000000000061c11000000000000000000061c0d000000000000000000061d0900000000000000061c1098c5000000000000000000061d010000000000000000000618d500000000000000000006189100000000000000061891c14d000000000000000618d41d090000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0087654321000876543210460000000000000000000614c50000000000000000000614c100000000000000000006100d000000000000000611c14d890018473205600750164382160000000000000000000611c1000000000000000000060d8900687543210007685432101a000000000000000000060d410000000000000006091c14c50000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c900c59007460832150048607321532000000000000000000061c91000000000000000000061d4d00746083215004860732154200000000000000061c9014c5000000000000000000061d410000000000000000000618d5000000000000000618c15c9100000000000000000006184d0000000000000006184d41090000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0000000000000000000615c90000000000000000000614c50000000000000000000614c100000000000000000006100d0078654321000786543210420000000000000006109d40c5007865432100078654321032007865432100078654321022000000000000000000060d85000000000000000000060d41000000000000000609d40d850000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c900c59008265437100082654371042000000000000000000061c9100726543810002865437101e000000000000000000061d0900000000000000061c9014c5000000000000000000061d010000000000000000000618d500781543260007815432603600000000000000000006184d0000000000000006184d41090000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0087654321000876543210420000000000000000000614c50000000000000000000614c100000000000000000006100d0000000000000000000611c900786543210007865432103600786543210007865432102e00786543210007865432101e000000000000000000060d85000000000000000000060d41000000000000000609d014c50000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c5900876543210008765432103e00000000000000061c58d411000000000000000000061c4d000000000000000000061d0900000000000000061d014d85000000000000000000061d010000000000000000000618d500876543210008765432103a00000000000000000006184d0000000000000006184d41090000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0000000000000006140c5d090000000000000000000614c50000000000000000000614c100000000000000000006100d0087654321000876543210360000000000000000000611c5000000000000000611c58d4100146823507005062734810e000000000000000000060d85000000000000000000060d41000000000000000609014d850000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061d014c59000000000000000000061c15000000000000000000061c11000000000000000000061c0d000000000000000000061d0900000000000000061d014d85000000000000000000061d010000000000000000000618d50000000000000006184d41d100000000000000000006184d0000000000000006184d41090000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0087654321000876543210320000000000000000000614c50000000000000000000614c100000000000000000006100d00876543210008765432102e000000000000000611c14d850000000000000000000611c100786543210007865432101a000000000000000000060d85000000000000000000060d410000000000000006091c14c50000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061cd9000000000000000000061cd5000000000000000000061c9100876543210008765432102a008765432100087654321026000000000000000000061cc5000000000000000000061cc10000000000000000000618d500410823567005012834760e00000000000000000006184d0000000000000006184d41090000000000000000000618c50000000000000000000618c100000000000000000006141100000000000000000006140d0087654321000876543210220000000000000000000614c50000000000000000000614c100000000000000000006100d00876543210008765432101e00416823507005062834710e00876543210008765432101a000000000000000000060dc9000000000000000000060d85000000000000000000060d41000000000000000609014d850000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c99000000000000000000061c95000000000000000000061c91000000000000000000061d8d000000000000000000061d8900000000000000061d8900c500000000000000061d8944c10000000000000000000618950000000000000000000618910087654321000876543210160000000000000000000619c90000000000000000000618c50000000000000000000618c100000000000000000006149100000000000000000006144d00687012345007680123450e0068735410200768435021120000000000000006144d890100000000000000000006100d00687102354007681023540e0000000000000006100d8945006875341200076853412012000000000000000000060d8900687453201007684532010a00687543210007685432100a0000000000000000000609450000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c944c19000000000000000000061c95000000000000000000061c91000000000000000000061d8d00000000000000061d80c54900000000000000061c9018c5000000000000000000061d8100173546280001735462800600000000000000000006181100000000000000000006180d0000000000000000000619c90000000000000000000618c50000000000000000000618c100000000000000000006149100000000000000000006144d0000000000000006144d81090000000000000006149d80c500786210543007862105430600000000000000000006100d00000000000000061018c5490000000000000006109d80c5000000000000000610944d8100786543210007865432100200000000000000060d810945000000000000000000060d810000000000000000000609450000000000000000000609010000000000000000000604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c549019000000000000000000061c55008762105430087621054312000000000000000000061c4d000000000000000000061d09008765432100087654321012000000000000000000061d01000000000000000618c11c5500000000000000000006181100000000000000000006180d0000000000000006180c5d090000000000000000000618c50000000000000000000618c100000000000000000006149100000000000000000006144d0000000000000006144d81090000000000000006149018c500000000000000061491c4c100000000000000000006100d00000000000000061018c5490000000000000000000611c5000000000000000610944d8100000000000000060c11c54900000000000000060d810945000000000000000000060d810000000000000000000609450000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061cd9000000000000000000061c95000000000000000000061c9100876543210008765432100e00876543210008765432100a000000000000000000061cc5000000000000000000061cc100876543210008765432100600000000000000000006181100000000000000000006180d0087654321000876543210020000000000000000000618c50000000000000000000618c100000000000000000006149100000000000000000006144d0000000000000006144d81090000000000000006149018c50000000000000006144dc90100000000000000000006100d00000000000000061018c5490000000000000006100dc945000000000000000610944d81000000000000000000060dc900000000000000060d810945000000000000000000060d810000000000000000000609450000000000000000000609010000000000000000000604c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x6609d00000000000000000006609900000000000000000006609500000000000000000006609100000000000000000006608d000000000000000000066109000000000000000000066085000000000000000000066081000000000000000000065c99000000000000000000065c95000000000000000000065c91000000000000000000065c8d000000000000000000065cc9000000000000000000065c85000000000000000000065c8100000000000000000006589500000000000000000006589100000000000000000006588d00000000000000000006584900000000000000000006588500000000000000000006588100000000000000000006549100000000000000000006548d00000000000000000006540900000000000000000006548500000000000000000006548100000000000000000006508d000000000000000000065209000000000000000000065085000000000000000000065081000000000000000000064dc9000000000000000000064c85000000000000000000064c81000000000000000000064985000000000000000000064941000000000000000000064481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000661940c5d00000000000000000006615900000000000000000006619500000000000000066194c09100000000000000000006614d00000000000000066194c109000000000000000661940dc500000000000000000006614100000000000000065c4c1619000000000000000000065cd500000000000000065c4d4091000000000000000000065c4d00000000000000065c4d4109000000000000000000065cc5000000000000000000065cc1000000000000000000065a1500000000000000065a14c09100000000000000000006594d00000000000000065a14c10900000000000000065a140dc500000000000000000006594100000000000000000006541100000000000000000006540d0000000000000000000654090000000000000000000654c50000000000000000000654c100000000000000000006500d000000000000000000065009000000000000000650814dc5000000000000000000065081000000000000000000064c09000000000000000000064dc5000000000000000000064d41000000000000000649014dc50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006619d0000000000000000000660d90000000000000000000660d50000000000000000000660d100000000000000000006618d0000000000000000000661890000000000000000000660c50000000000000000000660c1000000000000000000065c9900000000000000065c9a0c5500000000000000065c9a0c11000000000000000000065d8d000000000000000000065d8900000000000000065c9a0d4500000000000000065c9a0d010000000000000000000658d50000000000000000000658d1000000000000000000065a0d0000000000000000000659c90000000000000000000658c50000000000000000000658c10000000000000000000654d100000000000000000006544d0000000000000006544e19c90000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000006500e19c90000000000000000000650c50000000000000000000650c1000000000000000000064d89000000000000000000064d45000000000000000000064d01000000000000000649da0d45000000000000000649da0d010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005037864129005649371282a0000000000000000000660d90000000000000000000660d50000000000000000000661d10504768321900465973218160000000000000000000661c90000000000000000000660c50000000000000000000660c1000000000000000000065c9900000000000000065c900c55000000000000000000065c91000000000000000000065e0d000000000000000000065d0900000000000000065c900d45000000000000000000065d010000000000000000000658d500000000000000000006589105980623417087059234161605960814327085079321462a0000000000000000000658c50000000000000000000658c10000000000000006544e1c9100000000000000000006544d0000000000000006544e1d090000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000651c9000000000000000651c98d4505967834120085679341202a000000000000000000064d89000000000000000000064d45059876432100876594321016000000000000000649d00d450000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006615d0000000000000006614c10990000000000000006618900d500000000000000000006619100000000000000000006614d0000000000000000000661890000000000000006618900c5000000000000000000066141000000000000000000065c9900000000000000065c9900d5000000000000000000065c91000000000000000000065d4d00000000000000065d4c118900000000000000065c9900c5000000000000000000065d41000000000000000000065a1500000000000000000006589100000000000000065909d40d0000000000000000000659090000000000000006589d40c500000000000000000006590100000000000000000006541100000000000000000006540d0000000000000000000655c90000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000651890000000000000006509d40c500000000000000065189d4c100000000000000064c161909069875432100876954321032000000000000000000064d41000000000000000649a140c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006619d00000000000000066140c5d90000000000000006619c4c1500000000000000000006619100000000000000000006614d00000000000000066184c109000000000000000000066185000000000000000000066141000000000000000000065c5900000000000000065c5900d5000000000000000000065d91000000000000000000065c4d00000000000000065d84c109000000000000000000065d8500000000000000065c5a14c1000000000000000000065a15000000000000000659c4d41100000000000000000006584d0000000000000000000659090000000000000000000659c500000000000000000006590100000000000000000006541100000000000000000006540d0000000000000006540c59090000000000000000000654c50000000000000000000654c100000000000000000006500d0798654321008796543210360000000000000000000651850000000000000006519c4d4100000000000000064c16190900000000000000064d4119c5000000000000000000064d410000000000000006491a14c50000000000000000000649010000000000000000000644c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006614c109d08176345290019763452803606187345290017693452802e00000000000000000006619100000000000000000006614d00000000000000066184c109000000000000000000066185000000000000000000066141000000000000000000065d1900000000000000065d184c15000000000000000000065c9100000000000000065d1a140d000000000000000000065d0900000000000000065c9014c5000000000000000000065d01000000000000000000065a1505960832147085079143262200000000000000000006584d00000000000000000006590908976543210089765432103600000000000000000006590100000000000000000006541100000000000000000006540d0000000000000006540c59090000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000651c900000000000000000006518505967834120085679341200e00000000000000064c16190906987543210087695432102e000000000000000000064d41000000000000000649d014c50000000000000000000649010000000000000000000644c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006604c109d0000000000000000000660590000000000000006605900d500000000000000000006619100000000000000000006604d00000000000000066184c109000000000000000000066185095708412360957084123636000000000000000000065d1900000000000000065d184c15000000000000000000065c9100000000000000065c91a04d000000000000000000065d0900000000000000065c9014c5000000000000000000065d0109876543210098765432103600000000000000065a04d41100000000000000000006584d000000000000000000065909000000000000000000065a0500000000000000000006590100000000000000000006541100000000000000000006540d0000000000000006540c59090000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000651c9000000000000000000065185000000000000000651a04d4100000000000000064c6191c900000000000000064d411a05000000000000000000064d41000000000000000649d014c50000000000000000000649010000000000000000000644c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000661900d5d000000000000000661d4c1190000000000000000000661d5000000000000000000066191000000000000000661c9180d0000000000000000000661c9000000000000000661c900c5000000000000000000066181000000000000000000065e1900000000000000065e1900d5000000000000000000065c91000000000000000000065d4d00000000000000065d4c190900000000000000065e1900c5000000000000000000065d4100000000000000000006581500000000000000000006581100000000000000000006580d00000000000000000006590900000000000000065a1d40c500000000000000000006590100000000000000000006541100000000000000000006540d0000000000000000000655c90000000000000000000654c50000000000000000000654c100000000000000000006500d00000000000000065180d5c90000000000000006509d40c500000000000000000006518100000000000000064d5e1909069875432100876954321026000000000000000000064d41000000000000000649e180c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066014d89d0000000000000000000661d900000000000000000006601500000000000000000006601100000000000000000006600d0000000000000000000661c9000000000000000661c900c5000000000000000661c98d41000000000000000000065c9900000000000000065d8900d5000000000000000000065c91000000000000000000065d8d000000000000000000065d8900000000000000065d8900c5000000000000000000065e010000000000000000000658d5000000000000000000065891000000000000000659c9014d0000000000000000000659c90000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d000000000000000654c21d890000000000000000000654c50000000000000000000654c100000000000000000006500d00000000000000065014d9c90000000000000006509e00c50000000000000006509d8d41000000000000000000064d89069875432100876954321022000000000000000000064d410000000000000006499e00c50000000000000000000649010000000000000000000644c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006618c109d0000000000000000000660d90000000000000000000660d500000000000000066189d41100000000000000000006618d0000000000000000000661890000000000000000000660c50000000000000000000660c1000000000000000000065c9900000000000000065c9a0c15000000000000000000065c91000000000000000000065d4d00000000000000065d40e18900000000000000065c9014c5000000000000000000065d410000000000000000000658d5000000000000000000065891000000000000000000065a0d00000000000000065a0d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000000000655c90000000000000000000654c50000000000000000000654c100000000000000000006500d00000000000000065014e1890000000000000006509d40c50000000000000006509a0d41000000000000000000064d8906987543210087695432101e000000000000000000064d410598764321008765943210060000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d0000000000000000000660990000000000000006618900d500000000000000000006609100000000000000000006618d0000000000000000000661890000000000000006618900c500000000000000066189d4c1000000000000000000065c9900000000000000065ca18c15000000000000000000065c91000000000000000000065d4d00000000000000065d40da0900000000000000065c9014c5000000000000000000065d410000000000000000000658d500000000000000000006589100000000000000065a09d40d000000000000000000065a090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000000000655c90000000000000000000654c50000000000000000000654c100000000000000000006500d00000000000000065014da090000000000000006509d40c5000000000000000650a18d41000000000000000000064d8906987543210087695432101a000000000000000000064d410598764321008765943210020000000000000000000649010000000000000000000644c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660d4109d0000000000000000000660d90000000000000000000660d50000000000000000000661d1000000000000000661c9014d0000000000000000000661c90000000000000000000660c50000000000000000000660c1000000000000000000065c9900000000000000065d098c15000000000000000000065c91000000000000000000065e0d000000000000000000065d0900000000000000065c9014c5000000000000000000065d010000000000000000000658d50000000000000000000658910000000000000006589d014d000000000000000658d411c90000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000006540e1d090000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000651c9018649320570580716439202000000000000000651c98d41000000000000000000064d89069875432100876954321016000000000000000000064d41000000000000000649d014c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d0000000000000000000660990000000000000006609d00d500000000000000000006609100000000000000000006614d0000000000000006614c11c90000000000000006609d00c5000000000000000000066141000000000000000000065c9900000000000000065d098c15000000000000000000065c9100000000000000065d0a140d000000000000000000065d0900000000000000065ca140c5000000000000000000065d010000000000000000000658d50000000000000000000658910000000000000006589d014d000000000000000658d411c90000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000000000656090000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000651c9000000000000000650a140c5000000000000000651ca14c1000000000000000000064d89069875432100876954321012000000000000000000064d41000000000000000649d014c50000000000000000000649010000000000000000000644c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006618d411d000000000000000661d014d9000000000000000661891c150000000000000000000661d100000000000000000006618d0000000000000000000661890000000000000006618900c50000000000000000000661c1000000000000000000065e19000000000000000000065c15000000000000000000065c11000000000000000000065c0d000000000000000000065d0900000000000000065c1098c5000000000000000000065d010000000000000000000658d500000000000000000006589100000000000000065a1d014d000000000000000658d41d090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d000000000000000654da1d090000000000000000000654c50000000000000000000654c100000000000000000006500d000000000000000651c14d890000000000000006501e18c50000000000000000000651c1000000000000000000064d8906987543210087695432100e000000000000000000064d41000000000000000649a1c0c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066098d41d00000000000000000006609900000000000000066091c0d500000000000000000006609100000000000000000006614d0000000000000006614c1d0900000000000000066091c0c500000000000000000006614100000000000000065d016099000000000000000000065c15000000000000000000065c11000000000000000000065c0d000000000000000000065d0900000000000000065d0a14c5000000000000000000065d010000000000000000000658d500000000000000000006589100000000000000065891c14d000000000000000658d41d090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000000000656090000000000000000000654c50000000000000000000654c100000000000000000006500d000000000000000651c14d89000000000000000650a140c50000000000000000000651c1000000000000000000064d8906987543210087695432100a000000000000000000064d410000000000000006491c14c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d000000000000000660900c590000000000000006609d00d500000000000000000006609100000000000000000006614d0000000000000006614c11c90000000000000006609d00c500000000000000000006614100000000000000065c900c59098765432100987654321032000000000000000000065c9100000000000000065d0a140d000000000000000000065d0900000000000000065ca140c5000000000000000000065d010000000000000000000658d5000000000000000658c1609100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000000000656090000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000651c9000000000000000650a140c5000000000000000651ca14c1079865432100879654321012000000000000000000064d85000000000000000000064d41000000000000000649d014c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066140d85d000000000000000661d00c59000000000000000661c58c150000000000000000000661d100000000000000000006614d000000000000000661c4c1090000000000000000000661c5000000000000000000066141000000000000000000065c59000000000000000000065e1500000000000000065c58d411000000000000000000065c4d000000000000000000065d0900000000000000065e140d85000000000000000000065d010000000000000000000658d50000000000000006585e141100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000006540c5d090000000000000000000654c50000000000000000000654c100000000000000000006500d08976543210089765432102e0000000000000000000651c5000000000000000651c58d4100000000000000064c161d09000000000000000000064d85000000000000000000064d410000000000000006491e14c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006611d000000000000000661014c590000000000000006611c4c1500000000000000066184d41100000000000000000006618d000000000000000000066109000000000000000000066185000000000000000000066101000000000000000000065c5900000000000000065d218c1500000000000000065c58d411000000000000000000065c4d000000000000000000065d0900000000000000065d014d85000000000000000000065d010000000000000000000658d5000000000000000000065a1100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000006540c5d090000000000000000000654c50000000000000000000654c100000000000000000006500d08976543210089765432102a0000000000000000000651c5000000000000000652184d41018469235070580627349106000000000000000000064d85000000000000000000064d41000000000000000649014d850000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006611d000000000000000660900c590000000000000006611c4c1500000000000000000006609100000000000000066091c58d0000000000000000000661090000000000000006609014c5000000000000000000066101000000000000000000065c5909876543210098765432102e00000000000000065c58d411000000000000000000065c4d000000000000000000065d0900000000000000065d014d85000000000000000000065d010000000000000000000658d509876543210098765432102a00000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000006540c5d090000000000000000000654c50000000000000000000654c100000000000000000006500d0000000000000000000652090000000000000000000651c5000000000000000651c58d4100000000000000064d85d209000000000000000000064d85000000000000000000064d4100000000000000064a1014c50000000000000000000649010000000000000000000644c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098765432100987654321026000000000000000660900c5900000000000000066091c0d500000000000000000006609100000000000000000006614d0000000000000006614c1d0900000000000000066091c0c500000000000000000006614100000000000000065d014c59000000000000000000065c15000000000000000000065c11000000000000000000065c0d000000000000000000065d0900000000000000065d0a14c5000000000000000000065d010000000000000000000658d5000000000000000658c1609100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000000000656090000000000000000000654c50000000000000000000654c100000000000000000006500d000000000000000651c0d609000000000000000650a140c50000000000000000000651c107986543210087965432100a000000000000000000064d85000000000000000000064d410000000000000006491c14c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006611d000000000000000660900c5900000000000000066091c0d500000000000000000006609100000000000000066091c14d00000000000000000006610900000000000000066091c0c500000000000000000006610100000000000000065d014c59000000000000000000065c15000000000000000000065c11000000000000000000065c0d000000000000000000065d0900000000000000065d014d85000000000000000000065d010000000000000000000658d50000000000000006584d41d100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d000000000000000654c1d2090000000000000000000654c50000000000000000000654c100000000000000000006500d000000000000000000065209000000000000000651c14d850000000000000000000651c100000000000000064d41d209000000000000000000064d85000000000000000000064d4100000000000000064a11c0c50000000000000000000649010000000000000000000644c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660dd0000000000000000000660d90000000000000000000660d508506923417059068234171e0000000000000000000661cd0000000000000000000661c90000000000000000000660c50000000000000000000660c1000000000000000000065cd9000000000000000000065cd5000000000000000000065c91000000000000000000065e0d00000000000000065e0d4109000000000000000000065cc5000000000000000000065cc10000000000000000000658d50000000000000006584e1c9100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d08976543210089765432101e0000000000000000000654c50000000000000000000654c100000000000000000006500d00000000000000065014e1c90000000000000006509e0d850000000000000006509e0d41000000000000000000064dc9000000000000000000064d85000000000000000000064d41000000000000000649014d850000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d000000000000000660900c59000000000000000661c900d50000000000000000000660910000000000000000000661cd0000000000000000000661c9000000000000000661c900c5098765432100987654321022000000000000000000065cd9000000000000000000065cd5000000000000000000065c9100000000000000065e09014d000000000000000000065e09000000000000000000065cc5000000000000000000065cc10000000000000000000658d50000000000000006584de09100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d08976543210089765432101a0000000000000000000654c50000000000000000000654c100000000000000000006500d00000000000000065014de09000000000000000650a1cd85000000000000000650a1cd41000000000000000000064dc9000000000000000000064d85000000000000000000064d41000000000000000649014d850000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d000000000000000660900c5908476093215049760832150a00000000000000000006609100000000000000000006614d0847609321504976083215120000000000000006609014c5000000000000000000066141000000000000000000065cd9000000000000000000065cd5000000000000000000065c9109876543210098765432101e09876543210098765432101a000000000000000000065cc5000000000000000000065cc10000000000000000000658d5000000000000000658c1609100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0000000000000000000656090000000000000000000654c50000000000000000000654c100000000000000000006500d089765432100897654321012000000000000000650a140c508976543210089765432100a000000000000000000064dc9000000000000000000064d85000000000000000000064d4100000000000000064a140d850000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d000000000000000660900c5900000000000000066109cc150000000000000000000660910987654321009876543210160000000000000000000661090000000000000006609014c5000000000000000000066101000000000000000000065cd9000000000000000000065cd5000000000000000000065c9100000000000000065ca1014d00000000000000065cd41209000000000000000000065cc5000000000000000000065cc10000000000000000000658d50000000000000006584dca1100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d0987654321009876543210120000000000000000000654c50000000000000000000654c100000000000000000006500d00000000000000000006520900000000000000065209cd8500000000000000065209cd41000000000000000000064dc9000000000000000000064d85000000000000000000064d4100000000000000064a1014c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009876543210098765432100e000000000000000661014c5900000000000000000006601500000000000000000006601100000000000000000006600d000000000000000000066109000000000000000660109cc5000000000000000000066101000000000000000000065cd9000000000000000000065cd5000000000000000000065c9100000000000000065c92014d00000000000000065cd42109000000000000000000065cc5000000000000000000065cc10000000000000000000658d50000000000000006584d421100000000000000000006584d0000000000000006584d41090000000000000000000658c50000000000000000000658c100000000000000000006541100000000000000000006540d09876543210098765432100a0000000000000000000654c50000000000000000000654c100000000000000000006500d000000000000000652014dc9000000000000000652014d85000000000000000000065201000000000000000000064dc9000000000000000000064d85000000000000000000064d410000000000000006492014c50000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006619d0000000000000000000660d90000000000000006618c10950000000000000006618c549100000000000000000006618d0000000000000000000661890000000000000000000660c50000000000000000000660c1000000000000000000065c99000000000000000000065c95000000000000000000065c91000000000000000000065d8d000000000000000000065d8900000000000000065d8900c500000000000000065d8944c1000000000000000000065895000000000000000000065891000000000000000000065a0d0000000000000000000659c90000000000000000000658c50000000000000000000658c100000000000000000006549100000000000000000006544d0000000000000006544e19c90000000000000006549da0c50000000000000006549da0c100000000000000000006500d0000000000000006500e19c90000000000000006509da0c50000000000000006509da0c1000000000000000000064d8900000000000000064e19c94500000000000000064e19c9010000000000000000000649450000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006605d0000000000000006605490190000000000000000000660550000000000000000000661d100000000000000000006604d000000000000000661c4c1090000000000000000000661c5000000000000000661c5490100000000000000065c549019000000000000000000065c5500000000000000065e04d811000000000000000000065c4d000000000000000000065d09000000000000000000065e05000000000000000000065d01000000000000000658c11c5500000000000000000006581100000000000000000006580d0000000000000006580c5d090000000000000000000658c50000000000000000000658c100000000000000000006549100000000000000000006544d0000000000000006544d81090000000000000006549018c500000000000000065491c4c100000000000000000006500d00000000000000065018c5490000000000000000000651c5000000000000000650944d8100000000000000064c11c54900000000000000064d810945000000000000000000064d810000000000000000000649450000000000000000000649010000000000000000000644c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660dd0000000000000000000660d9000000000000000661cc1095000000000000000661cc54910000000000000000000661cd0000000000000000000661c90000000000000000000660c50000000000000000000660c1000000000000000000065cd9000000000000000000065c95000000000000000000065c91000000000000000000065e0d00000000000000065e0d8109000000000000000000065cc5000000000000000000065cc10000000000000006580e1c9500000000000000000006581100000000000000000006580d0897654321008976543210060000000000000000000658c50000000000000000000658c100000000000000000006549100000000000000000006544d0000000000000006544d81090000000000000006549018c50000000000000006544dc90100000000000000000006500d00000000000000065018c5490000000000000006500dc945000000000000000650944d81000000000000000000064dc900000000000000064d810945000000000000000000064d810000000000000000000649450000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d000000000000000660944c190000000000000000000660950000000000000000000660910000000000000000000661cd0000000000000000000661c9000000000000000661c900c5000000000000000661c944c1000000000000000000065cd9000000000000000000065c95000000000000000000065c9100000000000000065e09018d000000000000000000065e09000000000000000000065cc5000000000000000000065cc10000000000000006580de09500000000000000000006581100000000000000000006580d0897654321008976543210020000000000000000000658c50000000000000000000658c100000000000000000006549100000000000000000006544d0000000000000006544d81090000000000000006549018c50000000000000006544dc90100000000000000000006500d00000000000000065018c5490000000000000006500dc945000000000000000650944d81000000000000000000064dc900000000000000064d810945000000000000000000064d810000000000000000000649450000000000000000000649010000000000000000000644c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006618c109d00000000000000066149cc190000000000000006618c109500000000000000066149cc1100000000000000000006618d000000000000000000066149000000000000000000066145000000000000000000066181000000000000000000065cd9000000000000000000065c95000000000000000000065c9100000000000000065c96180d00000000000000065cc1a149000000000000000000065cc5000000000000000000065cc1000000000000000000065a1500000000000000000006581100000000000000000006580d00000000000000065a144dc90000000000000000000658c50000000000000000000658c100000000000000000006549100000000000000000006544d00000000000000065618c1090000000000000006549018c50000000000000006544dc90100000000000000000006500d00000000000000065018c5490000000000000006509618c50000000000000006509618c1000000000000000000064dc900000000000000064d810945000000000000000000064d810000000000000000000649450000000000000000000649010000000000000000000644c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006609d000000000000000660944c1900000000000000000006609500000000000000000006609100000000000000000006618d00000000000000066180c5490000000000000006609018c5000000000000000000066181000000000000000000065cd9000000000000000000065c95000000000000000000065c91098765432100987654321006098765432100987654321002000000000000000000065cc5000000000000000000065cc100000000000000065a09cc5500000000000000000006581100000000000000000006580d000000000000000000065a090000000000000000000658c50000000000000000000658c100000000000000000006549100000000000000000006544d0000000000000006544d8109000000000000000654a180c50000000000000006544dc90100000000000000000006500d00000000000000065018c549000000000000000650a180c5000000000000000650944d81000000000000000000064dc900000000000000064d810945000000000000000000064d810000000000000000000649450000000000000000000649010000000000000000000644c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x6a5a10000000000000006a54c109d0000000000000006a540c6190000000000000006a5a04c1500000000000000000006a59100000000000000000006a54d0000000000000006a584c10900000000000000000006a58500000000000000000006a5410000000000000006a04c109d00000000000000000006a0590000000000000006a05900d500000000000000000006a19100000000000000000006a04d0000000000000006a184c10900000000000000000006a1850000000000000006a05a54c1000000000000000000069d1900000000000000069d184c15000000000000000000069c9100000000000000069d1a540d000000000000000000069d0900000000000000069c9014c5000000000000000000069d01000000000000000000069a5500000000000000069a04d41100000000000000000006984d000000000000000000069909000000000000000000069a0500000000000000000006990100000000000000000006941100000000000000000006940d0000000000000006940c59090000000000000000000694c50000000000000000000694c100000000000000000006900d0000000000000000000691c9000000000000000000069185000000000000000691a04d4100000000000000068c16590900000000000000068d411a05000000000000000000068d41000000000000000689d014c50000000000000000000689010000000000000000000684c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a5610000000000000006a54c109d0000000000000006a5d00c590000000000000006a5c900d500000000000000000006a5d100000000000000000006a54d00000000000000000006a5c90000000000000006a5c900c500000000000000000006a54100000000000000000006a09d0000000000000006a0900c590000000000000006a09d00d500000000000000000006a09100000000000000000006a14d0000000000000006a14c11c90000000000000006a09d00c500000000000000000006a14100000000000000069c900c59000000000000000000069e55000000000000000000069c9100000000000000069d0a140d000000000000000000069d0900000000000000069ca140c5000000000000000000069d010000000000000000000698d5000000000000000698d65c9100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000000000696090000000000000000000694c50000000000000000000694c100000000000000000006900d0000000000000000000691c9000000000000000690a140c5000000000000000691ca14c100000000000000068c165d09000000000000000000068d85000000000000000000068d41000000000000000689e540c50000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a54c10a10000000000000006a540d85d0000000000000006a5d00c590000000000000006a5c58c1500000000000000000006a5d100000000000000000006a54d0000000000000006a5c4c10900000000000000000006a5c500000000000000000006a54100000000000000000006a11d0000000000000006a0900c590000000000000006a11c4c1500000000000000000006a0910000000000000006a11e540d00000000000000000006a1090000000000000006a09014c500000000000000000006a101000000000000000000069c59000000000000000000069e5500000000000000069c58d411000000000000000000069c4d000000000000000000069d0900000000000000069e540d85000000000000000000069d010000000000000000000698d50000000000000006985e541100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000006940c5d090000000000000000000694c50000000000000000000694c100000000000000000006900d0000000000000000000692090000000000000000000691c5000000000000000691c58d4100000000000000068c165d09000000000000000000068d85000000000000000000068d4100000000000000068a1014c50000000000000000000689010000000000000000000684c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a52100000000000000000006a51d0000000000000006a5014c590000000000000006a51c4c150000000000000006a584d41100000000000000000006a58d00000000000000000006a50900000000000000000006a58500000000000000000006a50100000000000000000006a11d0000000000000006a0900c590000000000000006a11c4c1500000000000000000006a0910000000000000006a092584d00000000000000000006a1090000000000000006a09014c500000000000000000006a101000000000000000000069c5900000000000000069d258c1500000000000000069c58d411000000000000000000069c4d000000000000000000069d0900000000000000069d014d85000000000000000000069d010000000000000000000698d5000000000000000000069a5100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000006940c5d090000000000000000000694c50000000000000000000694c100000000000000000006900d0000000000000000000692090000000000000000000691c5000000000000000692584d4100000000000000068d85d209000000000000000000068d85000000000000000000068d4100000000000000068a1014c50000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a5d00d610000000000000006a614c11d0000000000000006a5d00c5900000000000000000006a61500000000000000000006a5d10000000000000006a6091c0d00000000000000000006a6090000000000000006a60900c500000000000000000006a5c100000000000000000006a25d0000000000000006a0900c590000000000000006a25d00d500000000000000000006a09100000000000000000006a14d0000000000000006a14c1d090000000000000006a25d00c500000000000000000006a14100000000000000069d014c59000000000000000000069c15000000000000000000069c11000000000000000000069c0d000000000000000000069d0900000000000000069e6140c5000000000000000000069d010000000000000000000698d5000000000000000698c1609100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000000000696090000000000000000000694c50000000000000000000694c100000000000000000006900d000000000000000691c0d609000000000000000690a140c50000000000000000000691c100000000000000068d625d09000000000000000000068d85000000000000000000068d4100000000000000068a25c0c50000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a414dca100000000000000000006a61d0000000000000006a609cc5900000000000000000006a41500000000000000000006a41100000000000000000006a40d00000000000000000006a6090000000000000006a60900c50000000000000006a609cd4100000000000000000006a09d0000000000000006a0900c590000000000000006a1c900d500000000000000000006a09100000000000000000006a1cd00000000000000000006a1c90000000000000006a1c900c500000000000000000006a241000000000000000000069cd9000000000000000000069cd5000000000000000000069c9100000000000000069e09014d000000000000000000069e09000000000000000000069cc5000000000000000000069cc10000000000000000000698d5000000000000000698de241100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d000000000000000694c261c90000000000000000000694c50000000000000000000694c100000000000000000006900d00000000000000069014de09000000000000000690a240c5000000000000000690a1cd41000000000000000000068dc9000000000000000000068d85000000000000000000068d41000000000000000689e240c50000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a5cc10a100000000000000000006a4dd00000000000000000006a4d900000000000000000006a4d50000000000000006a5ca141100000000000000000006a5cd00000000000000000006a5c900000000000000000006a4c500000000000000000006a4c100000000000000000006a09d0000000000000006a0900c590000000000000006a09e4c1500000000000000000006a09100000000000000000006a14d0000000000000006a140e5c90000000000000006a09014c500000000000000000006a141000000000000000000069cd9000000000000000000069cd5000000000000000000069c91000000000000000000069e4d00000000000000069e4d4109000000000000000000069cc5000000000000000000069cc10000000000000000000698d50000000000000006984e5c9100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000000000696090000000000000000000694c50000000000000000000694c100000000000000000006900d00000000000000069014e5c9000000000000000690a140c50000000000000006909e4d41000000000000000000068dc9000000000000000000068d85000000000000000000068d4100000000000000068a140d850000000000000000000689010000000000000000000684c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a4a100000000000000000006a49d0000000000000006a4900c590000000000000006a5c900d500000000000000000006a49100000000000000000006a5cd00000000000000000006a5c90000000000000006a5c900c50000000000000006a5ca14c100000000000000000006a09d0000000000000006a0900c590000000000000006a0a5cc1500000000000000000006a09100000000000000000006a14d0000000000000006a140de490000000000000006a09014c500000000000000000006a141000000000000000000069cd9000000000000000000069cd5000000000000000000069c9100000000000000069e4a140d000000000000000000069e49000000000000000000069cc5000000000000000000069cc10000000000000000000698d5000000000000000698c1609100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000000000696090000000000000000000694c50000000000000000000694c100000000000000000006900d00000000000000069014de49000000000000000690a140c5000000000000000690a5cd41000000000000000000068dc9000000000000000000068d85000000000000000000068d4100000000000000068a140d850000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a4d410a100000000000000000006a4dd00000000000000000006a4d900000000000000000006a4d500000000000000000006a6110000000000000006a609014d00000000000000000006a60900000000000000000006a4c500000000000000000006a4c100000000000000000006a09d0000000000000006a0900c590000000000000006a109cc1500000000000000000006a09100000000000000000006a24d00000000000000000006a1090000000000000006a09014c500000000000000000006a101000000000000000000069cd9000000000000000000069cd5000000000000000000069c9100000000000000069ca1014d00000000000000069cd41209000000000000000000069cc5000000000000000000069cc10000000000000000000698d50000000000000006984e609100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000006940e61090000000000000000000694c50000000000000000000694c100000000000000000006900d00000000000000000006920900000000000000069209cd8500000000000000069209cd41000000000000000000068dc9000000000000000000068d85000000000000000000068d4100000000000000068a1014c50000000000000000000689010000000000000000000684c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a4a100000000000000000006a49d0000000000000006a4900c590000000000000006a4a100d500000000000000000006a49100000000000000000006a54d0000000000000006a54c12090000000000000006a4a100c500000000000000000006a54100000000000000000006a09d0000000000000006a0900c590000000000000006a109cc1500000000000000000006a0910000000000000006a10a540d00000000000000000006a1090000000000000006a0a540c500000000000000000006a101000000000000000000069cd9000000000000000000069cd5000000000000000000069c9100000000000000069ca1014d00000000000000069cd41209000000000000000000069cc5000000000000000000069cc10000000000000000000698d5000000000000000698c1649100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000000000696490000000000000000000694c50000000000000000000694c100000000000000000006900d000000000000000000069209000000000000000690a540c50000000000000006920a54c1000000000000000000068dc9000000000000000000068d85000000000000000000068d4100000000000000068a1014c50000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a5cd41210000000000000006a61014dd0000000000000006a6100c590000000000000006a5c9201500000000000000000006a61100000000000000000006a5cd00000000000000000006a5c90000000000000006a5c900c500000000000000000006a60100000000000000000006a25d0000000000000006a1014c5900000000000000000006a01500000000000000000006a01100000000000000000006a00d00000000000000000006a1090000000000000006a0109cc500000000000000000006a101000000000000000000069cd9000000000000000000069cd5000000000000000000069c9100000000000000069e61014d00000000000000069cd42109000000000000000000069cc5000000000000000000069cc10000000000000000000698d5000000000000000698de601100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d000000000000000694de61090000000000000000000694c50000000000000000000694c100000000000000000006900d000000000000000692014dc9000000000000000690225cc5000000000000000000069201000000000000000000068dc9000000000000000000068d85000000000000000000068d41000000000000000689e600c50000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a49cd42100000000000000000006a49d0000000000000006a4900c590000000000000006a49200d500000000000000000006a49100000000000000000006a54d0000000000000006a54c21090000000000000006a49200c500000000000000000006a5410000000000000006a101649d0000000000000006a1014c5900000000000000000006a01500000000000000000006a01100000000000000000006a00d00000000000000000006a1090000000000000006a10a54c500000000000000000006a101000000000000000000069cd9000000000000000000069cd5000000000000000000069c9100000000000000069c92014d00000000000000069cd42109000000000000000000069cc5000000000000000000069cc10000000000000000000698d5000000000000000698c1649100000000000000000006984d0000000000000006984d41090000000000000000000698c50000000000000000000698c100000000000000000006941100000000000000000006940d0000000000000000000696490000000000000000000694c50000000000000000000694c100000000000000000006900d000000000000000692014dc9000000000000000690a540c5000000000000000000069201000000000000000000068dc9000000000000000000068d85000000000000000000068d410000000000000006892014c50000000000000000000689010000000000000000000684c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a5cc10a100000000000000000006a4dd00000000000000000006a4d90000000000000006a5cc10950000000000000006a5ca181100000000000000000006a5cd00000000000000000006a5c900000000000000000006a4c500000000000000000006a4c100000000000000000006a09d0000000000000006a0944c1900000000000000000006a09500000000000000000006a09100000000000000000006a18d0000000000000006a180c5490000000000000006a09018c500000000000000000006a181000000000000000000069cd9000000000000000000069c95000000000000000000069c91000000000000000000069e4d00000000000000069e4d8109000000000000000000069cc5000000000000000000069cc100000000000000069a09cc5500000000000000000006981100000000000000000006980d000000000000000000069a090000000000000000000698c50000000000000000000698c100000000000000000006949100000000000000000006944d0000000000000006944d8109000000000000000694a180c50000000000000006944dc90100000000000000000006900d00000000000000069018c549000000000000000690a180c5000000000000000690944d81000000000000000000068dc900000000000000068d810945000000000000000000068d810000000000000000000689450000000000000000000689010000000000000000000684c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a4a100000000000000000006a49d0000000000000006a4944c1900000000000000000006a49500000000000000000006a49100000000000000000006a5cd00000000000000000006a5c90000000000000006a5c900c50000000000000006a5c944c100000000000000000006a09d0000000000000006a0944c1900000000000000000006a09500000000000000000006a09100000000000000000006a18d0000000000000006a180c5490000000000000006a09018c500000000000000000006a181000000000000000000069cd9000000000000000000069c95000000000000000000069c9100000000000000069e4a180d000000000000000000069e49000000000000000000069cc5000000000000000000069cc100000000000000069a09cc5500000000000000000006981100000000000000000006980d000000000000000000069a090000000000000000000698c50000000000000000000698c100000000000000000006949100000000000000000006944d0000000000000006944d8109000000000000000694a180c50000000000000006944dc90100000000000000000006900d00000000000000069018c549000000000000000690a180c5000000000000000690944d81000000000000000000068dc900000000000000068d810945000000000000000000068d810000000000000000000689450000000000000000000689010000000000000000000684c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

end ErdosGyarfas.Structural.ElevenCertificate

namespace ErdosGyarfas.Structural.ElevenCertificate

abbrev V := Fin 11

def field (xs width i : Nat) := (xs >>> (width*i)) % 2^width
def score (k tag : Nat) := field (stateScores k) 5 tag
def word (k tag : Nat) := field (stateWords k) 55 tag

def slot (i j : Nat) : Nat :=
  let hi := max i j
  hi*(hi-1)/2 + min i j

def adj (w : Nat) (i j : V) : Bool := (i != j) && w.testBit (slot i.val j.val)

def choices (v : V) : List (List V) :=
  [[]] ++ ((List.finRange 11).filter (· < v)).map (fun i => [i]) ++
    (List.finRange 11).flatMap (fun j =>
      ((List.finRange 11).filter fun i => decide (i < j ∧ j < v)).map (fun i => [i,j]))

def rowIndex (k : Nat) : List V → Nat
  | [] => 0
  | [i] => 1+i.val
  | i::j::_ => 1+k+slot i.val j.val

def transition (k tag : Nat) (q : List V) : Nat :=
  let width := 1+k+k*(k-1)/2
  field (transitionData k) 96 (tag*width + rowIndex k q)

def grown (w : Nat) (v : V) (q : List V) (i j : V) : Bool :=
  adj w i j || (i == v && q.contains j) || (j == v && q.contains i)

def relabel (out off k : Nat) (i : V) : V :=
  if i.val < k then ⟨((out >>> (off+4*i.val)) % 16) % k % 11, Nat.mod_lt _ (by decide)⟩ else i

def cycleVertices (encoded : Nat) : List V :=
  (List.range (if encoded < 2^32 then 4 else 8)).map fun i =>
    ⟨(encoded >>> (4*i)) % 16 % 11, Nat.mod_lt _ (by decide)⟩

def cycleValid (a : V → V → Bool) (c : List V) : Bool :=
  decide (c.length = 4 ∨ c.length = 8) && decide c.Nodup &&
  (List.finRange c.length).all fun i =>
    a (c.get i) (c.get ⟨(i.val+1)%c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def moveValid (k tag out : Nat) (q : List V) (a : V → V → Bool) : Bool :=
  let next := (out >>> 2) % 64
  let f := relabel out 8 (k+1)
  let g := relabel out 52 (k+1)
  decide (next < stateCount (k+1)) && decide (score (k+1) next = score k tag + q.length) &&
    (List.finRange 11).all fun i =>
      f (g i) == i && g (f i) == i &&
      (List.finRange 11).all fun j => !adj (word (k+1) next) i j || a (f i) (f j)

def checkTransition (v : V) (tag : Nat) (q : List V) : Bool :=
  let out := transition v.val tag q
  let a := grown (word v.val tag) v q
  if out % 4 = 0 then decide (score v.val tag + q.length + 2*(10-v.val) < 16)
  else if out % 4 = 1 then cycleValid a (cycleVertices (out >>> 2))
  else moveValid v.val tag out q a

def checkState (v : V) (tag : Nat) : Bool :=
  (choices v).all (checkTransition v tag)

def checkLayer (v : V) : Bool := (List.range (stateCount v.val)).all (checkState v)

end ErdosGyarfas.Structural.ElevenCertificate

namespace ErdosGyarfas.Structural.ElevenCertificate

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private theorem layer0ok : checkLayer 0 = true := by decide
private theorem layer1ok : checkLayer 1 = true := by decide
private theorem layer2ok : checkLayer 2 = true := by decide
private theorem layer3ok : checkLayer 3 = true := by decide
private theorem layer4ok : checkLayer 4 = true := by decide
private theorem layer5ok : checkLayer 5 = true := by decide
private theorem layer6ok : checkLayer 6 = true := by decide
private theorem layer7ok : checkLayer 7 = true := by decide
private theorem layer8ok : checkLayer 8 = true := by decide
private theorem layer9ok : checkLayer 9 = true := by decide
private theorem layer10ok : checkLayer 10 = true := by decide

theorem catalogueChecked (v : V) : checkLayer v = true := by
  have cover : ∀ i : V, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by decide
  rcases cover v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact layer0ok
  · exact layer1ok
  · exact layer2ok
  · exact layer3ok
  · exact layer4ok
  · exact layer5ok
  · exact layer6ok
  · exact layer7ok
  · exact layer8ok
  · exact layer9ok
  · exact layer10ok

end
end ErdosGyarfas.Structural.ElevenCertificate

namespace ErdosGyarfas.Structural.ElevenCertificate

private abbrev Lift {n} (G : SimpleGraphFin n) (p : V → Fin n) (a : V → V → Bool) :=
  ∀ i j, a i j = true → G.adj (p i) (p j) = true

private abbrev Rows {n} (G : SimpleGraphFin n) (p : V → Fin n) (d : V → Nat) (k : Nat) :=
  ∀ v : V, k ≤ v.val → ∃ xs : List V, xs.Nodup ∧ xs.length = d v ∧
    ∀ i ∈ xs, i < v ∧ G.adj (p i) (p v) = true

private theorem cycle_sound {n} (G : SimpleGraphFin n) (p : V → Fin n) (hp : Function.Injective p)
    {a : V → V → Bool} (lift : Lift G p a) {c : List V} (hc : cycleValid a c = true) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  simp only [cycleValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hl, hd⟩, step⟩ := hc
  have hlen : 3 ≤ c.length := by omega
  have cyc : G.HasCycleOfLen c.length := by
    refine ⟨hlen, fun i => p (c.get i), ?_, ?_⟩
    · intro i j e
      exact Fin.ext (hd.getElem_inj.mp (hp e))
    · intro i
      exact lift _ _ (step i (List.mem_finRange i))
  rcases hl with h | h
  · exact Or.inl (h ▸ cyc)
  · exact Or.inr (h ▸ cyc)

private theorem lift_grown {n} (G : SimpleGraphFin n) (p : V → Fin n) {w : Nat}
    (lift : Lift G p (adj w)) (v : V) (q : List V)
    (supp : ∀ i ∈ q, G.adj (p i) (p v) = true) : Lift G p (grown w v q) := by
  intro i j e
  simp only [grown, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
  rcases e with (he | ⟨rfl, hm⟩) | ⟨rfl, hm⟩
  · exact lift _ _ he
  · exact (G.symm _ _).trans (supp _ hm)
  · exact supp _ hm

private theorem relabel_fixed (out off k : Nat) {i : V} (hi : k ≤ i.val) :
    relabel out off k i = i := by simp [relabel, Nat.not_lt.mpr hi]

private theorem relabel_earlier (out off : Nat) {k : Nat} {i v : V} (hk : 0 < k)
    (hv : k ≤ v.val) (hi : i < v) : relabel out off k i < v := by
  unfold relabel
  split
  · exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_lt_of_le (Nat.mod_lt _ hk) hv)
  · exact hi

private theorem rows_transport {n} (G : SimpleGraphFin n) (p : V → Fin n) {d : V → Nat}
    (k out : Nat) (old : Rows G p d k)
    (hr : ∀ i, relabel out 8 (k+1) (relabel out 52 (k+1) i) = i) :
    Rows G (p ∘ relabel out 8 (k+1)) d (k+1) := by
  let f := relabel out 8 (k+1)
  let g := relabel out 52 (k+1)
  have inj : Function.Injective g := by
    intro x y he
    have hh := congrArg f he
    change relabel out 8 (k+1) (relabel out 52 (k+1) x) = relabel out 8 (k+1) (relabel out 52 (k+1) y) at hh
    simpa only [hr] using hh
  intro v hv
  obtain ⟨xs, hd, hl, he⟩ := old v (by omega)
  refine ⟨xs.map g, hd.map g (fun _ _ h eq => h (inj eq)), ?_, ?_⟩
  · simpa only [List.length_map] using hl
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    obtain ⟨h₁, h₂⟩ := he j hj
    refine ⟨relabel_earlier out 52 (by omega) hv h₁, ?_⟩
    change G.adj (p (relabel out 8 (k+1) (relabel out 52 (k+1) j)))
      (p (relabel out 8 (k+1) v)) = true
    simpa only [hr, relabel_fixed out 8 (k+1) hv] using h₂

private theorem choice_pair (v i j : V) (hij : i<j) (hj : j<v) : [i,j] ∈ choices v := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨j, List.mem_finRange _, List.mem_map.mpr ⟨i,
    List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hij,hj⟩⟩, rfl⟩⟩

private theorem normalize_row {v : V} (xs : List V) (hd : xs.Nodup) (hl : xs.length ≤ 2)
    (hs : ∀ i ∈ xs, i<v) : ∃ q ∈ choices v, q.Perm xs := by
  match xs with
  | [] => exact ⟨[], by simp [choices], .refl _⟩
  | [a] =>
    have ha := hs a (by simp)
    refine ⟨[a], List.mem_append_left _ (List.mem_append_right _ ?_), .refl _⟩
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ha⟩, rfl⟩
  | [a,b] =>
    have hne : a ≠ b := by simpa using hd
    by_cases hab : a<b
    · exact ⟨[a,b], choice_pair v a b hab (hs b (by simp)), .refl _⟩
    · have hba : b<a := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) (fun e => hne (Fin.ext e.symm))
      exact ⟨[b,a], choice_pair v b a hba (hs a (by simp)), List.Perm.swap ..⟩
  | a::b::c::xs => simp at hl

private def prefixScore (d : V → Nat) (k : Nat) : Nat :=
  ((List.range k).map fun j => d (Fin.ofNat 11 j)).sum

private theorem prefix_succ (d : V → Nat) (k : Nat) :
    prefixScore d (k+1) = prefixScore d k + d (Fin.ofNat 11 k) := by simp [prefixScore, List.range_succ]

private theorem prefix_full (d : V → Nat) : prefixScore d 11 = ((List.finRange 11).map d).sum := by
  have he : (List.range 11).map (Fin.ofNat 11) = List.finRange 11 := by decide
  rw [← he, List.map_map]
  rfl

private theorem budget (d : V → Nat) (hd : ∀ v, d v ≤ 2) (large : 16 ≤ prefixScore d 11)
    (j : Nat) (hj : j ≤ 11) : 16 ≤ prefixScore d j + 2*(11-j) := by
  have bound (gap : Nat) : prefixScore d (j+gap) ≤ prefixScore d j + 2*gap := by
    induction gap with
    | zero => simp
    | succ g ih =>
      rw [← Nat.add_assoc, prefix_succ]
      have h := hd (Fin.ofNat 11 (j+g))
      omega
  have h := bound (11-j)
  rw [show j+(11-j) = 11 by omega] at h
  omega

private theorem finish {n} (G : SimpleGraphFin n) (d : V → Nat)
    (checked : ∀ v, checkLayer v = true) (small : ∀ v, d v ≤ 2) (large : 16 ≤ prefixScore d 11)
    (k tag : Nat) (hk : k ≤ 11) (htag : tag < stateCount k) (sc : score k tag = prefixScore d k)
    (p : V → Fin n) (hp : Function.Injective p) (lift : Lift G p (adj (word k tag)))
    (remaining : Rows G p d k) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  by_cases hlt : k < 11
  · let v : V := ⟨k,hlt⟩
    obtain ⟨xs, hd, hl, hs⟩ := remaining v (by exact Nat.le_refl _)
    obtain ⟨q, hq, perm⟩ := normalize_row xs hd (hl ▸ small v) (fun i hi => (hs i hi).1)
    have hlen := perm.length_eq.trans hl
    have support (i : V) (hi : i ∈ q) := (hs i (perm.mem_iff.mp hi)).2
    have lift' := lift_grown G p lift v q support
    have h := List.all_eq_true.mp (List.all_eq_true.mp (checked v) tag (List.mem_range.mpr htag)) q hq
    let out := transition k tag q
    have vof : Fin.ofNat 11 k = v := Fin.ext (Nat.mod_eq_of_lt hlt)
    have nextScore : score k tag + q.length = prefixScore d (k+1) := by rw [sc, hlen, prefix_succ, vof]
    unfold checkTransition at h
    dsimp only at h
    split at h
    · have short := of_decide_eq_true h
      change score k tag + q.length + 2 * (10-k) < 16 at short
      have safe := budget d small large (k+1) (by omega)
      omega
    split at h
    · exact cycle_sound G p hp lift' h
    · simp only [moveValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨valid, newScore⟩, rel⟩ := h
      have info (i : V) := rel i (List.mem_finRange _)
      simp only [beq_iff_eq, Bool.or_eq_true] at info
      have hr (i : V) : relabel out 8 (k+1) (relabel out 52 (k+1) i) = i := (info i).1.1
      have hl' (i : V) : relabel out 52 (k+1) (relabel out 8 (k+1) i) = i := (info i).1.2
      have hpinj : Function.Injective (p ∘ relabel out 8 (k+1)) := by
        intro a b he
        simpa only [hl'] using congrArg (relabel out 52 (k+1)) (hp he)
      apply finish G d checked small large (k+1) ((out >>> 2)%64) (by omega) valid
        (newScore.trans nextScore) (p ∘ relabel out 8 (k+1)) hpinj ?_ (rows_transport G p k out remaining hr)
      intro i j hadj
      rcases (info i).2 j (List.mem_finRange _) with hbad | hgood
      · change adj (word (k+1) ((out >>> 2)%64)) i j = true at hadj
        change (!adj (word (k+1) ((out >>> 2)%64)) i j) = true at hbad
        simp [hadj] at hbad
      · exact lift' _ _ hgood
  · have he : k = 11 := by omega
    subst k
    exact False.elim ((Nat.not_lt_zero tag) htag)
termination_by 11-k
decreasing_by omega

theorem run {n} (G : SimpleGraphFin n) (p : V → Fin n) (hp : Function.Injective p)
    (checked : ∀ v, checkLayer v = true) (rows : V → List V) (hd : ∀ v, (rows v).Nodup)
    (small : ∀ v, (rows v).length ≤ 2)
    (hrow : ∀ v i, i ∈ rows v → i < v ∧ G.adj (p i) (p v) = true)
    (large : 16 ≤ ((List.finRange 11).map fun v => (rows v).length).sum) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  let d := fun v => (rows v).length
  have big : 16 ≤ prefixScore d 11 := by simpa only [prefix_full] using large
  apply finish G d checked small big 0 0 (by decide) (by decide) rfl p hp ?_ ?_
  · intro i j e
    have empty : ∀ i j : V, adj (word 0 0) i j = false := by decide
    simp [empty] at e
  · exact fun v _ => ⟨rows v, hd v, rfl, hrow v⟩

end ErdosGyarfas.Structural.ElevenCertificate

namespace ErdosGyarfas.Structural

/-- Any ordered graph on eleven distinct vertices carrying sixteen selected edges,
with at most two edges from each vertex to earlier indices, has a square or octagon. -/
theorem eleven_ordered_forces_cycle {n} (G : SimpleGraphFin n) (p : Fin 11 → Fin n)
    (hp : Function.Injective p) (rows : Fin 11 → List (Fin 11)) (hd : ∀ v, (rows v).Nodup)
    (small : ∀ v, (rows v).length ≤ 2)
    (hrow : ∀ v i, i ∈ rows v → i < v ∧ G.adj (p v) (p i) = true)
    (large : 16 ≤ ((List.finRange 11).map fun v => (rows v).length).sum) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 :=
  ElevenCertificate.run G p hp ElevenCertificate.catalogueChecked rows hd small
    (fun v i hi => ⟨(hrow v i hi).1, (G.symm _ _).trans (hrow v i hi).2⟩) large

end ErdosGyarfas.Structural


/-! ## Sharp eleven-vertex bound and minimal-counterexample estimates -/

namespace ErdosGyarfas.Structural

/-- On eleven vertices, a square- and octagon-free two-degenerate graph has at most fifteen edges. -/
theorem eleven_vertex_c4c8free_degree_sum (G : SimpleGraphFin 11) (hd : TwoDegenerate G)
    (h4 : ¬ G.HasCycleOfLen 4) (h8 : ¬ G.HasCycleOfLen 8) :
    ((List.finRange 11).map G.degree).sum ≤ 30 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨p,rows,hi,distinct,small,adjacent,mass⟩ := ordered_rows_witness G hd (by decide)
  exact (eleven_ordered_forces_cycle G p hi rows distinct small adjacent (by omega)).elim h4 h8

theorem TwoDegenerate.edge_bound_from_eleven {n : Nat} {G : SimpleGraphFin n}
    (hd : TwoDegenerate G) (hn : 11 ≤ n) (h4 : ¬ G.HasCycleOfLen 4) (h8 : ¬ G.HasCycleOfLen 8) :
    edgeCount G + 7 ≤ 2*n := by
  have cap := degree_sum_bound_from_c4c8free_base G hd h4 h8 hn eleven_vertex_c4c8free_degree_sum
  unfold edgeCount
  omega

/-- A numerical cycle criterion for graphs in which deleting one vertex of degree
at most three leaves a two-degenerate graph. It also applies if the vertex has smaller degree. -/
theorem four_or_eight_of_edgeCount_from_eleven {n : Nat} (G : SimpleGraphFin n) (hn : 12 ≤ n)
    (v : Fin n) (hv : G.degree v ≤ 3)
    (rem : TwoDegenerate (inducedOnList G ((List.finRange n).erase v)))
    (dense : 2*n ≤ edgeCount G+5) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  by_cases h4 : G.HasCycleOfLen 4
  · exact Or.inl h4
  apply Or.inr
  apply Classical.byContradiction
  intro h8
  have cap := smallCore_bound_after_vertex G v rem h4 h8 hn eleven_vertex_c4c8free_degree_sum
  unfold edgeCount at dense
  omega

theorem hasPower_of_edgeCount_from_eleven {n : Nat} (G : SimpleGraphFin n) (hn : 12 ≤ n)
    (v : Fin n) (hv : G.degree v ≤ 3)
    (rem : TwoDegenerate (inducedOnList G ((List.finRange n).erase v)))
    (dense : 2*n ≤ edgeCount G+5) : ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  rcases four_or_eight_of_edgeCount_from_eleven G hn v hv rem dense with h | h
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

theorem MinimalCounterexample.edge_bound_of_twelve_le {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hn : 12 ≤ n) : edgeCount G + 6 ≤ 2*n := by
  obtain ⟨v, _, hdv⟩ := hg.cubic_neighbor ⟨0,hg.nonempty⟩
  let xs := (List.finRange n).erase v
  have hl : xs.length = n-1 := by simp [xs]
  have hx : xs.Nodup := (List.nodup_finRange n).erase v
  have rem : TwoDegenerate (inducedOnList G xs) := hg.embedded_two_degenerate
    (H := inducedOnList G xs) (by omega) xs.get (fun _ _ e => Fin.ext (hx.getElem_inj.mp e))
    (fun _ _ h => h)
  apply Nat.le_of_not_gt
  intro big
  exact hg.noPower (hasPower_of_edgeCount_from_eleven G hn v (by omega) rem (by omega))

theorem MinimalCounterexample.two_high_bound_of_eleven_high {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hh : 11 ≤ (noncubicVertices G).length) :
    (twoHighCubicVertices G).length + 7 ≤ 2*(noncubicVertices G).length := by
  have := hg.high_links_from_c4c8free_base hh eleven_vertex_c4c8free_degree_sum
  omega

theorem MinimalCounterexample.cubic_surplus_of_eleven_high {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hh : 11 ≤ (noncubicVertices G).length) :
    ((noncubicVertices G).map G.degree).sum + (zeroHighCubicVertices G).length + 7 ≤
      (cubicVertices G).length + 2*(noncubicVertices G).length := by
  have := hg.two_high_bound_of_eleven_high hh
  have := hg.cubic_incidence_balance
  omega

theorem MinimalCounterexample.cubic_count_of_thirty_seven_le {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (hn : 37 ≤ n) : 2*n+7 ≤ 3*(cubicVertices G).length := by
  have := cubic_noncubic_length G
  by_cases hh : 11 ≤ (noncubicVertices G).length
  · have := hg.cubic_surplus_of_eleven_high hh
    have := (noncubic_degree_sum_bounds G hg.minDegree (fun _ _ => hg.cubic_endpoint) hg.cubic_neighbor).1
    omega
  · omega

/-- A single unrestricted vertex cannot support a subgraph of minimum degree three. -/
theorem twoDegenerate_of_all_but_one {n : Nat} (G : SimpleGraphFin n) (v : Fin n)
    (low : ∀ u, u ≠ v → G.degree u ≤ 2) : TwoDegenerate G := by
  intro xs nd hp
  let i : Fin xs.length := ⟨0,hp⟩
  by_cases hs : xs.length ≤ 2
  · exact ⟨i,Nat.le_trans List.countP_le_length hs⟩
  let j : Fin xs.length := ⟨1,by omega⟩
  have diff : xs.get i ≠ xs.get j := fun he =>
    (by decide : (0 : Nat) ≠ 1) (nd.getElem_inj.mp he)
  have witness : ∃ w : Fin xs.length, xs.get w ≠ v := by
    by_cases hi : xs.get i = v
    · exact ⟨j,fun hj => diff (hi.trans hj.symm)⟩
    · exact ⟨i,hi⟩
  obtain ⟨w,hw⟩ := witness
  have sub : xs.filter (G.adj (xs.get w)) ⊆ (List.finRange n).filter (G.adj (xs.get w)) :=
    fun {_} hx => List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hx).2⟩
  have dn : (xs.filter (G.adj (xs.get w))).Nodup := nd.filter _
  have hb := dn.length_le_of_subset sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at hb
  exact ⟨w,Nat.le_trans hb (low _ hw)⟩

/-- Five triangles sharing a single vertex attain the eleven-vertex maximum. -/
theorem eleven_vertex_bound_sharp : ∃ G : SimpleGraphFin 11, TwoDegenerate G ∧
    ¬ G.HasCycleOfLen 4 ∧ ¬ G.HasCycleOfLen 8 ∧ edgeCount G = 15 := by
  let G : SimpleGraphFin 11 := {
    adj := fun i j => decide (i ≠ j ∧ (i=0 ∨ j=0 ∨
      j.val = (if i.val % 2 = 1 then i.val+1 else i.val-1)))
    symm := by decide
    loopless := by decide }
  have hd : TwoDegenerate G := twoDegenerate_of_all_but_one G 0 (by decide)
  have matching : ∀ a b c : Fin 11, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      G.adj b a = true → G.adj b c = true → a = c := by
    intro a b c ha hb hc e f
    simp only [G, decide_eq_true_eq,ha,hb,hc,false_or] at e f
    exact Fin.ext (e.2.trans f.2.symm)
  have cap {L : Nat} (hc : G.HasCycleOfLen L) := cycle_length_le_three_of_hub_matching 0 matching hc
  exact ⟨G,hd,fun hc => (by decide : ¬4 ≤ 3) (cap hc),
    fun hc => (by decide : ¬8 ≤ 3) (cap hc),by decide⟩

end ErdosGyarfas.Structural


/-! ## Circumference and the density counterexample -/

namespace ErdosGyarfas.Structural

/-- An endpoint of degree at least two on a longest path gives a cycle longer than
its degree: some neighbor occurs at least that many steps before the endpoint. -/
theorem cycle_longer_than_longest_endpoint_degree {n l : Nat} {G : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath G x y l) (longest : IsLongestPath P) (hd : 2 ≤ G.degree y) :
    ∃ L, G.degree y < L ∧ G.HasCycleOfLen L := by
  let d := G.degree y
  have far : ∃ i, i+d ≤ l ∧ G.adj y (P.vertex i) = true := by
    apply Classical.byContradiction
    intro none
    let near := (List.range (d-1)).map (fun j => P.vertex (l-1-j))
    have sub : neighbors G y ⊆ near := by
      intro z hz
      have edge := (List.mem_filter.mp hz).2
      obtain ⟨i, hi, he⟩ := longest_endpoint_neighbors_on_path P longest z edge
      have short : ¬ i+d ≤ l := fun hl => none ⟨i,hl,he ▸ edge⟩
      apply List.mem_map.mpr
      exact ⟨l-1-i, List.mem_range.mpr (by omega), by simpa only [show l-1-(l-1-i)=i by omega] using he⟩
    have nd : (neighbors G y).Nodup := (List.nodup_finRange n).filter _
    have bound := nd.length_le_of_subset sub
    have eq : (neighbors G y).length = d := by
      simp [neighbors,d,SimpleGraphFin.degree,List.countP_eq_length_filter]
    simp only [eq, near, List.length_map, List.length_range] at bound
    change 2 ≤ d at hd
    omega
  obtain ⟨i, hi, hedge⟩ := far
  have endIndex : i+(l-i) = l := by omega
  have hmin : 2 ≤ l-i := by change 2 ≤ d at hd; omega
  refine ⟨l-i+1,?_,cycle_of_path_chord P (i := i) (d := l-i) (by omega) hmin ?_⟩
  · change d < l-i+1
    omega
  · simpa only [endIndex,P.target] using hedge

theorem four_le_cycle_of_min_degree_three {m : Nat} (H : SimpleGraphFin m) (hm : 0 < m)
    (hmin : ∀ v, 3 ≤ H.degree v) : ∃ L, 4 ≤ L ∧ H.HasCycleOfLen L := by
  obtain ⟨l,x,y,P,hl⟩ := exists_longest_path H hm
  have hdeg := hmin y
  obtain ⟨L,he,hc⟩ := cycle_longer_than_longest_endpoint_degree P hl (by omega)
  exact ⟨L,by omega,hc⟩

/-- Uniformly subdividing a nonempty minimum-degree-three graph creates a cycle
of length at least eight in any host containing the subdivision. -/
theorem no_subdivision_of_circumference_le_seven {m n : Nat} {H : SimpleGraphFin m}
    {G : SimpleGraphFin n} (host : ∀ L, G.HasCycleOfLen L → L ≤ 7)
    (hm : 0 < m) (hmin : ∀ v, 3 ≤ H.degree v) : ¬ Nonempty (SubdivisionEmbedding H G) := by
  rintro ⟨s⟩
  obtain ⟨L,hl,hc⟩ := four_le_cycle_of_min_degree_three H hm hmin
  have h := host (2*L) (s.liftCycle hc)
  omega

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural.DensityWedge

private def edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,5),(0,7),(1,3),(1,5),(2,4),(2,7),(3,4),(4,6),(5,6)]

def block : SimpleGraphFin 8 where
  adj x y := (x != y) && edges.contains (min x.val y.val, max x.val y.val)
  symm x y := by rw [Nat.min_comm, Nat.max_comm, bne_comm]
  loopless _ := by simp

def label (x : Nat) : Fin 8 :=
  if x = 0 then 0 else ⟨(x-1)%7 + 1, by omega⟩

def copyIndex (x : Nat) := (x-1)/7

/-- Identify vertex zero of each eight-vertex block. -/
def bouquet (t : Nat) : SimpleGraphFin (7*t+1) where
  adj x y := decide (x.val = 0 ∨ y.val = 0 ∨ copyIndex x.val = copyIndex y.val) &&
    block.adj (label x.val) (label y.val)
  symm x y := by
    rw [block.symm]
    congr 2
    apply propext
    grind
  loopless _ := by simp [block.loopless]

private theorem compatible_label_injective {x y : Nat} (he : label x = label y)
    (hs : x = 0 ∨ y = 0 ∨ copyIndex x = copyIndex y) : x=y := by
  have eq := congrArg Fin.val he
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [label,hx,hy,copyIndex] at eq hs <;> omega

private theorem project_order {t L : Nat} (hl : 3 ≤ L) (c : Fin L → Fin (7*t+1))
    (hi : Function.Injective c) (ha : ∀ j, (bouquet t).adj (c j) (c (EdgeContraction.next j)) = true)
    (noRoot : ∀ j : Fin L, 0 < j.val → (c j).val ≠ 0) : block.HasCycleOfLen L := by
  let one : Fin L := ⟨1, by omega⟩
  have same (k : Nat) (hk : k+1 < L) :
      copyIndex (c ⟨k+1,hk⟩).val = copyIndex (c one).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let prev : Fin L := ⟨k+1, by omega⟩
      have en : EdgeContraction.next prev = (⟨k+2,hk⟩ : Fin L) := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      have hadj := ha prev
      rw [en] at hadj
      have hcomp := of_decide_eq_true (Bool.and_eq_true_iff.mp hadj).1
      have hp := noRoot prev (by simp [prev])
      have hq := noRoot ⟨k+2,hk⟩ (by simp)
      exact ((hcomp.resolve_left hp).resolve_left hq).symm.trans (ih (by omega))
  have allNonroot (j : Fin L) (h : (c j).val ≠ 0) :
      copyIndex (c j).val = copyIndex (c one).val := by
    cases j with
    | mk k hk =>
      cases k with
      | zero =>
        let z : Fin L := ⟨0,by omega⟩
        have en : EdgeContraction.next z = one := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt (show 1 < L by omega)
        have hz := ha z
        rw [en] at hz
        have hc := of_decide_eq_true (Bool.and_eq_true_iff.mp hz).1
        exact (hc.resolve_left h).resolve_left (noRoot one (by simp [one]))
      | succ k => exact same k hk
  refine ⟨hl, fun j => label (c j).val, ?_, fun i => (Bool.and_eq_true_iff.mp (ha i)).2⟩
  intro i j e
  apply hi
  apply Fin.ext
  apply compatible_label_injective e
  by_cases e₁ : (c i).val = 0
  · exact Or.inl e₁
  by_cases e₂ : (c j).val = 0
  · exact Or.inr (Or.inl e₂)
  exact Or.inr (Or.inr ((allNonroot i e₁).trans (allNonroot j e₂).symm))

/-- A simple cycle cannot use two branches of a one-vertex sum. -/
theorem cycle_projects {t L : Nat} (hc : (bouquet t).HasCycleOfLen L) :
    block.HasCycleOfLen L := by
  obtain ⟨hl,c,hi,ha⟩ := hc
  by_cases hit : ∃ j, (c j).val = 0
  · obtain ⟨a,hz⟩ := hit
    obtain ⟨g,gi,ga,g0⟩ := EdgeContraction.rotate_to_first (bouquet t) a c hi ha
    apply project_order hl g gi ga
    intro j hj he
    have h : g j = g ⟨0,a.pos⟩ := Fin.ext (he.trans ((congrArg Fin.val g0).trans hz).symm)
    have hj0 : j.val = 0 := congrArg Fin.val (gi h)
    omega
  · exact project_order hl c hi ha (fun j _ e => hit ⟨j,e⟩)

/-- Close a simple path at its start, adding exactly the indicated number of vertices. -/
private def closes {n : Nat} (G : SimpleGraphFin n) (start : Fin n) :
    Nat → Fin n → List (Fin n) → Bool
  | 0, tip, _ => G.adj tip start
  | r+1, tip, seen => (List.finRange n).any fun v =>
      !seen.contains v && G.adj tip v && closes G start r v (v :: seen)

private theorem found_by_closes {n L : Nat} (G : SimpleGraphFin n)
    (hc : G.HasCycleOfLen L) : ∃ v, closes G v (L-1) v [v] = true := by
  obtain ⟨hl,c,hi,ha⟩ := hc
  let z : Fin L := ⟨0,by omega⟩
  have found (r i : Nat) (h : i+r+1=L) (seen : List (Fin n))
      (hs : ∀ x ∈ seen, ∃ j : Fin L, j.val ≤ i ∧ c j = x) :
      closes G (c z) r (c ⟨i,by omega⟩) seen = true := by
    induction r generalizing i seen with
    | zero =>
      have he : i+1 = L := by omega
      have step := ha ⟨i,by omega⟩
      simpa [closes,he,z] using step
    | succ r ih =>
      let next : Fin L := ⟨i+1,by omega⟩
      have fresh : c next ∉ seen := by
        intro hn
        obtain ⟨j,hle,eq⟩ := hs _ hn
        have je := congrArg Fin.val (hi eq)
        change j.val = i+1 at je
        omega
      have step := ha ⟨i,by omega⟩
      have en : (i+1)%L = i+1 := Nat.mod_eq_of_lt next.isLt
      have edge : G.adj (c ⟨i,by omega⟩) (c next) = true := by simpa [next,en] using step
      apply List.any_eq_true.mpr
      refine ⟨c next,List.mem_finRange _,?_⟩
      have cont := ih (i+1) (by omega) (c next :: seen) (by
        intro x hx
        rcases List.mem_cons.mp hx with eq | hx
        · exact ⟨next, Nat.le_refl _, eq.symm⟩
        · obtain ⟨j,hj,hx'⟩ := hs _ hx
          exact ⟨j,by omega,hx'⟩)
      simpa [fresh,edge] using cont
  refine ⟨c z, found (L-1) 0 (by omega) [c z] ?_⟩
  intro x hx
  exact ⟨z,Nat.le_refl _,(List.mem_singleton.mp hx).symm⟩

private theorem block_small : ∀ v : Fin 8,
    closes block v 3 v [v] = false ∧ closes block v 7 v [v] = false := by decide

private theorem block_order_bound {L : Nat} (hc : block.HasCycleOfLen L) : L ≤ 8 := by
  obtain ⟨_,c,hi,_⟩ := hc
  have nd : ((List.finRange L).map c).Nodup :=
    (List.nodup_finRange L).map c (fun _ _ h e => h (hi e))
  have h := nd.length_le_of_subset (l₂ := List.finRange 8) (fun {v} _ => List.mem_finRange v)
  simpa using h

theorem no_power (t k : Nat) : ¬ (bouquet t).HasCycleOfLen (2^k) := by
  intro hc
  have hb := cycle_projects hc
  have low : 3 ≤ 2^k := hb.1
  have upper := block_order_bound hb
  have hk : k ≤ 3 := by
    by_cases he : 4 ≤ k
    · have big := Nat.pow_le_pow_right (n := 2) (by decide) he
      omega
    · omega
  have alternatives : k = 2 ∨ k = 3 := by
    cases k with
    | zero => contradiction
    | succ k => cases k <;> simp_all <;> omega
  rcases alternatives with rfl | rfl
  · obtain ⟨v,h⟩ := found_by_closes block hb
    exact Bool.noConfusion (h.symm.trans (block_small v).1)
  · obtain ⟨v,h⟩ := found_by_closes block hb
    exact Bool.noConfusion (h.symm.trans (block_small v).2)

/-- Restrict an increasing vertex order to a subset and take its last vertex. -/
private theorem two_degenerate_of_earlier {n : Nat} (G : SimpleGraphFin n)
    (bound : ∀ v, (List.finRange n).countP (fun u => G.adj v u && decide (u < v)) ≤ 2) :
    TwoDegenerate G := by
  intro xs hn hp
  have hne : xs ≠ [] := by intro e; simp [e] at hp
  let v := xs.max hne
  obtain ⟨i,hi⟩ := List.get_of_mem (List.max_mem hne)
  refine ⟨i, ?_⟩
  change xs.countP (G.adj (xs.get i)) ≤ 2
  rw [hi]
  apply Nat.le_trans _ (bound v)
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (hn.filter _)
  intro u hu
  have hm := List.mem_filter.mp hu
  have hadj : G.adj v u = true := hm.2
  have hle : u ≤ v := List.le_max_of_mem hm.1
  have hne' : u ≠ v := by
    intro e
    simp [e,G.loopless] at hadj
  exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hadj,show u < v by omega]⟩

theorem bouquet_four_dense :
    TwoDegenerate (bouquet 4) ∧ edgeCount (bouquet 4) = 44 ∧
    (∀ k, ¬ (bouquet 4).HasCycleOfLen (2^k)) := by
  exact ⟨two_degenerate_of_earlier _ (by decide), by decide, no_power 4⟩

end ErdosGyarfas.Structural.DensityWedge

namespace ErdosGyarfas.Structural.DensityWedge

theorem circumference_le_seven {t L : Nat} (hc : (bouquet t).HasCycleOfLen L) : L ≤ 7 := by
  have h := block_order_bound (cycle_projects hc)
  by_cases he : L=8
  · subst L
    exact False.elim (no_power t 3 hc)
  · omega

private def edgeAt (x y : Nat) : Bool :=
  decide (x = 0 ∨ y = 0 ∨ copyIndex x = copyIndex y) && block.adj (label x) (label y)

private def coord (q i : Nat) := 7*q+1+i

private theorem coord_label {q i : Nat} (hi : i<7) :
    label (coord q i) = label (i+1) := by
  have h' : i+1 ≠ 0 := by omega
  simp only [coord,label,ite_eq_right h']
  apply Fin.ext
  simp

private theorem coord_copy {q i : Nat} (hi : i<7) : copyIndex (coord q i) = q := by
  unfold copyIndex coord
  omega

private theorem coord_eq_zero_false (q i : Nat) : coord q i ≠ 0 := by
  unfold coord
  omega

private def vertices (t : Nat) := List.range (7*t+1)

private theorem vertex_succ (t : Nat) :
    vertices (t+1) = vertices t ++ (List.range 7).map (coord t) := by
  unfold vertices
  rw [show 7*(t+1)+1=7*t+1+7 by omega, List.range_add]
  rfl

private def rowCount (t x : Nat) := (vertices t).countP (edgeAt x)

private def hubDegree (i : Nat) := if block.adj (label (i+1)) 0 then 1 else 0

private def innerDegree (i : Nat) :=
  (List.range 7).countP fun j => block.adj (label (i+1)) (label (j+1))

private theorem hub_row (t : Nat) : rowCount t 0 = 4*t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have e : (List.range 7).countP (edgeAt 0 ∘ coord t) =
        (List.range 7).countP (fun j => block.adj 0 (label (j+1))) := by
      apply List.countP_congr
      intro j hj
      simp [edgeAt, coord_label (List.mem_range.mp hj),show label 0 = 0 by decide]
    change (vertices (t+1)).countP (edgeAt 0) = _
    rw [vertex_succ,List.countP_append,List.countP_map,e]
    have hb : (List.range 7).countP (fun j => block.adj 0 (label (j+1))) = 4 := by decide
    change (vertices t).countP (edgeAt 0) = 4*t at ih
    omega

private theorem inside_row (t q i : Nat) (hi : i<7) :
    rowCount t (coord q i) = hubDegree i + if q<t then innerDegree i else 0 := by
  induction t with
  | zero =>
    change ([0] : List Nat).countP (edgeAt (coord q i)) = _
    simp [List.countP_cons,edgeAt,coord_label hi,hubDegree,show label 0 = 0 by decide]
  | succ t ih =>
    have e : (List.range 7).countP (edgeAt (coord q i) ∘ coord t) =
        (if q=t then innerDegree i else 0) := by
      by_cases he : q=t
      · subst q
        rw [ite_eq_left rfl]
        apply List.countP_congr
        intro j hj
        have hj' := List.mem_range.mp hj
        simp [edgeAt,coord_copy hi,coord_copy hj',coord_label hi,coord_label hj']
      · rw [ite_eq_right he]
        apply List.countP_eq_zero.mpr
        intro j hj
        simp [edgeAt,coord_eq_zero_false,coord_copy hi,coord_copy (List.mem_range.mp hj),he]
    change (vertices (t+1)).countP (edgeAt (coord q i)) = _
    rw [vertex_succ,List.countP_append,List.countP_map,e]
    change (vertices t).countP (edgeAt (coord q i)) = _ at ih
    rw [ih]
    split <;> split <;> split <;> omega

private theorem fin_values (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem degree_rows {t : Nat} (x : Fin (7*t+1)) :
    (bouquet t).degree x = rowCount t x.val := by
  unfold rowCount vertices
  rw [← fin_values, List.countP_map]
  rfl

private def linearRow (t x : Nat) :=
  if x=0 then 4*t else hubDegree ((x-1)%7) + innerDegree ((x-1)%7)

private theorem row_linear {t x : Nat} (hx : x < 7*t+1) : rowCount t x = linearRow t x := by
  by_cases e : x=0
  · subst x; simpa [linearRow] using hub_row t
  let q := (x-1)/7
  let i := (x-1)%7
  have hi : i < 7 := Nat.mod_lt _ (by decide)
  have hq : q < t := by dsimp [q]; omega
  have eq : coord q i = x := by dsimp [coord,q,i]; omega
  have h := inside_row t q i hi
  rw [eq] at h
  simpa [linearRow,e,hq,i] using h

private theorem linear_row_sum (t : Nat) :
    ((vertices t).map (linearRow t)).sum = 22*t := by
  have sumFix (s u : Nat) : ((vertices s).map (linearRow u)).sum = 4*u+18*s := by
    induction s with
    | zero => simp [vertices,linearRow]
    | succ s ih =>
      have e : (List.range 7).map (linearRow u ∘ coord s) =
          (List.range 7).map (fun j => hubDegree j + innerDegree j) := by
        apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range.mp hj
        have heq : (coord s j-1)%7=j := by unfold coord; omega
        simp [linearRow,coord_eq_zero_false,heq]
      rw [vertex_succ,List.map_append,List.sum_append_nat,List.map_map,e,ih]
      have hs : ((List.range 7).map (fun j => hubDegree j + innerDegree j)).sum = 18 := by decide
      omega
  have h := sumFix t t
  omega

theorem edge_count (t : Nat) : edgeCount (bouquet t) = 11*t := by
  have e : (List.finRange (7*t+1)).map (bouquet t).degree = (vertices t).map (linearRow t) := by
    unfold vertices
    rw [← fin_values,List.map_map]
    apply List.map_congr_left
    intro i _
    exact (degree_rows i).trans (row_linear i.isLt)
  unfold edgeCount
  rw [e,linear_row_sum]
  omega

end ErdosGyarfas.Structural.DensityWedge

namespace ErdosGyarfas.Structural.DensityWedge

private theorem earlier_label {x y : Nat} (hy : y < x) (ha : edgeAt x y = true) :
    label y < label x := by
  have ho := of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
  have hx : x ≠ 0 := by omega
  by_cases hz : y=0
  · subst y
    simp [label,hx,Fin.lt_def]
  · have he := (ho.resolve_left hx).resolve_left hz
    unfold copyIndex at he
    simp [label,hx,hz]
    omega

theorem two_degenerate (t : Nat) : TwoDegenerate (bouquet t) := by
  apply two_degenerate_of_earlier
  intro v
  let ys := (List.finRange (7*t+1)).filter fun u => (bouquet t).adj v u && decide (u<v)
  have hy (u : Fin (7*t+1)) (hu : u ∈ ys) : edgeAt v.val u.val = true ∧ u < v := by
    have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2
    exact ⟨h.1,of_decide_eq_true h.2⟩
  let f := fun x : Fin (7*t+1) => label x.val
  have nd : (ys.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := (List.nodup_finRange _).filter _)
    intro a b ha hb hne he
    have pa := hy a ha
    have pb := hy b hb
    have nz : v.val ≠ 0 := by have := pa.2; omega
    have sa := (of_decide_eq_true (Bool.and_eq_true_iff.mp pa.1).1).resolve_left nz
    have sb := (of_decide_eq_true (Bool.and_eq_true_iff.mp pb.1).1).resolve_left nz
    apply hne
    apply Fin.ext
    apply compatible_label_injective he
    grind
  let zs := (List.finRange 8).filter fun x => block.adj (label v.val) x && decide (x<label v.val)
  have he : (ys.map f).length ≤ zs.length := by
    apply List.Nodup.length_le_of_subset nd
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have hp := hy u hu
    exact List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp hp.1).2,decide_eq_true (earlier_label hp.2 hp.1)⟩⟩
  have hb : ∀ a : Fin 8, ((List.finRange 8).filter fun x => block.adj a x && decide (x<a)).length ≤ 2 :=
    by decide
  have h := Nat.le_trans he (hb (label v.val))
  simpa only [List.countP_eq_length_filter,List.length_map] using h

/-- Four or more blocks give strictly more than three edges for every two vertices. -/
theorem dense_family (t : Nat) (ht : 4 ≤ t) :
    TwoDegenerate (bouquet t) ∧ 3*(7*t+1) < 2*edgeCount (bouquet t) ∧
    (∀ k, ¬ (bouquet t).HasCycleOfLen (2^k)) := by
  exact ⟨two_degenerate t,by rw [edge_count]; omega,no_power t⟩

end ErdosGyarfas.Structural.DensityWedge

namespace ErdosGyarfas.Structural.DensityWedge

/-- The whole bouquet also excludes the uniform one-subdivision of every nonempty
simple graph of minimum degree three. Such a subdivision would have a cycle of length at least eight. -/
theorem no_subdivision (t : Nat) {m : Nat} (H : SimpleGraphFin m) (hm : 0<m)
    (hdeg : ∀ v, 3 ≤ H.degree v) : ¬ Nonempty (SubdivisionEmbedding H (bouquet t)) :=
  no_subdivision_of_circumference_le_seven (fun _ hc => circumference_le_seven hc) hm hdeg

end ErdosGyarfas.Structural.DensityWedge


/-! ## One, two, and three boundary vertices -/

namespace ErdosGyarfas.Structural

/-- All vertices except the designated port have degree at least three, and
the port itself has degree at least two. A graph in this class is nonempty. -/
def OnePortConjecture : Prop :=
  ∀ n, ∀ G : SimpleGraphFin n, ∀ p : Fin n, 2 ≤ G.degree p →
    (∀ x, x ≠ p → 3 ≤ G.degree x) → ∃ k, G.HasCycleOfLen (2^k)

namespace OnePort

def side {n : Nat} : Fin (n+n) → Bool :=
  Fin.addCases (fun _ : Fin n => false) (fun _ : Fin n => true)

def project {n : Nat} : Fin (n+n) → Fin n := Fin.addCases id id

/-- Two copies joined by the single edge between their respective ports. -/
def double {n : Nat} (G : SimpleGraphFin n) (p : Fin n) : SimpleGraphFin (n+n) where
  adj x y := if side x = side y then G.adj (project x) (project y)
    else decide (project x = p ∧ project y = p)
  symm x y := by
    by_cases he : side x = side y
    · simp [he,G.symm]
    · simp [he,Ne.symm he,And.comm]
  loopless x := by simp [G.loopless]

private theorem split_finRange (n : Nat) :
    List.finRange (n+n) = (List.finRange n).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd n) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
    split
    · apply Fin.ext
      simp
    · apply Fin.ext
      simp
      omega

private theorem count_port {n : Nat} (p : Fin n) :
    (List.finRange n).countP (fun y => decide (y=p)) = 1 := by
  have h := (List.nodup_finRange n).count_of_mem (List.mem_finRange p)
  calc _ = (List.finRange n).countP (fun y => y == p) := List.countP_congr (fun y _ => by simp)
       _ = 1 := by simpa [List.count_eq_countP] using h

theorem degree_double {n : Nat} (G : SimpleGraphFin n) (p : Fin n) (x : Fin (n+n)) :
    (double G p).degree x = G.degree (project x) + if project x = p then 1 else 0 := by
  unfold SimpleGraphFin.degree
  rw [split_finRange n,List.countP_append,List.countP_map,List.countP_map]
  cases x using Fin.addCases with
  | left i =>
    by_cases h : i=p
    · subst i
      simp [-Fin.natAdd_eq_addNat,double,project,side,Function.comp_def,count_port]
    · simp [-Fin.natAdd_eq_addNat,double,project,side,Function.comp_def,h]
  | right i =>
    by_cases h : i=p
    · subst i
      simp [-Fin.natAdd_eq_addNat,double,project,side,Function.comp_def,count_port,Nat.add_comm]
    · simp [-Fin.natAdd_eq_addNat,double,project,side,Function.comp_def,h]

private theorem separated_crossing {n : Nat} (G : SimpleGraphFin n) (p : Fin n) {x y : Fin (n+n)}
    (e : (double G p).adj x y = true) (hs : side x ≠ side y) :
    project x = p ∧ project y = p := by simpa [double,hs] using e

private theorem reconstruct {n : Nat} (v : Fin (n+n)) :
    v = if side v then Fin.natAdd n (project v) else Fin.castAdd n (project v) := by
  cases v using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,side,project]

/-- A simple cycle in the double projects injectively into one of its two copies. -/
theorem cycle_projects {n L : Nat} (G : SimpleGraphFin n) (p : Fin n)
    (hc : (double G p).HasCycleOfLen L) : G.HasCycleOfLen L := by
  obtain ⟨hl,c,ci,ce⟩ := hc
  let zero : Fin L := ⟨0,by omega⟩
  let left := Fin.castAdd n p
  have rotated : ∃ g : Fin L → Fin (n+n), Function.Injective g ∧
      (∀ i, (double G p).adj (g i) (g (EdgeContraction.next i)) = true) ∧
      ∀ i, 0<i.val → g i ≠ left := by
    by_cases hit : ∃ a, c a = left
    · obtain ⟨a,ha⟩ := hit
      obtain ⟨g,gi,ge,gz⟩ := EdgeContraction.rotate_to_first (double G p) a c ci ce
      refine ⟨g,gi,ge,fun i hi he => ?_⟩
      have h := congrArg Fin.val (gi (he.trans (gz.trans ha).symm))
      change i.val=0 at h
      omega
    · exact ⟨c,ci,ce,fun i _ he => hit ⟨i,he⟩⟩
  obtain ⟨g,gi,ge,away⟩ := rotated
  let first : Fin L := ⟨1,by omega⟩
  let last : Fin L := ⟨L-1,by omega⟩
  have interiorStep (i : Fin L) (lo : 0<i.val) (hi : i.val+1 < L) :
      side (g i) = side (g (EdgeContraction.next i)) := by
    apply Classical.byContradiction
    intro h
    let j := EdgeContraction.next i
    have hj : 0<j.val := by simp [j,EdgeContraction.next_val,hi]
    obtain ⟨a,b⟩ := separated_crossing G p (ge i) h
    have block (x : Fin L) (hx : 0<x.val) (hp : project (g x)=p) : side (g x) = true := by
      cases hs : side (g x)
      · exact (away x hx (by simpa [hs,hp,left] using reconstruct (g x))).elim
      · rfl
    exact h ((block i lo a).trans (block j hj b).symm)
  have constant (i : Nat) (hi : i+1<L) : side (g ⟨i+1,hi⟩) = side (g first) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let j : Fin L := ⟨i+1,by omega⟩
      have e := interiorStep j (by change 0<i+1; omega) hi
      have hj : EdgeContraction.next j = ⟨i+1+1,hi⟩ :=
        Fin.ext (by simp [j,EdgeContraction.next_val,hi])
      rw [hj] at e
      exact e.symm.trans (ih (by omega))
  have sameLast : side (g last) = side (g first) := by
    have h := constant (L-2) (by omega)
    have he : L-2+1 = L-1 := by omega
    simpa only [last,he] using h
  have sameZero : side (g zero) = side (g first) := by
    apply Classical.byContradiction
    intro h
    have fromZero : EdgeContraction.next zero = first :=
      Fin.ext (by simp [zero,first,EdgeContraction.next_val]; omega)
    have fromLast : EdgeContraction.next last = zero :=
      Fin.ext (by simp [zero,last,EdgeContraction.next_val]; omega)
    have e₁ := ge zero
    have e₂ := ge last
    rw [fromZero] at e₁
    rw [fromLast] at e₂
    have h₁ := (separated_crossing G p e₁ h).2
    have h₂ := (separated_crossing G p e₂ (fun he => h (he.symm.trans sameLast))).1
    have e : g last = g first := by
      calc g last = _ := reconstruct _
           _ = g first := by rw [sameLast,h₂]; simpa [h₁] using (reconstruct (g first)).symm
    have he := congrArg Fin.val (gi e)
    change L-1=1 at he
    omega
  have same (i : Fin L) : side (g i) = side (g first) := by
    cases i with
    | mk i hi =>
      cases i with
      | zero => exact sameZero
      | succ j => exact constant j hi
  refine ⟨hl,project ∘ g,?_,?_⟩
  · intro i j he
    apply gi
    calc g i = _ := reconstruct _
         _ = g j := by
           change project (g i) = project (g j) at he
           rw [(same i).trans (same j).symm,he]
           exact (reconstruct _).symm
  · intro i
    have e := ge i
    change G.adj (project (g i)) (project (g (EdgeContraction.next i))) = true
    simpa [double,(same i).trans (same (EdgeContraction.next i)).symm] using e

theorem bipartite_double {n : Nat} (G : SimpleGraphFin n) (p : Fin n) (hg : IsBipartite G) :
    IsBipartite (double G p) := by
  obtain ⟨col,proper⟩ := hg
  refine ⟨fun x => if side x then !col (project x) else col (project x),?_⟩
  intro x y e
  by_cases h : side x = side y
  · have eq : G.adj (project x) (project y) = true := by simpa [double,h] using e
    have he := proper _ _ eq
    cases hs : side y <;> simp [h,hs,he]
  · obtain ⟨ax,ay⟩ := separated_crossing G p e h
    cases sx : side x <;> cases sy : side y <;> simp_all

end OnePort

theorem conjecture_iff_one_port : ErdosGyarfasConjecture ↔ OnePortConjecture := by
  constructor
  · intro heg n G p hp hd
    have minThree (x : Fin (n+n)) : 3 ≤ (OnePort.double G p).degree x := by
      rw [OnePort.degree_double]
      by_cases h : OnePort.project x = p
      · simp [h]; omega
      · simpa [h] using hd _ h
    obtain ⟨k,hc⟩ := heg _ (OnePort.double G p) (by have := p.isLt; omega) minThree
    exact ⟨k,OnePort.cycle_projects G p hc⟩
  · intro h n G hn hd
    let p : Fin n := ⟨0,hn⟩
    exact h n G p (Nat.le_trans (by decide : 2≤3) (hd p)) (fun x _ => hd x)

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

def BipartiteMinThreeConjecture : Prop :=
  ∀ n, ∀ G : SimpleGraphFin n, 0<n → IsBipartite G →
    (∀ x, 3 ≤ G.degree x) → ∃ k, G.HasCycleOfLen (2^k)

/-- The two designated ports have opposite colors and can have degree two.
All remaining vertices must have degree at least three. -/
def OppositeTwoPortConjecture : Prop :=
  ∀ n, ∀ G : SimpleGraphFin n, ∀ col : Fin n → Bool,
    (∀ x y, G.adj x y = true → col y = !col x) →
    ∀ p q : Fin n, col p ≠ col q → 2 ≤ G.degree p → 2 ≤ G.degree q →
      (∀ x, x ≠ p → x ≠ q → 3 ≤ G.degree x) → ∃ k, G.HasCycleOfLen (2^k)

namespace OppositePorts

variable {n : Nat} {G : SimpleGraphFin n}

private theorem color_walk (col : Fin n → Bool)
    (color : ∀ x y, G.adj x y = true → col y = !col x)
    {a b : Fin n} {xs : List (Fin n)} (walk : SegmentWalk G a xs b) :
    col b = if xs.length%2=0 then col a else !col a := by
  induction walk with
  | nil => simp
  | @step u v w vs edge rest ih =>
    have e := color _ _ edge
    simp only [List.length_cons]
    rw [ih,e]
    split <;> split <;> first | omega | simp

/-- Identifying two opposite-color ports preserves all even cycle lengths.
A lift between different ports would be an even-length walk between opposite colors. -/
theorem even_cycle_projects (col : Fin n → Bool)
    (color : ∀ x y, G.adj x y = true → col y = !col x)
    {a b : Fin n} (opp : col a ≠ col b) {L : Nat} (even : L%2=0)
    (hc : (ClusterContraction.graph G [a,b]).HasCycleOfLen L) : G.HasCycleOfLen L := by
  rcases ClusterContraction.lift_or_passage G [a,b] hc with h | q
  · exact h
  obtain ⟨p⟩ := q
  have same := color_walk col color p.walk
  simp only [List.length_cons,p.length_eq,even,ite_true] at same
  have ea : p.entry = a ∨ p.entry = b := by simpa using p.entry_mem
  have eb : p.exitPort = a ∨ p.exitPort = b := by simpa using p.exit_mem
  exact p.close_same G hc.choose (by grind)

private theorem external_neighbor {p q : Fin n} (hp : 2 ≤ G.degree p) :
    ∃ x, x ≠ p ∧ x ≠ q ∧ G.adj p x = true := by
  let xs := (List.finRange n).erase q
  have eq := (List.perm_cons_erase (List.mem_finRange q)).countP_eq (G.adj p)
  change G.degree p = (q::xs).countP (G.adj p) at eq
  rw [List.countP_cons] at eq
  have pos : 0 < xs.countP (G.adj p) := by split at eq <;> omega
  obtain ⟨x,hx,he⟩ := List.countP_pos_iff.mp pos
  refine ⟨x,?_,((List.nodup_finRange n).mem_erase_iff.mp hx).1,he⟩
  rintro rfl
  simp [G.loopless] at he

/-- In the fused graph all untouched vertices keep their degree, and the fused
vertex has degree at least two, including when the two ports are adjacent. -/
theorem fused_degree_bounds (col : Fin n → Bool)
    (color : ∀ x y, G.adj x y = true → col y = !col x)
    {a b : Fin n} (opp : col a ≠ col b) (ha : 2 ≤ G.degree a) (hb : 2 ≤ G.degree b)
    (other : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x) :
    let F := ClusterContraction.graph G [a,b]
    2 ≤ F.degree 0 ∧ ∀ x, x ≠ 0 → 3 ≤ F.degree x := by
  dsimp only
  have ne : a ≠ b := fun e => opp (congrArg col e)
  have nd : [a,b].Nodup := by simp [ne]
  let rest := ClusterContraction.outside [a,b]
  have unique (x : Fin n) (_ : x ∈ rest) : [a,b].countP (G.adj x) ≤ 1 := by
    have h : G.adj x a = true → G.adj x b = true → False :=
      fun e f => opp ((color _ _ e).trans (color _ _ f).symm)
    cases ea : G.adj x a <;> cases eb : G.adj x b <;> simp_all
  constructor
  · rw [ClusterContraction.degree_root_of_unique G [a,b] unique]
    obtain ⟨x,xa,xb,ex⟩ := external_neighbor (q := b) ha
    obtain ⟨y,yb,ya,ey⟩ := external_neighbor (q := a) hb
    have ax : 0 < rest.countP (G.adj a) := List.countP_pos_iff.mpr
      ⟨x,by simp [rest,ClusterContraction.outside,xa,xb],ex⟩
    have by' : 0 < rest.countP (G.adj b) := List.countP_pos_iff.mpr
      ⟨y,by simp [rest,ClusterContraction.outside,ya,yb],ey⟩
    change 2 ≤ rest.countP (G.adj a) + (rest.countP (G.adj b) + 0)
    omega
  · intro x hx
    let i := x.pred hx
    have e : i.succ = x := Fin.succ_pred ..
    rw [← e,ClusterContraction.degree_outside_of_unique G [a,b] nd unique]
    have hm : rest.get i ∈ rest := List.get_mem _ _
    have hn : rest.get i ≠ a ∧ rest.get i ≠ b := by
      simpa [rest,ClusterContraction.outside] using hm
    exact other _ hn.1 hn.2

end OppositePorts

theorem opposite_two_ports_of_conjecture (heg : ErdosGyarfasConjecture) :
    OppositeTwoPortConjecture := by
  intro n G col color p q opp hp hq other
  obtain ⟨lo,hi⟩ := OppositePorts.fused_degree_bounds col color opp hp hq other
  obtain ⟨k,hc⟩ := conjecture_iff_one_port.mp heg _ (ClusterContraction.graph G [p,q]) 0 lo hi
  have even : (2^k)%2=0 := by
    cases k with
    | zero => have h := hc.choose; contradiction
    | succ k => rw [Nat.pow_succ]; omega
  exact ⟨k,OppositePorts.even_cycle_projects col color opp even hc⟩

theorem bipartite_min_three_of_opposite_two_ports (hp : OppositeTwoPortConjecture) :
    BipartiteMinThreeConjecture := by
  intro n G hpos hbi hmin
  obtain ⟨col,proper⟩ := hbi
  let a : Fin n := ⟨0,hpos⟩
  have deg : 0 < (List.finRange n).countP (G.adj a) := Nat.lt_of_lt_of_le (by decide : 0<3) (hmin a)
  obtain ⟨b,_,e⟩ := List.countP_pos_iff.mp deg
  have opp : col a ≠ col b := by rw [proper _ _ e]; cases col a <;> decide
  exact hp n G col proper a b opp (Nat.le_trans (by decide : 2≤3) (hmin a))
    (Nat.le_trans (by decide : 2≤3) (hmin b)) (fun x _ _ => hmin x)

end ErdosGyarfas.Structural

namespace ErdosGyarfas.Structural

/-- An induced copy of exactly the vertices left after removing the root. -/
structure VertexRemainder {m n : Nat} (H : SimpleGraphFin m) (G : SimpleGraphFin n)
    (root : Fin n) where
  embed : Fin m → Fin n
  injective : Function.Injective embed
  avoids : ∀ i, embed i ≠ root
  covers : ∀ w, w ≠ root → ∃ i, embed i = w
  adjEq : ∀ i j, H.adj i j = G.adj (embed i) (embed j)

namespace VertexRemainder
variable {m n : Nat} {H : SimpleGraphFin m} {G : SimpleGraphFin n} {v : Fin n}

private theorem close_path (R : VertexRemainder H G v) {d : Nat} (hd : 0 < d)
    {x y : Fin m} (P : BoundedPath H x y d)
    (hx : G.adj v (R.embed x) = true) (hy : G.adj v (R.embed y) = true) :
    G.HasCycleOfLen (d+2) := by
  let Q : BoundedPath G (R.embed x) (R.embed y) d := {
    vertex := fun i => R.embed (P.vertex i)
    source := congrArg R.embed P.source
    target := congrArg R.embed P.target
    injectiveOn := fun {_ _} hi hj e => P.injectiveOn hi hj (R.injective e)
    step := fun i hi => (R.adjEq _ _).symm.trans (P.step i hi) }
  apply cycle_of_path_fan Q v (i := 0) (by omega) hd (fun _ _ => R.avoids _) ?_ ?_
  · simpa only [Q, P.source] using hx
  · simpa only [Q, Nat.zero_add, P.target] using (G.symm (R.embed y) v).trans hy

/-- A cycle either avoids the root or leaves a simple path between two of its distinct
neighbors. Conversely, both alternatives produce a simple cycle of the specified length. -/
theorem cycle_iff_path (R : VertexRemainder H G v) {d : Nat} (hd : 0 < d) :
    G.HasCycleOfLen (d+2) ↔ H.HasCycleOfLen (d+2) ∨
      ∃ x y, x ≠ y ∧ G.adj v (R.embed x) = true ∧ G.adj v (R.embed y) = true ∧
        Nonempty (BoundedPath H x y d) := by
  classical
  constructor
  · rintro ⟨hl,c,ci,ce⟩
    by_cases hit : ∃ a, c a = v
    · right
      obtain ⟨a, eqv⟩ := hit
      obtain ⟨g, gi, ge, gz⟩ := EdgeContraction.rotate_to_first G a c ci ce
      let zero : Fin (d+2) := ⟨0, by omega⟩
      have gz' : g zero = v := gz.trans eqv
      let pos (t : Nat) : Fin (d+2) := ⟨min t d + 1, by omega⟩
      have avoid (t : Nat) : g (pos t) ≠ v := by
        intro e
        have h := congrArg Fin.val (gi (e.trans gz'.symm))
        change min t d+1 = 0 at h
        omega
      let b (t : Nat) := Classical.choose (R.covers _ (avoid t))
      have hb (t : Nat) : R.embed (b t) = g (pos t) := Classical.choose_spec (R.covers _ (avoid t))
      have nextMid (i : Nat) (hi : i<d) : EdgeContraction.next (pos i) = pos (i+1) := by
        apply Fin.ext
        simp only [EdgeContraction.next_val, pos]
        simp [Nat.min_eq_left (show i ≤ d by omega), Nat.min_eq_left (show i+1 ≤ d by omega),
          show i+1+1 < d+2 by omega]
      let P : BoundedPath H (b 0) (b d) d := {
        vertex := b, source := rfl, target := rfl
        injectiveOn := by
          intro i j hi hj e
          have h := congrArg R.embed e
          rw [hb, hb] at h
          have vals := congrArg Fin.val (gi h)
          simpa [pos, Nat.min_eq_left hi, Nat.min_eq_left hj] using vals
        step := by
          intro i hi
          rw [R.adjEq, hb, hb, ← nextMid i hi]
          exact ge _ }
      have h₀ : EdgeContraction.next zero = pos 0 := by
        apply Fin.ext
        simp [EdgeContraction.next_val, zero, pos]
      have hlast : EdgeContraction.next (pos d) = zero := by
        apply Fin.ext
        simp [EdgeContraction.next_val, zero, pos]
      refine ⟨b 0,b d, ?_, ?_, ?_, ⟨P⟩⟩
      · intro e
        have eq := P.injectiveOn (Nat.zero_le _) (Nat.le_refl _) e
        omega
      · rw [hb, ← gz', ← h₀]
        exact ge _
      · rw [hb, ← gz', G.symm, ← hlast]
        exact ge _
    · left
      have miss (i) : c i ≠ v := fun e => hit ⟨i,e⟩
      let f (i) := Classical.choose (R.covers _ (miss i))
      have he (i) : R.embed (f i) = c i := Classical.choose_spec (R.covers _ (miss i))
      refine ⟨hl,f,?_,?_⟩
      · intro i j eq
        apply ci
        simpa only [he] using congrArg R.embed eq
      · intro i
        rw [R.adjEq, he, he]
        exact ce _
  · rintro (cyc | ⟨x,y,_,hx,hy,⟨P⟩⟩)
    · exact hasCycleOfLen_of_embedding R.embed R.injective (fun i j h => (R.adjEq i j).symm.trans h) cyc
    · exact R.close_path hd P hx hy

end VertexRemainder

/-- The remaining vertices retain their original order. -/
def deletionVertices {n : Nat} (v : Fin n) := (List.finRange n).erase v

def deletionGraph {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :=
  inducedOnList G (deletionVertices v)

def deletionRemainder {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    VertexRemainder (deletionGraph G v) G v where
  embed := (deletionVertices v).get
  injective := fun _ _ e => Fin.ext (((List.nodup_finRange n).erase v).getElem_inj.mp e)
  avoids i := ((List.nodup_finRange n).mem_erase_iff.mp (List.get_mem (deletionVertices v) i)).1
  covers _ hn := List.get_of_mem ((List.nodup_finRange n).mem_erase_iff.mpr ⟨hn,List.mem_finRange _⟩)
  adjEq _ _ := rfl

def deletionPorts {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :=
  (List.finRange (deletionVertices v).length).filter fun i => G.adj v ((deletionVertices v).get i)

theorem mem_deletionPorts {n : Nat} {G : SimpleGraphFin n} {v : Fin n} {i} :
    i ∈ deletionPorts G v ↔ G.adj v ((deletionRemainder G v).embed i) = true := by
  simp [deletionPorts, deletionRemainder, List.mem_finRange]

theorem deletionPorts_length {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    (deletionPorts G v).length = G.degree v := by
  let xs := deletionVertices v
  have hmap : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp [List.get_eq_getElem]
  have he := (List.perm_cons_erase (List.mem_finRange v)).countP_eq (p := G.adj v)
  change G.degree v = (v :: xs).countP (G.adj v) at he
  rw [List.countP_cons, G.loopless] at he
  change ((List.finRange xs.length).filter (fun i => G.adj v (xs.get i))).length = _
  rw [← List.countP_eq_length_filter]
  change (List.finRange xs.length).countP ((G.adj v) ∘ xs.get) = _
  rw [← List.countP_map, hmap]
  simpa using he.symm

/-- Removing a vertex subtracts exactly its incident edge at each survivor. -/
theorem degree_deletionGraph {n : Nat} (G : SimpleGraphFin n) (v : Fin n)
    (i : Fin (deletionVertices v).length) :
    (deletionGraph G v).degree i + (G.adj v ((deletionVertices v).get i)).toNat =
      G.degree ((deletionVertices v).get i) := by
  let w := (deletionVertices v).get i
  have he := (List.perm_cons_erase (List.mem_finRange v)).countP_eq (p := G.adj w)
  change G.degree w = (v :: deletionVertices v).countP (G.adj w) at he
  rw [List.countP_cons, G.symm w v] at he
  rw [deletionGraph, degree_inducedOnList]
  change (deletionVertices v).countP (G.adj w) + (G.adj v w).toNat = G.degree w
  cases hadj : G.adj v w <;> simpa [hadj, Nat.add_comm] using he.symm

theorem MinimalCounterexample.deletion_two_degenerate {n : Nat} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (v : Fin n) : TwoDegenerate (deletionGraph G v) := by
  let R := deletionRemainder G v
  apply hg.embedded_two_degenerate (H := deletionGraph G v) ?_ R.embed R.injective
    (fun i j h => (R.adjEq i j).symm.trans h)
  have hl : (deletionVertices v).length = n-1 := by simp [deletionVertices]
  change (deletionVertices v).length < n
  have hp := v.pos
  omega

/-- A dyadic cycle through a removed vertex is exactly a port-to-port path two edges shorter. -/
def HasDyadicPortPath {m} (H : SimpleGraphFin m) (ports : List (Fin m)) : Prop :=
  ∃ k d x y, 0 < d ∧ d+2 = 2^k ∧ x ≠ y ∧ x ∈ ports ∧ y ∈ ports ∧
    Nonempty (BoundedPath H x y d)

theorem MinimalCounterexample.cubic_deletion_boundary {n} {G : SimpleGraphFin n}
    (hg : MinimalCounterexample G) (v : Fin n) (cubic : G.degree v = 3) :
    (deletionPorts G v).Nodup ∧ (deletionPorts G v).length = 3 ∧
    TwoDegenerate (deletionGraph G v) ∧ (¬ ∃ k, (deletionGraph G v).HasCycleOfLen (2^k)) ∧
    (∀ i, 2 ≤ (deletionGraph G v).degree i ∧
      ((deletionGraph G v).degree i = 2 ↔ i ∈ deletionPorts G v ∧
        G.degree ((deletionVertices v).get i) = 3)) ∧
    ¬ HasDyadicPortPath (deletionGraph G v) (deletionPorts G v) := by
  refine ⟨(List.nodup_finRange _).filter _, (deletionPorts_length G v).trans cubic,
    hg.deletion_two_degenerate v, ?_, ?_, ?_⟩
  · rintro ⟨k,c⟩
    exact hg.noPower ⟨k,lift_inducedOnList_cycle G _ ((List.nodup_finRange n).erase v) c⟩
  · intro i
    have hmin := hg.minDegree ((deletionVertices v).get i)
    have he := degree_deletionGraph G v i
    rw [mem_deletionPorts]
    change 2 ≤ (deletionGraph G v).degree i ∧ ((deletionGraph G v).degree i = 2 ↔
      G.adj v ((deletionVertices v).get i) = true ∧ G.degree ((deletionVertices v).get i) = 3)
    cases hb : G.adj v ((deletionVertices v).get i) with
    | false =>
      rw [hb] at he
      simp only [Bool.toNat_false, Nat.add_zero] at he
      simp only [Bool.false_eq_true, false_and, iff_false]
      omega
    | true =>
      rw [hb] at he
      simp only [Bool.toNat_true] at he
      simp only [true_and]
      omega
  · rintro ⟨k,d,x,y,hd,eq,hxy,hx,hy,P⟩
    have c := ((deletionRemainder G v).cycle_iff_path hd).2
      (Or.inr ⟨x,y,hxy,mem_deletionPorts.mp hx,mem_deletionPorts.mp hy,P⟩)
    exact hg.noPower ⟨k,eq ▸ c⟩

/-- Attach a new vertex, labelled zero, to precisely the supplied ports. -/
def adjoinPorts {m : Nat} (H : SimpleGraphFin m) (S : List (Fin m)) : SimpleGraphFin (m+1) where
  adj i j := Fin.cases (Fin.cases false S.contains j)
    (fun x => Fin.cases (S.contains x) (H.adj x) j) i
  symm i j := by
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
    · rfl
    · rfl
    · rfl
    · exact H.symm x y
  loopless i := by
    refine Fin.cases ?_ (fun x => ?_) i
    · rfl
    · exact H.loopless x

def adjoinPortsRemainder {m : Nat} (H : SimpleGraphFin m) (S : List (Fin m)) :
    VertexRemainder H (adjoinPorts H S) 0 where
  embed := Fin.succ
  injective := fun _ _ e => Fin.succ_inj.mp e
  avoids i := Fin.succ_ne_zero i
  covers w := Fin.cases (fun h => False.elim (h rfl)) (fun i _ => ⟨i,rfl⟩) w
  adjEq _ _ := rfl

theorem adjoinPorts_degree {m : Nat} (H : SimpleGraphFin m) (S : List (Fin m)) (i : Fin m) :
    (adjoinPorts H S).degree i.succ = H.degree i + (S.contains i).toNat := by
  unfold SimpleGraphFin.degree
  rw [List.finRange_succ, List.countP_cons, List.countP_map]
  change (List.finRange m).countP (H.adj i) + (if S.contains i = true then 1 else 0) = _
  cases h : S.contains i <;> rfl

theorem adjoinPorts_root_degree {m : Nat} (H : SimpleGraphFin m) (S : List (Fin m))
    (hd : S.Nodup) : (adjoinPorts H S).degree 0 = S.length := by
  have perm : ((List.finRange m).filter S.contains).Perm S := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) hd).2
    intro i
    simp [List.mem_finRange]
  unfold SimpleGraphFin.degree
  rw [List.finRange_succ, List.countP_cons, List.countP_map]
  change (List.finRange m).countP S.contains + (if false = true then 1 else 0) = S.length
  simpa only [ite_false, Bool.false_eq_true, Nat.add_zero, List.countP_eq_length_filter] using perm.length_eq

/-- A three-port remainder with no internal dyadic cycle must have a boundary path of the
right length if restoring its new cubic vertex would give minimum degree three. -/
def ThreePortPathConjecture : Prop :=
  ∀ m (H : SimpleGraphFin m) (S : List (Fin m)), S.Nodup → S.length = 3 →
    TwoDegenerate H → (¬ ∃ k, H.HasCycleOfLen (2^k)) →
    (∀ i, 3 ≤ H.degree i + (S.contains i).toNat) → HasDyadicPortPath H S

theorem conjecture_iff_three_port_path : ErdosGyarfasConjecture ↔ ThreePortPathConjecture := by
  constructor
  · intro eg m H S nd len _ noPower hdeg
    let G := adjoinPorts H S
    let R := adjoinPortsRemainder H S
    have hmin (w : Fin (m+1)) : 3 ≤ G.degree w := by
      refine Fin.cases ?_ (fun i => ?_) w
      · exact Nat.le_of_eq ((adjoinPorts_root_degree H S nd).trans len).symm
      · exact (adjoinPorts_degree H S i) ▸ hdeg i
    obtain ⟨k,hc⟩ := eg _ G (by omega) hmin
    have hl : 3 ≤ 2^k := hc.choose
    let d := 2^k-2
    have eq : d+2 = 2^k := by dsimp [d]; omega
    have hd : 0 < d := by dsimp [d]; omega
    rcases (R.cycle_iff_path hd).1 (eq ▸ hc) with hH | ⟨x,y,ne,hx,hy,P⟩
    · exact False.elim (noPower ⟨k,eq ▸ hH⟩)
    · exact ⟨k,d,x,y,hd,eq,ne,List.contains_iff_mem.mp hx,List.contains_iff_mem.mp hy,P⟩
  · intro hp
    apply Classical.byContradiction
    intro counter
    obtain ⟨n,G,hg⟩ := exists_minimalCounterexample counter
    obtain ⟨v,_,cubic⟩ := hg.cubic_neighbor ⟨0,hg.nonempty⟩
    obtain ⟨nd,len,deg,noPower,_,noPath⟩ := hg.cubic_deletion_boundary v cubic
    apply noPath (hp _ _ _ nd len deg noPower ?_)
    intro i
    have he := degree_deletionGraph G v i
    have hm := hg.minDegree ((deletionVertices v).get i)
    have eq : (deletionPorts G v).contains i = G.adj v ((deletionVertices v).get i) := by
      apply Bool.eq_iff_iff.mpr
      exact List.contains_iff_mem.trans mem_deletionPorts
    rw [eq, he]
    exact hm

end ErdosGyarfas.Structural


/-! ## Four-vertex contractions -/

namespace ErdosGyarfas.Structural.ClusterContraction

variable {n : Nat} (G : SimpleGraphFin n)

private theorem partition_cluster (S : List (Fin n)) (nd : S.Nodup) :
    (S ++ outside S).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange n)).mpr
  · intro x
    simp [outside,Classical.em]
  · apply List.pairwise_append.mpr
    refine ⟨nd,(List.nodup_finRange _).filter _,?_⟩
    rintro x hx y hy rfl
    simp [outside,hx] at hy

private theorem total_cluster_degrees (S : List (Fin n)) (nd : S.Nodup) :
    (S.map G.degree).sum = incidences G S S + incidences G S (outside S) := by
  have eq (x : Fin n) : G.degree x = S.countP (G.adj x) + (outside S).countP (G.adj x) := by
    simpa [SimpleGraphFin.degree] using ((partition_cluster S nd).countP_eq (G.adj x)).symm
  suffices aux : ∀ ys : List (Fin n), (ys.map G.degree).sum = incidences G ys S +
      incidences G ys (outside S) by exact aux S
  intro ys
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    change G.degree x + (xs.map G.degree).sum = (S.countP (G.adj x) + incidences G xs S) +
      ((outside S).countP (G.adj x) + incidences G xs (outside S))
    rw [eq,ih]; omega

/-- Four square-free vertices span at most four edges. In a graph of minimum
degree three, they have at least four outgoing incidences. If no two share
an outside neighbor, contracting them preserves minimum degree three. -/
theorem four_vertex_contracted_has_power (hG : MinimalCounterexample G)
    (S : List (Fin n)) (nd : S.Nodup) (four : S.length = 4)
    (unique : ∀ x ∈ outside S, S.countP (G.adj x) ≤ 1) :
    ∃ k, (graph G S).HasCycleOfLen (2^k) := by
  have base {r : Nat} (H : SimpleGraphFin r) (h : r=4) (free : ¬H.HasCycleOfLen 4) :
      ((List.finRange r).map H.degree).sum ≤ 8 := by
    subst r; exact four_vertex_c4free_degree_sum H free
  have bound := base (inducedOnList G S) four
    (fun c => hG.no_four (lift_inducedOnList_cycle G S nd c))
  rw [degree_sum_inducedOnList] at bound
  have total (ys : List (Fin n)) : 3*ys.length ≤ (ys.map G.degree).sum := by
    induction ys with
    | nil => simp
    | cons a xs ih =>
      have h := hG.minDegree a
      simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]; omega
  have sum := total_cluster_degrees G S nd
  have outgoing := total S
  have root : 4 ≤ (graph G S).degree 0 := by rw [degree_root_of_unique G S unique]; omega
  have order := (partition_cluster S nd).length_eq
  simp only [List.length_append,List.length_finRange,four] at order
  apply hG.smaller_hasPower _ (by omega) _ (Nat.zero_lt_succ _)
  intro i
  cases i using Fin.cases with
  | zero => omega
  | succ i => rw [degree_outside_of_unique G S nd unique]; exact hG.minDegree _

theorem Passage.close_three {S : List (Fin n)} {L : Nat} (p : Passage G S L) (hl : 3≤L)
    {w z : Fin n} (hw : w∈S) (hz : z∈S) (hd : [p.entry,p.exitPort,w,z].Nodup)
    (e : G.adj p.exitPort w = true) (f : G.adj w z = true) (g : G.adj z p.entry = true) :
    G.HasCycleOfLen (L+3) := by
  apply p.close G (.step e (.step f (.step g (.nil p.entry)))) hd
  · intro x hx
    rcases (by simpa using hx : x=p.exitPort ∨ x=w ∨ x=z) with rfl | rfl | rfl
    · exact p.exit_mem
    · exact hw
    · exact hz
  · change 3 ≤ L+3
    omega

private theorem exterior_four (a b c d : Fin n)
    (noPair : ∀ x ∈ outside [a,b,c,d], ∀ y ∈ [a,b,c,d], ∀ z ∈ [a,b,c,d], y≠z →
      G.adj x y = true → G.adj x z = true → False) (nd : [a,b,c,d].Nodup) :
    ∀ x ∈ outside [a,b,c,d], [a,b,c,d].countP (G.adj x) ≤ 1 := by
  intro x hx
  have distinct : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by simp at nd; grind
  have pair := noPair x hx
  have ab := pair a (by simp) b (by simp) distinct.1
  have ac := pair a (by simp) c (by simp) distinct.2.1
  have ad := pair a (by simp) d (by simp) distinct.2.2.1
  have bc := pair b (by simp) c (by simp) distinct.2.2.2.1
  have bd := pair b (by simp) d (by simp) distinct.2.2.2.2.1
  have cd := pair c (by simp) d (by simp) distinct.2.2.2.2.2
  cases ha : G.adj x a <;> cases hb : G.adj x b <;>
    cases hc : G.adj x c <;> cases hd : G.adj x d <;> simp_all

private theorem pair_forbidden_of_internal_common (h4 : ¬G.HasCycleOfLen 4)
    {u v w x : Fin n} (ne : u≠v) (ex : x≠w)
    (e : G.adj w u = true) (f : G.adj w v = true)
    (a : G.adj x u = true) (b : G.adj x v = true) : False :=
  ex (common_neighbor_unique_of_no_four h4 ne ((G.symm _ _).trans a) ((G.symm _ _).trans b)
    ((G.symm _ _).trans e) ((G.symm _ _).trans f))

/-- A four-vertex path contracts without external degree loss when its edges
are triangle-free and no outside neighbor connects its two ends. Distances two
are handled by the square exclusion. -/
theorem four_path_external_unique {a b c d : Fin n} (h4 : ¬G.HasCycleOfLen 4)
    (nd : [a,b,c,d].Nodup) (ab : G.adj a b = true) (bc : G.adj b c = true)
    (cd : G.adj c d = true)
    (adjacentPorts : ∀ x ∈ outside [a,b,c,d],
      (G.adj x a = true → G.adj x b = true → False) ∧
      (G.adj x b = true → G.adj x c = true → False) ∧
      (G.adj x c = true → G.adj x d = true → False))
    (endPorts : ∀ x ∈ outside [a,b,c,d], G.adj x a = true → G.adj x d = true → False) :
    ∀ x ∈ outside [a,b,c,d], [a,b,c,d].countP (G.adj x) ≤ 1 := by
  apply exterior_four G a b c d _ nd
  intro x hx u hu v hv ne e f
  have h := adjacentPorts x hx
  have hEnds := endPorts x hx
  have ex : x≠a ∧ x≠b ∧ x≠c ∧ x≠d := by simp [outside] at hx; grind
  have ac : a ≠ c := by simp at nd; grind
  have bd : b ≠ d := by simp at nd; grind
  have noAC := pair_forbidden_of_internal_common G h4 ac ex.2.1 ((G.symm _ _).trans ab) bc
  have noBD := pair_forbidden_of_internal_common G h4 bd ex.2.2.1 ((G.symm _ _).trans bc) cd
  simp only [List.mem_cons,List.not_mem_nil] at hu hv
  grind

/-- A path with four vertices offers the internal path between the ports selected
by the quotient cycle. Its three internal edges are all used precisely in the
endpoint-to-endpoint case for this tree route. -/
theorem four_path_lift {a b c d : Fin n} (ab : G.adj a b = true) (bc : G.adj b c = true)
    (cd : G.adj c d = true) (nd : [a,b,c,d].Nodup)
    {L : Nat} (hc : (graph G [a,b,c,d]).HasCycleOfLen L) :
    G.HasCycleOfLen L ∨ G.HasCycleOfLen (L+1) ∨ G.HasCycleOfLen (L+2) ∨ G.HasCycleOfLen (L+3) := by
  rcases lift_or_passage G [a,b,c,d] hc with h | q
  · exact .inl h
  obtain ⟨p⟩ := q
  by_cases ne : p.entry = p.exitPort
  · exact .inl (p.close_same G hc.choose ne.symm)
  have ba := (G.symm _ _).trans ab
  have cb := (G.symm _ _).trans bc
  have dc := (G.symm _ _).trans cd
  have he : p.entry=a ∨ p.entry=b ∨ p.entry=c ∨ p.entry=d := by simpa using p.entry_mem
  have hf : p.exitPort=a ∨ p.exitPort=b ∨ p.exitPort=c ∨ p.exitPort=d := by simpa using p.exit_mem
  by_cases short : G.adj p.exitPort p.entry = true
  · exact .inr (.inl (p.close_one G hc.choose short))
  by_cases two : ∃ y ∈ [a,b,c,d], G.adj p.exitPort y = true ∧ G.adj y p.entry = true
  · obtain ⟨w,hw,ex,en⟩ := two
    exact .inr (.inr (.inl (p.close_two G hc.choose ne w hw ex en)))
  have notB := fun h => two ⟨b,by simp,h⟩
  have notC := fun h => two ⟨c,by simp,h⟩
  have ends : (p.exitPort=a ∧ p.entry=d) ∨ (p.exitPort=d ∧ p.entry=a) := by grind
  have distinct : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by simp at nd; grind
  apply Or.inr ∘ Or.inr ∘ Or.inr
  rcases ends with h | h
  · apply p.close_three G hc.choose (w := b) (z := c) (by simp) (by simp)
    · simp [h.1,h.2]; grind
    · simpa [h.1] using ab
    · exact bc
    · simpa [h.2] using cd
  · apply p.close_three G hc.choose (w := c) (z := b) (by simp) (by simp)
    · simp [h.1,h.2]; grind
    · simpa [h.1] using dc
    · exact cb
    · simpa [h.2] using ba

/-- The shorter choices cannot in general be discarded for a four-vertex path. -/
theorem four_path_forces_one_two_or_three (hG : MinimalCounterexample G) {a b c d : Fin n}
    (nd : [a,b,c,d].Nodup) (ab : G.adj a b = true) (bc : G.adj b c = true)
    (cd : G.adj c d = true)
    (adjacentPorts : ∀ x ∈ outside [a,b,c,d],
      (G.adj x a = true → G.adj x b = true → False) ∧
      (G.adj x b = true → G.adj x c = true → False) ∧
      (G.adj x c = true → G.adj x d = true → False))
    (endPorts : ∀ x ∈ outside [a,b,c,d], G.adj x a = true → G.adj x d = true → False) :
    ∃ k, G.HasCycleOfLen (2^k+1) ∨ G.HasCycleOfLen (2^k+2) ∨ G.HasCycleOfLen (2^k+3) := by
  obtain ⟨k,hc⟩ := four_vertex_contracted_has_power G hG [a,b,c,d] nd rfl
    (four_path_external_unique G hG.no_four nd ab bc cd adjacentPorts endPorts)
  exact ⟨k,(four_path_lift G ab bc cd nd hc).resolve_left (fun c => hG.noPower ⟨k,c⟩)⟩

private theorem walk_start_allowed {u v : Fin n} {xs : List (Fin n)}
    (P : Fin n → Prop) (p : SegmentWalk G u xs v) (h : ∀ x ∈ xs, P x) (hv : P v) : P u := by
  cases p with
  | nil => exact hv
  | step => exact h _ (by simp)

private theorem walk_last_neighbor {u v : Fin n} {xs : List (Fin n)}
    (p : SegmentWalk G u xs v) (nz : xs ≠ []) : ∃ x ∈ xs, G.adj x v = true := by
  induction p with
  | nil => contradiction
  | @step u v w vs e tail ih =>
    by_cases h : vs=[]
    · subst vs
      cases tail
      exact ⟨u,by simp,e⟩
    · obtain ⟨x,hx,he⟩ := ih h
      exact ⟨x,by simp [hx],he⟩

private theorem passage_attachments {S : List (Fin n)} {L : Nat} (p : Passage G S L) (hl : 2≤L) :
    (∃ x ∈ p.inner, G.adj p.entry x = true) ∧ (∃ y ∈ p.inner, G.adj y p.exitPort = true) := by
  have pos : p.inner ≠ [] := by intro h; have e := p.length_eq; simp [h] at e; omega
  have path : ∃ y, G.adj p.entry y = true ∧ SegmentWalk G y p.inner p.exitPort := by
    have h := p.walk
    cases h with | step e tail => exact ⟨_,e,tail⟩
  obtain ⟨y,ey,tail⟩ := path
  have start {a b : Fin n} {xs : List (Fin n)} (q : SegmentWalk G a xs b) (ne : xs ≠ []) : a∈xs := by
    cases q with
    | nil => contradiction
    | step => simp
  have ymem := start tail pos
  exact ⟨⟨y,ymem,ey⟩,walk_last_neighbor G tail pos⟩

private theorem local_walk_parity {u v : Fin n} {xs : List (Fin n)}
    (col : Fin n → Bool) (P : Fin n → Prop)
    (colors : ∀ x y, P x → P y → G.adj x y = true → col y = !col x)
    (p : SegmentWalk G u xs v) (visited : ∀ x ∈ xs, P x) (hv : P v) :
    col v = if xs.length%2=0 then col u else !col u := by
  induction p with
  | nil => simp
  | @step u v w vs e tail ih =>
    have rest (x : Fin n) (hx : x∈vs) : P x := visited x (by simp [hx])
    have he := colors _ _ (visited u (by simp)) (walk_start_allowed G P tail rest hv) e
    rw [ih rest hv, he]
    simp only [List.length_cons]
    split <;> split <;> first | omega | simp

/-- A paw consists of triangle abc and the edge cd. If c is cubic, it has no
outside neighbors. If deleting c and d leaves a bipartite graph, the two
possible triangle ports a and b cannot be the endpoints of an even passage.
The passage must therefore run from d to a or b, with internal routes of
lengths two and three in the paw. -/
theorem paw_forces_power_plus_two_and_three (hG : MinimalCounterexample G) {a b c d : Fin n}
    (nd : [a,b,c,d].Nodup) (ab : G.adj a b = true) (bc : G.adj b c = true)
    (ca : G.adj c a = true) (cd : G.adj c d = true) (cubic : G.degree c = 3)
    (col : Fin n → Bool) (bipartiteOff : ∀ x y, x≠c → x≠d → y≠c → y≠d →
      G.adj x y = true → col y = !col x) :
    ∃ k, 2≤k ∧ G.HasCycleOfLen (2^k+2) ∧ G.HasCycleOfLen (2^k+3) := by
  let S := [a,b,c,d]
  have distinct : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by simp at nd; grind
  have ba := (G.symm _ _).trans ab
  have cb := (G.symm _ _).trans bc
  have ac := (G.symm _ _).trans ca
  have dc := (G.symm _ _).trans cd
  have only (x : Fin n) (hx : x∉S) : G.adj c x ≠ true := by
    intro ex
    have exs : x≠a ∧ x≠b ∧ x≠c ∧ x≠d := by simpa [S] using hx
    have hd : [a,b,d,x].Nodup := by simp; grind
    have sub : [a,b,d,x] ⊆ neighbors G c := by
      intro y hy
      rcases (by simpa using hy : y=a ∨ y=b ∨ y=d ∨ y=x) with rfl | rfl | rfl | rfl <;>
        simp [neighbors,ca,cb,cd,ex]
    have h := hd.length_le_of_subset sub
    change 4 ≤ ((List.finRange n).filter (G.adj c)).length at h
    rw [← List.countP_eq_length_filter] at h
    change 4 ≤ G.degree c at h
    omega
  have unique : ∀ x ∈ outside S, S.countP (G.adj x) ≤ 1 := by
    apply exterior_four G _ _ _ _ _ nd
    intro x hx u hu v hv ne e f
    have exS : x∉S := by simpa [outside,S] using hx
    have exC : x≠c := fun eq => exS (by simp [S,eq])
    have notC : G.adj x c ≠ true := fun e => only x exS ((G.symm _ _).trans e)
    have nab := pair_forbidden_of_internal_common G hG.no_four distinct.1 exC ca cb
    have nad := pair_forbidden_of_internal_common G hG.no_four distinct.2.2.1 exC ca cd
    have nbd := pair_forbidden_of_internal_common G hG.no_four distinct.2.2.2.2.1 exC cb cd
    simp only [List.mem_cons,List.not_mem_nil] at hu hv
    grind
  obtain ⟨k,hc⟩ := four_vertex_contracted_has_power G hG S nd rfl unique
  have hk : 2≤k := by
    have hl := hc.choose
    by_cases h : k=0 ∨ k=1
    · rcases h with rfl | rfl <;> contradiction
    · omega
  have even : 2^k%2=0 := by cases k with | zero => contradiction | succ k => rw [Nat.pow_succ]; omega
  obtain ⟨p⟩ := (lift_or_passage G S hc).resolve_left (fun h => hG.noPower ⟨k,h⟩)
  have ne : p.entry≠p.exitPort := fun h => hG.noPower ⟨k,p.close_same G hc.choose h.symm⟩
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := passage_attachments G p (by have := hc.choose; omega)
  have eC : p.entry≠c := fun eq => only x (p.exterior _ hx) (eq ▸ ex)
  have fC : p.exitPort≠c := fun eq => only y (p.exterior _ hy) ((G.symm c y).trans (eq ▸ ey))
  have emem : p.entry=a ∨ p.entry=b ∨ p.entry=d := by have := p.entry_mem; simp [S] at this; grind
  have fmem : p.exitPort=a ∨ p.exitPort=b ∨ p.exitPort=d := by have := p.exit_mem; simp [S] at this; grind
  have oneD : p.entry=d ∨ p.exitPort=d := by
    apply Classical.byContradiction
    intro h
    have eD : p.entry≠d := fun he => h (.inl he)
    have fD : p.exitPort≠d := fun he => h (.inr he)
    let P (x : Fin n) := x≠c ∧ x≠d
    have visited (x : Fin n) (hx : x∈p.entry::p.inner) : P x := by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨eC,eD⟩
      · have h := p.exterior x hmem
        exact ⟨fun he => h (by simp [S,he]),fun he => h (by simp [S,he])⟩
    have hcol := local_walk_parity G col P
      (fun x y px py => bipartiteOff x y px.1 px.2 py.1 py.2) p.walk visited ⟨fC,fD⟩
    simp only [List.length_cons,p.length_eq,even,ite_true] at hcol
    have flip := bipartiteOff a b distinct.2.1 distinct.2.2.1 distinct.2.2.2.1 distinct.2.2.2.2.1 ab
    have hn : col a ≠ col b := by rw [flip]; cases col a <;> decide
    grind
  have en : G.adj c p.entry = true := by grind
  have out : G.adj p.exitPort c = true := by grind
  refine ⟨k,hk,p.close_two G hc.choose ne c (by simp [S]) out en,?_⟩
  have pairs : (p.exitPort=d ∧ p.entry=a) ∨ (p.exitPort=d ∧ p.entry=b) ∨
      (p.exitPort=a ∧ p.entry=d) ∨ (p.exitPort=b ∧ p.entry=d) := by grind
  rcases pairs with h | h | h | h
  · apply p.close_three G hc.choose (w := c) (z := b) (by simp [S]) (by simp [S])
    · simp [h.1,h.2]; grind
    · simpa [h.1] using dc
    · exact cb
    · simpa [h.2] using ba
  · apply p.close_three G hc.choose (w := c) (z := a) (by simp [S]) (by simp [S])
    · simp [h.1,h.2]; grind
    · simpa [h.1] using dc
    · exact ca
    · simpa [h.2] using ab
  · apply p.close_three G hc.choose (w := b) (z := c) (by simp [S]) (by simp [S])
    · simp [h.1,h.2]; grind
    · simpa [h.1] using ab
    · exact bc
    · simpa [h.2] using cd
  · apply p.close_three G hc.choose (w := a) (z := c) (by simp [S]) (by simp [S])
    · simp [h.1,h.2]; grind
    · simpa [h.1] using ba
    · exact ac
    · simpa [h.2] using cd

end ErdosGyarfas.Structural.ClusterContraction
