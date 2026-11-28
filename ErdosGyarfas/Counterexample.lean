import ErdosGyarfas.Problem

namespace ErdosGyarfas.Counterexample

/-- Interpret an edge list in either orientation. Repeated edges have no effect. -/
def graphOfEdges (n : Nat) (edges : List (Fin n × Fin n)) : SimpleGraphFin n where
  adj u v := decide (u ≠ v) && (edges.contains (u, v) || edges.contains (v, u))
  symm u v := by simp [ne_comm, Bool.or_comm]
  loopless u := by simp

/-- Check the distinct vertices and all edges of a cyclic ordering, including its closing edge. -/
def checkCycle {n : Nat} (G : SimpleGraphFin n) (xs : List (Fin n)) : Bool :=
  decide (3 ≤ xs.length ∧ xs.Nodup ∧ ∀ i : Fin xs.length,
    G.adj xs[i.val] (xs.get ⟨(i.val + 1) % xs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = true)

theorem checkCycle_sound {n : Nat} {G : SimpleGraphFin n} {xs : List (Fin n)}
    (h : checkCycle G xs = true) : G.HasCycleOfLen xs.length := by
  obtain ⟨hL, hd, ha⟩ := of_decide_eq_true h
  refine ⟨hL, fun i => xs[i.val], ?_, ha⟩
  exact fun i j he => Fin.ext (hd.eq_of_getElem_eq i.isLt j.isLt he)

private theorem nodup_ordering {n L : Nat} {c : Fin L → Fin n} (hc : Function.Injective c) :
    (List.ofFn c).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  simp only [List.getElem_ofFn] at he
  exact congrArg Fin.val (hc he)

/-- Every cycle in the pinned definition can be serialized to an accepted certificate. -/
theorem hasCycleOfLen_iff_certificate {n L : Nat} (G : SimpleGraphFin n) :
    G.HasCycleOfLen L ↔ ∃ xs : List (Fin n), xs.length = L ∧ checkCycle G xs = true := by
  constructor
  · rintro ⟨hL, c, hc, ha⟩
    refine ⟨List.ofFn c, List.length_ofFn, decide_eq_true ?_⟩
    refine ⟨by simpa using hL, nodup_ordering hc, ?_⟩
    intro i
    simpa only [List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn] using
      ha ⟨i.val, by simpa using i.isLt⟩
  · rintro ⟨xs, rfl, hx⟩
    exact checkCycle_sound hx

/-- This bound justifies stopping a length search at the graph order. -/
theorem cycleLength_le_order {n L : Nat} {G : SimpleGraphFin n}
    (h : G.HasCycleOfLen L) : L ≤ n := by
  obtain ⟨_, c, hc, _⟩ := h
  have hsub : List.ofFn c ⊆ List.finRange n := fun {_} _ => List.mem_finRange _
  simpa using (nodup_ordering hc).length_le_of_subset hsub

/-- A graph with minimum degree three need only exclude powers up to its own order. -/
theorem counterexample_of_bounded_exclusion {n : Nat} (G : SimpleGraphFin n)
    (hn : 0 < n) (hd : ∀ v, 3 ≤ G.degree v)
    (exclude : ∀ k : Nat, 3 ≤ 2 ^ k → 2 ^ k ≤ n → ¬ G.HasCycleOfLen (2 ^ k)) :
    ¬ ErdosGyarfasConjecture := by
  intro heg
  obtain ⟨k, hk⟩ := heg n G hn hd
  exact exclude k hk.choose (cycleLength_le_order hk) hk

def k4 := graphOfEdges 4 [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def k33 := graphOfEdges 6 [(0,3), (0,4), (0,5), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)]

/-- Outer pentagon 0–4, inner pentagram 5–9, and five spokes. -/
def petersen := graphOfEdges 10
  [(0,1), (1,2), (2,3), (3,4), (4,0), (0,5), (1,6), (2,7), (3,8), (4,9),
   (5,7), (6,8), (7,9), (8,5), (9,6)]

/-- Point i is incident with lines 7 + ((i + d) % 7) for d in {0,1,3}. -/
def heawood := graphOfEdges 14
  [(0,7), (0,8), (0,10), (1,8), (1,9), (1,11), (2,9), (2,10), (2,12),
   (3,10), (3,11), (3,13), (4,11), (4,12), (4,7), (5,12), (5,13), (5,8),
   (6,13), (6,7), (6,9)]

theorem k4_cubic_and_C4 : (∀ v, k4.degree v = 3) ∧ k4.HasCycleOfLen 4 :=
  ⟨by decide, checkCycle_sound (xs := [0,1,2,3]) (by decide)⟩

theorem k33_cubic_and_C4 : (∀ v, k33.degree v = 3) ∧ k33.HasCycleOfLen 4 :=
  ⟨by decide, checkCycle_sound (xs := [0,3,1,4]) (by decide)⟩

theorem petersen_cubic_and_C8 : (∀ v, petersen.degree v = 3) ∧ petersen.HasCycleOfLen 8 :=
  ⟨by decide, checkCycle_sound (xs := [0,1,2,3,4,9,7,5]) (by decide)⟩

theorem heawood_cubic_and_C8 : (∀ v, heawood.degree v = 3) ∧ heawood.HasCycleOfLen 8 :=
  ⟨by decide, checkCycle_sound (xs := [0,7,4,11,1,9,2,10]) (by decide)⟩

/-- Sorted adjacency rows of the labeled graph in `gadget_results/best78.edges`. -/
private def gadget78Rows : Array (List (Fin 78)) :=
  #[[23,65,72], [6,7,64], [4,6,8], [5,7,37], [2,5,6], [3,4,7],
    [1,2,4], [1,3,5], [2,13,14], [11,13,15], [12,14,43], [9,12,13],
    [10,11,14], [8,9,11], [8,10,12], [9,20,21], [18,20,24], [19,21,51],
    [16,19,20], [17,18,21], [15,16,18], [15,17,19], [27,28,58], [0,25,27],
    [16,26,28], [23,26,27], [24,25,28], [22,23,25], [22,24,26], [34,35,71],
    [32,34,44], [33,35,50], [30,33,34], [31,32,35], [29,30,32], [29,31,33],
    [41,42,52], [3,39,41], [40,42,57], [37,40,41], [38,39,42], [36,37,39],
    [36,38,40], [10,48,49], [30,46,48], [47,49,59], [44,47,48], [45,46,49],
    [43,44,46], [43,45,47], [31,55,56], [17,53,55], [36,54,56], [51,54,55],
    [52,53,56], [50,51,53], [50,52,54], [38,62,63], [22,60,62], [45,61,63],
    [58,61,62], [59,60,63], [57,58,60], [57,59,61], [1,69,70], [0,67,69],
    [68,70,73], [65,68,69], [66,67,70], [64,65,67], [64,66,68], [29,76,77],
    [0,74,76], [66,75,77], [72,75,76], [73,74,77], [71,72,74], [71,73,75]]

private def gadget78Adj (u v : Fin 78) : Bool := gadget78Rows[u.val]!.contains v

set_option maxRecDepth 8192 in
def gadget78 : SimpleGraphFin 78 where
  adj := gadget78Adj
  symm := by decide
  loopless := by decide

set_option maxRecDepth 8192 in
theorem gadget78_cubic : ∀ v, gadget78.degree v = 3 := by decide

/-- The first surviving power of two reported by the search has this explicit witness. -/
theorem gadget78_has_C32 : gadget78.HasCycleOfLen 32 :=
  checkCycle_sound (xs := [0,23,25,26,24,16,20,15,9,13,8,2,4,5,3,37,41,36,52,56,50,31,33,35,29,71,77,73,75,74,76,72]) (by decide)

private theorem four_edges {n : Nat} {G : SimpleGraphFin n} (a b c d : Fin n)
    (hd : [a,b,c,d].Nodup) (hab : G.adj a b = true) (hbc : G.adj b c = true)
    (hcd : G.adj c d = true) (hda : G.adj d a = true) : G.HasCycleOfLen 4 := by
  apply checkCycle_sound (xs := [a,b,c,d])
  apply decide_eq_true
  refine ⟨by change 3 ≤ 4; decide, hd, ?_⟩
  intro i
  have split : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases split i with h | h | h | h <;> subst i <;> first | assumption | simpa [show (3 : Fin 4).val = 3 by decide] using hda

private theorem eight_edges {n : Nat} {G : SimpleGraphFin n} (a b c d e f g h : Fin n)
    (hd : [a,b,c,d,e,f,g,h].Nodup) (hab : G.adj a b = true) (hbc : G.adj b c = true)
    (hcd : G.adj c d = true) (hde : G.adj d e = true) (hef : G.adj e f = true)
    (hfg : G.adj f g = true) (hgh : G.adj g h = true) (hha : G.adj h a = true) :
    G.HasCycleOfLen 8 := by
  apply checkCycle_sound (xs := [a,b,c,d,e,f,g,h])
  apply decide_eq_true
  refine ⟨by change 3 ≤ 8; decide, hd, ?_⟩
  intro i
  have split : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 :=
    by decide
  rcases split i with hi | hi | hi | hi | hi | hi | hi | hi <;> subst i <;> first | assumption | simpa [show (7 : Fin 8).val = 7 by decide] using hha

/-- Two matched disjoint layers with commuting fixed-point-free moves force a square
    or an octagon. On I-graphs the two moves are addition by j and k modulo the layer order. -/
theorem matched_commuting_moves {n : Nat} {α : Type} (G : SimpleGraphFin n) (x : α)
    (up down : α → Fin n) (up_inj : Function.Injective up) (down_inj : Function.Injective down)
    (apart : ∀ a b, up a ≠ down b) (p q : α → α)
    (commute : q (p x) = p (q x)) (moveP : ∀ a, p a ≠ a) (moveQ : ∀ a, q a ≠ a)
    (outer : ∀ a, G.adj (up a) (up (p a)) = true)
    (inner : ∀ a, G.adj (down a) (down (q a)) = true)
    (spoke : ∀ a, G.adj (up a) (down a) = true) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  have up_eq (a b) : up a = up b ↔ a = b := ⟨fun e => up_inj e, congrArg up⟩
  have down_eq (a b) : down a = down b ↔ a = b := ⟨fun e => down_inj e, congrArg down⟩
  have revApart (a b) : down a ≠ up b := (apart _ _).symm
  have rev (a b) (he : G.adj a b = true) : G.adj b a = true := (G.symm _ _).trans he
  have square (he : G.adj (down (p x)) (down x) = true) : G.HasCycleOfLen 4 := by
    apply four_edges (up x) (up (p x)) (down (p x)) (down x)
    · simp [up_eq, down_eq, apart, moveP, (moveP x).symm]
    · exact outer x
    · exact spoke (p x)
    · exact he
    · exact rev _ _ (spoke x)
  by_cases same : p x = q x
  · exact Or.inl (square (same ▸ rev _ _ (inner x)))
  by_cases closes : q (p x) = x
  · exact Or.inl (square (by simpa only [closes] using inner (p x)))
  right
  let y := q (p x)
  have hyq : y ≠ q x := by simpa only [y, commute] using moveP (q x)
  have hyp : y ≠ p x := moveQ (p x)
  have hyx : y ≠ x := closes
  apply eight_edges (up x) (up (p x)) (down (p x)) (down y) (up y) (up (q x)) (down (q x)) (down x)
  · simp [up_eq, down_eq, apart, revApart, moveP, moveQ, same, hyq, hyx,
          hyp.symm, hyx.symm, (moveP x).symm, (moveQ x).symm]
  · exact outer x
  · exact spoke _
  · exact inner _
  · exact rev _ _ (spoke _)
  · exact rev _ _ (by simpa only [y, commute] using outer (q x))
  · exact spoke _
  · exact rev _ _ (inner _)
  · exact rev _ _ (spoke x)

/-- Every graph containing the rims and matching of an I(m,j,k) contains a C4 or a C8. -/
theorem iGraph_subgraph_has_C4_or_C8 {n m : Nat} [NeZero m] (G : SimpleGraphFin n)
    (up down : Fin m → Fin n) (up_inj : Function.Injective up) (down_inj : Function.Injective down)
    (apart : ∀ a b, up a ≠ down b) (j k : Fin m) (hj : j ≠ 0) (hk : k ≠ 0)
    (outer : ∀ a, G.adj (up a) (up (a + j)) = true)
    (inner : ∀ a, G.adj (down a) (down (a + k)) = true)
    (spoke : ∀ a, G.adj (up a) (down a) = true) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  have moves (t : Fin m) (ht : t ≠ 0) (a : Fin m) : a + t ≠ a := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add] at hv
    by_cases hsmall : a.val + t.val < m
    · rw [Nat.mod_eq_of_lt hsmall] at hv
      exact ht (Fin.ext (by change t.val = 0; omega))
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
  apply matched_commuting_moves G (0 : Fin m) up down up_inj down_inj apart
    (· + j) (· + k) _ (moves _ hj) (moves _ hk) outer inner spoke
  simp only [Fin.zero_add, Fin.ext_iff, Fin.val_add, Nat.add_comm]

namespace MixedExpansion

/-- `true` selects H15 and `false` selects H7. Both use the ambient label type `Fin 15`. -/
def pieceOrder (big : Bool) : Nat := if big then 15 else 7

def pieceGraph (big : Bool) : SimpleGraphFin 15 :=
  graphOfEdges 15 ([(0,5), (0,6), (1,3), (1,5), (2,4), (2,6), (3,4), (3,5), (4,6)] ++
    if big then [(1,8), (2,14), (7,12), (7,13), (8,10), (8,12), (9,11), (9,13), (9,14),
                 (10,11), (10,12), (11,13)] else [])

def port (big : Bool) (i : Fin 3) : Fin 15 :=
  if big then (if i = 0 then 14 else if i = 1 then 7 else 0) else i.castLE (by decide)

private def upPath (big long : Bool) (a b : Fin 3) : List (Fin 15) :=
  match big, a.val, b.val with
  | false, 0, 1 => if long then [0,6,2,4,3,5,1] else [0,6,4,3,5,1]
  | false, 0, 2 => if long then [0,5,1,3,4,6,2] else [0,5,3,4,6,2]
  | false, 1, 2 => if long then [1,3,5,0,6,4,2] else [1,5,3,4,6,2]
  | true, 0, 1 => if long then [14,9,13,11,10,12,7] else [14,9,11,10,12,7]
  | true, 0, 2 => if long then [14,2,6,4,3,5,0] else [14,2,4,3,5,0]
  | true, 1, 2 => if long then [7,13,9,14,2,6,0] else [7,12,8,1,5,0]
  | _, _, _ => []

private def visit (big long : Bool) (a b : Fin 3) (i : Nat) : Fin 15 :=
  let path := if a < b then upPath big long a b else (upPath big long b a).reverse
  path.getD i 0

private def segLen (long : Bool) : Nat := if long then 7 else 6

private theorem visit_spec : ∀ (big long : Bool) (a b : Fin 3), a ≠ b →
    (∀ i : Fin 7, i.val < segLen long → (visit big long a b i.val).val < pieceOrder big) ∧
    (∀ i j : Fin 7, i.val < segLen long → j.val < segLen long →
      visit big long a b i.val = visit big long a b j.val → i = j) ∧
    (∀ i : Fin 7, i.val + 1 < segLen long → (pieceGraph big).adj
      (visit big long a b i.val) (visit big long a b (i.val + 1)) = true) ∧
    visit big long a b 0 = port big a ∧
    visit big long a b (segLen long - 1) = port big b := by decide

/-- The cyclic successor of a finite index. -/
def nextIndex {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def block (i : Fin 64) : Fin 10 :=
  if h : i.val < 28 then ⟨i.val / 7, by omega⟩ else ⟨4 + (i.val - 28) / 6, by omega⟩

private def offset (i : Fin 64) : Fin 7 :=
  if i.val < 28 then ⟨i.val % 7, by omega⟩ else ⟨(i.val - 28) % 6, by omega⟩

private def longBlock (s : Fin 10) : Bool := decide (s.val < 4)
private theorem offset_lt : ∀ i, (offset i).val < segLen (longBlock (block i)) := by decide
private theorem index_inj : ∀ i j, block i = block j → offset i = offset j → i = j := by decide
private theorem step : ∀ i, (block (nextIndex i) = block i ∧
    (offset i).val + 1 < segLen (longBlock (block i)) ∧ (offset (nextIndex i)).val = (offset i).val + 1) ∨
    (block (nextIndex i) = nextIndex (block i) ∧ (offset i).val = segLen (longBlock (block i)) - 1 ∧
      (offset (nextIndex i)).val = 0) := by decide

/-- Ten disjoint H7/H15 copies with cyclically joined distinct ports force a 64-cycle.
    The first four copies supply seven vertices each and the other six supply six each.
    The map may take arbitrary values on the eight inactive labels of an H7 copy. -/
theorem ten_gadgets_force_C64 {n : Nat} (G : SimpleGraphFin n)
    (big : Fin 10 → Bool) (entry exit : Fin 10 → Fin 3) (ports_ne : ∀ s, entry s ≠ exit s)
    (embed : Fin 10 → Fin 15 → Fin n)
    (disjoint : ∀ s t (u v : Fin 15), u.val < pieceOrder (big s) → v.val < pieceOrder (big t) →
      embed s u = embed t v → s = t ∧ u = v)
    (internal : ∀ s u v, (pieceGraph (big s)).adj u v = true →
      G.adj (embed s u) (embed s v) = true)
    (join : ∀ s, G.adj (embed s (port (big s) (exit s)))
      (embed (nextIndex s) (port (big (nextIndex s)) (entry (nextIndex s)))) = true) : G.HasCycleOfLen 64 := by
  let w (s : Fin 10) := visit (big s) (longBlock s) (entry s) (exit s)
  have hw (s : Fin 10) := visit_spec (big s) (longBlock s) (entry s) (exit s) (ports_ne s)
  refine ⟨by decide, fun i => embed (block i) (w (block i) (offset i).val), ?_, ?_⟩
  · intro i j h
    obtain ⟨hs, hp⟩ := disjoint _ _ _ _ ((hw _).1 _ (offset_lt i)) ((hw _).1 _ (offset_lt j)) h
    apply index_inj i j hs
    have hj := offset_lt j
    change w (block i) (offset i).val = w (block j) (offset j).val at hp
    rw [← hs] at hp hj
    exact (hw _).2.1 _ _ (offset_lt i) hj hp
  · intro i
    change G.adj (embed (block i) (w (block i) (offset i).val))
      (embed (block (nextIndex i)) (w (block (nextIndex i)) (offset (nextIndex i)).val)) = true
    obtain ⟨hs, hi, ho⟩ | ⟨hs, hi, ho⟩ := step i
    · rw [hs, ho]
      exact internal _ _ _ ((hw _).2.2.1 _ hi)
    · rw [hs, hi, ho]
      change G.adj (embed _ (visit _ _ _ _ _)) (embed _ (visit _ _ _ _ 0)) = true
      rw [(hw (block i)).2.2.2.2, (hw (nextIndex (block i))).2.2.2.1]
      exact join _

end MixedExpansion

private theorem sumAddMap (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumSwapMap (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => induction ys with | nil => rfl | cons _ _ ih => simpa using ih
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sumAddMap]

namespace PortParity

private theorem countAsSum (xs : List α) (p : α → Bool) :
    xs.countP p = (xs.map (fun x => (p x).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx, ih, Nat.add_comm]

private theorem degreeSideSum {n : Nat} (G : SimpleGraphFin n) (color : Fin n → Bool)
    (cross : ∀ u v, G.adj u v = true → color u ≠ color v) (b : Bool) :
    let side := fun c => (List.finRange n).filter (fun v => color v == c)
    ((side b).map G.degree).sum =
      ((side b).map (fun u => ((side (!b)).map (fun v => (G.adj u v).toNat)).sum)).sum := by
  dsimp only
  congr 1
  apply List.map_congr_left
  intro u hu
  have hc : color u = b := by simpa using hu
  rw [← countAsSum, List.countP_filter]
  apply List.countP_congr
  intro v _
  cases he : G.adj u v with
  | false => simp
  | true =>
    have hne := cross u v he
    cases b <;> cases hv : color v <;> simp_all

/-- In any bipartite cubic three-port gadget all three degree-two ports are
    automatically on the same side of the bipartition. -/
theorem cubic_three_ports_monochrome {n : Nat} (G : SimpleGraphFin n) (color : Fin n → Bool)
    (cross : ∀ u v, G.adj u v = true → color u ≠ color v)
    (degree : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (three : (List.finRange n).countP (fun v => decide (G.degree v = 2)) = 3) :
    ∃ b : Bool, ∀ v, G.degree v = 2 → color v = b := by
  let side (c : Bool) := (List.finRange n).filter (fun v => color v == c)
  let p := fun v => decide (G.degree v = 2)
  have balance : ((side true).map G.degree).sum = ((side false).map G.degree).sum := by
    rw [degreeSideSum G color cross true, degreeSideSum G color cross false]
    rw [sumSwapMap]
    simp only [Bool.not_true, Bool.not_false]
    simp only [G.symm]
  have budget (xs : List (Fin n)) : (xs.map G.degree).sum + xs.countP p = 3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      rcases degree v with h | h <;> simp [p, h] at * <;> omega
  have h1 := budget (side true)
  have h0 := budget (side false)
  have total : (side true).countP p + (side false).countP p = 3 := by
    simpa [side, p] using (List.countP_eq_countP_filter_add (List.finRange n) p color).symm.trans three
  have choice : (side true).countP p = 0 ∨ (side false).countP p = 0 := by omega
  rcases choice with hz | hz
  · refine ⟨false, fun v hv => ?_⟩
    cases hc : color v with
    | false => rfl
    | true => exact False.elim ((List.countP_eq_zero.mp hz v (by simp [side, hc])) (by simp [p, hv]))
  · refine ⟨true, fun v hv => ?_⟩
    cases hc : color v with
    | true => rfl
    | false => exact False.elim ((List.countP_eq_zero.mp hz v (by simp [side, hc])) (by simp [p, hv]))

/-- The number of inter-piece edges in the first L steps of a vertex traversal. -/
def crossingCount {n : Nat} {ι : Type} [DecidableEq ι] (piece : Fin n → ι)
    (walk : Nat → Fin n) (L : Nat) : Nat :=
  (List.range L).countP (fun i => decide (piece (walk i) ≠ piece (walk (i+1))))

/-- Normalize the bipartition in each piece so that every joining port has color false.
    The parity of a closed walk is precisely the parity of its projected number of joins. -/
theorem sameColorPort_closedWalk_parity {n L : Nat} {ι : Type} [DecidableEq ι]
    (G : SimpleGraphFin n) (piece : Fin n → ι) (color : Fin n → Bool)
    (internal : ∀ u v, G.adj u v = true → piece u = piece v → color u ≠ color v)
    (ports : ∀ u v, G.adj u v = true → piece u ≠ piece v → color u = color v)
    (walk : Nat → Fin n) (edge : ∀ i, i < L → G.adj (walk i) (walk (i+1)) = true)
    (closed : walk L = walk 0) : crossingCount piece walk L % 2 = L % 2 := by
  have walkParity (j : Nat) (hj : j ≤ L) :
      (crossingCount piece walk j + (decide (color (walk 0) ≠ color (walk j))).toNat) % 2 = j % 2 := by
    induction j with
    | zero => simp [crossingCount]
    | succ j ih =>
      have he := edge j (by omega)
      have ih' := ih (by omega)
      have hs : crossingCount piece walk (j+1) = crossingCount piece walk j +
          (decide (piece (walk j) ≠ piece (walk (j+1)))).toNat := by
        simp [crossingCount, List.range_succ, Bool.toNat, apply_ite]
      rw [hs]
      by_cases h : piece (walk j) = piece (walk (j+1))
      · have hc := internal _ _ he h
        cases h₀ : color (walk 0) <;> cases h₁ : color (walk j) <;> cases h₂ : color (walk (j+1)) <;>
          simp_all <;> omega
      · have hc := ports _ _ he h
        cases h₀ : color (walk 0) <;> cases h₁ : color (walk j) <;> cases h₂ : color (walk (j+1)) <;>
          simp_all <;> omega
  simpa [closed] using walkParity L (Nat.le_refl _)

/-- Odd projected circuits across same-color ports cannot yield a nontrivial dyadic length. -/
theorem odd_crossings_exclude_power {n L : Nat} {ι : Type} [DecidableEq ι]
    (G : SimpleGraphFin n) (piece : Fin n → ι) (color : Fin n → Bool)
    (internal : ∀ u v, G.adj u v = true → piece u = piece v → color u ≠ color v)
    (ports : ∀ u v, G.adj u v = true → piece u ≠ piece v → color u = color v)
    (walk : Nat → Fin n) (edge : ∀ i, i < L → G.adj (walk i) (walk (i+1)) = true)
    (closed : walk L = walk 0) (odd : crossingCount piece walk L % 2 = 1) (k : Nat) :
    L ≠ 2 ^ (k+1) := by
  have hp := sameColorPort_closedWalk_parity G piece color internal ports walk edge closed
  rw [odd] at hp
  intro he
  rw [he, Nat.pow_succ] at hp
  omega

end PortParity

namespace TutteCoxeter

-- The 30 adjacency rows use the Hamiltonian labeling and sorted incidence slots.
-- The 90 octagons are grouped three per line into theta triples.
-- Each two-bit field in missedRows is the unused slot at v (3 means absent).
private def neighborRows : Array (List (Fin 30)) :=
  #[[1,17,29], [0,2,22], [1,3,9], [2,4,26], [3,5,13], [4,6,18],
    [5,7,23], [6,8,28], [7,9,15], [2,8,10], [9,11,19], [10,12,24],
    [11,13,29], [4,12,14], [13,15,21], [8,14,16], [15,17,25], [0,16,18],
    [5,17,19], [10,18,20], [19,21,27], [14,20,22], [1,21,23], [6,22,24],
    [11,23,25], [16,24,26], [3,25,27], [20,26,28], [7,27,29], [0,12,28]]

private def octagonRows : Array (List (Fin 30)) :=
  #[[0,1,2,3,4,5,18,17], [0,1,2,3,4,13,12,29], [0,17,18,5,4,13,12,29],
    [0,1,2,3,26,25,16,17], [0,1,2,3,26,27,28,29], [0,17,16,25,26,27,28,29],
    [0,1,2,9,8,7,28,29], [0,1,2,9,8,15,16,17], [0,17,16,15,8,7,28,29],
    [0,1,2,9,10,11,12,29], [0,1,2,9,10,19,18,17], [0,17,18,19,10,11,12,29],
    [0,1,22,21,14,13,12,29], [0,1,22,21,14,15,16,17], [0,17,16,15,14,13,12,29],
    [0,1,22,23,24,11,12,29], [0,1,22,23,24,25,16,17], [0,17,16,25,24,11,12,29],
    [0,1,22,21,20,19,18,17], [0,1,22,21,20,27,28,29], [0,17,18,19,20,27,28,29],
    [0,1,22,23,6,5,18,17], [0,1,22,23,6,7,28,29], [0,17,18,5,6,7,28,29],
    [1,2,3,4,5,6,23,22], [1,2,3,4,13,14,21,22], [4,5,6,23,22,21,14,13],
    [1,2,3,26,25,24,23,22], [1,2,3,26,27,20,21,22], [20,21,22,23,24,25,26,27],
    [1,2,9,8,7,6,23,22], [1,2,9,8,15,14,21,22], [6,7,8,15,14,21,22,23],
    [1,2,9,10,11,24,23,22], [1,2,9,10,19,20,21,22], [10,11,24,23,22,21,20,19],
    [5,6,7,28,27,20,19,18], [5,6,23,22,21,20,19,18], [6,7,28,27,20,21,22,23],
    [11,12,13,14,15,16,25,24], [11,12,13,14,21,22,23,24], [14,15,16,25,24,23,22,21],
    [2,3,4,5,6,7,8,9], [2,3,4,5,18,19,10,9], [5,6,7,8,9,10,19,18],
    [2,3,4,13,12,11,10,9], [2,3,4,13,14,15,8,9], [8,9,10,11,12,13,14,15],
    [2,3,26,25,16,15,8,9], [2,3,26,25,24,11,10,9], [8,9,10,11,24,25,16,15],
    [2,3,26,27,20,19,10,9], [2,3,26,27,28,7,8,9], [7,8,9,10,19,20,27,28],
    [6,7,8,9,10,11,24,23], [6,7,28,29,12,11,24,23], [7,8,9,10,11,12,29,28],
    [8,9,10,19,18,17,16,15], [8,9,10,19,20,21,14,15], [14,15,16,17,18,19,20,21],
    [3,4,5,6,7,28,27,26], [3,4,5,6,23,24,25,26], [6,7,28,27,26,25,24,23],
    [7,8,15,14,21,20,27,28], [7,8,15,16,25,26,27,28], [14,15,16,25,26,27,20,21],
    [4,5,6,7,8,15,14,13], [4,5,6,7,28,29,12,13], [7,8,15,14,13,12,29,28],
    [3,4,13,12,11,24,25,26], [3,4,13,12,29,28,27,26], [11,12,29,28,27,26,25,24],
    [10,11,12,13,14,21,20,19], [10,11,12,29,28,27,20,19], [12,13,14,21,20,27,28,29],
    [10,11,24,25,16,17,18,19], [10,11,24,25,26,27,20,19], [16,17,18,19,20,27,26,25],
    [3,4,5,18,17,16,25,26], [3,4,13,14,15,16,25,26], [4,5,18,17,16,15,14,13],
    [3,4,5,18,19,20,27,26], [3,4,13,14,21,20,27,26], [4,5,18,19,20,21,14,13],
    [4,5,6,23,24,11,12,13], [4,5,18,19,10,11,12,13], [5,6,23,24,11,10,19,18],
    [5,6,7,8,15,16,17,18], [5,6,23,24,25,16,17,18], [6,7,8,15,16,25,24,23]]

private def missedRows : Array Nat :=
  #[0xfffffe7fffff6aa, 0xbfffffff8fffda9, 0xbffffe7f8fff4fc,
    0xfe7fff8ffffff6a, 0x41fffffffffff69, 0x407fff8fffffffc,
    0x5fffffffffa3fd9, 0xffffffa7ff8ffda, 0x5fffffa7ffd3ffc,
    0xbfffffffda7ffd9, 0xfffff87ffd7ffda, 0xbffff87fd8ffffc,
    0xbffe7ffd0fffff5, 0xfffe7fa0ffffff6, 0xbfffffa20fffffc,
    0xbfe1ffffd3ffff5, 0xff81ff8fffffff6, 0xbf9fff8fd3ffffc,
    0xfffe207fffffff6, 0x47fe0fffffffff5, 0x47ffd07fffffffc,
    0xfff9fe7ffffd3f6, 0x5ff9fffffff4ff5, 0x5ffffe7ffff63fc,
    0xfff9fffffffdaa3, 0xfffe7ffd7fffda3, 0xfff87ffd7ffd8ff,
    0xfe01fffffffff63, 0xf9fe0ffffffff63, 0xf8000ffffffffff,
    0xfff9ffffffa8fd3, 0xfffe7ff8ff8ffd3, 0xfff87ff8ffd8fff,
    0xffe1fffff67ffd3, 0xfffe27fffd7ffd3, 0xffe027fff4fffff,
    0xe7ffd1fffff63ff, 0xfff821fffffd3ff, 0xe7f80ffffff4fff,
    0xff9fffd223fffff, 0xffe07ffd23fffff, 0xff807fd0fffffff,
    0xffffffffffaaa8f, 0xfffff9fffd7f68f, 0xfffff9fffd2a3ff,
    0xffffffffaa7fd8f, 0xfffffffa7f8fd8f, 0xfffffffa2a0ffff,
    0xfe7fffd7ff8ff4f, 0xfe1ffffff67ff4f, 0xff9fffd7f60ffff,
    0xf9ffd7fffd7ff4f, 0xe1ffffffffa3f4f, 0xe7ffd7fffd23fff,
    0xffe7fffff628fff, 0x1fe7ffffd3f4fff, 0x1fffffffda23fff,
    0xfffff827fd0ffff, 0xffffa7f8fd0ffff, 0xffffa020fffffff,
    0xe1fffffffff6a3f, 0xfe07fffffffda3f, 0xe007fffffff4fff,
    0xe7ff8ff8ffd3fff, 0xe07fffd7ffd3fff, 0xf87f8fd0fffffff,
    0xfffffffa7fda8ff, 0x1fffffff8ff68ff, 0x1ffffffa0fd3fff,
    0xfe1fffffa3ffd3f, 0x1ffffff8fffd3f, 0x1fffffd3fffff,
    0xffffa7fd28fffff, 0x7ffd7ffd8fffff, 0x7ff8ffd0ffffff,
    0xff9ff80ff4fffff, 0xf81fd7fff4fffff, 0xf87fd00ffffffff,
    0xfe7ffe0fffff63f, 0xfe7fffd27fffd3f, 0xfffffe227fff4ff,
    0xf9ffd1ffffff63f, 0xf9ff8ffd7fffd3f, 0xffffa1fd7fff4ff,
    0xffe7ffffa3fd8ff, 0xfffff9ffa8ff4ff, 0xffe7f9fff4fd3ff,
    0xfffffe27ffda3ff, 0xff87fe0ffffd3ff, 0xff87ffd7ffd8fff]

def base : SimpleGraphFin 30 where
  adj u v := neighborRows[u.val]!.contains v
  symm := by decide
  loopless := by decide

def octagon (i : Fin 90) := octagonRows[i.val]!

set_option maxRecDepth 8192 in
theorem octagons_are_cycles : ∀ i, (octagon i).length = 8 ∧ checkCycle base (octagon i) = true :=
  by decide

def missed (i : Fin 90) (v : Fin 30) : Nat := (missedRows[i.val]! >>> (2*v.val)) % 4

private def usesEdge (i : Fin 90) (u v : Fin 30) : Bool :=
  let xs := octagon i
  let edges := xs.zip (xs.drop 1 ++ xs.take 1)
  edges.contains (u,v) || edges.contains (v,u)

set_option maxRecDepth 8192 in
/-- The omitted-slot certificate describes the actual adjacent pairs in each cyclic ordering. -/
theorem missedSlots_correct : ∀ (i : Fin 90) (v : Fin 30),
    (decide (missed i v < 3) = (octagon i).contains v) ∧
    ∀ j : Fin 3, (decide (missed i v < 3 ∧ j.val ≠ missed i v)) =
      usesEdge i v (neighborRows[v.val]![j.val]!) := by decide

/-- States 0–2 put H7 at v, states 3–5 put H15 there. The residue is its distinguished port. -/
def localMinimum (s : Fin 6) (unused : Nat) : Nat :=
  if unused = 3 then 0 else
    if s.val < 3 then 3 + (decide (unused = s.val % 3)).toNat
    else 4 + 2 * (decide (unused = s.val % 3)).toNat

def octagonMinimum (s : Fin 30 → Fin 6) (i : Fin 90) : Nat :=
  ((List.finRange 30).map (fun v => localMinimum (s v) (missed i v))).sum

def largeCount (s : Fin 30 → Fin 6) : Nat :=
  (List.finRange 30).countP (fun v => decide (3 ≤ (s v).val))

private def ix (g : Fin 30) (j : Fin 3) : Fin 90 := ⟨3*g.val+j.val, by omega⟩

private def tripleCost (g v : Fin 30) (s : Fin 6) : Nat :=
  localMinimum s (missed (ix g 0) v) + localMinimum s (missed (ix g 1) v) +
    localMinimum s (missed (ix g 2) v)

set_option maxRecDepth 8192 in
private theorem tripleEven : ∀ g v s, tripleCost g v s % 2 = 0 := by decide

set_option maxRecDepth 8192 in
private theorem columnBudget : ∀ v s,
    ((List.finRange 30).map (fun g => tripleCost g v s)).sum =
      80 + (if 3 ≤ s.val then 32 else 0) := by decide

private theorem sumEven (xs : List α) (f : α → Nat) (h : ∀ x, f x % 2 = 0) :
    (xs.map f).sum % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := h x; omega

private theorem sumLower (xs : List α) (f : α → Nat) (h : ∀ x, 100 ≤ f x) :
    100 * xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := h x; omega

/-- Every assignment meeting the 90 octagon minimum-length constraints has at least 19 H15s.
    Each theta triple has even total, so three minima at least 33 sum to at least 100. -/
theorem nineteen_le_largeCount (s : Fin 30 → Fin 6) (noShort : ∀ i, 33 ≤ octagonMinimum s i) :
    19 ≤ largeCount s := by
  let vs := List.finRange 30
  have bound (g) : 100 ≤ (vs.map (fun v => tripleCost g v (s v))).sum := by
    have parity := sumEven vs _ (fun v => tripleEven g v (s v))
    have a := noShort (ix g 0)
    have b := noShort (ix g 1)
    have c := noShort (ix g 2)
    change 33 ≤ (vs.map _).sum at a b c
    simp only [tripleCost, sumAddMap] at parity ⊢
    omega
  have total := sumLower vs _ bound
  rw [sumSwapMap] at total
  change 100 * vs.length ≤ (vs.map (fun v => ((List.finRange 30).map (fun g => tripleCost g v (s v))).sum)).sum at total
  simp only [columnBudget] at total
  have cost (xs : List (Fin 30)) :
      (xs.map (fun v => 80 + (if 3 ≤ (s v).val then 32 else 0))).sum =
        80 * xs.length + 32 * xs.countP (fun v => decide (3 ≤ (s v).val)) := by
    induction xs with
    | nil => rfl
    | cons v xs ih => by_cases hv : 3 ≤ (s v).val <;> simp [hv, ih] <;> omega
  rw [cost] at total
  change 100 * 30 ≤ 80 * 30 + 32 * largeCount s at total
  omega

end TutteCoxeter


namespace Periodic

private def shift {n : Nat} [NeZero n] (u d : Fin n) : Fin n :=
  ⟨(u.val + d.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
private def negShift {n : Nat} [NeZero n] (d : Fin n) : Fin n :=
  ⟨(n - d.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
private def phase {p : Nat} [NeZero p] (x : Nat) : Fin p :=
  ⟨x % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

private theorem shift_injective {n : Nat} [NeZero n] (u : Fin n) : Function.Injective (shift u) := by
  intro d e h
  have he := congrArg (fun v : Fin n => (v.val + (n-u.val)) % n) h
  change ((u.val+d.val)%n+(n-u.val))%n = ((u.val+e.val)%n+(n-u.val))%n at he
  simp only [Nat.mod_add_mod] at he
  have cancel (a : Fin n) : u.val+a.val+(n-u.val) = a.val+n := by omega
  simp only [cancel, Nat.add_mod_right, Nat.mod_eq_of_lt d.isLt, Nat.mod_eq_of_lt e.isLt] at he
  exact Fin.ext he

/-- A labeled cyclic cover specified by the three modular neighbor offsets in each phase. -/
structure CubicTable (n p : Nat) [NeZero n] [NeZero p] where
  period_dvd : p ∣ n
  rows : Fin p → List (Fin n)
  valid : ∀ r, (rows r).length = 3 ∧ (rows r).Nodup ∧
    (rows r).all (fun d => decide (0 < d.val) &&
      (rows (phase (r.val+d.val))).contains (negShift d)) = true

variable {n p : Nat} [NeZero n] [NeZero p]
private def neighbors (T : CubicTable n p) (u : Fin n) := (T.rows (phase u.val)).map (shift u)

private theorem reverseEdge (T : CubicTable n p) (u v : Fin n)
    (h : v ∈ neighbors T u) : u ∈ neighbors T v := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp (T.valid (phase u.val)).2.2 d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
  obtain ⟨pos, reverse⟩ := ok
  have ph : (phase (shift u d).val : Fin p) = phase ((phase u.val : Fin p).val+d.val) := by
    apply Fin.ext
    change ((u.val+d.val)%n)%p = (u.val%p+d.val)%p
    rw [Nat.mod_mod_of_dvd _ T.period_dvd, Nat.mod_add_mod]
  apply List.mem_map.mpr
  refine ⟨negShift d, ph ▸ reverse, Fin.ext ?_⟩
  change ((u.val+d.val)%n+(n-d.val)%n)%n = u.val
  rw [Nat.add_mod_mod, Nat.mod_add_mod, show u.val+d.val+(n-d.val) = u.val+n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]

def CubicTable.graph (T : CubicTable n p) : SimpleGraphFin n where
  adj u v := (neighbors T u).contains v
  symm u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    exact ⟨reverseEdge T u v, reverseEdge T v u⟩
  loopless u := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    have ok := List.all_eq_true.mp (T.valid (phase u.val)).2.2 d hd
    have hz : shift u 0 = u := Fin.ext (by simp [shift, Nat.mod_eq_of_lt u.isLt])
    have de : d = 0 := shift_injective u (he.trans hz.symm)
    simp [de] at ok

theorem CubicTable.cubic (T : CubicTable n p) (u : Fin n) : T.graph.degree u = 3 := by
  let row := neighbors T u
  have noDup : row.Nodup := by
    exact (T.valid (phase u.val)).2.1.map (shift u) (fun _ _ hab he => hab (shift_injective u he))
  have perm : ((List.finRange n).filter (fun v => row.contains v)).Perm row := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) noDup).2
    intro a
    simp [List.mem_finRange]
  change (List.finRange n).countP (fun v => row.contains v) = 3
  rw [List.countP_eq_length_filter, perm.length_eq]
  simpa [row, neighbors] using (T.valid (phase u.val)).1

-- Periodic decoding of barrier_voltage.edges, SHA-256 99556443f7d6b44a2e9c3726bac2b3b58e43d496ebfa366ca1b28a1ad1be1662.
private def voltageRows : Array (List (Fin 10650)) :=
  #[[5,6,67], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,22], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [68,10638,10645],
    [5,6,89], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,15], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [10628,10638,10645],
    [5,6,772], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,10635], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [7725,10638,10645],
    [5,6,15], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,9878], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [4418,10638,10645],
    [5,6,10635], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,10583], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [75,10638,10645],
    [5,6,37], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,10582], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [45,10638,10645],
    [5,6,2302], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,7973], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [10561,10638,10645],
    [5,6,9780], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,10613], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [2925,10638,10645],
    [5,6,2677], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,6232], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [10605,10638,10645],
    [5,6,870], [2,4,7], [2,4,12], [1,2,10648], [2,10648,10649],
    [10645,10646,10648], [10644,10646,10648], [5,6,8348], [2,4,10643], [2,4,5],
    [1,2,10648], [2,10648,10649], [10645,10646,10648], [10644,10646,10648], [10575,10638,10645]]

set_option maxRecDepth 8192 in
def voltageTable : CubicTable 10650 150 where
  period_dvd := ⟨71, by decide⟩
  rows r := voltageRows[r.val]!
  valid := by decide

theorem voltage_cubic : ∀ v, voltageTable.graph.degree v = 3 := voltageTable.cubic

set_option maxRecDepth 8192 in
theorem voltage_has_C128 : voltageTable.graph.HasCycleOfLen 128 :=
  checkCycle_sound (xs := [14,9,13,7,29,24,28,22,37,42,38,31,35,30,802,807,
    803,796,800,795,810,815,811,818,822,817,750,755,751,758,762,757,
    779,774,778,772,787,792,788,781,785,780,1552,1557,1553,1546,1550,1545,
    1560,1565,1561,1568,1572,1567,1500,1505,1501,1508,1512,1507,1529,1517,1521,1515,
    1604,1592,1596,1590,3892,3898,3894,3899,3824,3812,3816,3810,3795,3800,3796,3803,
    3805,3807,3802,3030,3036,3032,3034,3033,3035,3031,3038,3040,3042,3037,3043,3041,
    3039,3044,119,107,109,111,105,110,108,106,113,117,115,116,114,118,
    112,75,80,76,78,79,81,77,89,84,88,86,85,83,87,82]) (by decide)

end Periodic

namespace PortReduction

private def next {L : Nat} (i : Fin L) : Fin L :=
  ⟨(i.val+1)%L, Nat.mod_lt _ i.pos⟩

private theorem next_val {L : Nat} (i : Fin L) :
    (next i).val = if i.val+1 < L then i.val+1 else 0 := by
  by_cases h : i.val+1 < L
  · simp [next, h, Nat.mod_eq_of_lt]
  · have he : i.val+1=L := by omega
    simp [next, he]

private theorem no_backtrack {L : Nat} (hl : 3 ≤ L) (i : Fin L) : next (next i) ≠ i := by
  intro h
  have e := congrArg Fin.val h
  simp only [next_val] at e
  split at e <;> split at e <;> omega

private def onEdge (a b u v : α) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

private theorem edge_unique {L : Nat} (hl : 3 ≤ L) (c : Fin L → α) (inj : Function.Injective c)
    {a b : α} {i j : Fin L} (ei : onEdge a b (c i) (c (next i)))
    (ej : onEdge a b (c j) (c (next j))) : i = j := by
  rcases ei with ⟨e,f⟩ | ⟨e,f⟩ <;> rcases ej with ⟨u,v⟩ | ⟨u,v⟩
  · exact inj (e.trans u.symm)
  · have hi := inj (e.trans v.symm)
    have hj := inj (f.trans u.symm)
    exact (no_backtrack hl i (by rw [hj, ← hi])).elim
  · have hi := inj (e.trans v.symm)
    have hj := inj (f.trans u.symm)
    exact (no_backtrack hl i (by rw [hj, ← hi])).elim
  · exact inj (e.trans u.symm)

private theorem exceptional_parity (f : Nat → Bool) (flip : Bool) (L : Nat) (closed : f L = f 0) :
    (List.range L).countP (fun i => decide (f (i+1) ≠ (f i ^^ flip))) % 2 =
    if flip then L%2 else 0 := by
  have step (j : Nat) :
      ((List.range j).countP (fun i => decide (f (i+1) ≠ (f i ^^ flip))) +
        (decide (f 0 ≠ f j)).toNat) % 2 = if flip then j%2 else 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.countP_append]
      cases flip <;> cases h0 : f 0 <;> cases hj : f j <;> cases hk : f (j+1) <;>
        simp_all <;> omega
  simpa [closed] using step L

/-- A simple cycle never traverses the unique exceptional edge of a Boolean coloring
    if its length is compatible with the prescribed constant color change. -/
private theorem no_exception {L : Nat} (hl : 3 ≤ L) (c : Fin L → α) (inj : Function.Injective c)
    (color : α → Bool) (flip : Bool) (compatible : flip = true → L%2 = 0) (a b : α)
    (exc : ∀ i, color (c (next i)) ≠ (color (c i) ^^ flip) →
      onEdge a b (c i) (c (next i))) : ∀ i, color (c (next i)) = (color (c i) ^^ flip) := by
  intro i
  apply Classical.byContradiction
  intro bad
  let f (t : Nat) := color (c ⟨t%L,Nat.mod_lt _ (by omega)⟩)
  let marker := fun t => decide (f (t+1) ≠ (f t ^^ flip))
  have project (t) (ht : t<L) : marker t = true ↔
      color (c (next ⟨t,ht⟩)) ≠ (color (c ⟨t,ht⟩) ^^ flip) := by
    simp [marker, f, next, Nat.mod_eq_of_lt ht]
  have cnt : (List.range L).countP marker = (List.range L).count i.val := by
    apply List.countP_congr
    intro t ht
    have bound := List.mem_range.mp ht
    rw [project t bound]
    simp only [beq_iff_eq]
    constructor
    · intro hb
      exact congrArg Fin.val (edge_unique hl c inj (exc _ hb) (exc _ bad))
    · intro eq
      have he : (⟨t,bound⟩ : Fin L) = i := Fin.ext eq
      simpa only [he] using bad
  have count_one := (List.nodup_range (n := L)).count_of_mem (List.mem_range.mpr i.isLt)
  have parity := exceptional_parity f flip L (by simp [f])
  change (List.range L).countP marker % 2 = _ at parity
  rw [cnt, count_one] at parity
  cases flip <;> simp_all

private theorem cycle_constant {L : Nat} (hl : 0<L) (s : Fin L → Bool)
    (h : ∀ i, s (next i) = s i) : ∀ i, s i = s ⟨0,hl⟩ := by
  have aux (j : Nat) (hj : j<L) : s ⟨j,hj⟩ = s ⟨0,hl⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hnext : next (⟨j,by omega⟩ : Fin L) = ⟨j+1,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [← hnext, h]
      exact ih (by omega)
  exact fun i => aux i.val i.isLt

private def side {n : Nat} (v : Fin (n+n)) : Bool := Fin.addCases (fun _ => false) (fun _ => true) v
private def coord {n : Nat} (v : Fin (n+n)) : Fin n := Fin.addCases id id v

/-- Two copies with the distinguished vertices joined by a single bridge. -/
def bridgeDouble {n : Nat} (G : SimpleGraphFin n) (w : Fin n) : SimpleGraphFin (n+n) where
  adj a b := if side a = side b then G.adj (coord a) (coord b) else decide (coord a = w ∧ coord b = w)
  symm a b := by
    by_cases h : side a = side b
    · simp [h, G.symm]
    · simp [h, Ne.symm h, and_comm]
  loopless a := by simp [G.loopless]

private theorem finRangeAdd (n m : Nat) :
    List.finRange (n+m) = (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  rw [List.finRange, List.ofFn_add]
  simp only [List.finRange, List.map_ofFn]
  rfl

private theorem uniquePort {n : Nat} (w : Fin n) :
    (List.finRange n).countP (fun x => decide (x = w)) = 1 := by
  have eq : (List.finRange n).countP (fun x => decide (x = w)) = (List.finRange n).count w := by
    apply List.countP_congr
    simp
  exact eq.trans ((List.nodup_finRange n).count_of_mem (List.mem_finRange w))

private theorem bridge_degree {n : Nat} (G : SimpleGraphFin n) (w : Fin n) (v : Fin (n+n)) :
    (bridgeDouble G w).degree v = G.degree (coord v) + (if coord v = w then 1 else 0) := by
  induction v using Fin.addCases <;> rename_i x <;>
    rw [SimpleGraphFin.degree, finRangeAdd, List.countP_append] <;>
    by_cases h : x=w <;>
    simp [-Fin.natAdd_eq_addNat,List.countP_map, Function.comp_def, bridgeDouble, side, coord,
      h, uniquePort, SimpleGraphFin.degree, Nat.add_comm]

private theorem coordinate_inj {n : Nat} {a b : Fin (n+n)}
    (hs : side a = side b) (hv : coord a = coord b) : a=b := by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp_all [-Fin.natAdd_eq_addNat, side, coord]

/-- Simple cycles cannot use the bridge and project injectively onto the original graph. -/
theorem bridgeDouble_cycle_iff {n L : Nat} (G : SimpleGraphFin n) (w : Fin n) :
    (bridgeDouble G w).HasCycleOfLen L ↔ G.HasCycleOfLen L := by
  constructor
  · rintro ⟨hl,c,inj,edge⟩
    change ∀ i, (bridgeDouble G w).adj (c i) (c (next i)) = true at edge
    have stable := no_exception hl c inj side false (by simp) (Fin.castAdd n w) (Fin.natAdd n w) (by
      intro i h
      have he := edge i
      simp only [Bool.xor_false] at h
      have data : coord (c i) = w ∧ coord (c (next i)) = w := by
        simpa [bridgeDouble, Ne.symm h] using he
      have leftAt (v : Fin (n+n)) (hs : side v = false) (hw : coord v = w) : v = w.castAdd n :=
        coordinate_inj (by simpa only [side,Fin.addCases_left] using hs) (by simpa only [coord,Fin.addCases_left,id_eq] using hw)
      have rightAt (v : Fin (n+n)) (hs : side v = true) (hw : coord v = w) : v = Fin.natAdd n w :=
        coordinate_inj (by simpa only [side,Fin.addCases_right] using hs) (by simpa only [coord,Fin.addCases_right,id_eq] using hw)
      cases hs : side (c i) <;> cases hn : side (c (next i)) <;> simp_all only [ne_eq,not_true_eq_false]
      · exact .inl ⟨leftAt _ hs data.1,rightAt _ hn data.2⟩
      · exact .inr ⟨rightAt _ hs data.1,leftAt _ hn data.2⟩)
    simp only [Bool.xor_false] at stable
    have const := cycle_constant (by omega : 0 < L) (fun i => side (c i)) stable
    refine ⟨hl, fun i => coord (c i), fun i j e => inj (coordinate_inj ((const i).trans (const j).symm) e), ?_⟩
    intro i
    change G.adj _ (coord (c (next i))) = true
    simpa [bridgeDouble, (stable i).symm] using edge i
  · rintro ⟨hl,c,inj,edge⟩
    refine ⟨hl,fun i => (c i).castAdd n, fun i j he => inj (Fin.ext (congrArg (fun u : Fin (n+n) => u.val) he)), ?_⟩
    intro i
    simpa [bridgeDouble, side, coord] using edge i

private def portPair {n : Nat} (u v x : Fin n) : Bool := decide (x=u ∨ x=v)

/-- Add a fresh degree-two vertex 0, adjacent to the two old ports, without deleting any edge. -/
def closeTwoPorts {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : SimpleGraphFin (n+1) where
  adj := Fin.cases (Fin.cases false (portPair u v)) (fun x => Fin.cases (portPair u v x) (G.adj x))
  symm a b := by induction a using Fin.cases <;> induction b using Fin.cases <;> simp [G.symm]
  loopless a := by induction a using Fin.cases <;> simp [G.loopless]

private theorem pairCount {n : Nat} (u v : Fin n) (huv : u ≠ v) :
    (List.finRange n).countP (portPair u v) = 2 := by
  have split (xs : List (Fin n)) : xs.countP (portPair u v) =
      xs.countP (fun x => decide (x=u)) + xs.countP (fun x => decide (x=v)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases hu : a=u <;> by_cases hv : a=v <;> simp_all [portPair] <;> omega
  rw [split, uniquePort, uniquePort]

private theorem closeDegreeZero {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) (huv : u ≠ v) :
    (closeTwoPorts G u v).degree 0 = 2 := by
  simpa [SimpleGraphFin.degree, List.finRange_succ, closeTwoPorts, List.countP_map, Function.comp_def] using pairCount u v huv

private theorem closeDegreeSucc {n : Nat} (G : SimpleGraphFin n) (u v a : Fin n) :
    (closeTwoPorts G u v).degree a.succ = G.degree a + (if a=u ∨ a=v then 1 else 0) := by
  by_cases hu : a=u <;> by_cases hv : a=v <;>
    simp [SimpleGraphFin.degree, List.finRange_succ, closeTwoPorts, List.countP_cons, List.countP_map, Function.comp_def, portPair, hu, hv] at * <;> simp_all

private theorem next_surjective {L : Nat} (i : Fin L) : ∃ j, next j = i := by
  by_cases h : i.val=0
  · refine ⟨⟨L-1,by omega⟩,Fin.ext ?_⟩
    rw [next_val]; change (if L-1+1<L then L-1+1 else 0)=i.val
    split <;> omega
  · refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
    rw [next_val]; change (if i.val-1+1<L then i.val-1+1 else 0)=i.val
    split <;> omega

/-- Adding the new vertex preserves the full even simple-cycle spectrum for opposite-color ports. -/
theorem closeTwoPorts_even_cycle_iff {n L : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (color : Fin n → Bool) (proper : ∀ a b, G.adj a b = true → color b ≠ color a)
    (opposite : color u ≠ color v) (even : L%2=0) :
    (closeTwoPorts G u v).HasCycleOfLen L ↔ G.HasCycleOfLen L := by
  let col : Fin (n+1) → Bool := Fin.cases (color u) color
  have badEdge (a b) (e : (closeTwoPorts G u v).adj a b = true) (exceptional : col b ≠ (col a ^^ true)) :
      onEdge (0 : Fin (n+1)) u.succ a b := by
    induction a using Fin.cases <;> induction b using Fin.cases
    · simp [closeTwoPorts] at e
    · rename_i b
      have casesB : b=u ∨ b=v := by simpa [closeTwoPorts,portPair] using e
      rcases casesB with hb | hb <;> subst b
      · exact .inl ⟨rfl,rfl⟩
      · cases h : color u <;> cases hv : color v <;> simp_all [col]
    · rename_i a
      have casesA : a=u ∨ a=v := by simpa [closeTwoPorts,portPair] using e
      rcases casesA with ha | ha <;> subst a
      · exact .inr ⟨rfl,rfl⟩
      · cases h : color u <;> cases hv : color v <;> simp_all [col]
    · rename_i a b
      have neq := proper a b e
      cases h : color a <;> cases hb : color b <;> simp_all [col]
  have onlyNeighbor (b : Fin (n+1)) (e : (closeTwoPorts G u v).adj 0 b = true)
      (flip : col b = !(col 0)) : b = v.succ := by
    induction b using Fin.cases
    · simp [closeTwoPorts] at e
    · rename_i a
      have casesA : a=u ∨ a=v := by simpa [closeTwoPorts,portPair] using e
      rcases casesA with ha | ha <;> subst a
      · cases h : color u <;> simp_all [col]
      · rfl
  constructor
  · rintro ⟨hl,c,inj,edge⟩
    change ∀ i, (closeTwoPorts G u v).adj (c i) (c (next i)) = true at edge
    have flips := no_exception hl c inj col true (fun _ => even) 0 u.succ (fun i => badEdge _ _ (edge i))
    simp only [Bool.xor_true] at flips
    have old (i) : c i ≠ 0 := by
      intro atZero
      obtain ⟨j,hj⟩ := next_surjective i
      have hf := onlyNeighbor (c (next i)) (atZero ▸ edge i) (atZero ▸ flips i)
      have he := (closeTwoPorts G u v).symm (c (next j)) (c j) |>.trans (edge j)
      have hg := flips j
      rw [hj,atZero] at he hg
      have before := onlyNeighbor (c j) he (by rw [hg,Bool.not_not])
      exact no_backtrack hl j (by rw [hj]; exact inj (hf.trans before.symm))
    let d (i : Fin L) := (c i).pred (old i)
    refine ⟨hl,d,fun i j he => inj (by simpa [d] using congrArg Fin.succ he), ?_⟩
    intro i
    change G.adj (d i) (d (next i)) = true
    have h : (closeTwoPorts G u v).adj (d i).succ (d (next i)).succ = true := by
      simpa only [d,Fin.succ_pred] using edge i
    exact h
  · rintro ⟨hl,c,inj,edge⟩
    exact ⟨hl,fun i => (c i).succ, fun _ _ h => inj (Fin.succ_inj.mp h), edge⟩

private theorem exponent_ge_two {k : Nat} (h : 3 ≤ 2 ^ k) : 2 ≤ k := by
  cases k with
  | zero => simp at h
  | succ k => cases k with | zero => simp at h | succ k => omega

end PortReduction
/-- One deficient vertex suffices for a disproof. The two copies are joined by a bridge. -/
theorem disproof_of_onePort_avoiding_powers {n : Nat} (G : SimpleGraphFin n) (w : Fin n)
    (portDegree : G.degree w = 2) (others : ∀ x, x ≠ w → 3 ≤ G.degree x)
    (avoid : ∀ k : Nat, 2 ≤ k → ¬ G.HasCycleOfLen (2^k)) : ¬ ErdosGyarfasConjecture := by
  intro heg
  obtain ⟨k,h⟩ := heg (n+n) (PortReduction.bridgeDouble G w) (by have := w.pos; omega) (by
    intro v
    rw [PortReduction.bridge_degree]
    split
    · rename_i he; rw [he,portDegree]; decide
    · exact others _ ‹_›)
  exact avoid k (PortReduction.exponent_ge_two h.choose) ((PortReduction.bridgeDouble_cycle_iff G w).mp h)

/-- Two opposite-color ports suffice for a disproof. The two ports need not be nonadjacent. -/
theorem disproof_of_bipartite_twoPort_avoiding_powers {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (color : Fin n → Bool) (proper : ∀ a b, G.adj a b = true → color b ≠ color a)
    (opposite : color u ≠ color v) (du : G.degree u = 2) (dv : G.degree v = 2)
    (others : ∀ x, x ≠ u → x ≠ v → 3 ≤ G.degree x)
    (avoid : ∀ k : Nat, 2 ≤ k → ¬ G.HasCycleOfLen (2^k)) : ¬ ErdosGyarfasConjecture := by
  have huv : u ≠ v := fun h => opposite (congrArg color h)
  apply disproof_of_onePort_avoiding_powers (PortReduction.closeTwoPorts G u v) 0 (PortReduction.closeDegreeZero G u v huv)
  · intro x hx
    induction x using Fin.cases with
    | zero => exact (hx rfl).elim
    | succ a =>
      rw [PortReduction.closeDegreeSucc]
      by_cases hu : a=u
      · simp [hu,du]
      by_cases hv : a=v
      · simp [hv,dv]
      simpa [hu,hv] using others a hu hv
  · intro k hk hc
    have even : 2^k%2=0 := by
      cases k with | zero => omega | succ k => rw [Nat.pow_succ]; omega
    exact avoid k hk ((PortReduction.closeTwoPorts_even_cycle_iff G u v color proper opposite even).mp hc)

namespace PortReduction

/-- Delete either orientation of a prescribed edge. -/
def erase {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : SimpleGraphFin n where
  adj a b := G.adj a b && !decide ((a=u ∧ b=v) ∨ (a=v ∧ b=u))
  symm a b := by simp only [G.symm a b]; congr 2; grind
  loopless a := by simp [G.loopless]

private theorem erase_sub {n : Nat} (G : SimpleGraphFin n) (u v a b : Fin n)
    (h : (erase G u v).adj a b = true) : G.adj a b = true := (Bool.and_eq_true_iff.mp h).1

private theorem erase_degree {n : Nat} (G : SimpleGraphFin n) (u v a : Fin n)
    (e : G.adj u v = true) :
    (erase G u v).degree a + (if a=u ∨ a=v then 1 else 0) = G.degree a := by
  have uv : u ≠ v := by intro he; simp [he,G.loopless] at e
  have rev := (G.symm v u).trans e
  have cut (x y : Fin n) (ex : G.adj x y = true) (xy : x ≠ y) (xs : List (Fin n)) :
      xs.countP (fun b => G.adj x b && !decide (b=y)) + xs.countP (fun b => decide (b=y)) =
      xs.countP (G.adj x) := by
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      by_cases hz : z=y <;> cases hEdge : G.adj x z <;> simp_all <;> omega
  by_cases hu : a=u
  · subst a
    simpa [SimpleGraphFin.degree, erase, uv, uniquePort] using cut u v e uv (List.finRange n)
  by_cases hv : a=v
  · subst a
    simpa [SimpleGraphFin.degree, erase, Ne.symm uv, uniquePort] using cut v u rev (Ne.symm uv) (List.finRange n)
  simp [SimpleGraphFin.degree, erase, hu,hv]

private def rotate {L : Nat} (a i : Fin L) : Fin L :=
  ⟨if a.val+i.val<L then a.val+i.val else a.val+i.val-L, by split <;> omega⟩

private theorem rotate_inj {L : Nat} (a : Fin L) : Function.Injective (rotate a) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [rotate] at he
  split at he <;> split at he <;> apply Fin.ext <;> omega

private theorem rotate_next {L : Nat} (a i : Fin L) : rotate a (next i) = next (rotate a i) := by
  apply Fin.ext
  simp only [rotate,next_val]
  grind

/-- A simple cycle whose closing edge is the specified undirected edge. -/
def HasCycleThroughEdge {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) (L : Nat) : Prop :=
  ∃ hl : 3≤L, ∃ c : Fin L → Fin n, Function.Injective c ∧
    (∀ i, G.adj (c i) (c (next i))=true) ∧
    onEdge u v (c ⟨L-1,by omega⟩) (c ⟨0,by omega⟩)

private theorem closeCycleCases {n L : Nat} (G : SimpleGraphFin n) (u v : Fin n) (e : G.adj u v = true)
    (hL : 4≤L) (cycle : (closeTwoPorts (erase G u v) u v).HasCycleOfLen L) :
    (erase G u v).HasCycleOfLen L ∨ HasCycleThroughEdge G u v (L-1) := by
  obtain ⟨hl,c,inj,edge⟩ := cycle
  let H := closeTwoPorts (erase G u v) u v
  change ∀ i, H.adj (c i) (c (next i))=true at edge
  by_cases hit : ∃ i, c i=0
  · right
    obtain ⟨a,ha⟩ := hit
    let f (i) := c (rotate a i)
    have fi : Function.Injective f := fun _ _ h => rotate_inj a (inj h)
    have fe (i) : H.adj (f i) (f (next i))=true := by simpa [f,rotate_next] using edge (rotate a i)
    let z : Fin L := ⟨0,by omega⟩
    let first : Fin L := ⟨1,by omega⟩
    let last : Fin L := ⟨L-1,by omega⟩
    have fz : f z=0 := by
      have rz : rotate a z=a := Fin.ext (by simp [rotate,z,a.isLt])
      exact (congrArg c rz).trans ha
    have nz : next z=first := Fin.ext (by change (0+1)%L=1; exact Nat.mod_eq_of_lt (by omega))
    have nl : next last=z := Fin.ext (by rw [next_val]; change (if L-1+1<L then L-1+1 else 0)=0; split <;> omega)
    let idx (i : Fin (L-1)) : Fin L := ⟨i.val+1,by omega⟩
    have old (i) : f (idx i) ≠ 0 := by
      intro same
      have bad := congrArg Fin.val (fi (same.trans fz.symm))
      change i.val+1=0 at bad
      omega
    let d (i : Fin (L-1)) := (f (idx i)).pred (old i)
    let start : Fin (L-1) := ⟨0,by omega⟩
    let finish : Fin (L-1) := ⟨L-1-1,by omega⟩
    have atStart : idx start=first := rfl
    have atEnd : idx finish=last := Fin.ext (by change L-1-1+1=L-1; omega)
    have di : Function.Injective d := by
      intro i j h
      have he := fi (show f (idx i)=f (idx j) by simpa [d] using congrArg Fin.succ h)
      have hv := congrArg Fin.val he
      apply Fin.ext
      change i.val+1=j.val+1 at hv
      omega
    have startAdj : H.adj 0 (d start).succ=true := by
      have he := fe z
      rw [fz,nz] at he
      simpa only [d,Fin.succ_pred,atStart] using he
    have endAdj : H.adj (d finish).succ 0=true := by
      have he := fe last
      rw [nl,fz] at he
      simpa only [d,Fin.succ_pred,atEnd] using he
    have hs : d start=u ∨ d start=v := by simpa [H,closeTwoPorts,portPair] using startAdj
    have ht : d finish=u ∨ d finish=v := by simpa [H,closeTwoPorts,portPair] using endAdj
    have diff : d finish ≠ d start := by
      intro h
      have hv := congrArg Fin.val (di h)
      change L-1-1=0 at hv
      omega
    have seam : onEdge u v (d finish) (d start) := by unfold onEdge; grind
    refine ⟨by omega,d,di,?_,seam⟩
    intro i
    by_cases hi : i.val+1 < L-1
    · have nm : idx (next i) = next (idx i) := by
        apply Fin.ext
        simp only [idx,next_val]
        split <;> split <;> omega
      have he : H.adj (d i).succ (d (next i)).succ=true := by
        simpa only [d,Fin.succ_pred,nm] using fe (idx i)
      exact erase_sub G u v _ _ he
    · have atLast : i=finish := Fin.ext (by change i.val=L-1-1; omega)
      have wrap : next i=start := Fin.ext (by rw [next_val]; simp [hi,start])
      rw [atLast] at wrap ⊢
      rw [wrap]
      rcases seam with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · simpa [h1,h2] using e
      · simpa [h1,h2] using (G.symm v u).trans e
  · left
    have old (i) : c i≠0 := fun he => hit ⟨i,he⟩
    let d (i) := (c i).pred (old i)
    refine ⟨hl,d,fun _ _ he => inj (by simpa [d] using congrArg Fin.succ he), ?_⟩
    intro i
    change (erase G u v).adj (d i) (d (next i))=true
    have he : H.adj (d i).succ (d (next i)).succ=true := by
      simpa only [d,Fin.succ_pred] using edge i
    exact he

end PortReduction

/-- Subdividing an edge that destroys every original dyadic cycle and belongs to no
    cycle one shorter than a dyadic length produces a one-port counterexample gadget. -/
theorem disproof_of_singleEdge_subdivision {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (e : G.adj u v = true) (minimum : ∀ a, 3≤G.degree a)
    (hit : ∀ k : Nat, 2≤k → ¬ (PortReduction.erase G u v).HasCycleOfLen (2^k))
    (noPredecessor : ∀ k : Nat, 2≤k → ¬ PortReduction.HasCycleThroughEdge G u v (2^k-1)) :
    ¬ ErdosGyarfasConjecture := by
  have uv : u ≠ v := by intro he; simp [he,G.loopless] at e
  apply disproof_of_onePort_avoiding_powers (PortReduction.closeTwoPorts (PortReduction.erase G u v) u v) 0
    (PortReduction.closeDegreeZero _ u v uv)
  · intro x hx
    induction x using Fin.cases with
    | zero => exact (hx rfl).elim
    | succ a => rw [PortReduction.closeDegreeSucc,PortReduction.erase_degree G u v a e]; exact minimum a
  · intro k hk hc
    have large : 4≤2^k := Nat.le_trans (by decide : 4≤2^2) (Nat.pow_le_pow_right (by decide) hk)
    rcases PortReduction.closeCycleCases G u v e large hc with avoided | shorter
    · exact hit _ hk avoided
    · exact noPredecessor _ hk shorter

end ErdosGyarfas.Counterexample

#print axioms ErdosGyarfas.Counterexample.gadget78_cubic
#print axioms ErdosGyarfas.Counterexample.gadget78_has_C32
#print axioms ErdosGyarfas.Counterexample.k4_cubic_and_C4
#print axioms ErdosGyarfas.Counterexample.k33_cubic_and_C4
#print axioms ErdosGyarfas.Counterexample.petersen_cubic_and_C8
#print axioms ErdosGyarfas.Counterexample.heawood_cubic_and_C8
#print axioms ErdosGyarfas.Counterexample.counterexample_of_bounded_exclusion
#print axioms ErdosGyarfas.Counterexample.hasCycleOfLen_iff_certificate
#print axioms ErdosGyarfas.Counterexample.matched_commuting_moves
#print axioms ErdosGyarfas.Counterexample.iGraph_subgraph_has_C4_or_C8
#print axioms ErdosGyarfas.Counterexample.MixedExpansion.ten_gadgets_force_C64
#print axioms ErdosGyarfas.Counterexample.PortParity.cubic_three_ports_monochrome
#print axioms ErdosGyarfas.Counterexample.PortParity.sameColorPort_closedWalk_parity
#print axioms ErdosGyarfas.Counterexample.PortParity.odd_crossings_exclude_power
#print axioms ErdosGyarfas.Counterexample.TutteCoxeter.octagons_are_cycles
#print axioms ErdosGyarfas.Counterexample.TutteCoxeter.missedSlots_correct
#print axioms ErdosGyarfas.Counterexample.TutteCoxeter.nineteen_le_largeCount
#print axioms ErdosGyarfas.Counterexample.Periodic.CubicTable.cubic
#print axioms ErdosGyarfas.Counterexample.Periodic.voltage_cubic
#print axioms ErdosGyarfas.Counterexample.Periodic.voltage_has_C128
#print axioms ErdosGyarfas.Counterexample.PortReduction.bridgeDouble_cycle_iff
#print axioms ErdosGyarfas.Counterexample.PortReduction.closeTwoPorts_even_cycle_iff
#print axioms ErdosGyarfas.Counterexample.disproof_of_onePort_avoiding_powers
#print axioms ErdosGyarfas.Counterexample.disproof_of_bipartite_twoPort_avoiding_powers
#print axioms ErdosGyarfas.Counterexample.disproof_of_singleEdge_subdivision
