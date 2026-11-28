import ErdosGyarfas.Problem

/-!
# Dyadic even subgraphs

`exists_evenSubgraph_pow_two` gives an even edge set of dyadic size under the
hypotheses of the Erdős–Gyárfás conjecture. `exists_evenSubgraph_dyadic_at_rank`
locates its size at one of two consecutive powers. The proof restricts the
available edges and imposes incidence and Hamming-weight equations on their
Boolean selection variables. `eight_even_edges_without_eight_cycle` exhibits
the distinction between total edge count and simple-cycle length.
-/

namespace ErdosGyarfas.Algebraic

variable {n : Nat}

/-- Adjacency bits above the diagonal, padded with zeroes elsewhere. An edge
has exactly one coordinate equal to `true`. -/
def edgeBits (G : SimpleGraphFin n) : List Bool :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => decide (u < v) && G.adj u v

def edgeCount (G : SimpleGraphFin n) : Nat := (edgeBits G).countP id

private theorem sumMap_add (s : List α) (f g : α → Nat) :
    (s.map (fun x => f x + g x)).sum = (s.map f).sum + (s.map g).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumMap_zero (s : List α) : (s.map (fun _ => 0 : α → Nat)).sum = 0 := by
  induction s <;> simp_all

private theorem sumMap_swap (s : List α) (t : List β) (f : α → β → Nat) :
    (s.map (fun a => (t.map (f a)).sum)).sum =
    (t.map (fun b => (s.map (fun a => f a b)).sum)).sum := by
  induction s with
  | nil => simp [sumMap_zero]
  | cons a s ih => simp only [List.map_cons, List.sum_cons, ih, sumMap_add]

private theorem countP_sumMap (s : List α) (p : α → Bool) :
    s.countP p = (s.map (fun a => (p a).toNat)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => cases h : p a <;> simp [h, ih, Bool.toNat, Nat.add_comm]

private def upperEntry (G : SimpleGraphFin n) (u v : Fin n) : Nat :=
  (decide (u < v) && G.adj u v).toNat

private theorem adj_split (G : SimpleGraphFin n) (u v : Fin n) :
    (G.adj u v).toNat = upperEntry G u v + upperEntry G v u := by
  rcases Nat.lt_trichotomy u.val v.val with h | h | h
  · have h₁ : u < v := h
    have h₂ : ¬ v < u := by omega
    simp [upperEntry, h₁, h₂]
  · have h₁ : u = v := Fin.ext h
    subst v
    simp [upperEntry, G.loopless]
  · have h₁ : v < u := h
    have h₂ : ¬ u < v := by omega
    simp [upperEntry, h₁, h₂, G.symm v u]

/-- Each undirected edge contributes once to each endpoint's degree. -/
theorem handshake (G : SimpleGraphFin n) :
    ((List.finRange n).map G.degree).sum = 2 * edgeCount G := by
  let vs := List.finRange n
  have row (u : Fin n) : G.degree u = (vs.map (upperEntry G u)).sum +
      (vs.map (fun v => upperEntry G v u)).sum := by
    simp only [SimpleGraphFin.degree, countP_sumMap, vs, adj_split, sumMap_add]
  have edges : edgeCount G = (vs.map (fun u => (vs.map (upperEntry G u)).sum)).sum := by
    unfold edgeCount edgeBits
    rw [List.countP_flatMap]
    simp only [Function.comp_def, countP_sumMap, List.map_map]
    rfl
  change (vs.map G.degree).sum = 2 * edgeCount G
  rw [show G.degree = _ from funext row, sumMap_add, edges]
  have flip := sumMap_swap vs vs (upperEntry G)
  change _ + _ = 2 * _
  omega

private theorem lower_sumMap (s : List α) (f : α → Nat) (d : Nat) (h : ∀ a, d ≤ f a) :
    d * s.length ≤ (s.map f).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ];
                   have := h a; omega

/-- The minimum-degree hypothesis supplies the edge budget for the binary incidence kernel. -/
theorem minDegree_edge_bound (G : SimpleGraphFin n) (d : Nat) (h : ∀ v, d ≤ G.degree v) :
    d * n ≤ 2 * edgeCount G := by
  simpa only [List.length_finRange, handshake] using lower_sumMap (List.finRange n) G.degree d h

/-- Addition of edge indicators over the binary field. -/
def xorGraph (G H : SimpleGraphFin n) : SimpleGraphFin n where
  adj u v := G.adj u v ^^ H.adj u v
  symm u v := by rw [G.symm u v, H.symm u v]
  loopless u := by simp [G.loopless, H.loopless]

/-- A subgraph supported on ambient edges with zero boundary modulo two. -/
def EvenSubgraph (ambient H : SimpleGraphFin n) : Prop :=
  (∀ u v, H.adj u v = true → ambient.adj u v = true) ∧ (∀ v, H.degree v % 2 = 0)

/-- Hamming distance plus twice the overlap equals the sum of the two row weights. -/
theorem xor_count_identity (s : List α) (p q : α → Bool) :
    s.countP (fun x => p x ^^ q x) + 2 * s.countP (fun x => p x && q x) =
    s.countP p + s.countP q := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases hp : p a <;> cases hq : q a <;> simp only [List.countP_cons, hp, hq] <;>
      simp at * <;> omega

theorem xor_degree_parity (G H : SimpleGraphFin n) (v : Fin n) :
    (xorGraph G H).degree v % 2 = (G.degree v + H.degree v) % 2 := by
  have := xor_count_identity (List.finRange n) (fun u => G.adj v u) (fun u => H.adj v u)
  simp only [SimpleGraphFin.degree, xorGraph]
  omega

theorem evenSubgraph_xor {G H K : SimpleGraphFin n} (h : EvenSubgraph G H)
    (k : EvenSubgraph G K) : EvenSubgraph G (xorGraph H K) := by
  constructor
  · intro u v huv
    cases hh : H.adj u v with
    | true => exact h.1 u v hh
    | false => apply k.1 u v; simpa [xorGraph, hh] using huv
  · intro v
    rw [xor_degree_parity, Nat.add_mod, h.2 v, k.2 v]

/-! ## Adjacency rows and four-cycles -/

/-- Overlap of two rows of the adjacency matrix, computed over the natural numbers. -/
def commonCount {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : Nat :=
  (List.finRange n).countP (fun x => G.adj u x && G.adj v x)

theorem hasCycleFour_of_commonCount {n : Nat} (G : SimpleGraphFin n) {u v : Fin n}
    (huv : u ≠ v) (h : 2 ≤ commonCount G u v) : G.HasCycleOfLen 4 := by
  let ns := (List.finRange n).filter (fun x => G.adj u x && G.adj v x)
  have hlen : 2 ≤ ns.length := by simpa [ns, commonCount, List.countP_eq_length_filter] using h
  let a := ns[0]'(by omega)
  let b := ns[1]'(by omega)
  have nd : ns.Nodup := (List.nodup_finRange n).filter _
  have hab : a ≠ b := fun he => by
    have : (0 : Nat) = 1 := nd.getElem_inj.mp he
    omega
  have good (x : Fin n) (hx : x ∈ ns) : G.adj u x = true ∧ G.adj v x = true :=
    Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
  obtain ⟨hua, hva⟩ := good a (List.getElem_mem ..)
  obtain ⟨hub, hvb⟩ := good b (List.getElem_mem ..)
  have adjNe {x y : Fin n} (hxy : G.adj x y = true) : x ≠ y := by
    rintro rfl
    simp [G.loopless] at hxy
  let vs := [u, a, v, b]
  have distinct : vs.Nodup := by
    simp [vs, huv, hab, adjNe hua, adjNe hub, (adjNe hva).symm, adjNe hvb]
  refine ⟨by decide, fun i => vs[i.val]'(by simp [vs]), ?_, ?_⟩
  · intro i j e
    exact Fin.ext (distinct.getElem_inj.mp e)
  · rintro ⟨i, hi⟩
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases4 with rfl | rfl | rfl | rfl
    · exact hua
    · exact (G.symm a v).trans hva
    · exact hvb
    · simpa [vs] using (G.symm b u).trans hub

/-- A simple four-cycle is equivalent to two distinct rows meeting in two columns. -/
theorem hasCycleFour_iff_commonCount {n : Nat} (G : SimpleGraphFin n) :
    G.HasCycleOfLen 4 ↔ ∃ u v : Fin n, u ≠ v ∧ 2 ≤ commonCount G u v := by
  constructor
  · rintro ⟨_, c, inj, adj⟩
    refine ⟨c 0, c 2, fun he => (by decide : (0 : Fin 4) ≠ 2) (inj he), ?_⟩
    let ns := (List.finRange n).filter (fun x => G.adj (c 0) x && G.adj (c 2) x)
    have odd1 : c 1 ∈ ns := List.mem_filter.mpr ⟨List.mem_finRange _, Bool.and_eq_true_iff.mpr
      ⟨adj 0, (G.symm (c 2) (c 1)).trans (adj 1)⟩⟩
    have odd3 : c 3 ∈ ns := List.mem_filter.mpr ⟨List.mem_finRange _, Bool.and_eq_true_iff.mpr
      ⟨(G.symm (c 0) (c 3)).trans (adj 3), adj 2⟩⟩
    have ne13 : c 1 ≠ c 3 := fun he => (by decide : (1 : Fin 4) ≠ 3) (inj he)
    have : 2 ≤ ns.length := by
      cases hn : ns with
      | nil => simp_all
      | cons x xs =>
        cases hx : xs with
        | nil => simp_all
        | cons y ys => simp
    simpa [ns, commonCount, List.countP_eq_length_filter] using this
  · rintro ⟨u, v, huv, h⟩
    exact hasCycleFour_of_commonCount G huv h

/-- The Hamming distances between adjacency rows detect exactly the four-cycles. -/
theorem hasCycleFour_iff_rowDistance (G : SimpleGraphFin n) :
    G.HasCycleOfLen 4 ↔ ∃ u v : Fin n, u ≠ v ∧
      (List.finRange n).countP (fun x => G.adj u x ^^ G.adj v x) + 4 ≤ G.degree u + G.degree v := by
  rw [hasCycleFour_iff_commonCount]
  have rows (u v : Fin n) :
      (List.finRange n).countP (fun x => G.adj u x ^^ G.adj v x) + 2 * commonCount G u v =
      G.degree u + G.degree v := xor_count_identity _ (fun x => G.adj u x) (fun x => G.adj v x)
  constructor <;> rintro ⟨u, v, huv, h⟩ <;> refine ⟨u, v, huv, ?_⟩ <;> have := rows u v <;> omega

/-! ## Elementary symmetric polynomials and binary digits -/

/-- The elementary symmetric polynomial of degree `t`, evaluated on Boolean
coordinates over the binary field. The two terms omit or include the head. -/
def elementary : List Bool → Nat → Bool
  | [], t => t == 0
  | _ :: _, 0 => true
  | b :: bs, t+1 => elementary bs (t+1) ^^ (b && elementary bs t)

private def pascal : Nat → Nat → Bool
  | 0, t => t == 0
  | _+1, 0 => true
  | w+1, t+1 => pascal w (t+1) ^^ pascal w t

private theorem pascal_zero (w : Nat) : pascal w 0 = true := by cases w <;> rfl

private theorem elementary_pascal (bs : List Bool) (t : Nat) :
    elementary bs t = pascal (bs.countP id) t := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => cases b <;> cases t <;> simp [elementary, ih, pascal, pascal_zero]

private theorem pascal_two_steps (w t : Nat) :
    pascal (w+2) (t+2) = (pascal w (t+2) ^^ pascal w t) := by
  change ((pascal w (t+2) ^^ pascal w (t+1)) ^^ (pascal w (t+1) ^^ pascal w t)) = _
  cases pascal w (t+2) <;> cases pascal w (t+1) <;> cases pascal w t <;> rfl

private theorem pascal_double (w t : Nat) :
    pascal (2*w) (2*t) = pascal w t ∧ pascal (2*w) (2*t+1) = false := by
  induction w generalizing t with
  | zero => cases t <;> simp [pascal, Nat.mul_succ]
  | succ w ih =>
    rw [Nat.mul_succ]
    cases t with
    | zero =>
      have h := (ih 0).2
      simp only [Nat.mul_zero, Nat.zero_add] at h ⊢
      simp [pascal, h, pascal_zero]
    | succ t =>
      rw [Nat.mul_succ, pascal_two_steps,
        show 2*t+2+1 = (2*t+1)+2 by omega, pascal_two_steps,
        show 2*t+2 = 2*(t+1) by omega, show 2*t+1+2 = 2*(t+1)+1 by omega]
      simp [ih, pascal]

private theorem pascal_double_degree (w t : Nat) :
    pascal w (2*t) = pascal (w/2) t := by
  have h := pascal_double (w/2) t
  by_cases p : w % 2 = 0
  · conv => lhs; rw [show w = 2*(w/2) by omega]
    exact h.1
  · conv => lhs; rw [show w = 2*(w/2)+1 by omega]
    cases t with
    | zero => simp [pascal_zero]
    | succ t =>
      rw [show 2*(t+1) = (2*t+1)+1 by omega, pascal,
        show 2*t+1+1 = 2*(t+1) by omega, h.1, (pascal_double (w/2) t).2]
      simp

private theorem pascal_one (w : Nat) : pascal w 1 = w.testBit 0 := by
  by_cases p : w % 2 = 0
  · rw [Nat.testBit_zero]; simp [p]
    conv => lhs; rw [show w = 2*(w/2) by omega]
    exact (pascal_double (w/2) 0).2
  · rw [Nat.testBit_zero]; simp [show w % 2 = 1 by omega]
    conv => lhs; rw [show w = 2*(w/2)+1 by omega]
    rw [pascal, pascal_zero, (show pascal (2*(w/2)) 1 = false from (pascal_double (w/2) 0).2)]
    rfl

/-- The coefficient of degree `2^j` reads bit `j` of the Hamming weight. -/
theorem elementary_pow_two (bits : List Bool) (j : Nat) :
    elementary bits (2^j) = (bits.countP id).testBit j := by
  rw [elementary_pascal]
  generalize bits.countP id = w
  induction j generalizing w with
  | zero => exact pascal_one w
  | succ j ih => rw [Nat.pow_succ, Nat.mul_comm, pascal_double_degree, Nat.testBit_succ, ih]

/-- The polynomial equations test the exact edge count of a graph. -/
theorem edgeCount_eq_pow_iff (G : SimpleGraphFin n) (k : Nat) :
    edgeCount G = 2^k ↔ ∀ j, elementary (edgeBits G) (2^j) = decide (k = j) := by
  simp only [elementary_pow_two, ← Nat.testBit_two_pow]
  exact ⟨fun h j => congrArg (fun m : Nat => m.testBit j) h, Nat.eq_of_testBit_eq⟩

/-- Test the `k` low bits of a word's weight against a prescribed residue. -/
def residueTest (bits : List Bool) (r : Nat) : Nat → Bool
  | 0 => true
  | j+1 => residueTest bits r j && (elementary bits (2^j) == r.testBit j)

private theorem residueTest_bits (bits : List Bool) (r k : Nat) :
    residueTest bits r k = true ↔ ∀ j < k, (bits.countP id).testBit j = r.testBit j := by
  induction k with
  | zero => simp [residueTest]
  | succ k ih =>
    simp only [residueTest, Bool.and_eq_true, beq_iff_eq, elementary_pow_two, ih]
    constructor
    · rintro ⟨lower, last⟩ j hj
      by_cases h : j = k
      · simpa [h] using last
      · exact lower j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h k (by omega)⟩

theorem residueTest_iff (bits : List Bool) (r k : Nat) :
    residueTest bits r k = true ↔ (bits.countP id) % 2^k = r % 2^k := by
  rw [residueTest_bits]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k <;> simp [Nat.testBit_mod_two_pow, hj, h]
  · intro h j hj
    have e := congrArg (fun m : Nat => m.testBit j) h
    simpa [Nat.testBit_mod_two_pow, hj] using e

/-! ## Boolean degree and weight congruences -/

/-- The binary sum of functions each supported on at most `d` input coordinates.
This describes Boolean functions of algebraic degree at most `d`. -/
inductive LowDegree {n : Nat} (d : Nat) : ((Fin n → Bool) → Bool) → Prop where
  | term {f : (Fin n → Bool) → Bool} (s : List (Fin n)) (bound : s.length ≤ d)
      (depends : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y) : LowDegree d f
  | xor {f g} : LowDegree d f → LowDegree d g → LowDegree d (fun x => f x ^^ g x)

theorem lowDegree_const {n : Nat} (b : Bool) :
    LowDegree 0 (fun _ : Fin n → Bool => b) :=
  .term [] (by simp) (by intros; rfl)

theorem lowDegree_coord {n : Nat} (i : Fin n) : LowDegree 1 (fun x => x i) :=
  .term [i] (by simp) (fun x y h => h i (by simp))

theorem lowDegree_mono {n d e : Nat} {f : (Fin n → Bool) → Bool}
    (h : LowDegree d f) (le : d ≤ e) : LowDegree e f := by
  induction h with
  | term s b p => exact .term s (Nat.le_trans b le) p
  | xor _ _ ih₁ ih₂ => exact .xor ih₁ ih₂

theorem lowDegree_xor {n d : Nat} {f g : (Fin n → Bool) → Bool}
    (hf : LowDegree d f) (hg : LowDegree d g) : LowDegree d (fun x => f x ^^ g x) :=
  .xor hf hg

private theorem and_xor_left (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem and_xor_right (a b c : Bool) : (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lowDegree_and {n d e : Nat} {f g : (Fin n → Bool) → Bool}
    (hf : LowDegree d f) (hg : LowDegree e g) : LowDegree (d+e) (fun x => f x && g x) := by
  induction hf with
  | @term f s bs ps =>
    induction hg with
    | term t bt pt =>
      apply LowDegree.term (s++t) (by simp; omega)
      intro x y h
      rw [ps x y (fun j hj => h j (List.mem_append_left t hj)),
          pt x y (fun j hj => h j (List.mem_append_right s hj))]
    | xor _ _ ih₁ ih₂ => simpa only [and_xor_right] using LowDegree.xor ih₁ ih₂
  | xor _ _ ih₁ ih₂ => simpa only [and_xor_left] using LowDegree.xor ih₁ ih₂

/-- XOR of all function values on a Boolean cube. -/
def cubeParity : {n : Nat} → ((Fin n → Bool) → Bool) → Bool
  | 0, f => f Fin.elim0
  | n+1, f => @cubeParity n (fun x => f (Fin.cases false x)) ^^
               @cubeParity n (fun x => f (Fin.cases true x))

private theorem cubeParity_xor {n} (f g : (Fin n → Bool) → Bool) :
    cubeParity (fun x => f x ^^ g x) = (cubeParity f ^^ cubeParity g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeParity]
    rw [ih (fun x => f (Fin.cases false x)) (fun x => g (Fin.cases false x)),
        ih (fun x => f (Fin.cases true x)) (fun x => g (Fin.cases true x))]
    generalize cubeParity (fun x => f (Fin.cases false x)) = a
    generalize cubeParity (fun x => f (Fin.cases true x)) = b
    generalize cubeParity (fun x => g (Fin.cases false x)) = c
    generalize cubeParity (fun x => g (Fin.cases true x)) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem cubeParity_independent {n} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (indep : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) : cubeParity f = false := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have eq : (fun x => f (Fin.cases false x)) = (fun x => f (Fin.cases true x)) := by
        funext x
        apply indep
        intro j hj
        cases j using Fin.cases with
        | zero => exact False.elim (hj rfl)
        | succ j => rfl
      simp [cubeParity, eq]
    | succ i =>
      have step (b : Bool) : cubeParity (fun x => f (Fin.cases b x)) = false := by
        apply ih _ i
        intro x y h
        apply indep
        intro j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact h j (fun heq => hj (congrArg Fin.succ heq))
      simp [cubeParity, step]

/-- A function of degree below the cube dimension takes the value `true`
an even number of times. -/
theorem lowDegree_parity_zero {n d} {f : (Fin n → Bool) → Bool}
    (hf : LowDegree d f) (hd : d < n) : cubeParity f = false := by
  induction hf with
  | term s bound depends =>
    have missing : ∃ i : Fin n, i ∉ s := by
      apply Classical.byContradiction
      intro h
      have hs : List.finRange n ⊆ s := by
        intro i _
        exact Classical.byContradiction (fun hi => h ⟨i,hi⟩)
      have := (List.nodup_finRange n).length_le_of_subset hs
      simp only [List.length_finRange] at this
      omega
    obtain ⟨i,hi⟩ := missing
    apply cubeParity_independent _ i
    intro x y h
    exact depends x y (fun j hj => h j (fun eq => hi (eq ▸ hj)))
  | xor _ _ ih₁ ih₂ => simp [cubeParity_xor, ih₁, ih₂]

private theorem cubeParity_false (n : Nat) : cubeParity (fun _ : Fin n → Bool => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeParity, ih]

private theorem cubeParity_singleton {n} (a : Fin n → Bool) :
    cubeParity (fun x => decide (∀ i, x i = a i)) = true := by
  induction n with
  | zero => simp [cubeParity]
  | succ n ih =>
    have slice (b : Bool) (x : Fin n → Bool) :
        (∀ i, Fin.cases b x i = a i) ↔ b = a 0 ∧ ∀ i, x i = a i.succ := by
      constructor
      · intro h; exact ⟨h 0, fun i => h i.succ⟩
      · intro ⟨h, ht⟩ i
        cases i using Fin.cases with
        | zero => exact h
        | succ i => exact ht i
    cases h : a 0 <;> simp [cubeParity, slice, h, ih, cubeParity_false]

/-- If a low-degree indicator contains the origin, it contains another point. -/
theorem lowDegree_second_point {n d} {f : (Fin n → Bool) → Bool}
    (hf : LowDegree d f) (hd : d < n) (origin : f (fun _ => false) = true) :
    ∃ x, x ≠ (fun _ => false) ∧ f x = true := by
  apply Classical.byContradiction
  intro noOther
  have singleton : f = fun x => decide (∀ i, x i = false) := by
    funext x
    by_cases h : ∀ i, x i = false
    · simpa [h, funext h] using origin
    · simp only [decide_eq_false h]
      cases hx : f x with
      | false => rfl
      | true => exact False.elim (noOther ⟨x, fun heq => h (fun i => congrFun heq i), hx⟩)
  have h := lowDegree_parity_zero hf hd
  rw [singleton, cubeParity_singleton (fun _ => false)] at h
  contradiction

/-- Substituting affine binary forms into the elementary symmetric polynomial
preserves its degree bound. -/
theorem lowDegree_elementary {d : Nat} (forms : List ((Fin d → Bool) → Bool))
    (affine : ∀ f ∈ forms, LowDegree 1 f) (t : Nat) :
    LowDegree t (fun x => elementary (forms.map (fun f => f x)) t) := by
  induction forms generalizing t with
  | nil => exact lowDegree_mono (lowDegree_const (t == 0)) (Nat.zero_le t)
  | cons f fs ih =>
    have hf := affine f List.mem_cons_self
    have tail := ih (fun g hg => affine g (List.mem_cons_of_mem f hg))
    cases t with
    | zero => exact lowDegree_const true
    | succ t =>
      apply lowDegree_xor (tail (t+1))
      simpa only [Nat.add_comm 1 t] using lowDegree_and hf (tail t)

private theorem lowDegree_matchBit {d t : Nat} {f : (Fin d → Bool) → Bool}
    (hf : LowDegree t f) (b : Bool) : LowDegree t (fun x => f x == b) := by
  cases b with
  | true => simpa using hf
  | false =>
    have h := lowDegree_xor hf (lowDegree_mono (lowDegree_const true) (Nat.zero_le t))
    simpa using h

/-- The indicator of any weight residue modulo `2^k` has degree at most `2^k-1`. -/
theorem lowDegree_residueTest {d : Nat} (forms : List ((Fin d → Bool) → Bool))
    (affine : ∀ f ∈ forms, LowDegree 1 f) (r k : Nat) :
    LowDegree (2^k-1) (fun x => residueTest (forms.map (fun f => f x)) r k) := by
  induction k with
  | zero => exact lowDegree_const true
  | succ k ih =>
    have hp : 0 < 2^k := Nat.two_pow_pos _
    have bound : 2^k - 1 + 2^k = 2^(k+1) - 1 := by rw [Nat.pow_succ]; omega
    rw [← bound]
    exact lowDegree_and ih (lowDegree_matchBit (lowDegree_elementary forms affine (2^k)) (r.testBit k))

private theorem lowDegree_equalResidue {d : Nat} (forms : List ((Fin d → Bool) → Bool))
    (affine : ∀ f ∈ forms, LowDegree 1 f) (r k : Nat) :
    LowDegree (2^k-1) (fun x => decide (((forms.map (fun f => f x)).countP id) % 2^k = r % 2^k)) := by
  have eq (x : Fin d → Bool) :
      decide (((forms.map (fun f => f x)).countP id) % 2^k = r % 2^k) =
      residueTest (forms.map (fun f => f x)) r k := by
    apply Bool.eq_iff_iff.mpr
    simp [residueTest_iff]
  simp only [eq]
  exact lowDegree_residueTest forms affine r k

/-- Binary Chevalley–Warning for the Hamming weight of an affine code family. -/
theorem weight_residue_parity {d : Nat} (forms : List ((Fin d → Bool) → Bool))
    (affine : ∀ f ∈ forms, LowDegree 1 f) (r k : Nat) (dim : 2^k ≤ d) :
    cubeParity (fun x => decide (((forms.map (fun f => f x)).countP id) % 2^k = r % 2^k)) = false := by
  exact lowDegree_parity_zero (lowDegree_equalResidue forms affine r k)
    (by have := Nat.two_pow_pos k; omega)

/-- Some non-origin message has the same weight residue as the origin. -/
theorem exists_nonzero_weight_residue {d : Nat} (forms : List ((Fin d → Bool) → Bool))
    (affine : ∀ f ∈ forms, LowDegree 1 f) (r k : Nat) (dim : 2^k ≤ d)
    (origin : ((forms.map (fun f => f (fun _ => false))).countP id) % 2^k = r % 2^k) :
    ∃ x, x ≠ (fun _ => false) ∧ ((forms.map (fun f => f x)).countP id) % 2^k = r % 2^k := by
  obtain ⟨x, hx, hr⟩ := lowDegree_second_point (lowDegree_residueTest forms affine r k)
    (by have := Nat.two_pow_pos k; omega) ((residueTest_iff _ _ _).mpr origin)
  exact ⟨x, hx, (residueTest_iff _ _ _).mp hr⟩

private theorem small_multiple {q w : Nat} (hw : 0 < w) (hcap : w < 3*q)
    (hd : w % q = 0) : w = q ∨ w = 2*q := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hd
  have hlow : 0 < t := by cases t <;> simp_all
  have hhigh : t < 3 := by
    have hlt : q*t < q*3 := by simpa [ht, Nat.mul_comm 3 q] using hcap
    exact Nat.lt_of_mul_lt_mul_left hlt
  rcases (show t = 1 ∨ t = 2 by omega) with h | h <;> simp [ht, h, Nat.mul_comm]

/-- A family of even subgraphs with affine edge indicators, nonzero weight away
from the origin, and a strict weight cap yields a dyadic even subgraph. -/
theorem exists_evenSubgraph_dyadic_of_family {d : Nat} (G : SimpleGraphFin n)
    (H : (Fin d → Bool) → SimpleGraphFin n) (k : Nat) (dim : 2^k ≤ d)
    (even : ∀ x, EvenSubgraph G (H x))
    (affine : ∀ u v, LowDegree 1 (fun x => (H x).adj u v))
    (origin : edgeCount (H (fun _ => false)) = 0)
    (positive : ∀ x, x ≠ (fun _ => false) → 0 < edgeCount (H x))
    (cap : ∀ x, edgeCount (H x) < 3 * 2^k) :
    ∃ K, EvenSubgraph G K ∧ (edgeCount K = 2^k ∨ edgeCount K = 2^(k+1)) := by
  let forms := (List.finRange n).flatMap (fun u => (List.finRange n).map
    (fun v (x : Fin d → Bool) => decide (u < v) && (H x).adj u v))
  have bits (x : Fin d → Bool) : forms.map (fun f => f x) = edgeBits (H x) := by
    simp [forms, edgeBits, List.map_flatMap, List.map_map, Function.comp_def]
  have lin : ∀ f ∈ forms, LowDegree 1 f := by
    intro f hf
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    exact lowDegree_and (lowDegree_const _) (affine u v)
  have zero : ((forms.map (fun f => f (fun _ => false))).countP id) % 2^k = 0 % 2^k := by
    rw [bits, ← edgeCount, origin]
  obtain ⟨x, hx, hr⟩ := exists_nonzero_weight_residue forms lin 0 k dim zero
  rw [bits, ← edgeCount, Nat.zero_mod] at hr
  refine ⟨H x, even x, ?_⟩
  simpa only [Nat.pow_succ, Nat.mul_comm (2^k) 2] using small_multiple (positive x hx) (cap x) hr

/-! ## A deletion criterion for simple cycles -/

/-- Whether deleting a vertex preserves this cyclic word. -/
def avoidsVertex {n L : Nat} (w : Fin L → Fin n) (v : Fin n) : Bool :=
  !((List.finRange L).map w).contains v

private theorem omitted_of_collision {n L : Nat} (w : Fin L → Fin n)
    (h : ¬ Function.Injective w) :
    n + 1 - L ≤ (List.finRange n).countP (avoidsVertex w) := by
  classical
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, w i = w j ∧ i ≠ j := by
    apply Classical.byContradiction
    intro hc
    apply h
    intro i j he
    exact Classical.byContradiction fun hn => hc ⟨i, j, he, hn⟩
  let visited := ((List.finRange L).map w).contains
  let vs := (List.finRange n).filter visited
  have distinct : vs.Nodup := (List.nodup_finRange n).filter _
  have sub : vs ⊆ ((List.finRange L).erase i).map w := by
    intro v hv
    have hv' : v ∈ (List.finRange L).map w := by
      simpa [vs, visited] using (List.mem_filter.mp hv).2
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv'
    rcases Classical.em (a = i) with rfl | han
    · exact List.mem_map.mpr ⟨j, (List.mem_erase_of_ne hne.symm).mpr (List.mem_finRange j), hij.symm⟩
    · exact List.mem_map.mpr ⟨a, (List.mem_erase_of_ne han).mpr (List.mem_finRange a), rfl⟩
  have hl := distinct.length_le_of_subset sub
  simp [List.mem_finRange] at hl
  have hp := List.length_eq_countP_add_countP (l := List.finRange n) visited
  change n + 1 - L ≤ (List.finRange n).countP (fun x => !visited x)
  change ((List.finRange n).filter visited).length ≤ L - 1 at hl
  rw [← List.countP_eq_length_filter] at hl
  simp only [List.length_finRange] at hp
  have comp : (fun a => decide (¬ visited a = true)) = (fun a => !visited a) := by
    funext a
    cases visited a <;> rfl
  rw [comp] at hp
  have : 0 < L := Nat.zero_lt_of_lt i.isLt
  omega

private theorem omitted_walks_bound {n L : Nat} (walks : List (Fin L → Fin n))
    (hn : ∀ w ∈ walks, ¬ Function.Injective w) :
    (n + 1 - L) * walks.length ≤
    ((List.finRange n).map (fun v => walks.countP (fun w => avoidsVertex w v))).sum := by
  induction walks with
  | nil => simp
  | cons w ws ih =>
    have hw := omitted_of_collision w (hn w (by simp))
    have hws := ih (fun a ha => hn a (by simp [ha]))
    simp only [List.length_cons, Nat.mul_succ, List.countP_cons] at *
    have split : (fun v => ws.countP (fun z => avoidsVertex z v) + (if avoidsVertex w v then 1 else 0)) =
        (fun v => ws.countP (fun z => avoidsVertex z v) + (avoidsVertex w v).toNat) := by
      funext v
      cases avoidsVertex w v <;> rfl
    rw [split, sumMap_add, ← countP_sumMap]
    omega

/-- A strict vertex-deletion moment bound among closed length-L words certifies a simple cycle. -/
theorem hasCycle_of_deletion_count {n L : Nat} (G : SimpleGraphFin n) (hl : 3 ≤ L)
    (walks : List (Fin L → Fin n))
    (adjacent : ∀ w ∈ walks, ∀ i : Fin L,
      G.adj (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true)
    (moment : ((List.finRange n).map (fun v => walks.countP (fun w => avoidsVertex w v))).sum <
      (n + 1 - L) * walks.length) : G.HasCycleOfLen L := by
  apply Classical.byContradiction
  intro h
  exact Nat.not_le_of_lt moment (omitted_walks_bound walks
    (fun w hw hInj => h ⟨hl, w, hInj, adjacent w hw⟩))

/-! ## Edge lists and selections with at most two odd vertices -/

/-- Incidences at `v` in a list of loopless undirected edges. -/
def edgeDegree {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) : Nat :=
  edges.countP fun e => decide (e.1 = v ∨ e.2 = v)

/-- Repeatedly transfer a nonempty even part from the residual list until
fewer than `n` edges remain. The permutation records every edge occurrence. -/
theorem large_even_partition {n : Nat} (edges : List (Fin n × Fin n))
    (kernel : ∀ t : List (Fin n × Fin n), t ⊆ edges → n ≤ t.length →
      ∃ a b, t.Perm (a ++ b) ∧ a ≠ [] ∧ ∀ v, edgeDegree a v % 2 = 0) :
    ∃ y r, edges.Perm (y ++ r) ∧ (∀ v, edgeDegree y v % 2 = 0) ∧
      r.length < n ∧ edges.length - (n-1) ≤ y.length := by
  have decompose (k : Nat) (t : List (Fin n × Fin n)) (len : t.length = k)
      (sub : t ⊆ edges) :
      ∃ y r, t.Perm (y ++ r) ∧ (∀ v, edgeDegree y v % 2 = 0) ∧ r.length < n := by
    induction k using Nat.strongRecOn generalizing t with
    | ind k ih =>
      by_cases lt : t.length < n
      · exact ⟨[], t, by simp, by simp [edgeDegree], lt⟩
      · obtain ⟨a, b, part, ne, ha⟩ := kernel t sub (by omega)
        have lenAB := part.length_eq
        simp only [List.length_append] at lenAB
        have positive : 0 < a.length := List.length_pos_iff.mpr ne
        have subB : b ⊆ edges := by
          intro e he
          exact sub (part.mem_iff.mpr (List.mem_append_right a he))
        obtain ⟨y, r, pr, hy, hr⟩ := ih b.length (by omega) b rfl subB
        refine ⟨a ++ y, r, ?_, ?_, hr⟩
        · simpa only [List.append_assoc] using part.trans (pr.append_left a)
        · intro v
          have hadd : edgeDegree (a++y) v = edgeDegree a v + edgeDegree y v := by
            simp [edgeDegree]
          rw [hadd, Nat.add_mod, ha v, hy v]
  obtain ⟨y,r,part,hy,hr⟩ := decompose edges.length edges rfl (fun _ h => h)
  have len := part.length_eq
  simp only [List.length_append] at len
  exact ⟨y,r,part,hy,hr,by omega⟩

/-- An upper bound on the number of selected edges, obtained by rounding each
vertex degree down to an even number. -/
def edgeCapacity {n : Nat} (es : List (Fin n × Fin n)) : Nat :=
  ((List.finRange n).map (fun v => edgeDegree es v / 2)).sum

private def vertexPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map (Prod.mk u)

/-- The actual edges, oriented from smaller to larger endpoint. -/
def edgeList (G : SimpleGraphFin n) : List (Fin n × Fin n) :=
  (vertexPairs n).filter (fun e => decide (e.1 < e.2) && G.adj e.1 e.2)

@[simp] theorem mem_edgeList {G : SimpleGraphFin n} {u v : Fin n} :
    (u, v) ∈ edgeList G ↔ u < v ∧ G.adj u v = true := by
  have hp : (u, v) ∈ vertexPairs n :=
    List.mem_flatMap.mpr ⟨u, List.mem_finRange _, List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩⟩
  simp [edgeList, hp]

theorem edgeList_nodup (G : SimpleGraphFin n) : (edgeList G).Nodup := by
  apply List.Pairwise.filter
  change List.Pairwise (· ≠ ·) ((List.finRange n).flatMap _)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun h e => h (congrArg Prod.snd e))
  · apply (List.nodup_finRange n).imp
    intro u v huv a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact fun h => huv (congrArg Prod.fst h)

theorem edgeList_length (G : SimpleGraphFin n) : (edgeList G).length = edgeCount G := by
  let p := fun e : Fin n × Fin n => decide (e.1 < e.2) && G.adj e.1 e.2
  have bits : edgeBits G = (vertexPairs n).map p := by
    simp [edgeBits, vertexPairs, List.map_flatMap, List.map_map, Function.comp_def, p]
  change ((vertexPairs n).filter p).length = (edgeBits G).countP id
  rw [← List.countP_eq_length_filter, bits, List.countP_map]
  rfl

/-- Build an undirected simple graph, ignoring loops and duplicate entries. -/
def fromEdgeList (l : List (Fin n × Fin n)) : SimpleGraphFin n where
  adj u v := decide (u ≠ v ∧ ((u, v) ∈ l ∨ (v, u) ∈ l))
  symm u v := by simp [ne_comm, or_comm]
  loopless u := by simp

@[simp] theorem fromEdgeList_adj {l : List (Fin n × Fin n)} {u v : Fin n} :
    (fromEdgeList l).adj u v = true ↔ u ≠ v ∧ ((u, v) ∈ l ∨ (v, u) ∈ l) := by
  simp [fromEdgeList]

theorem fromEdgeList_supported {G : SimpleGraphFin n} {l : List (Fin n × Fin n)}
    (h : l ⊆ edgeList G) : ∀ u v, (fromEdgeList l).adj u v = true → G.adj u v = true := by
  intro u v huv
  rcases (fromEdgeList_adj.mp huv).2 with a | a
  · exact (mem_edgeList.mp (h a)).2
  · exact (G.symm u v).trans (mem_edgeList.mp (h a)).2

theorem edgeCount_fromEdgeList {l : List (Fin n × Fin n)} (hn : l.Nodup)
    (hc : ∀ e ∈ l, e.1 < e.2) : edgeCount (fromEdgeList l) = l.length := by
  rw [← edgeList_length]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (edgeList_nodup _) hn).mpr
  rintro ⟨u, v⟩
  rw [mem_edgeList, fromEdgeList_adj]
  constructor
  · rintro ⟨huv, _, hm | hm⟩
    · exact hm
    · have : v < u := hc _ hm
      omega
  · intro hm
    have huv : u < v := hc _ hm
    exact ⟨huv, by omega, Or.inl hm⟩

/-- A vertex degree is the number of selected canonical edges incident with it. -/
theorem degree_fromEdgeList {l : List (Fin n × Fin n)} (hn : l.Nodup)
    (hc : ∀ e ∈ l, e.1 < e.2) (v : Fin n) :
    (fromEdgeList l).degree v = l.countP (fun e => decide (e.1 = v ∨ e.2 = v)) := by
  let ns := (List.finRange n).filter ((fromEdgeList l).adj v)
  let inc := l.filter (fun e => decide (e.1 = v ∨ e.2 = v))
  let edge := fun x : Fin n => if v < x then (v, x) else (x, v)
  have inj : Function.Injective edge := by
    intro x y eq
    by_cases hx : v < x <;> by_cases hy : v < y <;> simp_all [edge]
  have dn : (ns.map edge).Nodup := by
    apply List.pairwise_map.mpr
    have nd : ns.Nodup := (List.nodup_finRange n).filter _
    exact nd.imp (fun h he => h (inj he))
  have di : inc.Nodup := hn.filter _
  have eqLen : (ns.map edge).length = inc.length := by
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup dn di).mpr
    rintro ⟨a, b⟩
    constructor
    · intro he
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp he
      have adj := fromEdgeList_adj.mp (List.mem_filter.mp hx).2
      by_cases hlt : v < x
      · have eq : (v, x) = (a, b) := by simpa [edge, hlt] using ex
        have mem : (v, x) ∈ l := adj.2.resolve_right (fun h => by have : x < v := hc _ h; omega)
        simp [inc, ← eq, mem]
      · have eq : (x, v) = (a, b) := by simpa [edge, hlt] using ex
        have mem : (x, v) ∈ l := adj.2.resolve_left (fun h => hlt (hc _ h))
        simp [inc, ← eq, mem]
    · intro he
      obtain ⟨mem, hit⟩ := List.mem_filter.mp he
      have alt : a = v ∨ b = v := of_decide_eq_true hit
      have hab : a < b := hc _ mem
      rcases alt with rfl | rfl
      · apply List.mem_map.mpr
        refine ⟨b, List.mem_filter.mpr ⟨List.mem_finRange _, fromEdgeList_adj.mpr ⟨by omega, Or.inl mem⟩⟩, ?_⟩
        simp [edge, hab]
      · apply List.mem_map.mpr
        refine ⟨a, List.mem_filter.mpr ⟨List.mem_finRange _, fromEdgeList_adj.mpr ⟨by omega, Or.inr mem⟩⟩, ?_⟩
        simp [edge, show ¬ b < a by omega]
  simpa [SimpleGraphFin.degree, ns, inc, List.countP_eq_length_filter] using eqLen

private def oddVertices {n} (edges : List (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (edgeDegree edges v % 2 = 1))

private theorem oddVertices_cover {n} {es : List (Fin n × Fin n)} (cover : List (Fin n))
    (covers : ∀ v, edgeDegree es v % 2 = 1 → v ∈ cover) :
    (oddVertices es).length ≤ cover.length := by
  have hd : (oddVertices es).Nodup := (List.nodup_finRange n).filter _
  apply hd.length_le_of_subset
  intro v hv
  apply covers
  simpa [oddVertices] using (List.mem_filter.mp hv).2

private theorem peelDegree {n} {es rs : List (Fin n × Fin n)} {e}
    (hp : es.Perm (e :: rs)) (v : Fin n) :
    edgeDegree es v = edgeDegree rs v + (if e.1 = v ∨ e.2 = v then 1 else 0) := by
  unfold edgeDegree
  rw [hp.countP_eq, List.countP_cons]
  simp only [decide_eq_true_eq]

private theorem peel_boundary {n} (es : List (Fin n × Fin n)) (hn : 0 < es.length)
    (ho : (oddVertices es).length ≤ 2) :
    ∃ e rs, es.Perm (e :: rs) ∧ (oddVertices rs).length ≤ 2 := by
  classical
  by_cases odd : ∃ a, edgeDegree es a % 2 = 1
  · obtain ⟨a, ha⟩ := odd
    have pos : 0 < edgeDegree es a := by omega
    obtain ⟨e, he, hinc⟩ := List.countP_pos_iff.mp pos
    have hinc' : e.1 = a ∨ e.2 = a := of_decide_eq_true hinc
    obtain ⟨s, t, hes⟩ := List.append_of_mem he
    let rs := s ++ t
    have hp : es.Perm (e :: rs) := hes ▸ List.perm_middle
    let b := if e.1 = a then e.2 else e.1
    have ends (v : Fin n) : e.1 = v ∨ e.2 = v → v = a ∨ v = b := by
      dsimp [b]
      split <;> grind
    let old := oddVertices es
    have hmem : a ∈ old := by simp [old, oddVertices, ha]
    refine ⟨e, rs, hp, Nat.le_trans (oddVertices_cover (b :: old.erase a) ?_) ?_⟩
    · intro v hv
      have hd := peelDegree hp v
      have hne : v ≠ a := by
        intro h
        subst v
        simp [hinc'] at hd
        omega
      by_cases inc : e.1 = v ∨ e.2 = v
      · have eqb : v = b := (ends v inc).resolve_left hne
        simp [eqb]
      · simp [inc] at hd
        apply List.mem_cons_of_mem
        apply (List.mem_erase_of_ne hne).mpr
        simp [old, oddVertices, hd, hv]
    · have hlen : (old.erase a).length = old.length - 1 := by simp [hmem]
      change (old.erase a).length + 1 ≤ 2
      change old.length ≤ 2 at ho
      omega
  · cases es with
    | nil => simp at hn
    | cons e rs =>
      refine ⟨e, rs, .refl _, Nat.le_trans (oddVertices_cover [e.1, e.2] ?_) (by simp)⟩
      intro v hv
      by_cases inc : e.1 = v ∨ e.2 = v
      · simpa [eq_comm] using inc
      · have h := peelDegree (List.Perm.refl (e :: rs)) v
        simp [inc] at h
        exact False.elim (odd ⟨v, h ▸ hv⟩)

private theorem shorten_boundary {n} (es : List (Fin n × Fin n))
    (ho : (oddVertices es).length ≤ 2) (L : Nat) (le : L ≤ es.length) :
    ∃ D R, es.Perm (D ++ R) ∧ D.length = L ∧ (oddVertices D).length ≤ 2 := by
  by_cases eq : L = es.length
  · exact ⟨es, [], by simp, eq.symm, ho⟩
  · obtain ⟨e, rs, hp, hrest⟩ := peel_boundary es (by omega) ho
    have hlen : es.length = rs.length + 1 := hp.length_eq
    obtain ⟨D, R, hperm, hL, hb⟩ := shorten_boundary rs hrest L (by omega)
    exact ⟨D, e :: R, hp.trans ((hperm.cons e).trans List.perm_middle.symm), hL, hb⟩
termination_by es.length
decreasing_by omega

/-- Every length up to the size of an even edge list has a selection with at most two odd vertices. -/
theorem even_edges_select_length {n} (es : List (Fin n × Fin n))
    (heven : ∀ v, edgeDegree es v % 2 = 0) (L : Nat) (le : L ≤ es.length) :
    ∃ D R, es.Perm (D ++ R) ∧ D.length = L ∧
      (List.finRange n).countP (fun v => decide (edgeDegree D v % 2 = 1)) ≤ 2 := by
  have h0 : (oddVertices es).length ≤ 2 := by
    apply Nat.le_trans (oddVertices_cover [] ?_) (by simp)
    intro v hv
    rw [heven] at hv
    contradiction
  simpa only [List.countP_eq_length_filter, oddVertices] using shorten_boundary es h0 L le

/-! ## Incidence and weight equations on edge selections -/

/-- Select list occurrences using one Boolean coordinate per position. -/
private def selectPositions (es : List α) (x : Fin es.length → Bool) : List α :=
  ((List.finRange es.length).filter x).map (fun i => es[i.val])

private theorem selectPositions_perm (es : List α) (x : Fin es.length → Bool) :
    es.Perm (selectPositions es x ++ selectPositions es (fun i => !x i)) := by
  have h := (List.filter_append_perm x (List.finRange es.length)).symm.map (fun i => es[i.val])
  have entries : (List.finRange es.length).map (fun i => es[i.val]) = es := by
    apply List.ext_getElem <;> simp
  simpa only [entries, List.map_append, selectPositions] using h

private theorem selectionLength_test (es : List α) (k : Nat) :
    LowDegree (2^k-1) (fun x => decide ((selectPositions es x).length % 2^k = 0)) := by
  let fs := (List.finRange es.length).map (fun i (x : Fin es.length → Bool) => x i)
  have ha : ∀ f ∈ fs, LowDegree 1 f := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact lowDegree_coord i
  simpa [fs, selectPositions, List.countP_eq_length_filter, List.filter_map, Function.comp_def] using
    lowDegree_equalResidue fs ha 0 k

private theorem selectionIncidence_test {n} (es : List (Fin n × Fin n)) (v : Fin n) :
    LowDegree 1 (fun x => decide (edgeDegree (selectPositions es x) v % 2 = 0)) := by
  let inc (i : Fin es.length) := decide (es[i.val].1 = v ∨ es[i.val].2 = v)
  let fs := (List.finRange es.length).map (fun i (x : Fin es.length → Bool) => x i && inc i)
  have ha : ∀ f ∈ fs, LowDegree 1 f := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact lowDegree_and (lowDegree_coord i) (lowDegree_const _)
  have heq (x : Fin es.length → Bool) : (fs.map (fun f => f x)).countP id =
      edgeDegree (selectPositions es x) v := by
    simp [fs, inc, edgeDegree, selectPositions, Function.comp_def, List.countP_filter, Bool.and_comm]
  simpa only [heq, Nat.pow_one, Nat.zero_mod] using lowDegree_equalResidue fs ha 0 1

private theorem lowDegree_allRows {n d} (vs : List (Fin n)) (rows : Fin n → (Fin d → Bool) → Bool)
    (lin : ∀ v, LowDegree 1 (rows v)) :
    LowDegree vs.length (fun x => vs.all (fun v => rows v x)) := by
  induction vs with
  | nil => exact lowDegree_const true
  | cons v vs ih =>
    simpa only [List.length_cons, List.all_cons, Nat.add_comm 1] using lowDegree_and (lin v) ih

private theorem selected_zero_iff (es : List α) (x : Fin es.length → Bool) :
    selectPositions es x = [] ↔ x = (fun _ => false) := by
  simp only [selectPositions, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · intro h
    funext i
    simpa using h i (List.mem_finRange _)
  · rintro rfl
    simp

/-- Impose vertex parities and a modular edge-count constraint simultaneously.
The omitted vertex parity follows from handshaking in a loopless edge list. -/
private theorem evenSelection_core {n} (es : List (Fin (n+1) × Fin (n+1)))
    (finishParity : ∀ a, a ⊆ es → (∀ v : Fin n, edgeDegree a v.succ % 2 = 0) →
      ∀ v, edgeDegree a v % 2 = 0) (k : Nat) (dim : n + 2^k ≤ es.length) :
    ∃ a b, es.Perm (a ++ b) ∧ a ≠ [] ∧ (∀ v, edgeDegree a v % 2 = 0) ∧ a.length % 2^k = 0 := by
  let row (v : Fin n) (x : Fin es.length → Bool) := decide (edgeDegree (selectPositions es x) v.succ % 2 = 0)
  let allRows (x : Fin es.length → Bool) := (List.finRange n).all (fun v => row v x)
  have rowDegree : LowDegree n allRows := by
    simpa [allRows] using lowDegree_allRows (List.finRange n) row (fun v => selectionIncidence_test es v.succ)
  have origin : selectPositions es (fun _ => false) = [] := (selected_zero_iff es _).mpr rfl
  have indicator := lowDegree_and rowDegree (selectionLength_test es k)
  obtain ⟨x, hn, hx⟩ := lowDegree_second_point indicator (by have := Nat.two_pow_pos k; omega)
    (by simp [allRows, row, origin, edgeDegree])
  have ⟨hr, hw⟩ := Bool.and_eq_true_iff.mp hx
  let a := selectPositions es x
  let b := selectPositions es (fun i => !x i)
  have hp : es.Perm (a ++ b) := selectPositions_perm es x
  refine ⟨a, b, hp, fun h => hn ((selected_zero_iff es x).mp h), finishParity a ?_ ?_, of_decide_eq_true hw⟩
  · intro e he
    exact hp.mem_iff.mpr (List.mem_append_left b he)
  · intro v
    exact of_decide_eq_true ((List.all_eq_true.mp hr) v (List.mem_finRange _))

/-! ## Capacity of the remaining edge set -/

private theorem capSum_mono (s : List α) (f g : α → Nat) (le : ∀ x, f x ≤ g x) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (le a) ih

private theorem capSum_const (s : List α) (c : Nat) :
    (s.map (fun _ => c)).sum = s.length*c := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem capSum_test (s : List α) (p : α → Bool) :
    (s.map (fun x => if p x then 1 else 0)).sum = s.countP p := by
  induction s with
  | nil => rfl
  | cons a s ih => cases h : p a <;> simp [ih,h,Nat.add_comm]

private theorem capSum_single {n} (u : Fin n) :
    ((List.finRange n).map (fun v => if u = v then 1 else 0)).sum = 1 := by
  have eqf : (fun v => if u = v then 1 else 0) = (fun v => if (v == u) then 1 else 0) := by
    funext v
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h]
  rw [eqf, capSum_test, ← List.count_eq_countP]
  exact (List.nodup_finRange n).count_of_mem (List.mem_finRange _)

/-- Summing endpoint counts over all vertices counts each loopless edge twice. -/
theorem sum_edgeDegree {n} (es : List (Fin n × Fin n)) (simple : ∀ e ∈ es, e.1 ≠ e.2) :
    ((List.finRange n).map (edgeDegree es)).sum = 2 * es.length := by
  induction es with
  | nil =>
    change ((List.finRange n).map (fun _ => 0)).sum = 0
    simp [capSum_const]
  | cons e es ih =>
    have ne := simple e (by simp)
    have rest := ih (fun f hf => simple f (List.mem_cons_of_mem _ hf))
    have point : edgeDegree (e::es) = (fun v => edgeDegree es v +
        ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))) := by
      funext v
      by_cases h₁ : e.1 = v <;> by_cases h₂ : e.2 = v <;>
        simp_all [edgeDegree]
    rw [point, sumMap_add, sumMap_add, capSum_single, capSum_single, rest]
    simp [Nat.mul_succ]

/-- Twice the capacity plus the number of odd vertices is the degree sum. -/
theorem capacity_odd_balance {n} (es : List (Fin n × Fin n)) (simple : ∀ e ∈ es, e.1 ≠ e.2) :
    2 * edgeCapacity es + (List.finRange n).countP (fun v => decide (edgeDegree es v % 2 = 1)) =
      2 * es.length := by
  have split : edgeDegree es = fun v => (edgeDegree es v / 2 + edgeDegree es v / 2) +
      (if decide (edgeDegree es v % 2 = 1) then 1 else 0) := by
    funext v
    split <;> simp_all <;> omega
  have h := sum_edgeDegree es simple
  conv at h => lhs; rw [split, sumMap_add, capSum_test, sumMap_add]
  unfold edgeCapacity
  omega

/-- Vertex degrees at least three bound the largest even edge support. -/
theorem capacity_minDegree {n} (es : List (Fin n × Fin n)) (simple : ∀ e ∈ es, e.1 ≠ e.2)
    (minDegree : ∀ v, 3 ≤ edgeDegree es v) :
    edgeCapacity es ≤ 2 * es.length - 2 * n := by
  have h := capSum_mono (List.finRange n) (fun v => edgeDegree es v / 2 + 2)
    (edgeDegree es) (fun v => by have := minDegree v; omega)
  rw [sumMap_add, capSum_const, List.length_finRange, sum_edgeDegree es simple] at h
  unfold edgeCapacity
  omega

private theorem cap_append {n} {es a b : List (Fin n × Fin n)} (part : es.Perm (a++b)) :
    edgeCapacity a + edgeCapacity b ≤ edgeCapacity es := by
  have h := capSum_mono (List.finRange n) (fun v => edgeDegree a v / 2 + edgeDegree b v / 2)
    (fun v => edgeDegree es v / 2) (fun v => by
      have de : edgeDegree es v = edgeDegree a v + edgeDegree b v := by
        unfold edgeDegree
        rw [part.countP_eq, List.countP_append]
      omega)
  exact (sumMap_add ..) ▸ h

/-- Removing a set with at most two odd endpoints decreases capacity by
at least its length minus one. -/
theorem capacity_remove {n} {es d r : List (Fin n × Fin n)} (part : es.Perm (d++r))
    (simple : ∀ e ∈ es, e.1 ≠ e.2)
    (boundary : (List.finRange n).countP (fun v => decide (edgeDegree d v % 2 = 1)) ≤ 2) :
    edgeCapacity r + d.length ≤ edgeCapacity es + 1 := by
  have hd := capacity_odd_balance d (fun e he => simple e (part.mem_iff.mpr (List.mem_append_left r he)))
  have split := cap_append part
  omega

/-- Every even sublist has size at most its ambient edge capacity. -/
theorem even_length_le_capacity {n} {es y r : List (Fin n × Fin n)} (part : es.Perm (y++r))
    (simple : ∀ e ∈ es, e.1 ≠ e.2) (even : ∀ v, edgeDegree y v % 2 = 0) :
    y.length ≤ edgeCapacity es := by
  have hy := capacity_odd_balance y (fun e he => simple e (part.mem_iff.mpr (List.mem_append_left r he)))
  simp [even] at hy
  have split := cap_append part
  omega

/-- If every vertex other than `u` has even degree, the omitted row is even too. -/
theorem even_at_last_vertex {n} (es : List (Fin n × Fin n)) (simple : ∀ e ∈ es, e.1 ≠ e.2)
    (u : Fin n) (others : ∀ v, v ≠ u → edgeDegree es v % 2 = 0) :
    edgeDegree es u % 2 = 0 := by
  by_cases even : edgeDegree es u % 2 = 0
  · exact even
  have pu : edgeDegree es u % 2 = 1 := by omega
  have pred : (fun v => decide (edgeDegree es v % 2 = 1)) = (fun v => v == u) := by
    funext v
    by_cases h : v = u
    · simp [h,pu]
    · simp [others v h,h]
  have bal := capacity_odd_balance es simple
  rw [pred, ← List.count_eq_countP, (List.nodup_finRange n).count_of_mem (List.mem_finRange u)] at bal
  omega

/-- A nonempty even selection of size divisible by `2^k`, using one variable
per edge and omitting one redundant incidence equation. -/
theorem evenSelection_mod_pow {n} (es : List (Fin (n+1) × Fin (n+1)))
    (simple : ∀ e ∈ es, e.1 ≠ e.2) (k : Nat) (dim : n + 2^k ≤ es.length) :
    ∃ a b, es.Perm (a ++ b) ∧ a ≠ [] ∧ (∀ v, edgeDegree a v % 2 = 0) ∧ a.length % 2^k = 0 := by
  apply evenSelection_core es _ k dim
  intro a sub h v
  cases v using Fin.cases with
  | zero =>
    apply even_at_last_vertex a (fun e he => simple e (sub he)) 0
    intro w hw
    cases w using Fin.cases with
    | zero => contradiction
    | succ w => exact h w
  | succ v => exact h v

private theorem edgeList_canonical (G : SimpleGraphFin n) :
    ∀ e ∈ edgeList G, e.1 < e.2 := fun ⟨_, _⟩ h => (mem_edgeList.mp h).1

private theorem edgeDegree_edgeList (G : SimpleGraphFin n) (v : Fin n) :
    edgeDegree (edgeList G) v = G.degree v := by
  have equal (u w : Fin n) : (fromEdgeList (edgeList G)).adj u w = G.adj u w := by
    apply Bool.eq_iff_iff.mpr
    rw [fromEdgeList_adj, mem_edgeList, mem_edgeList, G.symm w u]
    rcases Nat.lt_trichotomy u.val w.val with h | h | h
    · have hlt : u < w := h
      simp [hlt, show u ≠ w by omega]
    · have eq : u = w := Fin.ext h
      simp [eq, G.loopless]
    · have hlt : w < u := h
      simp [hlt, show u ≠ w by omega]
  rw [show edgeDegree (edgeList G) v = (fromEdgeList (edgeList G)).degree v from
    (degree_fromEdgeList (edgeList_nodup G) (edgeList_canonical G) v).symm]
  simp [SimpleGraphFin.degree, equal]

/-! ## Dyadic edge count under minimum degree three -/

/-- Write `b = |E| - |V| + 1` and let `q` be the largest power of two at
most `b`. A graph of minimum degree three has an even edge set of size `q`
or `2*q`. The support may contain several simple cycles. -/
theorem exists_evenSubgraph_dyadic_at_rank (G : SimpleGraphFin n) (hn : 0 < n)
    (minimum : ∀ v, 3 ≤ G.degree v) :
    let k := (edgeCount G - (n-1)).log2
    ∃ H, EvenSubgraph G H ∧ (edgeCount H = 2^k ∨ edgeCount H = 2^(k+1)) := by
  cases n with
  | zero => contradiction
  | succ n =>
    let es := edgeList G
    let rank := es.length - n
    let k := rank.log2
    let q := 2^k
    have canonical := edgeList_canonical G
    have simple : ∀ e ∈ es, e.1 ≠ e.2 := fun e he => Fin.ne_of_lt (canonical e he)
    have minList (v : Fin (n+1)) : 3 ≤ edgeDegree es v := by rw [edgeDegree_edgeList]; exact minimum v
    have many : 3*(n+1) ≤ 2*es.length := by simpa [es, edgeList_length] using minDegree_edge_bound G 3 minimum
    have pos : rank ≠ 0 := by dsimp [rank]; omega
    have lo : q ≤ rank := Nat.log2_self_le pos
    have hi : rank < 2*q := by simpa only [q, k, Nat.pow_succ, Nat.mul_comm _ 2] using Nat.lt_log2_self (n := rank)
    have upper := capacity_minDegree es simple minList
    obtain ⟨y, r, split, hy, _, hsize⟩ := large_even_partition es (by
      intro t sub ht
      obtain ⟨a, b, p, ne, ev, _⟩ := evenSelection_mod_pow t (fun e he => simple e (sub he)) 0 (by simpa using ht)
      exact ⟨a, b, p, ne, ev⟩)
    obtain ⟨d, z, peel, dlen, dbound⟩ := even_edges_select_length y hy (rank-q) (by simpa [rank] using (show es.length - n - q ≤ y.length by omega))
    let rest := z ++ r
    have partition : es.Perm (d ++ rest) := by simpa only [rest, List.append_assoc] using split.trans (peel.append_right r)
    have retained : rest.length = n + q := by
      have hlen := partition.length_eq
      simp only [List.length_append] at hlen
      dsimp [rank] at dlen lo
      omega
    have bound : edgeCapacity rest < 3*q := by
      have h := capacity_remove partition simple dbound
      dsimp [rank] at dlen hi lo
      omega
    have sub : rest ⊆ es := fun _ he => partition.mem_iff.mpr (List.mem_append_right d he)
    have simpleRest := fun e he => simple e (sub (a := e) he)
    obtain ⟨a, b, p, ne, even, divisible⟩ := evenSelection_mod_pow rest simpleRest k (by rw [retained]; exact Nat.le_refl _)
    have aSub : a ⊆ es := fun _ he => sub (p.mem_iff.mpr (List.mem_append_left b he))
    have aCanon := fun e he => canonical e (aSub (a := e) he)
    have restNoDup : rest.Nodup := (List.nodup_append.mp (partition.nodup_iff.mp (edgeList_nodup G))).2.1
    have aNoDup : a.Nodup := (List.nodup_append.mp (p.nodup_iff.mp restNoDup)).1
    have eligible : EvenSubgraph G (fromEdgeList a) := ⟨fromEdgeList_supported aSub, fun v => by
      rw [degree_fromEdgeList aNoDup aCanon]; exact even v⟩
    have sz := small_multiple (List.length_pos_iff.mpr ne) (Nat.lt_of_le_of_lt (even_length_le_capacity p simpleRest even) bound) divisible
    have result : ∃ H, EvenSubgraph G H ∧ (edgeCount H = 2^k ∨ edgeCount H = 2^(k+1)) :=
      ⟨fromEdgeList a, eligible, by simpa only [edgeCount_fromEdgeList aNoDup aCanon, Nat.pow_succ, Nat.mul_comm (2^k) 2] using sz⟩
    simpa only [k, rank, es, edgeList_length, Nat.add_one_sub_one] using result

/-- A nonempty even set of distinct canonical edges in a simple graph has at least three edges. -/
theorem even_edges_min_size {n : Nat} (es : List (Fin n × Fin n)) (nonempty : es ≠ [])
    (nodup : es.Nodup) (oriented : ∀ e ∈ es, e.1 < e.2)
    (even : ∀ v, edgeDegree es v % 2 = 0) : 3 ≤ es.length := by
  cases es with
  | nil => contradiction
  | cons e tail =>
    rcases e with ⟨a,b⟩
    cases tail with
    | nil => simpa [edgeDegree] using even a
    | cons f tail =>
      rcases f with ⟨c,d⟩
      cases tail with
      | cons g rest => simp
      | nil =>
        have hab := oriented (a,b) (by simp)
        have hcd := oriented (c,d) (by simp)
        change a < b at hab
        change c < d at hcd
        have inc (v : Fin n) (hit : a = v ∨ b = v) : c = v ∨ d = v := by
          by_cases h : c = v ∨ d = v
          · exact h
          · have parity := even v
            simp [edgeDegree,hit,h] at parity
        have ha := inc a (Or.inl rfl)
        have hb := inc b (Or.inr rfl)
        have ne : (a,b) ≠ (c,d) := by simpa using nodup
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · omega
        · exact False.elim (ne (Prod.ext ha.symm hb.symm))
        · omega
        · omega

/-- The minimum-degree-three hypotheses force an even subgraph with `4, 8, 16, …`
edges. A single simple cycle of that size is the additional conjectural step. -/
theorem exists_evenSubgraph_pow_two (G : SimpleGraphFin n) (hn : 0 < n)
    (minimum : ∀ v, 3 ≤ G.degree v) :
    ∃ k, 2 ≤ k ∧ ∃ H, EvenSubgraph G H ∧ edgeCount H = 2^k := by
  obtain ⟨h, hh, hw⟩ := exists_evenSubgraph_dyadic_at_rank G hn minimum
  let j := (edgeCount G - (n-1)).log2
  have witness (k : Nat) (hsize : edgeCount h = 2^k) :
      2 ≤ k ∧ ∃ H, EvenSubgraph G H ∧ edgeCount H = 2^k := by
    have nonempty : edgeList h ≠ [] := by
      intro empty
      have eq := edgeList_length h
      rw [empty, List.length_nil, hsize] at eq
      have := Nat.two_pow_pos k
      omega
    have size := even_edges_min_size (edgeList h) nonempty (edgeList_nodup h)
      (edgeList_canonical h) (fun v => by rw [edgeDegree_edgeList]; exact hh.2 v)
    rw [edgeList_length, hsize] at size
    refine ⟨?_, h, hh, hsize⟩
    cases k with
    | zero => contradiction
    | succ k => cases k with
      | zero => contradiction
      | succ k => omega
  exact hw.elim (fun e => ⟨j, witness j e⟩) (fun e => ⟨j+1, witness (j+1) e⟩)

/-- In a subcubic host, every vertex of an even subgraph has degree zero or two. -/
theorem evenSubgraph_subcubic_degrees {G H : SimpleGraphFin n} (even : EvenSubgraph G H)
    (subcubic : ∀ v, G.degree v ≤ 3) (v : Fin n) : H.degree v = 0 ∨ H.degree v = 2 := by
  have le : H.degree v ≤ G.degree v := List.countP_mono_left (fun u _ h => even.1 v u h)
  have parity := even.2 v
  have maxDegree := subcubic v
  omega

/-- A simple cycle uses distinct vertices, so its length is at most the order. -/
theorem cycle_length_le_order (G : SimpleGraphFin n) {L : Nat} (h : G.HasCycleOfLen L) : L ≤ n := by
  obtain ⟨_, c, inj, _⟩ := h
  have nd : ((List.finRange L).map c).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange L).imp (fun hne he => hne (inj he)))
  have bound := nd.length_le_of_subset (show ((List.finRange L).map c) ⊆ List.finRange n from
    fun v _ => List.mem_finRange v)
  simpa using bound

/-- In `K₆`, the triangle `0,1,2` and pentagon `0,3,1,4,5` are edge-disjoint.
Their union has eight edges, whereas the host has no simple eight-cycle. -/
theorem eight_even_edges_without_eight_cycle :
    ∃ G H : SimpleGraphFin 6, (∀ v, 3 ≤ G.degree v) ∧ EvenSubgraph G H ∧
      edgeCount H = 8 ∧ ¬ G.HasCycleOfLen 8 := by
  let G : SimpleGraphFin 6 := {
    adj := fun u v => decide (u ≠ v)
    symm := fun u v => by simp [ne_comm]
    loopless := fun u => by simp }
  let H : SimpleGraphFin 6 := fromEdgeList [(0,1), (1,2), (0,2), (0,3), (1,3), (1,4), (4,5), (0,5)]
  refine ⟨G, H, ?_, ⟨?_, ?_⟩, ?_, fun h => by have := cycle_length_le_order G h; omega⟩ <;> decide +revert

/-! ## Round two: extracting a circuit from an even support -/

variable {n L : Nat}

/-- Advance once in the cyclic vertex ordering. -/
def cyclicStep (i : Fin L) : Fin L := ⟨(i.val+1)%L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A canonical undirected edge. -/
def sortedEdge (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u,v) else (v,u)

/-- The edge occurrences of a cyclic vertex ordering. -/
def cyclicEdges (c : Fin L → Fin n) : List (Fin n × Fin n) :=
  (List.finRange L).map fun i => sortedEdge (c i) (c (cyclicStep i))

private theorem cyclicStep_val (i : Fin L) :
    (cyclicStep i).val = if i.val+1 < L then i.val+1 else 0 := by
  unfold cyclicStep
  split
  next h => simp [Nat.mod_eq_of_lt h]
  next h => have e : i.val + 1 = L := by omega
            simp [e]

theorem cyclicStep_injective (L : Nat) : Function.Injective (@cyclicStep L) := by
  intro i j h
  have a := congrArg Fin.val h
  simp only [cyclicStep_val] at a
  apply Fin.ext
  split at a <;> split at a <;> omega

private theorem cyclicStep_surjective (j : Fin L) : ∃ i, cyclicStep i = j := by
  by_cases h : j.val = 0
  · refine ⟨⟨L-1, by omega⟩, Fin.ext ?_⟩
    rw [cyclicStep_val]
    simp [h, show ¬ L-1+1 < L by omega]
  · refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
    rw [cyclicStep_val]
    simp [show j.val-1+1 = j.val by omega]

private theorem cyclicStep_ne (hl : 2 ≤ L) (i : Fin L) : i ≠ cyclicStep i := by
  intro h
  have hv := congrArg Fin.val h
  rw [cyclicStep_val] at hv
  split at hv <;> omega

private theorem cyclicStep_twice_ne (hl : 3 ≤ L) (i : Fin L) : i ≠ cyclicStep (cyclicStep i) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cyclicStep_val] at hv
  split at hv <;> split at hv <;> omega

private theorem sortedEdge_cases (a b c d : Fin n) (eq : sortedEdge a b = sortedEdge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sortedEdge at eq
  split at eq <;> split at eq <;> simp_all

theorem cyclicEdges_nodup {c : Fin L → Fin n} (hl : 3 ≤ L) (hinj : Function.Injective c) :
    (cyclicEdges c).Nodup := by
  apply List.pairwise_map.mpr ((List.nodup_finRange L).imp ?_)
  intro i j hne eq
  obtain ⟨same, _⟩ | ⟨back, forth⟩ := sortedEdge_cases _ _ _ _ eq
  · exact hne (hinj same)
  · have ij := hinj forth
    have ji := hinj back
    exact cyclicStep_twice_ne hl i (ji.trans (congrArg cyclicStep ij.symm))

theorem cyclicEdges_degree_even {c : Fin L → Fin n} (hl : 3 ≤ L) (hinj : Function.Injective c)
    (v : Fin n) : edgeDegree (cyclicEdges c) v % 2 = 0 := by
  let p := fun i => decide (c i = v ∨ c (cyclicStep i) = v)
  have degree : edgeDegree (cyclicEdges c) v = ((List.finRange L).filter p).length := by
    unfold edgeDegree cyclicEdges
    rw [List.countP_map, List.countP_eq_length_filter]
    congr 2
    funext i
    dsimp [p, sortedEdge]
    split <;> simp [or_comm]
  rw [degree]
  by_cases present : ∃ j, c j = v
  · obtain ⟨j, rfl⟩ := present
    obtain ⟨i, hi⟩ := cyclicStep_surjective j
    have ne : i ≠ j := by rw [← hi]; exact cyclicStep_ne (by omega) i
    have hp : ((List.finRange L).filter p).Perm [j,i] := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange L).filter p) (by simp [ne.symm])).mpr
      intro x
      simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
        or_false, p, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact Or.inl (hinj h)
        · exact Or.inr (cyclicStep_injective L ((hinj h).trans hi.symm))
      · rintro (rfl | rfl) <;> simp [hi]
    rw [hp.length_eq]
    simp
  · have zero : ((List.finRange L).filter p) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i _
      simp only [p, decide_eq_true_eq, not_or]
      exact ⟨fun h => present ⟨i,h⟩, fun h => present ⟨cyclicStep i,h⟩⟩
    simp [zero]

/-- A non-backtracking closed segment contains a simple cycle no longer than itself. -/
theorem simpleCycle_of_nonbacktracking_segment (G : SimpleGraphFin n) (f : Nat → Fin n)
    (a d : Nat) (pos : 0 < d) (closes : f a = f (a+d))
    (steps : ∀ t < d, G.adj (f (a+t)) (f (a+(t+1))) = true)
    (nb : ∀ t, t+2 ≤ d → f (a+t) ≠ f (a+(t+2))) :
    ∃ s, s ≤ d ∧ G.HasCycleOfLen s := by
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    have two : 3 ≤ d := by
      by_cases hd : d = 1
      · subst d
        have e := steps 0 (by decide)
        simp [← closes, G.loopless] at e
      by_cases hd : d = 2
      · subst d
        exact False.elim ((nb 0 (by decide)) (by simpa using closes))
      omega
    let c : Fin d → Fin n := fun i => f (a+i.val)
    by_cases injective : Function.Injective c
    · refine ⟨d, Nat.le_refl _, two, c, injective, ?_⟩
      intro i
      change G.adj (f (a+i.val)) (f (a+(cyclicStep i).val)) = true
      rw [cyclicStep_val]
      split
      next _ => exact steps i.val i.isLt
      next h =>
        have last : i.val+1=d := by omega
        simpa [last, ← closes] using steps i.val i.isLt
    · obtain ⟨i, j, eq, ne⟩ : ∃ i j, c i = c j ∧ i ≠ j := by
        apply Classical.byContradiction
        intro none
        apply injective
        intro i j eq
        exact Classical.byContradiction fun ne => none ⟨i,j,eq,ne⟩
      have recur (i j : Fin d) (lt : i.val < j.val) (eq : c i = c j) :
          ∃ s, s ≤ d ∧ G.HasCycleOfLen s := by
        have shorter : j.val-i.val < d := by omega
        obtain ⟨s, bound, cycle⟩ := ih (j.val-i.val) shorter (a+i.val) (by omega)
          (by simpa only [c, show a+i.val+(j.val-i.val) = a+j.val by omega] using eq)
          (fun t ht => by simpa only [Nat.add_assoc] using steps (i.val+t) (by omega))
          (fun t ht => by simpa only [Nat.add_assoc] using nb (i.val+t) (by omega))
        exact ⟨s, by omega, cycle⟩
      by_cases lt : i.val < j.val
      · exact recur i j lt eq
      · exact recur j i (by have : i.val ≠ j.val := fun h => ne (Fin.ext h); omega) eq.symm

private theorem evenVertex_other_neighbor (G : SimpleGraphFin n) {u v : Fin n}
    (h : G.adj u v = true) (he : G.degree v % 2 = 0) :
    ∃ z, G.adj v z = true ∧ u ≠ z := by
  apply Classical.byContradiction
  intro none
  have adj : (fun z => G.adj v z) = (fun z => z == u) := by
    funext z
    by_cases e : z = u
    · simp [e, G.symm v u, h]
    · have hz : G.adj v z = false := by
        cases hz : G.adj v z with
        | false => rfl
        | true => exact False.elim (none ⟨z, hz, fun eq => e eq.symm⟩)
      simp [e, hz]
  have one : G.degree v = 1 := by
    unfold SimpleGraphFin.degree
    rw [adj, ← List.count_eq_countP]
    exact (List.nodup_finRange n).count_of_mem (List.mem_finRange u)
  omega

private theorem exists_cycle_of_even_edge (G : SimpleGraphFin n) (he : ∀ v, G.degree v % 2 = 0)
    {u v : Fin n} (huv : G.adj u v = true) : ∃ s, G.HasCycleOfLen s := by
  let Arc := {p : Fin n × Fin n // G.adj p.1 p.2 = true}
  let go (p : Arc) : Arc := ⟨(p.val.2, Classical.choose (evenVertex_other_neighbor G p.property (he p.val.2))),
    (Classical.choose_spec (evenVertex_other_neighbor G p.property (he p.val.2))).1⟩
  let orbit (i : Nat) : Arc := Nat.rec ⟨(u,v),huv⟩ (fun _ prev => go prev) i
  let f (i : Nat) := (orbit i).val.1
  have step (i : Nat) : G.adj (f i) (f (i+1)) = true := (orbit i).property
  have nb (i : Nat) : f i ≠ f (i+2) :=
    (Classical.choose_spec (evenVertex_other_neighbor G (orbit i).property (he _))).2
  have coll : ∃ i j : Fin (n+1), i.val < j.val ∧ f i.val = f j.val := by
    apply Classical.byContradiction
    intro noPair
    have inj : Function.Injective (fun i : Fin (n+1) => f i.val) := by
      intro i j e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact False.elim (noPair ⟨i,j,h,e⟩)
      · exact h
      · exact False.elim (noPair ⟨j,i,h,e.symm⟩)
    have nd : ((List.finRange (n+1)).map fun i => f i.val).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange (n+1)).imp (fun h eq => h (inj eq)))
    have impossible := nd.length_le_of_subset (show _ ⊆ List.finRange n from fun z _ => List.mem_finRange z)
    simp at impossible; omega
  obtain ⟨i,j,below,rep⟩ := coll
  obtain ⟨s, _, hcycle⟩ := simpleCycle_of_nonbacktracking_segment G f i.val (j.val-i.val)
    (by omega) (by simpa only [show i.val+(j.val-i.val)=j.val by omega] using rep)
    (fun t _ => by simpa only [Nat.add_assoc] using step (i.val+t))
    (fun t _ => by simpa only [Nat.add_assoc] using nb (i.val+t))
  exact ⟨s,hcycle⟩

/-- A cyclic ordering realizes its own canonical edge set. -/
theorem hasCycleOfLen_cyclicEdges {c : Fin L → Fin n} (hl : 3 ≤ L) (hinj : Function.Injective c) :
    (fromEdgeList (cyclicEdges c)).HasCycleOfLen L := by
  refine ⟨hl, c, hinj, ?_⟩
  intro i
  change (fromEdgeList (cyclicEdges c)).adj (c i) (c (cyclicStep i)) = true
  have m : sortedEdge (c i) (c (cyclicStep i)) ∈ cyclicEdges c :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  refine fromEdgeList_adj.mpr ⟨fun e => cyclicStep_ne (by omega) i (hinj e), ?_⟩
  unfold sortedEdge at m
  split at m
  · exact Or.inl m
  · exact Or.inr m

private theorem sortedEdge_mem_of_adj {es : List (Fin n × Fin n)} (hc : ∀ e ∈ es, e.1 < e.2)
    {u v : Fin n} (huv : (fromEdgeList es).adj u v = true) : sortedEdge u v ∈ es := by
  obtain ⟨_, h | h⟩ := fromEdgeList_adj.mp huv
  · have lt : u < v := hc _ h
    simp [sortedEdge, lt, h]
  · have lt : v < u := hc _ h
    simp [sortedEdge, show ¬ u < v by omega, h]

/-- Separate one simple cycle from a nonempty even edge set. The complementary
edges are even, and the permutation records the entire partition. -/
theorem cycle_edges_split_witness (es : List (Fin n × Fin n)) (hn : es.Nodup)
    (hc : ∀ e ∈ es, e.1 < e.2) (hp : es ≠ []) (he : ∀ v, edgeDegree es v % 2 = 0) :
    ∃ L, 3 ≤ L ∧ ∃ c : Fin L → Fin n, Function.Injective c ∧ ∃ r,
      es.Perm (cyclicEdges c ++ r) ∧ (∀ v, edgeDegree r v % 2 = 0) := by
  obtain ⟨⟨u,v⟩, member⟩ := List.exists_mem_of_ne_nil es hp
  have ne : u ≠ v := Fin.ne_of_lt (hc (u,v) member)
  have adj := fromEdgeList_adj.mpr (show u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es) from ⟨ne,.inl member⟩)
  obtain ⟨L,hl,c,inj,step⟩ := exists_cycle_of_even_edge (fromEdgeList es)
    (fun v => by rw [degree_fromEdgeList hn hc]; exact he v) adj
  have sub : cyclicEdges c ⊆ es := by
    intro e h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact sortedEdge_mem_of_adj hc (step i)
  let p (e : Fin n × Fin n) := (cyclicEdges c).contains e
  have piece : (es.filter p).Perm (cyclicEdges c) := by
    apply (List.perm_ext_iff_of_nodup (hn.filter _) (cyclicEdges_nodup hl inj)).mpr
    intro e
    simp only [List.mem_filter, p, List.contains_iff_mem, and_iff_right_iff_imp]
    exact fun h => sub h
  let r := es.filter (fun e => !p e)
  have perm : es.Perm (cyclicEdges c ++ r) := (List.filter_append_perm p es).symm.trans (piece.append_right r)
  refine ⟨L, hl, c, inj, r, perm, ?_⟩
  intro v
  have split : edgeDegree es v = edgeDegree (cyclicEdges c) v + edgeDegree r v := by
    unfold edgeDegree
    rw [perm.countP_eq, List.countP_append]
  have := he v
  have := cyclicEdges_degree_even hl inj v
  omega

theorem cycle_edges_split (es : List (Fin n × Fin n)) (hn : es.Nodup)
    (hc : ∀ e ∈ es, e.1 < e.2) (hp : es ≠ []) (he : ∀ v, edgeDegree es v % 2 = 0) :
    ∃ c r, es.Perm (c ++ r) ∧ (fromEdgeList c).HasCycleOfLen c.length ∧
      (∀ v, edgeDegree c v % 2 = 0) ∧ (∀ v, edgeDegree r v % 2 = 0) := by
  obtain ⟨L, hl, c, inj, r, split, even⟩ := cycle_edges_split_witness es hn hc hp he
  refine ⟨cyclicEdges c, r, split, ?_, cyclicEdges_degree_even hl inj, even⟩
  simpa only [cyclicEdges, List.length_map, List.length_finRange] using hasCycleOfLen_cyclicEdges hl inj

private theorem cycle_in_ambient {H G : SimpleGraphFin n} (sub : ∀ u v, H.adj u v = true → G.adj u v = true)
    {k} (cycle : H.HasCycleOfLen k) : G.HasCycleOfLen k := by
  obtain ⟨hl, c, inj, step⟩ := cycle
  exact ⟨hl, c, inj, fun i => sub _ _ (step i)⟩

theorem fromEdgeList_edgeList_eq (G : SimpleGraphFin n) : fromEdgeList (edgeList G) = G := by
  suffices h : (fromEdgeList (edgeList G)).adj = G.adj by
    have ext {A B : SimpleGraphFin n} (eq : A.adj = B.adj) : A = B := by
      cases A; cases B; cases eq; rfl
    exact ext h
  funext u v
  apply Bool.eq_iff_iff.mpr
  rw [fromEdgeList_adj, mem_edgeList, mem_edgeList, G.symm v u]
  rcases Nat.lt_trichotomy u.val v.val with lt | eq | gt
  · have lt' : u < v := lt
    simp [lt', show u ≠ v by omega]
  · have h := Fin.ext eq
    simp [h,G.loopless]
  · have lt' : v < u := gt
    simp [lt', show u ≠ v by omega]

/-- An even support of size L is a single simple L-cycle if the host has no
cycle of length at most L/2. The cycle lies in the actual selected subgraph. -/
theorem hasCycleOfLen_of_evenSubgraph_lt_twice_girth {G H : SimpleGraphFin n}
    (even : EvenSubgraph G H) (weight : edgeCount H = L) (positive : 0 < L)
    (girth : ∀ k, k ≤ L/2 → ¬ G.HasCycleOfLen k) :
    H.HasCycleOfLen L := by
  let es := edgeList H
  have len : es.length = L := (edgeList_length H).trans weight
  have canon : ∀ e ∈ es, e.1 < e.2 := fun ⟨_,_⟩ h => (mem_edgeList.mp h).1
  have parity (v : Fin n) : edgeDegree es v % 2 = 0 := by
    have deg := degree_fromEdgeList (edgeList_nodup H) canon v
    rw [fromEdgeList_edgeList_eq] at deg
    change edgeDegree (edgeList H) v % 2 = 0
    rw [edgeDegree, ← deg]
    exact even.2 v
  obtain ⟨c,r,split,first,_,restEven⟩ := cycle_edges_split es (edgeList_nodup H) canon
    (fun he => by simp [he] at len; omega) parity
  have stay {t : List (Fin n × Fin n)} (sub : t ⊆ es) {k}
      (cyc : (fromEdgeList t).HasCycleOfLen k) : H.HasCycleOfLen k :=
    cycle_in_ambient (fromEdgeList_supported sub) cyc
  have h1 := stay (fun _ h => split.mem_iff.mpr (List.mem_append_left r h)) first
  have total := split.length_eq
  simp only [List.length_append, len] at total
  by_cases empty : r = []
  · rw [empty,List.length_nil,Nat.add_zero] at total
    exact total ▸ h1
  · have rs : r ⊆ es := fun _ h => split.mem_iff.mpr (List.mem_append_right c h)
    obtain ⟨c₂,r₂,split₂,second,_,_⟩ := cycle_edges_split r
      (List.nodup_append.mp (split.nodup_iff.mp (edgeList_nodup H))).2.1
      (fun e h => canon e (rs h)) empty restEven
    have h2 := stay (fun _ h => rs (split₂.mem_iff.mpr (List.mem_append_left r₂ h))) second
    have total₂ := split₂.length_eq
    simp only [List.length_append] at total₂
    have long (k : Nat) (cyc : H.HasCycleOfLen k) : L/2 < k := by
      apply Nat.lt_of_not_le
      exact fun short => girth k short (cycle_in_ambient even.1 cyc)
    have := long _ h1
    have := long _ h2
    omega

/-- At the two dyadic sizes supplied by the rank theorem, excluding cycles
up to the smaller size suffices to realize the graph's dyadic simple cycle. -/
theorem hasPowerCycle_of_girth_gt_rank_power (G : SimpleGraphFin n) (hn : 0 < n)
    (minimum : ∀ v, 3 ≤ G.degree v)
    (girth : ∀ t, t ≤ 2^(edgeCount G - (n-1)).log2 → ¬ G.HasCycleOfLen t) :
    ∃ k, G.HasCycleOfLen (2^k) := by
  let j := (edgeCount G - (n-1)).log2
  obtain ⟨H, even, small | large⟩ := exists_evenSubgraph_dyadic_at_rank G hn minimum
  · exact ⟨j, cycle_in_ambient even.1 (hasCycleOfLen_of_evenSubgraph_lt_twice_girth
       even small (Nat.two_pow_pos j) (fun t ht => girth t (Nat.le_trans ht (Nat.div_le_self ..))))⟩
  · exact ⟨j+1, cycle_in_ambient even.1 (hasCycleOfLen_of_evenSubgraph_lt_twice_girth
       even large (Nat.two_pow_pos (j+1)) (fun t ht => girth t (by simpa [Nat.pow_succ] using ht)))⟩

/-! ## The marked cycle-space coefficient -/

/-- Count accepted edge selections, including a separate choice at each position. -/
def cubeCount : {m : Nat} → ((Fin m → Bool) → Bool) → Nat
  | 0, f => (f Fin.elim0).toNat
  | m+1, f => @cubeCount m (fun x => f (Fin.cases false x)) +
      @cubeCount m (fun x => f (Fin.cases true x))

private def maskAdd {m : Nat} (x y : Fin m → Bool) (i : Fin m) := x i ^^ y i

private theorem splitMask {m} (b : Bool) (x : Fin m → Bool) (a : Fin (m+1) → Bool) :
    maskAdd (Fin.cases b x) a = Fin.cases (b ^^ a 0) (maskAdd x (fun i => a i.succ)) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem cubeCount_translate {m} (f : (Fin m → Bool) → Bool) (a : Fin m → Bool) :
    cubeCount (fun x => f (maskAdd x a)) = cubeCount f := by
  induction m with
  | zero =>
    have : maskAdd Fin.elim0 a = Fin.elim0 := funext fun i => i.elim0
    simp [cubeCount, this]
  | succ m ih =>
    simp only [cubeCount, splitMask]
    rw [ih (fun x => f (Fin.cases (false ^^ a 0) x)), ih (fun x => f (Fin.cases (true ^^ a 0) x))]
    cases a 0 <;> simp [Nat.add_comm]

private theorem cubeCount_empty (m : Nat) : cubeCount (fun _ : Fin m → Bool => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cubeCount, ih]

private theorem cubeCount_pos_iff {m} (f : (Fin m → Bool) → Bool) :
    0 < cubeCount f ↔ ∃ x, f x = true := by
  induction m with
  | zero =>
    have eq (x : Fin 0 → Bool) : x = Fin.elim0 := funext fun i => i.elim0
    cases h : f Fin.elim0 <;> simp [cubeCount, h, eq]
  | succ m ih =>
    simp only [cubeCount, Nat.add_pos_iff_pos_or_pos, ih]
    constructor
    · rintro (⟨x,h⟩ | ⟨x,h⟩)
      · exact ⟨Fin.cases false x, h⟩
      · exact ⟨Fin.cases true x, h⟩
    · rintro ⟨x,h⟩
      have eq : Fin.cases (x 0) (fun i => x i.succ) = x := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← eq] at h
      cases h0 : x 0 <;> simp [h0] at h
      · exact Or.inl ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩

private theorem cubeCount_split {m} (f g : (Fin m → Bool) → Bool) :
    cubeCount f = cubeCount (fun x => f x && g x) + cubeCount (fun x => f x && !g x) := by
  induction m with
  | zero => simp only [cubeCount]; cases f Fin.elim0 <;> cases g Fin.elim0 <;> rfl
  | succ m ih =>
    simp only [cubeCount]
    have h0 := ih (fun x => f (Fin.cases false x)) (fun x => g (Fin.cases false x))
    have h1 := ih (fun x => f (Fin.cases true x)) (fun x => g (Fin.cases true x))
    omega

private theorem cubeCount_singleton {m} (a : Fin m → Bool) :
    cubeCount (fun x => decide (∀ i, x i = a i)) = 1 := by
  induction m with
  | zero => simp [cubeCount]
  | succ m ih =>
    have slice (b : Bool) (x : Fin m → Bool) :
        (∀ i, Fin.cases b x i = a i) ↔ b = a 0 ∧ ∀ i, x i = a i.succ := by
      rw [Fin.forall_fin_succ]; rfl
    cases h : a 0 <;> simp [cubeCount, slice, h, cubeCount_empty, ih]

private theorem cubeCount_one_iff {m} (f : (Fin m → Bool) → Bool) (a : Fin m → Bool)
    (ha : f a = true) : cubeCount f = 1 ↔ ∀ x, f x = true → x = a := by
  let g := fun x : Fin m → Bool => decide (∀ i, x i = a i)
  have sg : (fun x => f x && g x) = g := by
    funext x
    by_cases h : ∀ i, x i = a i
    · simp [g, funext h, ha]
    · simp [g, h]
  have bare : cubeCount g = 1 := cubeCount_singleton a
  have split := cubeCount_split f g
  rw [sg, bare] at split
  constructor
  · intro h x hx
    apply Classical.byContradiction
    intro ne
    have e : ¬∀ i, x i = a i := fun eq => ne (funext eq)
    have pos := (cubeCount_pos_iff (fun y => f y && !g y)).mpr ⟨x, by simp [g,hx,e]⟩
    omega
  · intro h
    have other : (fun x => f x && !g x) = fun _ => false := by
      funext x
      cases hx : f x with
      | false => simp
      | true => have eq := h x hx; simp [g, eq]
    rw [other, cubeCount_empty] at split
    omega

private theorem cubeCount_subspace {m} (f : (Fin m → Bool) → Bool)
    (zero : f (fun _ => false) = true)
    (closed : ∀ a, f a = true → ∀ x, f (maskAdd x a) = f x) :
    ∃ r : Nat, cubeCount f = 2^r := by
  induction m with
  | zero =>
    have eq : (Fin.elim0 : Fin 0 → Bool) = (fun _ => false) := funext fun i => i.elim0
    exact ⟨0, by simp [cubeCount, eq, zero]⟩
  | succ m ih =>
    let f0 := fun x : Fin m → Bool => f (Fin.cases false x)
    let f1 := fun x : Fin m → Bool => f (Fin.cases true x)
    have z : f0 (fun _ => false) = true := by
      have ez : (Fin.cases false (fun _ : Fin m => false)) = (fun _ => false) :=
        funext fun i => by cases i using Fin.cases <;> rfl
      simp [f0,ez,zero]
    have cl : ∀ a, f0 a = true → ∀ x, f0 (maskAdd x a) = f0 x := by
      intro a ha x
      simpa [f0, splitMask] using closed (Fin.cases false a) ha (Fin.cases false x)
    obtain ⟨r,hr⟩ := ih f0 z cl
    change ∃ r, cubeCount f0 + cubeCount f1 = 2^r
    by_cases pos : ∃ a, f1 a = true
    · obtain ⟨a,ha⟩ := pos
      have eq : (fun x => f1 (maskAdd x a)) = f0 := by
        funext x
        simpa [f0,f1,splitMask] using closed (Fin.cases true a) ha (Fin.cases false x)
      have hc : cubeCount f0 = cubeCount f1 := eq ▸ cubeCount_translate f1 a
      exact ⟨r+1, by rw [← hc,hr,Nat.pow_succ]; omega⟩
    · have no : ¬0 < cubeCount f1 := fun h => pos ((cubeCount_pos_iff f1).mp h)
      exact ⟨r, by omega⟩

private abbrev FilterEdge (n : Nat) := Fin n × Fin n

private def markedBit {n} (s : List (FilterEdge n)) (x : Fin s.length → Bool) (e : FilterEdge n) :=
  if h : e ∈ s then x ⟨s.idxOf e, List.idxOf_lt_length_of_mem h⟩ else false

private theorem bit_at_index {n} (s : List (FilterEdge n)) (nd : s.Nodup)
    (x : Fin s.length → Bool) (i : Fin s.length) : markedBit s x s[i.val] = x i := by
  simp only [markedBit, List.getElem_mem, ↓reduceDIte]
  exact congrArg x (Fin.ext (nd.idxOf_getElem ..))

/-- The binary incidence-kernel predicate on one bit per edge of `s`. -/
def isEvenWord {n} (s : List (Fin n × Fin n)) (x : Fin s.length → Bool) : Bool :=
  decide (∀ v, edgeDegree (s.filter (markedBit s x)) v % 2 = 0)

private theorem evenWord_full {n} (s : List (FilterEdge n)) (he : ∀ v, edgeDegree s v % 2 = 0) :
    isEvenWord s (fun _ => true) = true := by
  have eq : s.filter (markedBit s (fun _ => true)) = s :=
    List.filter_eq_self.mpr (fun e h => by simp [markedBit,h])
  simpa [isEvenWord,eq] using he

private theorem evenWord_add {n} (s : List (FilterEdge n)) (a : Fin s.length → Bool)
    (ha : isEvenWord s a = true) (x : Fin s.length → Bool) :
    isEvenWord s (maskAdd x a) = isEvenWord s x := by
  have ha' : ∀ v, edgeDegree (s.filter (markedBit s a)) v % 2 = 0 := of_decide_eq_true ha
  have per (v : Fin n) : edgeDegree (s.filter (markedBit s (maskAdd x a))) v % 2 =
      edgeDegree (s.filter (markedBit s x)) v % 2 := by
    let hit := fun e : FilterEdge n => decide (e.1 = v ∨ e.2 = v)
    let row := fun (y : Fin s.length → Bool) e => markedBit s y e && hit e
    have deg (y : Fin s.length → Bool) : edgeDegree (s.filter (markedBit s y)) v = s.countP (row y) := by
      simp [edgeDegree,List.countP_filter,row,hit,Bool.and_comm]
    have dist : (fun e => row x e ^^ row a e) = row (maskAdd x a) := by
      funext e
      by_cases h : e ∈ s
      · simp only [row,markedBit,h,↓reduceDIte, maskAdd]
        cases hit e <;> simp
      · simp [row, markedBit, h]
    have eq := xor_count_identity s (row x) (row a)
    rw [dist] at eq
    have av := ha' v
    rw [deg] at av
    rw [deg, deg]
    omega
  simp only [isEvenWord, per]

/-- Cycle-space rank read from the number of even selections of canonical distinct edges. -/
def cycleWordRank {n} (s : List (Fin n × Fin n)) := (cubeCount (isEvenWord s)).log2

/-- The integer coefficient counting disjoint factorizations of the support
monomial in `M_e Z`. One selected factor is even and contains `e`, and the
complementary factor is even. Reduction modulo two gives the binary coefficient. -/
def markedCircuitCount {n} (s : List (Fin n × Fin n)) (e : Fin n × Fin n) :=
  cubeCount fun x => (isEvenWord s x && markedBit s x e) && isEvenWord s (fun i => !x i)

private theorem marked_count_reduced {n} (s : List (FilterEdge n)) (he : ∀ v, edgeDegree s v % 2 = 0)
    (e : FilterEdge n) : markedCircuitCount s e = cubeCount (fun x => isEvenWord s x && markedBit s x e) := by
  have eq (x : Fin s.length → Bool) : isEvenWord s (fun i => !x i) = isEvenWord s x := by
    have hx : maskAdd x (fun _ => true) = fun i => !x i := funext fun i => by simp [maskAdd]
    rw [← hx]
    exact evenWord_add s _ (evenWord_full s he) x
  simp [markedCircuitCount,eq,Bool.and_comm]

private theorem marked_count_half {n} (s : List (FilterEdge n)) (he : ∀ v, edgeDegree s v % 2 = 0)
    (e : FilterEdge n) (hm : e ∈ s) : cubeCount (isEvenWord s) = 2 * markedCircuitCount s e := by
  let f := fun x => isEvenWord s x && markedBit s x e
  have trans := cubeCount_translate f (fun _ => true)
  have eq : (fun x => f (maskAdd x (fun _ => true))) = (fun x => isEvenWord s x && !(markedBit s x e)) := by
    funext x
    have h := evenWord_add s _ (evenWord_full s he) x
    simp [f,h,markedBit,hm,maskAdd]
  rw [eq] at trans
  have split := cubeCount_split (isEvenWord s) (fun x => markedBit s x e)
  rw [trans] at split
  rw [marked_count_reduced s he]
  dsimp [f] at split
  omega

theorem evenWord_count_pow_rank {n} (s : List (Fin n × Fin n)) :
    cubeCount (isEvenWord s) = 2^(cycleWordRank s) := by
  have zero : isEvenWord s (fun _ => false) = true := by
    have z : markedBit s (fun _ => false) = fun _ => false := funext fun e => by simp [markedBit]
    have h0 : s.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [isEvenWord,z,h0,edgeDegree]
  obtain ⟨r, hr⟩ := cubeCount_subspace (isEvenWord s) zero (evenWord_add s)
  simp [cycleWordRank,hr,Nat.log2_two_pow]

theorem markedCircuitCount_eq_pow {n} (s : List (Fin n × Fin n)) (he : ∀ v, edgeDegree s v % 2 = 0)
    (e : Fin n × Fin n) (hm : e ∈ s) : markedCircuitCount s e = 2^(cycleWordRank s - 1) := by
  have half := marked_count_half s he e hm
  rw [evenWord_count_pow_rank] at half
  cases h : cycleWordRank s with
  | zero => simp [h] at half; omega
  | succ r => simp only [h, Nat.pow_succ] at half; simp; omega

theorem markedCircuitCount_odd_iff_rank_one {n} (s : List (Fin n × Fin n))
    (he : ∀ v, edgeDegree s v % 2 = 0) (e : Fin n × Fin n) (hm : e ∈ s) :
    markedCircuitCount s e % 2 = 1 ↔ cycleWordRank s = 1 := by
  have half := marked_count_half s he e hm
  rw [evenWord_count_pow_rank] at half
  rw [markedCircuitCount_eq_pow s he e hm]
  cases h : cycleWordRank s with
  | zero => simp [h] at half; omega
  | succ r => cases r <;> simp [Nat.pow_succ]

private theorem marked_count_one_iff {n} (s : List (FilterEdge n)) (he : ∀ v, edgeDegree s v % 2 = 0)
    (e : FilterEdge n) (hm : e ∈ s) : markedCircuitCount s e = 1 ↔ cycleWordRank s = 1 := by
  constructor
  · intro h
    exact (markedCircuitCount_odd_iff_rank_one s he e hm).mp (by rw [h])
  · intro h
    rw [markedCircuitCount_eq_pow s he e hm,h]

private theorem rank_one_iff_only_constant {n} (s : List (FilterEdge n)) (he : ∀ v, edgeDegree s v % 2 = 0)
    (e : FilterEdge n) (hm : e ∈ s) : cycleWordRank s = 1 ↔
    ∀ x, isEvenWord s x = true → x = (fun _ => false) ∨ x = (fun _ => true) := by
  let f := fun x => isEvenWord s x && markedBit s x e
  have hf : f (fun _ => true) = true := by simp [f, evenWord_full s he, markedBit,hm]
  rw [← marked_count_one_iff s he e hm, marked_count_reduced s he]
  change cubeCount f = 1 ↔ _
  rw [cubeCount_one_iff f (fun _ => true) hf]
  constructor
  · intro unique x hx
    cases h : markedBit s x e with
    | true => exact Or.inr (unique x (by simp [f,hx,h]))
    | false =>
      have cy : isEvenWord s (maskAdd x (fun _ => true)) = true := (evenWord_add _ _ (evenWord_full s he) x).trans hx
      have bybit : markedBit s (maskAdd x (fun _ => true)) e = true := by
        simp [markedBit,hm] at h ⊢; simp [maskAdd,h]
      have u := unique (maskAdd x (fun _ => true)) (by simp [f,cy,bybit])
      left; funext i
      simpa [maskAdd] using congrFun u i
  · intro h x good
    have ⟨hx, hb⟩ := Bool.and_eq_true_iff.mp good
    rcases h x hx with rfl | full
    · simp [markedBit,hm] at hb
    · exact full

private theorem membership_filter_word {n} (s a : List (FilterEdge n)) :
    s.filter (markedBit s (fun i => decide (s[i.val] ∈ a))) = s.filter (fun e => decide (e ∈ a)) := by
  apply List.filter_congr
  intro e he
  simp [markedBit,he]

private theorem kernel_minimal_at_rank_one {n} (s : List (FilterEdge n)) (nd : s.Nodup)
    (he : ∀ v, edgeDegree s v % 2 = 0) (e : FilterEdge n) (hm : e ∈ s) (rank : cycleWordRank s = 1)
    {a b : List (FilterEdge n)} (p : s.Perm (a++b)) (ha : ∀ v, edgeDegree a v % 2 = 0) :
    a = [] ∨ b = [] := by
  have disj := (List.nodup_append.mp (p.nodup_iff.mp nd)).2.2
  let x := fun i : Fin s.length => decide (s[i.val] ∈ a)
  have pa : (s.filter (markedBit s x)).Perm a := by
    rw [membership_filter_word]
    have f := p.filter (fun e => decide (e ∈ a))
    have keep : a.filter (fun e => decide (e ∈ a)) = a := List.filter_eq_self.mpr (by simp)
    have drop : b.filter (fun e => decide (e ∈ a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      simpa using (show t ∉ a from fun hat => disj t hat t ht rfl)
    simpa [List.filter_append,keep,drop] using f
  have even : isEvenWord s x = true := by
    apply decide_eq_true
    intro v
    change (s.filter (markedBit s x)).countP _ % 2 = 0
    rw [pa.countP_eq]; exact ha v
  rcases (rank_one_iff_only_constant s he e hm).mp rank x even with x0 | x1
  · left
    have eq : s.filter (markedBit s x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      simp [x0,markedBit,ht]
    rw [eq] at pa
    exact List.perm_nil.mp pa.symm
  · right
    have eq : s.filter (markedBit s x) = s := List.filter_eq_self.mpr (fun t ht => by simp [x1,markedBit,ht])
    rw [eq] at pa
    have len := pa.length_eq
    have full := p.length_eq
    simp only [List.length_append] at full
    exact List.length_eq_zero_iff.mp (by omega)

private theorem even_cycle_filter_constant {n L} (c : Fin L → Fin n) (hl : 3 ≤ L)
    (inj : Function.Injective c) (choose : FilterEdge n → Bool)
    (even : ∀ v, edgeDegree ((cyclicEdges c).filter choose) v % 2 = 0) :
    ∃ b, ∀ f ∈ cyclicEdges c, choose f = b := by
  let E := fun i => sortedEdge (c i) (c (cyclicStep i))
  have step (i : Fin L) : choose (E i) = choose (E (cyclicStep i)) := by
    let j := cyclicStep i
    let hit := fun e : FilterEdge n => decide (e.1 = c j ∨ e.2 = c j)
    have unfoldHit (t : Fin L) : hit (E t) = true ↔ t = j ∨ t = i := by
      have iff1 : hit (E t) = true ↔ c t = c j ∨ c (cyclicStep t) = c j := by
        simp only [hit,E,sortedEdge]; split <;> simp [or_comm]
      rw [iff1]
      exact or_congr ⟨fun h => inj h, fun h => congrArg c h⟩
        ⟨fun h => cyclicStep_injective L (inj h), fun h => congrArg (fun t => c (cyclicStep t)) h⟩
    have p : ((List.finRange L).filter (fun t => hit (E t))).Perm [j,i] := by
      have neq : i ≠ j := cyclicStep_ne (by omega) i
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange L).filter _) (by simp [neq.symm])).mpr
      intro t; simp [unfoldHit]
    have deg : edgeDegree ((cyclicEdges c).filter choose) (c j) =
        ((List.finRange L).filter (fun t => hit (E t))).countP (fun t => choose (E t)) := by
      simp [cyclicEdges,edgeDegree,List.countP_map,List.countP_filter,Function.comp_def, E,hit,Bool.and_comm]
    have h := even (c j)
    rw [deg, p.countP_eq] at h
    cases hi : choose (E i) <;> cases hj : choose (E j) <;> simp [hi,hj] at h ⊢ <;> contradiction
  let z : Fin L := ⟨0,by omega⟩
  have allIdx (t : Nat) (ht : t < L) : choose (E ⟨t,ht⟩) = choose (E z) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let ti : Fin L := ⟨t,by omega⟩
      have eq : cyclicStep ti = ⟨t+1,ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
      exact (eq ▸ (step ti).symm).trans (ih ti.isLt)
  refine ⟨choose (E z), ?_⟩
  intro f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact allIdx i.val i.isLt

/-- The support consists exactly of the undirected edges of an injective cyclic ordering. -/
def IsCircuitSupport {n} (s : List (Fin n × Fin n)) : Prop :=
  ∃ L, 3 ≤ L ∧ ∃ c : Fin L → Fin n, Function.Injective c ∧ s.Perm (cyclicEdges c)

/-- A nonempty even graphic support has rank one exactly when the whole support
is a single circuit. No connectedness or maximum-degree condition is required. -/
theorem cycleWordRank_one_iff_circuit {n} (s : List (Fin n × Fin n)) (nd : s.Nodup)
    (canon : ∀ f ∈ s, f.1 < f.2) (he : ∀ v, edgeDegree s v % 2 = 0)
    (e : Fin n × Fin n) (hm : e ∈ s) : cycleWordRank s = 1 ↔ IsCircuitSupport s := by
  constructor
  · intro rank
    have ne : s ≠ [] := fun h => List.not_mem_nil (h ▸ hm)
    obtain ⟨L,hl,c,inj,r,p,_⟩ := cycle_edges_split_witness s nd canon ne he
    rcases kernel_minimal_at_rank_one s nd he e hm rank p (cyclicEdges_degree_even hl inj) with h | h
    · have emp := congrArg List.length h
      simp [cyclicEdges] at emp
      omega
    · exact ⟨L,hl,c,inj,by simpa [h] using p⟩
  · rintro ⟨L,hl,c,inj,p⟩
    apply (rank_one_iff_only_constant s he e hm).mpr
    intro x hx
    let choose := markedBit s x
    have even : ∀ v, edgeDegree ((cyclicEdges c).filter choose) v % 2 = 0 := by
      intro v
      have ox := (of_decide_eq_true hx : ∀ v, edgeDegree (s.filter choose) v % 2 = 0) v
      unfold edgeDegree at *
      rw [(p.filter choose).countP_eq] at ox
      exact ox
    obtain ⟨b, hb⟩ := even_cycle_filter_constant c hl inj choose even
    have fixed : x = fun _ => b := by
      funext i
      rw [← bit_at_index s nd x i]
      exact hb _ (p.mem_iff.mp (List.getElem_mem ..))
    cases b <;> simp [fixed]

/-- The square-zero product `M_e Z`, reduced modulo two, recognizes exactly
single simple cycles through the marked edge among even supports containing it. -/
theorem markedCircuitCount_odd_iff_circuit {n} (s : List (Fin n × Fin n)) (nd : s.Nodup)
    (canon : ∀ f ∈ s, f.1 < f.2) (he : ∀ v, edgeDegree s v % 2 = 0)
    (e : Fin n × Fin n) (hm : e ∈ s) : markedCircuitCount s e % 2 = 1 ↔ IsCircuitSupport s :=
  (markedCircuitCount_odd_iff_rank_one s he e hm).trans (cycleWordRank_one_iff_circuit s nd canon he e hm)

/-- Support and parity conditions follow from a disjoint factorization counted
by the marked square-zero product. -/
private theorem marked_positive_implies_even {n} (s : List (Fin n × Fin n)) (e : Fin n × Fin n)
    (positive : 0 < markedCircuitCount s e) : e ∈ s ∧ ∀ v, edgeDegree s v % 2 = 0 := by
  obtain ⟨x, h⟩ := (cubeCount_pos_iff _).mp positive
  obtain ⟨⟨left, hit⟩,right⟩ := (Bool.and_eq_true_iff.mp h).imp (fun he => Bool.and_eq_true_iff.mp he) id
  have mem : e ∈ s := by
    apply Classical.byContradiction
    intro no
    simp [markedBit,no] at hit
  refine ⟨mem, ?_⟩
  let p := markedBit s x
  let q := markedBit s (fun i => !x i)
  have full : (s.filter p ++ s.filter q).Perm s := by
    have eq : s.filter q = s.filter (fun a => !p a) := List.filter_congr (fun a ha => by simp [p,q,markedBit,ha])
    rw [eq]; exact List.filter_append_perm p s
  intro v
  have l := (of_decide_eq_true left : ∀ v, edgeDegree (s.filter p) v % 2 = 0) v
  have r := (of_decide_eq_true right : ∀ v, edgeDegree (s.filter q) v % 2 = 0) v
  have sum : edgeDegree (s.filter p) v + edgeDegree (s.filter q) v = edgeDegree s v := by
    unfold edgeDegree; rw [← List.countP_append,full.countP_eq]
  omega

/-- Full coefficient criterion for arbitrary squarefree edge monomials. The
right side describes every surviving monomial of the marked product. -/
theorem markedCircuitCount_odd_iff_marked_circuit {n} (s : List (Fin n × Fin n)) (nd : s.Nodup)
    (canon : ∀ f ∈ s, f.1 < f.2) (e : Fin n × Fin n) :
    markedCircuitCount s e % 2 = 1 ↔ e ∈ s ∧ IsCircuitSupport s := by
  constructor
  · intro odd
    obtain ⟨mem, even⟩ := marked_positive_implies_even s e (by omega)
    exact ⟨mem, (markedCircuitCount_odd_iff_circuit s nd canon even e mem).mp odd⟩
  · rintro ⟨mem, cycle⟩
    have even (v : Fin n) : edgeDegree s v % 2 = 0 := by
      obtain ⟨_,hl,c,inj,part⟩ := cycle
      change s.countP _ % 2 = 0
      rw [part.countP_eq]; exact cyclicEdges_degree_even hl inj v
    exact (markedCircuitCount_odd_iff_circuit s nd canon even e mem).mpr cycle

/-- Extract a simple circuit containing a specified edge from any even support;
the complementary edge set is still even. -/
theorem marked_cycle_edges_split_witness {n} (s : List (Fin n × Fin n)) (nd : s.Nodup)
    (canon : ∀ f ∈ s, f.1 < f.2) (even : ∀ v, edgeDegree s v % 2 = 0)
    (e : Fin n × Fin n) (hm : e ∈ s) :
    ∃ L, 3 ≤ L ∧ ∃ c : Fin L → Fin n, Function.Injective c ∧ e ∈ cyclicEdges c ∧
      ∃ r, s.Perm (cyclicEdges c ++ r) ∧ ∀ v, edgeDegree r v % 2 = 0 := by
  have ne : s ≠ [] := fun h => List.not_mem_nil (h ▸ hm)
  obtain ⟨L, hl, c, inj, r, split, er⟩ := cycle_edges_split_witness s nd canon ne even
  by_cases hit : e ∈ cyclicEdges c
  · exact ⟨L, hl, c, inj, hit, r, split, er⟩
  · have mr : e ∈ r := (List.mem_append.mp (split.mem_iff.mp hm)).resolve_left hit
    have sub : r ⊆ s := fun _ h => split.mem_iff.mpr (List.mem_append_right _ h)
    have ndR := (List.nodup_append.mp (split.nodup_iff.mp nd)).2.1
    obtain ⟨K, hk, w, iw, hw, tail, perm, et⟩ :=
      marked_cycle_edges_split_witness r ndR (fun f hf => canon f (sub hf)) er e mr
    have perm' : (cyclicEdges c ++ (cyclicEdges w ++ tail)).Perm (cyclicEdges w ++ (cyclicEdges c ++ tail)) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := cyclicEdges c) (l₂ := cyclicEdges w)).append_right tail
    refine ⟨K, hk, w, iw, hw, cyclicEdges c ++ tail, split.trans ((perm.append_left _).trans perm'), ?_⟩
    intro v
    have ec := cyclicEdges_degree_even hl inj v
    have ew := et v
    simp only [edgeDegree, List.countP_append] at ec ew ⊢
    omega
termination_by s.length
decreasing_by
  have len := split.length_eq
  simp [cyclicEdges] at len
  omega

/-- A simple cycle in an ambient graph with an indicated edge on its cyclic ordering. -/
def HasMarkedCycleOfLen {n} (G : SimpleGraphFin n) (e : Fin n × Fin n) (L : Nat) : Prop :=
  3 ≤ L ∧ ∃ c : Fin L → Fin n, Function.Injective c ∧ e ∈ cyclicEdges c ∧ cyclicEdges c ⊆ edgeList G

/-- Below the sum of the shortest marked cycle and the girth, every marked even
support is one circuit and its square-zero coefficient is exactly one. -/
theorem marked_girth_forces_circuit {n} (G : SimpleGraphFin n) (s : List (Fin n × Fin n))
    (nd : s.Nodup) (sub : s ⊆ edgeList G) (even : ∀ v, edgeDegree s v % 2 = 0)
    (e : Fin n × Fin n) (hm : e ∈ s) (tau g : Nat)
    (markedLower : ∀ L, HasMarkedCycleOfLen G e L → tau ≤ L)
    (girthLower : ∀ L, G.HasCycleOfLen L → g ≤ L) (small : s.length < tau + g) :
    IsCircuitSupport s ∧ markedCircuitCount s e = 1 := by
  have canon (f : Fin n × Fin n) (hf : f ∈ s) : f.1 < f.2 := (mem_edgeList.mp (sub hf)).1
  obtain ⟨L, hl, c, inj, hit, r, split, er⟩ := marked_cycle_edges_split_witness s nd canon even e hm
  have clen := markedLower L ⟨hl,c,inj,hit,fun _ h => sub (split.mem_iff.mpr (List.mem_append_left r h))⟩
  have len := split.length_eq
  simp [cyclicEdges] at len
  have rsub : r ⊆ s := fun _ h => split.mem_iff.mpr (List.mem_append_right _ h)
  have empty : r = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨K, hk, w, iw, rest, p, _⟩ := cycle_edges_split_witness r
      (List.nodup_append.mp (split.nodup_iff.mp nd)).2.1 (fun f hf => canon f (rsub hf)) ne er
    have part := p.length_eq
    simp [cyclicEdges] at part
    have wsub : cyclicEdges w ⊆ edgeList G := fun _ h => sub (rsub (p.mem_iff.mpr (List.mem_append_left rest h)))
    have cycle := hasCycleOfLen_cyclicEdges hk iw
    obtain ⟨_,d,id,steps⟩ := cycle
    have gk := girthLower K ⟨hk,d,id,fun i => fromEdgeList_supported wsub _ _ (steps i)⟩
    omega
  have cs : IsCircuitSupport s := ⟨L,hl,c,inj,by simpa [empty] using split⟩
  have rank := (cycleWordRank_one_iff_circuit s nd canon even e hm).mpr cs
  exact ⟨cs, by rw [markedCircuitCount_eq_pow s even e hm,rank]⟩

/-! ## Random vertex cuts and cyclic non-backtracking walks -/

/-- Retain the edges crossing a Boolean vertex coloring. -/
def cutGraph (G : SimpleGraphFin n) (color : Fin n → Bool) : SimpleGraphFin n where
  adj u v := G.adj u v && (color u != color v)
  symm u v := by simp [G.symm u v, bne_comm]
  loopless u := by simp

/-- A cyclic word indexed by its starting vertex and orientation. -/
def WalkEdges (G : SimpleGraphFin n) (w : Fin L → Fin n) : Prop :=
  ∀ i, G.adj (w i) (w (cyclicStep i)) = true

def CyclicNonbacktracking (w : Fin L → Fin n) : Prop :=
  ∀ i, w i ≠ w (cyclicStep (cyclicStep i))

def Alternates (color : Fin n → Bool) (w : Fin L → Fin n) : Prop :=
  ∀ i, color (w i) ≠ color (w (cyclicStep i))

theorem cutGraph_walk_iff (G : SimpleGraphFin n) (color : Fin n → Bool) (w : Fin L → Fin n) :
    WalkEdges (cutGraph G color) w ↔ WalkEdges G w ∧ Alternates color w := by
  simp only [WalkEdges, cutGraph, Bool.and_eq_true, bne_iff_ne, forall_and, Alternates]

private def alternatingBit (initial : Bool) (i : Nat) : Bool :=
  if i % 2 = 0 then initial else !initial

private theorem alternatingBit_succ (b : Bool) (i : Nat) : alternatingBit b (i+1) = !alternatingBit b i := by
  by_cases h : i % 2 = 0 <;> simp [alternatingBit, h, show ((i+1)%2=0) ↔ i%2≠0 by omega]

private theorem alternating_nat {f : Nat → Bool} (step : ∀ i, f i ≠ f (i+1)) (i : Nat) :
    f i = alternatingBit (f 0) i := by
  induction i with
  | zero => simp [alternatingBit]
  | succ i ih =>
    rw [alternatingBit_succ, ← ih]
    have h := step i
    cases h₁ : f i <;> cases h₂ : f (i+1) <;> simp_all

private def wrapIndex {L : Nat} (h : 0 < L) (t : Nat) : Fin L := ⟨t % L, Nat.mod_lt _ h⟩

private theorem wrapIndex_step {L : Nat} (h : 0 < L) (t : Nat) :
    wrapIndex h (t+1) = cyclicStep (wrapIndex h t) := by
  apply Fin.ext
  simp [wrapIndex, cyclicStep, Nat.mod_add_mod]

private theorem alternate_word_pattern {w : Fin L → Fin n} {color : Fin n → Bool} (hL : 0 < L)
    (h : Alternates color w) (t : Nat) :
    color (w (wrapIndex hL t)) = alternatingBit (color (w (wrapIndex hL 0))) t :=
  alternating_nat (f := fun j => color (w (wrapIndex hL j)))
    (fun j => by simpa only [wrapIndex_step] using h (wrapIndex hL j)) t

theorem cutGraph_cycle_even (G : SimpleGraphFin n) (color : Fin n → Bool)
    (hc : (cutGraph G color).HasCycleOfLen L) : L % 2 = 0 := by
  obtain ⟨hl, w, _, hadj⟩ := hc
  have eq := alternate_word_pattern (by omega) ((cutGraph_walk_iff G color w).mp hadj).2 L
  by_cases he : L % 2 = 0
  · exact he
  · simp [alternatingBit, wrapIndex, he] at eq

private theorem short_arc_of_collision {w : Fin L → Fin n} (hL : 0 < L) (bad : ¬Function.Injective w) :
    ∃ a d, 0 < d ∧ d ≤ L/2 ∧ w (wrapIndex hL a) = w (wrapIndex hL (a+d)) := by
  have ordered (i j : Fin L) (lt : i.val < j.val) (eq : w i = w j) :
      ∃ a d, 0 < d ∧ d ≤ L/2 ∧ w (wrapIndex hL a) = w (wrapIndex hL (a+d)) := by
    by_cases short : j.val-i.val ≤ L/2
    · exact ⟨i.val, j.val-i.val, by omega, short, by simpa [wrapIndex, show i.val+(j.val-i.val) = j.val by omega, Nat.mod_eq_of_lt] using eq⟩
    · refine ⟨j.val, L-(j.val-i.val), by omega, by omega, ?_⟩
      simpa [wrapIndex, show j.val+(L-(j.val-i.val)) = i.val+L by omega, Nat.mod_eq_of_lt] using eq.symm
  apply Classical.byContradiction
  intro no
  apply bad
  intro i j eq
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | he | gt
  · exact False.elim (no (ordered i j lt eq))
  · exact he
  · exact False.elim (no (ordered j i gt eq.symm))

/-- Below twice the even girth of the host, every cyclic non-backtracking word
in any bipartite cut is injective. -/
theorem cut_nonbacktracking_injective (G : SimpleGraphFin n) (color : Fin n → Bool) (hl : 3 ≤ L)
    (girth : ∀ s, s ≤ L/2 → s % 2 = 0 → ¬ G.HasCycleOfLen s) {w : Fin L → Fin n}
    (adj : WalkEdges (cutGraph G color) w) (nb : CyclicNonbacktracking w) : Function.Injective w := by
  apply Classical.byContradiction
  intro collision
  have hL : 0 < L := by omega
  obtain ⟨a,d,pos,small,closed⟩ := short_arc_of_collision hL collision
  obtain ⟨s,bound,cycle⟩ := simpleCycle_of_nonbacktracking_segment (cutGraph G color)
    (fun t => w (wrapIndex hL t)) a d pos closed
    (fun t _ => by simpa only [← Nat.add_assoc, wrapIndex_step] using adj (wrapIndex hL (a+t)))
    (fun t _ => by simpa only [show t+2=t+1+1 by omega, ← Nat.add_assoc, wrapIndex_step] using nb (wrapIndex hL (a+t)))
  obtain ⟨hs,c,hc,edges⟩ := cycle
  exact girth s (Nat.le_trans bound small) (cutGraph_cycle_even G color ⟨hs,c,hc,edges⟩)
    ⟨hs,c,hc,((cutGraph_walk_iff G color c).mp edges).1⟩

/-- Enumerate all assignments of letters to labelled positions. With two
Boolean letters this gives the uniform sample space of vertex cuts. -/
def allAssignments (letters : List α) : (d : Nat) → List (Fin d → α)
  | 0 => [Fin.elim0]
  | d+1 => letters.flatMap (fun a => (allAssignments letters d).map (fun tail => Fin.cases a tail))

private theorem assignment_respects_count {d : Nat} (spec : Fin d → Option Bool) :
    ((allAssignments [false,true] d).countP (fun c => (List.finRange d).all (fun i =>
      (spec i).all (fun b => c i == b)))) = 2 ^ ((List.finRange d).countP (fun i => (spec i).isNone)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let tail := fun i : Fin d => spec i.succ
    have split (b : Bool) (c : Fin d → Bool) :
        ((List.finRange (d+1)).all (fun i => (spec i).all (fun t => Fin.cases b c i == t))) =
        ((spec 0).all (fun t => b == t) && (List.finRange d).all (fun i => (tail i).all (fun t => c i == t))) := by
      simp [List.finRange_succ, List.all_map, tail, Function.comp_def]
    simp only [allAssignments, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.countP_append, List.countP_map, Function.comp_def, split]
    conv => rhs; rw [List.finRange_succ, List.countP_cons, List.countP_map]
    change _ = 2 ^ ((List.finRange d).countP (fun i => (tail i).isNone) + _)
    cases spec 0 with
    | none => simp [ih tail, Nat.pow_succ, Nat.mul_two]
    | some t => cases t <;> simp [ih tail]

private noncomputable def patternSpec {w : Fin L → Fin n} (b : Bool) (v : Fin n) : Option Bool :=
  open Classical in
  if h : ∃ i, w i = v then some (alternatingBit b (Classical.choose h).val) else none

private theorem patternSpec_at {w : Fin L → Fin n} (inj : Function.Injective w) (b : Bool) (i : Fin L) :
    patternSpec (w := w) b (w i) = some (alternatingBit b i.val) := by
  have found : ∃ j, w j = w i := ⟨i,rfl⟩
  simp [patternSpec, found, inj (Classical.choose_spec found)]

private theorem count_visited {w : Fin L → Fin n} (inj : Function.Injective w) :
    (List.finRange n).countP (fun v => ((List.finRange L).map w).contains v) = L := by
  let used := (List.finRange L).map w
  have un : used.Nodup := List.pairwise_map.mpr ((List.nodup_finRange L).imp (fun h he => h (inj he)))
  have equals : ((List.finRange n).filter (fun v => used.contains v)).Perm used := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) un).mpr
    simp
  simpa [List.countP_eq_length_filter, used] using equals.length_eq

private theorem pattern_free_count {w : Fin L → Fin n} (inj : Function.Injective w) (b : Bool) :
    (List.finRange n).countP (fun i => (patternSpec (w := w) b i).isNone) = n-L := by
  let used := (List.finRange L).map w
  have indicator (v : Fin n) : (patternSpec (w := w) b v).isNone = decide (¬ used.contains v = true) := by
    classical
    by_cases h : ∃ i, w i = v <;> simp [patternSpec, h, used]
  have partition := List.length_eq_countP_add_countP (l := List.finRange n) (fun v => used.contains v)
  rw [List.length_finRange, show (List.finRange n).countP (fun v => used.contains v) = L from count_visited inj] at partition
  simp only [indicator]
  omega

private def agrees (w : Fin L → Fin n) (initial : Bool) (c : Fin n → Bool) : Bool :=
  (List.finRange L).all fun i => c (w i) == alternatingBit initial i.val

private theorem pattern_count {w : Fin L → Fin n} (inj : Function.Injective w) (b : Bool) :
    (allAssignments [false,true] n).countP (agrees w b) = 2^(n-L) := by
  have eq (c : Fin n → Bool) : agrees w b c = (List.finRange n).all
      (fun i => (patternSpec (w := w) b i).all (fun t => c i == t)) := by
    classical
    apply Bool.eq_iff_iff.mpr
    simp only [agrees, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
    constructor
    · intro h v
      by_cases e : ∃ i, w i = v
      · obtain ⟨i,rfl⟩ := e
        simp [patternSpec_at inj, h]
      · simp [patternSpec, e]
    · intro h i
      simpa [patternSpec_at inj] using h (w i)
  rw [show agrees w b = _ from funext eq, assignment_respects_count, pattern_free_count inj b]

private theorem alternates_iff_patterns {w : Fin L → Fin n} {c : Fin n → Bool} (pos : 0 < L) (heven : L % 2 = 0) :
    Alternates c w ↔ agrees w false c = true ∨ agrees w true c = true := by
  constructor
  · intro h
    have hp : agrees w (c (w (wrapIndex pos 0))) c = true := by
      apply List.all_eq_true.mpr
      intro i _
      simpa [wrapIndex, Nat.mod_eq_of_lt i.isLt] using alternate_word_pattern pos h i.val
    cases h0 : c (w (wrapIndex pos 0)) <;> simp_all
  · have altern (b : Bool) (ok : agrees w b c = true) : Alternates c w := by
      have pattern (i : Fin L) : c (w i) = alternatingBit b i.val := by
        simpa [agrees] using (List.all_eq_true.mp ok) i (List.mem_finRange _)
      intro i
      rw [pattern, pattern]
      have next : alternatingBit b (cyclicStep i).val = !alternatingBit b i.val := by
        by_cases small : i.val+1 < L
        · simp [cyclicStep, Nat.mod_eq_of_lt small, alternatingBit_succ]
        · have last : i.val+1=L := by omega
          have odd : i.val % 2 = 1 := by omega
          simp [cyclicStep, last, alternatingBit, odd]
      rw [next]
      cases alternatingBit b i.val <;> decide
    exact fun h => h.elim (altern false) (altern true)

/-- Exactly `2 * 2^(n-L)` of the `2^n` colorings retain the edges of an
injective cyclic word of positive even length. -/
theorem randomCut_cycleColorings {w : Fin L → Fin n} (pos : 0 < L) (heven : L % 2 = 0) (inj : Function.Injective w) :
    (allAssignments [false,true] n).countP (fun c =>
      (List.finRange L).all (fun i => c (w i) != c (w (cyclicStep i)))) = 2 * 2^(n-L) := by
  have count (colors : List (Fin n → Bool)) :
      colors.countP (fun c => (List.finRange L).all (fun i => c (w i) != c (w (cyclicStep i)))) =
      colors.countP (agrees w false) + colors.countP (agrees w true) := by
    induction colors with
    | nil => rfl
    | cons c cs ih =>
      have all : ((List.finRange L).all (fun i => c (w i) != c (w (cyclicStep i)))) = true ↔
          agrees w false c = true ∨ agrees w true c = true := by
        simpa [Alternates] using (alternates_iff_patterns (w := w) (c := c) pos heven)
      have apart (h₀ : agrees w false c = true) (h₁ : agrees w true c = true) : False := by
        let i : Fin L := ⟨0,pos⟩
        have a := (List.all_eq_true.mp h₀) i (List.mem_finRange _)
        have b := (List.all_eq_true.mp h₁) i (List.mem_finRange _)
        simp [i, alternatingBit] at a b
        simp_all
      simp only [List.countP_cons, ih, all]
      cases h₀ : agrees w false c <;> cases h₁ : agrees w true c <;> simp_all <;> omega
  rw [count, pattern_count inj, pattern_count inj, Nat.two_mul]

private theorem assignments_length (letters : List α) (d : Nat) :
    (allAssignments letters d).length = letters.length^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [allAssignments, List.length_flatMap, List.length_map, ih, capSum_const]
    rw [Nat.pow_succ, Nat.mul_comm]

private theorem assignments_mem {letters : List α} (w : Fin d → α) (h : ∀ i, w i ∈ letters) : w ∈ allAssignments letters d := by
  induction d with
  | zero => simp [allAssignments, show w = Fin.elim0 from funext (fun i => i.elim0)]
  | succ d ih =>
    apply List.mem_flatMap.mpr
    refine ⟨w 0, h 0, List.mem_map.mpr ⟨fun i => w i.succ, ih _ (fun i => h i.succ), ?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem assignments_nodup {letters : List α} (distinct : letters.Nodup) (d : Nat) :
    (allAssignments letters d).Nodup := by
  induction d with
  | zero => simp [allAssignments]
  | succ d ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr (ih.imp ?_)
      intro x y ne eq
      exact ne (funext fun i => congrFun eq i.succ)
    · apply distinct.imp
      intro a b ne f hf g hg eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
      exact ne (congrFun eq 0)

/-- Uniform labelled vertex colorings have cardinality `2^n`, no duplicates,
and include every function to the two colors. -/
theorem uniformCut_space (n : Nat) :
    (allAssignments [false,true] n).length = 2^n ∧ (allAssignments [false,true] n).Nodup ∧
    ∀ c : Fin n → Bool, c ∈ allAssignments [false,true] n := by
  refine ⟨assignments_length _ _, assignments_nodup (by decide) _, fun c => assignments_mem c ?_⟩
  intro i
  cases c i <;> simp

private def nbWord (G : SimpleGraphFin n) (w : Fin L → Fin n) : Bool :=
  (List.finRange L).all (fun i => G.adj (w i) (w (cyclicStep i)) && (w i != w (cyclicStep (cyclicStep i))))

private theorem nbWord_iff {G : SimpleGraphFin n} {w : Fin L → Fin n} :
    nbWord G w = true ↔ WalkEdges G w ∧ CyclicNonbacktracking w := by
  simp [nbWord, WalkEdges, CyclicNonbacktracking, forall_and]

private def simpleWord (G : SimpleGraphFin n) (w : Fin L → Fin n) : Bool :=
  ((List.finRange L).all (fun i => G.adj (w i) (w (cyclicStep i)))) && decide (((List.finRange L).map w).Nodup)

private theorem simpleWord_iff {G : SimpleGraphFin n} {w : Fin L → Fin n} :
    simpleWord G w = true ↔ WalkEdges G w ∧ Function.Injective w := by
  simp only [simpleWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const, WalkEdges]
  apply and_congr_right
  intro _
  constructor
  · intro nd i j he
    apply Fin.ext
    have h : ((List.finRange L).map w)[i.val]'(by simp) = ((List.finRange L).map w)[j.val]'(by simp) := by simpa using he
    exact nd.getElem_inj.mp h
  · intro hinj
    exact List.pairwise_map.mpr ((List.nodup_finRange L).imp (fun ne he => ne (hinj he)))

/-- Count rooted, oriented, cyclically non-backtracking closed walks. This is
the combinatorial definition of the trace of the directed-edge matrix power. -/
def nonbacktrackingTrace (G : SimpleGraphFin n) (L : Nat) : Nat :=
  (allAssignments (List.finRange n) L).countP (nbWord G)

/-- Each unoriented simple cycle is counted once per starting point and direction. -/
def rootedCycleCount (G : SimpleGraphFin n) (L : Nat) : Nat :=
  (allAssignments (List.finRange n) L).countP (simpleWord G)

theorem rootedCycleCount_pos_iff (G : SimpleGraphFin n) (hl : 3 ≤ L) :
    0 < rootedCycleCount G L ↔ G.HasCycleOfLen L := by
  rw [rootedCycleCount, List.countP_pos_iff]
  constructor
  · rintro ⟨c,_,hc⟩
    obtain ⟨walk, inj⟩ := simpleWord_iff.mp hc
    exact ⟨hl,c,inj,walk⟩
  · rintro ⟨_,c,inj,walk⟩
    exact ⟨c,assignments_mem c (fun _ => List.mem_finRange _),simpleWord_iff.mpr ⟨walk,inj⟩⟩

/-- The integer form of the uniform random-cut trace identity. Dividing by
`2^n` gives a retention probability of `2^(1-L)` for each rooted simple cycle. -/
theorem randomCut_trace_sum (G : SimpleGraphFin n) (hl : 3 ≤ L) (heven : L % 2 = 0)
    (girth : ∀ s, s ≤ L/2 → s % 2 = 0 → ¬ G.HasCycleOfLen s) :
    ((allAssignments [false,true] n).map (fun c => nonbacktrackingTrace (cutGraph G c) L)).sum =
    2 * 2^(n-L) * rootedCycleCount G L := by
  let colors := allAssignments [false,true] n
  let words := allAssignments (List.finRange n) L
  let factor := 2 * 2^(n-L)
  have contribution (w : Fin L → Fin n) : colors.countP (fun c => nbWord (cutGraph G c) w) =
      if simpleWord G w then factor else 0 := by
    by_cases simple : simpleWord G w = true
    · obtain ⟨adj,inj⟩ := simpleWord_iff.mp simple
      rw [ite_eq_left simple]
      dsimp only [factor]
      rw [← randomCut_cycleColorings (by omega) heven inj]
      apply List.countP_congr
      intro c _
      have nb : CyclicNonbacktracking w := fun i eq => cyclicStep_twice_ne hl i (inj eq)
      simp [nbWord_iff, cutGraph_walk_iff, adj, nb, Alternates]
    · rw [ite_eq_right simple, List.countP_eq_zero]
      intro c _ h
      have cut := nbWord_iff.mp h
      exact simple (simpleWord_iff.mpr ⟨((cutGraph_walk_iff G c w).mp cut.1).1,
        cut_nonbacktracking_injective G c hl girth cut.1 cut.2⟩)
  have transpose := sumMap_swap colors words (fun c w => (nbWord (cutGraph G c) w).toNat)
  change (colors.map (fun c => words.countP (nbWord (cutGraph G c)))).sum = factor * words.countP (simpleWord G)
  simp only [← countP_sumMap] at transpose
  rw [transpose]
  simp only [contribution]
  induction words with
  | nil => simp
  | cons w ws ih =>
    cases h : simpleWord G w <;> simp [h, ih, Nat.mul_add, Nat.add_comm]

/-! ## XOR and external ear replacements -/

variable {n : Nat}

/-- Number of actual unordered edges shared by the fixed support and the detour. -/
def overlapCount (C Y : SimpleGraphFin n) : Nat :=
  (edgeList Y).countP (fun e => C.adj e.1 e.2)

/-- Integral support accounting for a binary detour, including disconnected outputs. -/
theorem edgeCount_xor (C Y : SimpleGraphFin n) :
    edgeCount (xorGraph C Y) + 2 * overlapCount C Y = edgeCount C + edgeCount Y := by
  let pairs := (List.finRange n).flatMap (fun u => (List.finRange n).map (Prod.mk u))
  let bit (H : SimpleGraphFin n) (e : Fin n × Fin n) := decide (e.1 < e.2) && H.adj e.1 e.2
  have count (H : SimpleGraphFin n) : edgeCount H = pairs.countP (bit H) := by
    rw [← edgeList_length, List.countP_eq_length_filter]
    rfl
  have xorBit : bit (xorGraph C Y) = fun e => bit C e ^^ bit Y e := by
    funext e
    by_cases h : e.1 < e.2 <;> simp [bit, xorGraph, h]
  have overlap : overlapCount C Y = pairs.countP (fun e => bit C e && bit Y e) := by
    change ((pairs.filter (bit Y)).countP (fun e => C.adj e.1 e.2)) = _
    rw [List.countP_filter]
    congr 1
    funext e
    by_cases h : e.1 < e.2 <;> simp [bit, h]
  simpa only [count, xorBit, overlap] using xor_count_identity pairs (bit C) (bit Y)

/-- Saving one edge amounts to an exact overlap equation. -/
theorem xor_saving_one_iff (C Y : SimpleGraphFin n) :
    edgeCount (xorGraph C Y) + 1 = edgeCount C ↔ edgeCount Y + 1 = 2 * overlapCount C Y := by
  have := edgeCount_xor C Y
  omega

theorem xor_saving_one_iff_odd_half (C Y : SimpleGraphFin n) :
    edgeCount (xorGraph C Y) + 1 = edgeCount C ↔
      edgeCount Y % 2 = 1 ∧ overlapCount C Y = (edgeCount Y + 1) / 2 := by
  rw [xor_saving_one_iff]
  omega

theorem xorGraph_cancel_left (C Y : SimpleGraphFin n) : xorGraph C (xorGraph C Y) = Y := by
  cases Y with
  | mk adj symm loopless =>
    unfold xorGraph
    congr 1
    funext a b
    change (C.adj a b ^^ (C.adj a b ^^ adj a b)) = adj a b
    cases C.adj a b <;> cases adj a b <;> rfl

/-- Translation by an even support identifies the unrestricted saving-one equation
with the existence of an even support of the target weight. -/
theorem exists_even_detour_iff {G C : SimpleGraphFin n} (hc : EvenSubgraph G C)
    (L : Nat) (hsize : edgeCount C = L+1) :
    (∃ Y, EvenSubgraph G Y ∧ edgeCount Y + 1 = 2 * overlapCount C Y) ↔
    ∃ S, EvenSubgraph G S ∧ edgeCount S = L := by
  constructor
  · rintro ⟨Y, he, h⟩
    have saved := (xor_saving_one_iff C Y).mpr h
    exact ⟨xorGraph C Y, evenSubgraph_xor hc he, by omega⟩
  · rintro ⟨S, he, h⟩
    refine ⟨xorGraph C S, evenSubgraph_xor hc he, (xor_saving_one_iff C _).mp ?_⟩
    rw [xorGraph_cancel_left, h, hsize]

/-- Counts agree on any finite catalogue closed under the XOR permutation.
In particular this applies to the complete cycle space, with each support listed once. -/
theorem count_saving_one_of_xor_perm (C : SimpleGraphFin n) (L : Nat) (hsize : edgeCount C = L+1)
    (states : List (SimpleGraphFin n)) (perm : (states.map (xorGraph C)).Perm states) :
    states.countP (fun Y => decide (edgeCount Y + 1 = 2 * overlapCount C Y)) =
      states.countP (fun S => decide (edgeCount S = L)) := by
  rw [← perm.countP_eq (fun S => decide (edgeCount S = L)), List.countP_map]
  apply List.countP_congr
  intro Y _
  simp only [Function.comp_apply, decide_eq_true_eq]
  rw [← xor_saving_one_iff]
  omega

/-- Edges of a path described by its starting vertex and subsequent vertices. -/
def pathEdgesFrom {n} (u : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | v :: vs => sortedEdge u v :: pathEdgesFrom v vs

private theorem pathEdges_length (u : Fin n) (vs : List (Fin n)) : (pathEdgesFrom u vs).length = vs.length := by
  induction vs generalizing u <;> simp_all [pathEdgesFrom]

private theorem pathEdge_vertices {u : Fin n} {vs : List (Fin n)} {e} (he : e ∈ pathEdgesFrom u vs) :
    e.1 ∈ u :: vs ∧ e.2 ∈ u :: vs := by
  induction vs generalizing u with
  | nil => contradiction
  | cons v vs ih =>
    rcases List.mem_cons.mp he with rfl | rest
    · unfold sortedEdge
      split <;> simp
    · exact ⟨List.mem_cons_of_mem _ (ih rest).1, List.mem_cons_of_mem _ (ih rest).2⟩

private theorem pathEdges_nodup (u : Fin n) (vs : List (Fin n)) (simple : (u :: vs).Nodup) :
    (pathEdgesFrom u vs).Nodup := by
  induction vs generalizing u with
  | nil => simp [pathEdgesFrom]
  | cons v vs ih =>
    have ⟨absent,tail⟩ := List.nodup_cons.mp simple
    apply List.nodup_cons.mpr ⟨?_, ih v tail⟩
    intro m
    have vertices := pathEdge_vertices m
    unfold sortedEdge at vertices
    split at vertices
    · exact absent vertices.1
    · exact absent vertices.2

private theorem endpointParityStep (a b c : Bool) (m : Nat) (different : ¬ (a = true ∧ b = true))
    (parity : m % 2 = (b ^^ c).toNat) : (m + (a || b).toNat) % 2 = (a ^^ c).toNat := by
    cases a <;> cases b <;> cases c <;> simp_all <;> omega

private theorem pathEdges_parity (u : Fin n) (vs : List (Fin n)) (simple : (u :: vs).Nodup) (z : Fin n) :
    edgeDegree (pathEdgesFrom u vs) z % 2 = ((u == z) ^^ (vs.getLastD u == z)).toNat := by
  induction vs generalizing u with
  | nil => simp [pathEdgesFrom, edgeDegree]
  | cons v vs ih =>
    have ⟨hu,hs⟩ := List.nodup_cons.mp simple
    have ne : u ≠ v := fun eq => hu (eq ▸ List.mem_cons_self)
    have inc : ((sortedEdge u v).1 = z ∨ (sortedEdge u v).2 = z) ↔ u = z ∨ v = z := by
      unfold sortedEdge; split <;> simp [or_comm]
    have hd : edgeDegree (pathEdgesFrom u (v::vs)) z = edgeDegree (pathEdgesFrom v vs) z +
        (if u = z ∨ v = z then 1 else 0) := by simp only [pathEdgesFrom, edgeDegree, List.countP_cons, decide_eq_true_eq, inc]
    have one : (if u = z ∨ v = z then 1 else 0) = ((u == z) || (v == z)).toNat := by
      by_cases h₁ : u = z <;> by_cases h₂ : v = z <;> simp [Bool.beq_eq_decide_eq,h₁,h₂]
    have exclusive : ¬ ((u == z) = true ∧ (v == z) = true) := by
      simp only [beq_iff_eq]; exact fun ⟨h₁,h₂⟩ => ne (h₁.trans h₂.symm)
    have last : (v::vs).getLastD u = vs.getLastD v := List.getLastD_cons
    rw [hd, one, last]
    exact endpointParityStep _ _ _ _ exclusive (ih v hs)

/-- One arc of the old support and one external simple path with the same ends.
The tail of each path includes its terminal vertex. Interior new vertices
are absent from the old support. -/
structure ExternalEar (G C : SimpleGraphFin n) where
  start : Fin n
  old : List (Fin n)
  replacement : List (Fin n)
  oldSimple : (start :: old).Nodup
  newSimple : (start :: replacement).Nodup
  sameEnd : old.getLastD start = replacement.getLastD start
  distinctEnds : start ≠ old.getLastD start
  oldInCycle : pathEdgesFrom start old ⊆ edgeList C
  newInGraph : pathEdgesFrom start replacement ⊆ edgeList G
  newOffCycle : ∀ e ∈ pathEdgesFrom start replacement, e ∉ edgeList C
  external : ∀ v ∈ replacement.dropLast, C.degree v = 0

def ExternalEar.edges {G C : SimpleGraphFin n} (ear : ExternalEar G C) :=
  pathEdgesFrom ear.start ear.old ++ pathEdgesFrom ear.start ear.replacement

private theorem ExternalEar.parity {G C : SimpleGraphFin n} (ear : ExternalEar G C) (v : Fin n) :
    edgeDegree ear.edges v % 2 = 0 := by
  have a := pathEdges_parity ear.start ear.old ear.oldSimple v
  have b := pathEdges_parity ear.start ear.replacement ear.newSimple v
  rw [ear.sameEnd] at a
  change (List.countP _ (_ ++ _)) % 2 = 0
  rw [List.countP_append]
  unfold edgeDegree at a b
  omega

private theorem ExternalEar.edges_supported {G C : SimpleGraphFin n} (ear : ExternalEar G C)
    (sub : EvenSubgraph G C) : ear.edges ⊆ edgeList G := by
  rintro ⟨u,v⟩ m
  obtain old | new := List.mem_append.mp m
  · have e := mem_edgeList.mp (ear.oldInCycle old)
    exact mem_edgeList.mpr ⟨e.1,sub.1 _ _ e.2⟩
  · exact ear.newInGraph new

private theorem ExternalEar.overlap_and_size {G C : SimpleGraphFin n} (ear : ExternalEar G C) :
    ear.edges.countP (fun e => C.adj e.1 e.2) = ear.old.length ∧ ear.edges.length = ear.old.length + ear.replacement.length := by
  have old : (pathEdgesFrom ear.start ear.old).countP (fun e => C.adj e.1 e.2) = _ :=
    List.countP_eq_length.mpr (fun ⟨_,_⟩ he => (mem_edgeList.mp (ear.oldInCycle he)).2)
  have new : (pathEdgesFrom ear.start ear.replacement).countP (fun e => C.adj e.1 e.2) = 0 := by
    apply List.countP_eq_zero.mpr
    rintro ⟨u,v⟩ he hadj
    exact ear.newOffCycle _ he (mem_edgeList.mpr ⟨(mem_edgeList.mp (ear.newInGraph he)).1,hadj⟩)
  simp [ExternalEar.edges, old, new, pathEdges_length]

private theorem canonicalEdgeList_perm {es : List (Fin n × Fin n)} (disjoint : es.Nodup)
    (canon : ∀ e ∈ es, e.1 < e.2) : (edgeList (fromEdgeList es)).Perm es := by
  apply (List.perm_ext_iff_of_nodup (edgeList_nodup _) disjoint).mpr
  rintro ⟨u,v⟩
  simp only [mem_edgeList, fromEdgeList_adj]
  constructor
  · rintro ⟨lt, _, huv | hvu⟩
    · exact huv
    · have : v < u := canon _ hvu
      omega
  · intro huv
    have : u < v := canon _ huv
    exact ⟨this, by omega, .inl huv⟩

theorem ExternalEar.edges_nodup {G C : SimpleGraphFin n} (ear : ExternalEar G C) : ear.edges.Nodup := by
  apply List.nodup_append.mpr
  exact ⟨pathEdges_nodup _ _ ear.oldSimple, pathEdges_nodup _ _ ear.newSimple,
    fun e he f hf eq => ear.newOffCycle f hf (eq ▸ ear.oldInCycle he)⟩

/-- Select distinct edges across any number of ears. The signed saving-one
equation reduces to the difference between the total old and new arc lengths.
Connectivity of the resulting support can be tested separately by its marked coefficient. -/
theorem earFamily_saving_one {G C : SimpleGraphFin n} (hc : EvenSubgraph G C) (ears : List (ExternalEar G C))
    (disjoint : (ears.flatMap ExternalEar.edges).Nodup) :
    let Y := fromEdgeList (ears.flatMap ExternalEar.edges)
    EvenSubgraph G Y ∧ (edgeCount (xorGraph C Y) + 1 = edgeCount C ↔
      (ears.map (fun p => p.old.length)).sum = (ears.map (fun p => p.replacement.length)).sum + 1) := by
  let es := ears.flatMap ExternalEar.edges
  have sub : es ⊆ edgeList G := by
    intro e he
    obtain ⟨ear, _, own⟩ := List.mem_flatMap.mp he
    exact ear.edges_supported hc own
  have canon := fun e he => edgeList_canonical G e (sub (a := e) he)
  have hz (vs : List (ExternalEar G C)) (v : Fin n) : edgeDegree (vs.flatMap ExternalEar.edges) v % 2 = 0 := by
    induction vs with
    | nil => simp [edgeDegree]
    | cons a vs ih =>
      have := a.parity v
      simp only [edgeDegree, List.flatMap_cons, List.countP_append] at *
      omega
  have same := canonicalEdgeList_perm disjoint canon
  have counts (vs : List (ExternalEar G C)) :
      (vs.flatMap ExternalEar.edges).countP (fun e => C.adj e.1 e.2) = (vs.map (fun p => p.old.length)).sum ∧
      (vs.flatMap ExternalEar.edges).length = (vs.map (fun p => p.old.length)).sum + (vs.map (fun p => p.replacement.length)).sum := by
    induction vs with
    | nil => simp
    | cons a vs ih =>
      have ab := a.overlap_and_size
      simp only [List.flatMap_cons, List.countP_append, List.length_append, List.map_cons, List.sum_cons]
      rw [ab.1, ab.2, ih.1, ih.2]
      omega
  have c := counts ears
  refine ⟨⟨fromEdgeList_supported sub, fun v => by rw [degree_fromEdgeList disjoint canon]; exact hz ears v⟩, ?_⟩
  rw [xor_saving_one_iff, edgeCount_fromEdgeList disjoint canon]
  change _ + 1 = 2 * (edgeList (fromEdgeList es)).countP _ ↔ _
  rw [same.countP_eq, c.1, c.2]
  omega

private theorem cycleEdges_in_host {G : SimpleGraphFin n} {w : Fin L → Fin n} (walk : WalkEdges G w) :
    cyclicEdges w ⊆ edgeList G := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  apply sortedEdge_mem_of_adj (edgeList_canonical G)
  rw [fromEdgeList_edgeList_eq]
  exact walk i

private theorem pinned_cycle_of_circuit {S : SimpleGraphFin n} (circuit : IsCircuitSupport (edgeList S)) :
    S.HasCycleOfLen (edgeCount S) := by
  obtain ⟨l,hl,c,inj,p⟩ := circuit
  have size : edgeCount S = l := by simpa [edgeList_length, cyclicEdges] using p.length_eq
  rw [size]
  exact cycle_in_ambient (fromEdgeList_supported p.symm.subset) (hasCycleOfLen_cyclicEdges hl inj)

/-- Exact detour criterion. Relative to any even support of size `L+1`, the
saving equation together with one odd marked coefficient is equivalent to a
simple `L`-cycle in the host. The detour may be a general even edge set. -/
theorem exists_marked_detour_iff_cycle {G C : SimpleGraphFin n} (hc : EvenSubgraph G C) (hsize : edgeCount C = L+1) :
    (∃ Y, EvenSubgraph G Y ∧ edgeCount Y + 1 = 2 * overlapCount C Y ∧
      ∃ e, markedCircuitCount (edgeList (xorGraph C Y)) e % 2 = 1) ↔ G.HasCycleOfLen L := by
  constructor
  · rintro ⟨Y,even,gain,e,odd⟩
    let S := xorGraph C Y
    have output := evenSubgraph_xor hc even
    have saved := (xor_saving_one_iff C Y).mpr gain
    have len : edgeCount S = L := by dsimp [S]; omega
    have circuit := ((markedCircuitCount_odd_iff_marked_circuit (edgeList S) (edgeList_nodup S)
      (edgeList_canonical S) e).mp odd).2
    exact len ▸ cycle_in_ambient output.1 (pinned_cycle_of_circuit circuit)
  · rintro ⟨hl,c,inj,walk⟩
    let s := cyclicEdges c
    let S := fromEdgeList s
    have sub : s ⊆ edgeList G := cycleEdges_in_host walk
    have canon := fun e he => edgeList_canonical G e (sub (a := e) he)
    have nd : s.Nodup := cyclicEdges_nodup hl inj
    have es : EvenSubgraph G S := ⟨fromEdgeList_supported sub, fun v => by
      rw [degree_fromEdgeList nd canon]; exact cyclicEdges_degree_even hl inj v⟩
    have len : edgeCount S = L := by
      dsimp only [S]
      rw [edgeCount_fromEdgeList nd canon]
      simp [s, cyclicEdges]
    have p := canonicalEdgeList_perm nd canon
    let i : Fin L := ⟨0,by omega⟩
    let e := sortedEdge (c i) (c (cyclicStep i))
    have mem : e ∈ edgeList S := p.mem_iff.mpr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    refine ⟨xorGraph C S,evenSubgraph_xor hc es, (xor_saving_one_iff C _).mp ?_, e, ?_⟩
    · rw [xorGraph_cancel_left, len, hsize]
    · rw [xorGraph_cancel_left]
      exact (markedCircuitCount_odd_iff_marked_circuit (edgeList S) (edgeList_nodup S)
        (edgeList_canonical S) e).mpr ⟨mem, L, hl, c, inj, p⟩

namespace Hexagon72

/-- Replace the twelve vertices of K₆,₆ by port hexagons. Left blocks use the
natural order; right blocks alternate the orders 012345 and 024153. -/
private def rows : Array (List (Fin 72)) := #[
    [1,5,36], [0,2,42], [1,3,48], [2,4,54], [3,5,60], [0,4,66],
    [7,11,37], [6,8,45], [7,9,49], [8,10,57], [9,11,61], [6,10,69],
    [13,17,38], [12,14,43], [13,15,50], [14,16,55], [15,17,62], [12,16,67],
    [19,23,39], [18,20,47], [19,21,51], [20,22,59], [21,23,63], [18,22,71],
    [25,29,40], [24,26,44], [25,27,52], [26,28,56], [27,29,64], [24,28,68],
    [31,35,41], [30,32,46], [31,33,53], [32,34,58], [33,35,65], [30,34,70],
    [0,37,41], [6,36,38], [12,37,39], [18,38,40], [24,39,41], [30,36,40],
    [1,43,47], [13,42,44], [25,43,45], [7,44,46], [31,45,47], [19,42,46],
    [2,49,53], [8,48,50], [14,49,51], [20,50,52], [26,51,53], [32,48,52],
    [3,55,59], [15,54,56], [27,55,57], [9,56,58], [33,57,59], [21,54,58],
    [4,61,65], [10,60,62], [16,61,63], [22,62,64], [28,63,65], [34,60,64],
    [5,67,71], [17,66,68], [29,67,69], [11,68,70], [35,69,71], [23,66,70]
  ]

private def nbrs (u : Fin 72) := rows[u.val]!

set_option maxRecDepth 8192 in
def graph : SimpleGraphFin 72 where
  adj u v := (nbrs u).contains v
  symm := by decide
  loopless := by decide

set_option maxRecDepth 8192 in
theorem cubic : ∀ v, graph.degree v = 3 := by decide

/-- A finite kernel-checkable search for a simple return to the initial vertex. -/
private def finish (start last : Fin 72) (seen : List (Fin 72)) : Nat → Bool
  | 0 => graph.adj last start
  | fuel+1 => (nbrs last).any fun next =>
    !seen.contains next && finish start next (next :: seen) fuel

private def search (k : Nat) : Bool :=
  (List.finRange 72).any fun start => finish start start [start] (k-1)

private theorem search_complete {k} (cyc : graph.HasCycleOfLen k) : search k = true := by
  obtain ⟨hl, c, inj, adj⟩ := cyc
  let root : Fin k := ⟨0,by omega⟩
  have trail (fuel : Nat) (i : Fin k) (budget : i.val+fuel+1=k) (seen : List (Fin 72))
      (fresh : ∀ j : Fin k, i.val < j.val → c j ∉ seen) :
      finish (c root) (c i) seen fuel = true := by
    induction fuel generalizing i seen with
    | zero =>
      have last : i.val+1=k := by omega
      have close : cyclicStep i = root := by apply Fin.ext; simp [cyclicStep,root,last]
      exact close ▸ adj i
    | succ fuel ih =>
      let j : Fin k := ⟨i.val+1,by omega⟩
      have nxt : cyclicStep i = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      apply List.any_eq_true.mpr
      refine ⟨c j, List.contains_iff_mem.mp (show graph.adj (c i) (c j) = true from nxt ▸ adj i), ?_⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,ih j (by dsimp [j]; omega) _ ?_⟩
      · simp [fresh j (by dsimp [j]; omega)]
      · intro t ht
        have ne : c t ≠ c j := fun eq => (show t.val ≠ j.val by omega) (congrArg Fin.val (inj eq))
        have earlier : i.val < t.val := by dsimp [j] at ht; omega
        simp [ne, fresh t earlier]
  apply List.any_eq_true.mpr
  exact ⟨c root,List.mem_finRange _, trail (k-1) root (by dsimp [root]; omega) [c root]
    (fun j hj => by simp; exact fun e => (show j.val ≠ root.val by omega) (congrArg Fin.val (inj e)))⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem searches : [3,4,5,8].all (fun k => !search k) = true := by decide

theorem no_short_or_eight (k : Nat) (hk : k ≤ 5 ∨ k = 8) : ¬ graph.HasCycleOfLen k := by
  intro h
  have lower := h.1
  have mem : k ∈ [3,4,5,8] := by simp; omega
  have no := (List.all_eq_true.mp searches) k mem
  simp [search_complete h] at no

/-- A covering family of explicit chordless nine-cycles. -/
private def witnesses : List (List (Fin 72)) := [
    [0,1,42,43,13,12,38,37,36], [2,3,54,55,15,14,50,49,48], [4,5,66,67,17,16,62,61,60], [18,19,47,46,31,30,41,40,39], [20,21,59,58,33,32,53,52,51], [22,23,71,70,35,34,65,64,63],
    [6,11,69,68,67,17,12,38,37], [7,8,49,48,53,32,31,46,45], [9,10,61,60,65,34,33,58,57], [13,14,50,51,52,26,25,44,43], [15,16,62,63,64,28,27,56,55], [24,29,68,69,70,35,30,41,40],
    [0,5,66,71,70,35,30,41,36], [1,2,48,53,32,31,46,47,42], [3,4,60,65,34,33,58,59,54], [6,7,45,44,43,13,12,38,37], [8,9,57,56,55,15,14,50,49], [12,13,43,44,25,24,40,39,38],
    [10,11,69,68,67,17,16,62,61], [12,17,67,66,71,23,18,39,38], [13,14,50,51,20,19,47,42,43], [14,15,55,56,27,26,52,51,50], [15,16,62,63,22,21,59,54,55], [16,17,67,68,29,28,64,63,62]
  ]

private def vertexAt (xs : List (Fin 72)) (i : Fin 9) := xs.getD i.val 0

private def validNine (xs : List (Fin 72)) : Bool :=
  decide ((∀ i j, vertexAt xs i = vertexAt xs j → i = j) ∧
    (∀ i j, graph.adj (vertexAt xs i) (vertexAt xs j) = decide (j = cyclicStep i ∨ i = cyclicStep j)))

set_option maxRecDepth 8192 in
private theorem nines_valid : witnesses.all validNine = true := by decide

private def hasExternal (xs : List (Fin 72)) : Bool :=
  (List.finRange 9).all fun i => (nbrs (vertexAt xs i)).any fun z =>
    (List.finRange 9).all fun j => z != vertexAt xs j

set_option maxRecDepth 8192 in
private theorem external_valid : witnesses.all hasExternal = true := by decide

private def noTwoStep (xs : List (Fin 72)) : Bool :=
  (List.finRange 9).all fun i => (nbrs (vertexAt xs i)).all fun z =>
    ((List.finRange 9).any fun t => z == vertexAt xs t) ||
    ((List.finRange 9).all fun j => i == j || !(graph.adj z (vertexAt xs j)))

set_option maxRecDepth 8192 in
private theorem noTwoStep_valid : witnesses.all noTwoStep = true := by decide

private def coveredEdges := witnesses.flatMap (fun xs => cyclicEdges (vertexAt xs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem all_covered :
    (List.finRange 72).all (fun u => (nbrs u).all (fun v => coveredEdges.contains (sortedEdge u v))) = true := by
  decide

/-- Every graph edge lies on a chordless C9, certified by a vertex ordering. -/
theorem edge_on_induced_nine_no_two_step (u v : Fin 72) (edge : graph.adj u v = true) :
    ∃ c : Fin 9 → Fin 72, Function.Injective c ∧ sortedEdge u v ∈ cyclicEdges c ∧
      (∀ i j, graph.adj (c i) (c j) = decide (j = cyclicStep i ∨ i = cyclicStep j)) ∧
      (∀ i, ∃ z, graph.adj (c i) z = true ∧ ∀ j, z ≠ c j) ∧
      ∀ i j, i ≠ j → ∀ z, (∀ t, z ≠ c t) → graph.adj (c i) z = true → graph.adj z (c j) = false := by
  have row := (List.all_eq_true.mp all_covered) u (List.mem_finRange u)
  have he := (List.all_eq_true.mp row) v (List.contains_iff_mem.mp edge)
  obtain ⟨xs, member, covered⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp he)
  have valid := of_decide_eq_true ((List.all_eq_true.mp nines_valid) xs member)
  refine ⟨vertexAt xs, valid.1, covered, valid.2, ?_, ?_⟩
  · intro i
    have hx := (List.all_eq_true.mp external_valid) xs member
    obtain ⟨z, fromRow, outside⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hx) i (List.mem_finRange _))
    exact ⟨z, List.contains_iff_mem.mpr fromRow, fun j => by
      simpa using (List.all_eq_true.mp outside) j (List.mem_finRange _)⟩
  · intro i j ne z outside adj
    have hx := (List.all_eq_true.mp noTwoStep_valid) xs member
    have row := (List.all_eq_true.mp hx) i (List.mem_finRange _)
    have disj := (List.all_eq_true.mp row) z (List.contains_iff_mem.mp adj)
    rcases Bool.or_eq_true_iff.mp disj with inside | restricted
    · obtain ⟨t, _, eq⟩ := List.any_eq_true.mp inside
      exact False.elim (outside t (beq_iff_eq.mp eq))
    · have rule := (List.all_eq_true.mp restricted) j (List.mem_finRange _)
      simpa [ne] using rule

theorem edge_on_induced_nine (u v : Fin 72) (edge : graph.adj u v = true) :
    ∃ c : Fin 9 → Fin 72, Function.Injective c ∧ sortedEdge u v ∈ cyclicEdges c ∧
      (∀ i j, graph.adj (c i) (c j) = decide (j = cyclicStep i ∨ i = cyclicStep j)) ∧
      ∀ i, ∃ z, graph.adj (c i) z = true ∧ ∀ j, z ≠ c j := by
  obtain ⟨c,inj,mark,adj,outer,_⟩ := edge_on_induced_nine_no_two_step u v edge
  exact ⟨c,inj,mark,adj,outer⟩

theorem girth_six : graph.HasCycleOfLen 6 ∧ ∀ k < 6, ¬ graph.HasCycleOfLen k := by
  constructor
  · let c (i : Fin 6) : Fin 72 := ⟨i.val, by omega⟩
    refine ⟨by decide, c, fun i j eq => Fin.ext (congrArg (fun z : Fin 72 => z.val) eq), ?_⟩
    decide +revert
  · exact fun k h => no_short_or_eight k (.inl (by omega))

theorem has_sixteen : graph.HasCycleOfLen 16 := by
  let vs : List (Fin 72) := [0,1,2,3,4,5,66,67,68,29,24,40,39,38,37,36]
  let c (i : Fin 16) := vs.getD i.val 0
  refine ⟨by decide, c, ?_, ?_⟩
  · change ∀ i j : Fin 16, c i = c j → i = j
    decide +revert
  · decide +revert

/-- This cubic example obstructs both smaller dyadic scales and shortening
any of its induced C9s to an even eight-edge support. -/
theorem no_even_four_or_eight {H : SimpleGraphFin 72} (even : EvenSubgraph graph H) :
    edgeCount H ≠ 4 ∧ edgeCount H ≠ 8 := by
  constructor
  · intro size
    have cyc := hasCycleOfLen_of_evenSubgraph_lt_twice_girth even size (by decide)
      (fun t h => no_short_or_eight t (.inl (by omega)))
    obtain ⟨l,c,inj,step⟩ := cyc
    exact no_short_or_eight 4 (.inl (by decide)) ⟨l,c,inj,fun i => even.1 _ _ (step i)⟩
  · intro size
    have cyc := hasCycleOfLen_of_evenSubgraph_lt_twice_girth even size (by decide)
      (fun t h => no_short_or_eight t (.inl (by omega)))
    obtain ⟨l,c,inj,step⟩ := cyc
    exact no_short_or_eight 8 (.inr rfl) ⟨l,c,inj,fun i => even.1 _ _ (step i)⟩

theorem rank_scale : 2^(edgeCount graph - (72-1)).log2 = 32 := by
  have sum := handshake graph
  rw [funext cubic] at sum
  have size : ((List.finRange 72).map (fun _ => 3)).sum = 216 := by decide
  rw [size] at sum
  have edges : edgeCount graph = 108 := by omega
  rw [edges]
  decide

end Hexagon72

/-- Three copies of `K₄` minus the edge between their terminals, joined in a ring. -/
def diamondNecklace : SimpleGraphFin 12 := fromEdgeList
  [(0,2),(0,3),(1,2),(1,3),(2,3),
   (4,6),(4,7),(5,6),(5,7),(6,7),
   (8,10),(8,11),(9,10),(9,11),(10,11),
   (1,4),(5,8),(0,9)]

theorem diamondNecklace_cubic : ∀ v, diamondNecklace.degree v = 3 := by decide

/-- Reachability using undirected edges different from the designated pair. -/
inductive EdgeAvoidingReach {n} (G : SimpleGraphFin n) (u v : Fin n) : Fin n → Fin n → Prop where
  | refl (a) : EdgeAvoidingReach G u v a a
  | edge {a b} (h : G.adj a b = true) (ab : (a,b) ≠ (u,v)) (ba : (a,b) ≠ (v,u)) :
      EdgeAvoidingReach G u v a b
  | symm {a b} : EdgeAvoidingReach G u v a b → EdgeAvoidingReach G u v b a
  | trans {a b c} : EdgeAvoidingReach G u v a b → EdgeAvoidingReach G u v b c → EdgeAvoidingReach G u v a c

private def necklaceOrder : Fin 12 → Fin 12 := fun i =>
  ([0,2,3,1,4,6,7,5,8,10,11,9] : List (Fin 12))[i.val]'(by simp)

private def necklaceAt (s : Fin 12) (j : Nat) : Fin 12 := necklaceOrder ⟨(s.val+j)%12, by omega⟩

private theorem necklace_span_after_delete (u v : Fin 12) :
    ∃ s : Fin 12, (∀ a : Fin 12, ∃ j : Fin 12, necklaceAt s j.val = a) ∧
      ∀ j : Fin 11, diamondNecklace.adj (necklaceAt s j.val) (necklaceAt s (j.val+1)) = true ∧
        (necklaceAt s j.val,necklaceAt s (j.val+1)) ≠ (u,v) ∧
        (necklaceAt s j.val,necklaceAt s (j.val+1)) ≠ (v,u) := by decide +revert

/-- Removing any single edge leaves the diamond necklace connected. -/
theorem diamondNecklace_connected_after_deletion (u v a b : Fin 12) : EdgeAvoidingReach diamondNecklace u v a b := by
  obtain ⟨s,onto,step⟩ := necklace_span_after_delete u v
  have walk (j : Nat) (hj : j < 12) : EdgeAvoidingReach diamondNecklace u v (necklaceAt s 0) (necklaceAt s j) := by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      have ⟨h,hf,hb⟩ := step ⟨j,by omega⟩
      exact .trans (ih (by omega)) (.edge h hf hb)
  obtain ⟨i,rfl⟩ := onto a
  obtain ⟨j,rfl⟩ := onto b
  exact .trans (.symm (walk i.val i.isLt)) (walk j.val j.isLt)

private def necklaceRow (i : Fin 12) : List (Fin 12) :=
  ([[9,2,3], [4,2,3], [0,1,3], [0,1,2],
    [1,6,7], [8,6,7], [4,5,7], [4,5,6],
    [5,10,11], [0,10,11], [8,9,11], [8,9,10]] : List (List (Fin 12)))[i.val]'(by simp)

private theorem necklaceRow_perm (v : Fin 12) : ((List.finRange 12).filter (diamondNecklace.adj v)).Perm (necklaceRow v) := by
  decide +revert

private def diamondBit (H : SimpleGraphFin 12) (u v : Fin 12) := if u ≤ v then H.adj u v else H.adj v u

private theorem necklaceDegreeRow (H : SimpleGraphFin 12) (he : EvenSubgraph diamondNecklace H) (v : Fin 12) :
    H.degree v = ((necklaceRow v).map (fun t => (diamondBit H v t).toNat)).sum := by
  have sub : (List.finRange 12).countP (H.adj v) = ((List.finRange 12).filter (diamondNecklace.adj v)).countP (H.adj v) := by
    rw [List.countP_filter]
    apply List.countP_congr
    intro t _
    cases h : H.adj v t with
    | false => simp
    | true => simp [he.1 v t h]
  have bit (t : Fin 12) : diamondBit H v t = H.adj v t := by unfold diamondBit; split <;> simp [H.symm t v]
  change (List.finRange 12).countP (H.adj v) = _
  rw [sub,(necklaceRow_perm v).countP_eq]
  simp only [bit]
  induction necklaceRow v with
  | nil => rfl
  | cons a s ih => cases h : H.adj v a <;> simp [h, ih, Nat.add_comm]

private theorem diamond_parity_table (p q ac ad bc bd cd : Bool)
    (da db dc dd : Nat)
    (a : da = p.toNat+(ac.toNat+ad.toNat)) (b : db = q.toNat+(bc.toNat+bd.toNat))
    (c : dc = ac.toNat+(bc.toNat+cd.toNat)) (d : dd = ad.toNat+(bd.toNat+cd.toNat))
    (ea : da%2=0) (eb : db%2=0) (ec : dc%2=0) (ed : dd%2=0) :
    p = q ∧ (p = true → 6 ≤ da+db+dc+dd ∧ da+db+dc+dd ≤ 8) := by
  subst da; subst db; subst dc; subst dd
  revert ea eb ec ed
  decide +revert

/-- Each used connector forces both connector bits of every diamond. Each block
then contributes degree sum six or eight. -/
theorem diamondNecklace_marked_interval (H : SimpleGraphFin 12) (he : EvenSubgraph diamondNecklace H)
    (mark : H.adj 0 9 = true) : 9 ≤ edgeCount H ∧ edgeCount H ≤ 12 := by
  have row := necklaceDegreeRow H he
  have block0 := diamond_parity_table
    (diamondBit H 0 9) (diamondBit H 1 4) (diamondBit H 0 2) (diamondBit H 0 3)
    (diamondBit H 1 2) (diamondBit H 1 3) (diamondBit H 2 3)
    (H.degree 0) (H.degree 1) (H.degree 2) (H.degree 3)
    (row 0)
    (row 1)
    (row 2)
    (row 3)
    (he.2 0) (he.2 1) (he.2 2) (he.2 3)
  have block4 := diamond_parity_table
    (diamondBit H 4 1) (diamondBit H 5 8) (diamondBit H 4 6) (diamondBit H 4 7)
    (diamondBit H 5 6) (diamondBit H 5 7) (diamondBit H 6 7)
    (H.degree 4) (H.degree 5) (H.degree 6) (H.degree 7)
    (row 4)
    (row 5)
    (row 6)
    (row 7)
    (he.2 4) (he.2 5) (he.2 6) (he.2 7)
  have block8 := diamond_parity_table
    (diamondBit H 8 5) (diamondBit H 9 0) (diamondBit H 8 10) (diamondBit H 8 11)
    (diamondBit H 9 10) (diamondBit H 9 11) (diamondBit H 10 11)
    (H.degree 8) (H.degree 9) (H.degree 10) (H.degree 11)
    (row 8)
    (row 9)
    (row 10)
    (row 11)
    (he.2 8) (he.2 9) (he.2 10) (he.2 11)
  have m0 : diamondBit H 0 9 = true := mark
  have m4 : diamondBit H 4 1 = true := block0.1.symm.trans m0
  have m8 : diamondBit H 8 5 = true := block4.1.symm.trans m4
  obtain ⟨min0,max0⟩ := block0.2 m0
  obtain ⟨min4,max4⟩ := block4.2 m4
  obtain ⟨min8,max8⟩ := block8.2 m8
  have sum := handshake H
  change H.degree 0 + (H.degree 1 + (H.degree 2 + (H.degree 3 + (H.degree 4 + (H.degree 5 + (H.degree 6 + (H.degree 7 + (H.degree 8 + (H.degree 9 + (H.degree 10 + (H.degree 11 + 0))))))))))) = 2 * edgeCount H at sum
  omega

/-- A prescribed edge in this bridgeless cubic graph is absent from every
power-of-two even subgraph. -/
theorem diamondNecklace_marked_no_dyadic (H : SimpleGraphFin 12) (he : EvenSubgraph diamondNecklace H)
    (mark : H.adj 0 9 = true) (k : Nat) : edgeCount H ≠ 2^k := by
  obtain ⟨lo,hi⟩ := diamondNecklace_marked_interval H he mark
  intro eq
  rw [eq] at lo hi
  by_cases h : k ≤ 3
  · have bound : 2^k ≤ 2^3 := Nat.pow_le_pow_of_le (by decide) h
    omega
  · have bound : 2^4 ≤ 2^k := Nat.pow_le_pow_of_le (by decide) (by omega)
    omega

/-- A single explicit graph and edge refute prescribed-edge dyadicity under
cubicity and connectivity after deletion of each edge. -/
theorem exists_cubic_bridgeless_edge_without_dyadic_even_support :
    ∃ (G : SimpleGraphFin 12) (x y : Fin 12), G.adj x y = true ∧
      (∀ v, G.degree v = 3) ∧ (∀ u v a b, EdgeAvoidingReach G u v a b) ∧
      ∀ H, EvenSubgraph G H → H.adj x y = true → ∀ k, edgeCount H ≠ 2^k :=
  ⟨diamondNecklace, 0, 9, by decide, diamondNecklace_cubic, diamondNecklace_connected_after_deletion,
    diamondNecklace_marked_no_dyadic⟩

/-- No parity-preserving rearrangement of any nine-edge even support here saves one edge. -/
theorem Hexagon72.no_saving_one_from_nine {C : SimpleGraphFin 72}
    (even : EvenSubgraph Hexagon72.graph C) (size : edgeCount C = 9) :
    ¬ ∃ Y, EvenSubgraph Hexagon72.graph Y ∧ edgeCount Y + 1 = 2 * overlapCount C Y := by
  intro detour
  obtain ⟨S, hS, weight⟩ := (exists_even_detour_iff even 8 size).mp detour
  exact (Hexagon72.no_even_four_or_eight hS).2 weight

/-! ## A free parity bit in a bipartite edge set -/

/-- The degree sum in one class counts each crossing edge exactly once. -/
theorem sum_one_side_edgeDegree (es : List (Fin n × Fin n)) (color : Fin n → Bool)
    (cross : ∀ e ∈ es, color e.1 ≠ color e.2) :
    ((List.finRange n).map (fun v => if color v then edgeDegree es v else 0)).sum = es.length := by
  induction es with
  | nil => simp [edgeDegree, capSum_const]
  | cons e es ih =>
    have split := cross e List.mem_cons_self
    have tail := ih fun a ha => cross a (List.mem_cons_of_mem _ ha)
    let u := if color e.1 then e.1 else e.2
    have next : (fun v => if color v then edgeDegree (e::es) v else 0) =
        (fun v => (if color v then edgeDegree es v else 0) + (if u = v then 1 else 0)) := by
      funext v
      by_cases left : e.1 = v <;> by_cases right : e.2 = v <;>
        cases c₁ : color e.1 <;> cases c₂ : color e.2 <;> cases cv : color v <;>
        simp_all [u, edgeDegree]
    rw [next, sumMap_add, tail, capSum_single]
    simp

private theorem sum_even_entries (s : List α) (f : α → Nat) (even : ∀ a, f a % 2 = 0) :
    (s.map f).sum % 2 = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.map_cons, List.sum_cons]; have := even a; omega

/-- Every even edge selection in a bipartite graph has even total size. -/
theorem even_length_of_bipartite_edges (es : List (Fin n × Fin n)) (color : Fin n → Bool)
    (cross : ∀ e ∈ es, color e.1 ≠ color e.2) (even : ∀ v, edgeDegree es v % 2 = 0) :
    es.length % 2 = 0 := by
  rw [← sum_one_side_edgeDegree es color cross]
  exact sum_even_entries _ _ (fun v => by cases color v <;> simp [*])

private theorem incidenceBit_with_slack {n} (es : List (Fin n × Fin n)) (v : Fin n) :
    LowDegree 1 (fun x : Fin (es.length+1) → Bool =>
      decide (edgeDegree (selectPositions es (fun i => x i.succ)) v % 2 = 0)) := by
  let inc (i : Fin es.length) := decide (es[i.val].1 = v ∨ es[i.val].2 = v)
  let fs := (List.finRange es.length).map (fun i (x : Fin (es.length+1) → Bool) => x i.succ && inc i)
  have aff : ∀ f ∈ fs, LowDegree 1 f := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact lowDegree_and (lowDegree_coord i.succ) (lowDegree_const _)
  have eq (x : Fin (es.length+1) → Bool) : (fs.map (fun f => f x)).countP id =
      edgeDegree (selectPositions es (fun i => x i.succ)) v := by
    simp [fs, inc, edgeDegree, selectPositions, Function.comp_def, List.countP_filter, Bool.and_comm]
  simpa only [eq, Nat.pow_one, Nat.zero_mod] using lowDegree_equalResidue fs aff 0 1

/-- At any even dyadic modulus a bipartition saves one cycle-rank dimension.
The extra Boolean coordinate adds zero or one to the selected weight. -/
theorem evenSelection_bipartite_mod_pow {n} (es : List (Fin (n+1) × Fin (n+1)))
    (color : Fin (n+1) → Bool) (cross : ∀ e ∈ es, color e.1 ≠ color e.2)
    (k : Nat) (dim : n + 2^(k+1) ≤ es.length+1) :
    ∃ a b, es.Perm (a ++ b) ∧ a ≠ [] ∧ (∀ v, edgeDegree a v % 2 = 0) ∧ a.length % 2^(k+1) = 0 := by
  let selected (x : Fin (es.length+1) → Bool) := selectPositions es (fun i => x i.succ)
  let row (v : Fin n) (x : Fin (es.length+1) → Bool) := decide (edgeDegree (selected x) v.succ % 2 = 0)
  let allRows (x : Fin (es.length+1) → Bool) := (List.finRange n).all (fun v => row v x)
  have deg : LowDegree n allRows := by
    simpa only [allRows,List.length_finRange] using
      lowDegree_allRows (List.finRange n) row (fun v => incidenceBit_with_slack es v.succ)
  let fs := (List.finRange (es.length+1)).map (fun i (x : Fin (es.length+1) → Bool) => x i)
  have affine : ∀ f ∈ fs, LowDegree 1 f := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact lowDegree_coord i
  have size (x : Fin (es.length+1) → Bool) : (fs.map (fun f => f x)).countP id =
      (selected x).length + (x 0).toNat := by
    simp only [fs, List.map_map, Function.comp_def, List.countP_map, id_eq,
      List.finRange_succ, List.countP_cons, selected, selectPositions, List.length_map,
      List.countP_map, ← List.countP_eq_length_filter]
    cases x 0 <;> simp [Bool.toNat, Nat.add_comm]
  have test := lowDegree_equalResidue fs affine 0 (k+1)
  simp only [size,Nat.zero_mod] at test
  have origin : selected (fun _ => false) = [] := (selected_zero_iff es _).mpr rfl
  obtain ⟨x, nonzero, success⟩ := lowDegree_second_point (lowDegree_and deg test)
    (by have := Nat.two_pow_pos (k+1); omega) (by simp [allRows,row,origin,edgeDegree])
  obtain ⟨all,weight⟩ := Bool.and_eq_true_iff.mp success
  let a := selected x
  let b := selectPositions es (fun i => !x i.succ)
  have perm : es.Perm (a++b) := selectPositions_perm es _
  have sub : a ⊆ es := fun _ h => perm.mem_iff.mpr (List.mem_append_left _ h)
  have atSucc (i : Fin n) : edgeDegree a i.succ % 2 = 0 :=
    of_decide_eq_true ((List.all_eq_true.mp all) i (List.mem_finRange _))
  have even : ∀ v, edgeDegree a v % 2 = 0 := by
    intro v
    cases v using Fin.cases with
    | succ i => exact atSucc i
    | zero =>
      apply even_at_last_vertex a (fun e he eq => cross e (sub he) (congrArg color eq)) 0
      intro t ht
      cases t using Fin.cases with
      | zero => contradiction
      | succ i => exact atSucc i
  have evenSize := even_length_of_bipartite_edges a color (fun e he => cross e (sub he)) even
  have modSize : (a.length + (x 0).toNat) % 2^(k+1) = 0 := of_decide_eq_true weight
  have two : 2 ∣ 2^(k+1) := ⟨2^k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have low := Nat.dvd_trans two (Nat.dvd_of_mod_eq_zero modSize)
  have low' := Nat.mod_eq_zero_of_dvd low
  have unmarked : x 0 = false := by cases h : x 0 <;> simp_all [Bool.toNat] <;> omega
  refine ⟨a,b,perm,?_,even,by simpa [unmarked] using modSize⟩
  intro empty
  have tail := (selected_zero_iff es (fun i => x i.succ)).mp empty
  apply nonzero
  funext i
  cases i using Fin.cases with
  | zero => exact unmarked
  | succ j => exact congrFun tail j

/-! ## Non-backtracking traces below twice the girth -/

/-- A repetition in a cyclic word gives a closed non-backtracking segment of
length at most half the word. Such a segment contains a simple cycle. -/
theorem nonbacktracking_injective_of_lt_twice_girth (G : SimpleGraphFin n) {g : Nat}
    (hl : 3 ≤ L) (short : L < 2*g) (girth : ∀ s < g, ¬ G.HasCycleOfLen s)
    {w : Fin L → Fin n} (adj : WalkEdges G w) (nb : CyclicNonbacktracking w) :
    Function.Injective w := by
  apply Classical.byContradiction
  intro collision
  have pos : 0 < L := by omega
  obtain ⟨a,d,hd,small,closed⟩ := short_arc_of_collision pos collision
  obtain ⟨s,bound,cycle⟩ := simpleCycle_of_nonbacktracking_segment G
    (fun t => w (wrapIndex pos t)) a d hd closed
    (fun t _ => by simpa only [← Nat.add_assoc, wrapIndex_step] using adj (wrapIndex pos (a+t)))
    (fun t _ => by simpa only [show t+2=t+1+1 by omega, ← Nat.add_assoc, wrapIndex_step] using nb (wrapIndex pos (a+t)))
  exact girth s (by omega) cycle

/-- The Hashimoto trace equals the number of rooted, oriented simple cycles
throughout the strict range below twice the girth. -/
theorem nonbacktrackingTrace_eq_rooted_of_lt_twice_girth (G : SimpleGraphFin n) {g : Nat}
    (hl : 3 ≤ L) (short : L < 2*g) (girth : ∀ s < g, ¬ G.HasCycleOfLen s) :
    nonbacktrackingTrace G L = rootedCycleCount G L := by
  apply List.countP_congr
  intro w _
  rw [nbWord_iff, simpleWord_iff]
  exact ⟨fun ⟨adj,nb⟩ => ⟨adj,nonbacktracking_injective_of_lt_twice_girth G hl short girth adj nb⟩,
    fun ⟨adj,inj⟩ => ⟨adj,fun i eq => cyclicStep_twice_ne hl i (inj eq)⟩⟩

private theorem cyclicStep_eq_add_one [NeZero L] (i : Fin L) : cyclicStep i = i+1 := by
  apply Fin.ext
  change (i.val + 1) % L = (i.val + 1 % L) % L
  rw [Nat.add_mod_mod]

private def turnIndex (a : Fin L) (back : Bool) (i : Fin L) : Fin L :=
  if back then a-i else a+i

private def inverseTurnIndex (a : Fin L) (back : Bool) (i : Fin L) : Fin L :=
  if back then a-i else i-a

private theorem turnIndex_inverse [NeZero L] (a i : Fin L) (back : Bool) :
    turnIndex a back (inverseTurnIndex a back i) = i ∧
    inverseTurnIndex a back (turnIndex a back i) = i := by
  cases back <;> simp only [turnIndex,inverseTurnIndex, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem reroot_simple [NeZero L] (G : SimpleGraphFin n) (w : Fin L → Fin n)
    (a : Fin L) (back : Bool) : simpleWord G (w ∘ turnIndex a back) = simpleWord G w := by
  apply Bool.eq_iff_iff.mpr
  rw [simpleWord_iff, simpleWord_iff]
  have inj : Function.Injective (w ∘ turnIndex a back) ↔ Function.Injective w := by
    constructor
    · intro h x y eq
      have e := h (a₁ := inverseTurnIndex a back x) (a₂ := inverseTurnIndex a back y)
        (by simpa only [Function.comp_apply,(turnIndex_inverse ..).1] using eq)
      simpa only [(turnIndex_inverse ..).1] using congrArg (turnIndex a back) e
    · intro h x y eq
      exact (by simpa only [(turnIndex_inverse ..).2] using congrArg (inverseTurnIndex a back) (h eq))
  rw [inj, and_congr_left_iff]
  intro _
  simp only [WalkEdges, Function.comp_apply, cyclicStep_eq_add_one]
  cases back
  · simp only [turnIndex, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h i
      have t := h (i-a)
      rwa [show a+(i-a) = i by grind, show a+(i-a+1) = i+1 by grind] at t
    · intro h i
      simpa only [show a+(i+1) = (a+i)+1 by grind] using h (a+i)
  · simp only [turnIndex, ↓reduceIte]
    constructor
    · intro h i
      have t := h (a-(i+1))
      rwa [show a-(a-(i+1)) = i+1 by grind, show a-(a-(i+1)+1) = i by grind, G.symm] at t
    · intro h i
      rw [G.symm]
      simpa only [show a-(i+1)+1 = a-i by grind] using h (a-(i+1))

private theorem reroot_assignments [NeZero L] (a : Fin L) (back : Bool) :
    let words := allAssignments (List.finRange n) L
    (words.map (fun w => w ∘ turnIndex a back)).Perm words := by
  dsimp only
  have nd := assignments_nodup (List.nodup_finRange n) L
  apply (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr (nd.imp ?_)) nd).mpr
  · intro w
    constructor
    · exact fun _ => assignments_mem w (fun _ => List.mem_finRange _)
    · intro _
      refine List.mem_map.mpr ⟨w ∘ inverseTurnIndex a back, assignments_mem _ (fun _ => List.mem_finRange _), ?_⟩
      funext i
      simp only [Function.comp_apply, (turnIndex_inverse ..).2]
  · intro x y ne eq
    apply ne
    funext i
    simpa only [Function.comp_apply, (turnIndex_inverse ..).1] using congrFun eq (inverseTurnIndex a back i)

private def canonicalCycleWord [NeZero L] (G : SimpleGraphFin n) (w : Fin L → Fin n) : Bool :=
  simpleWord G w && ((List.finRange L).all (fun i => decide (w 0 ≤ w i))) && decide (w 1 < w (-1))

/-- Count one labelled ordering per unoriented simple cycle. Its first vertex
is the smallest on the cycle, and the next vertex is smaller than the last. -/
def unorientedCycleCount (G : SimpleGraphFin n) (L : Nat) : Nat :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    (allAssignments (List.finRange n) L).countP (canonicalCycleWord G)

private theorem canonical_reroot_iff [NeZero L] (G : SimpleGraphFin n) (w : Fin L → Fin n)
    (a : Fin L) (back : Bool) :
    canonicalCycleWord G (w ∘ turnIndex a back) = true ↔
      simpleWord G w = true ∧ (∀ j, w a ≤ w j) ∧
      (if back then w (a-1) < w (a+1) else w (a+1) < w (a-1)) := by
  have first : turnIndex a back 0 = a := by cases back <;> simp [turnIndex] <;> grind
  have least : (∀ i, w a ≤ w (turnIndex a back i)) ↔ ∀ j, w a ≤ w j :=
    ⟨fun h j => by simpa only [(turnIndex_inverse ..).1] using h (inverseTurnIndex a back j),
     fun h i => h _⟩
  simp only [canonicalCycleWord, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq, Function.comp_apply, first, least, reroot_simple, and_assoc]
  cases back <;> simp only [turnIndex, Bool.false_eq_true, ↓reduceIte] <;>
    first | rw [show a+(-1) = a-1 by grind] | rw [show a-(-1) = a+1 by grind]

private theorem canonical_placement_count [NeZero L] (G : SimpleGraphFin n) (hl : 3 ≤ L)
    (w : Fin L → Fin n) :
    ((List.finRange L).map (fun a =>
      (canonicalCycleWord G (w ∘ turnIndex a false)).toNat +
      (canonicalCycleWord G (w ∘ turnIndex a true)).toNat)).sum = (simpleWord G w).toNat := by
  by_cases simple : simpleWord G w = true
  · have inj := (simpleWord_iff.mp simple).2
    let vs := (List.finRange L).map w
    have nonempty : vs ≠ [] := by
      intro eq
      have := congrArg List.length eq
      simp [vs] at this
      omega
    obtain ⟨root,_,hr⟩ := List.mem_map.mp (List.min_mem (l := vs) nonempty)
    have least : ∀ j, w root ≤ w j := fun j => hr ▸ List.min_le_of_mem (l := vs)
      (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    have per (a : Fin L) :
        (canonicalCycleWord G (w ∘ turnIndex a false)).toNat +
        (canonicalCycleWord G (w ∘ turnIndex a true)).toNat = if root = a then 1 else 0 := by
      by_cases eq : root = a
      · subst a
        have ne : w (root+1) ≠ w (root-1) := by
          intro h
          have e := inj h
          apply cyclicStep_twice_ne hl (root-1)
          simp only [cyclicStep_eq_add_one]
          grind
        rcases Fin.lt_or_lt_of_ne ne with left | right
        · have f := (canonical_reroot_iff G w root false).mpr ⟨simple,least,left⟩
          have b : canonicalCycleWord G (w ∘ turnIndex root true) = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            exact (Fin.not_lt.mpr (Fin.le_of_lt left)) ((canonical_reroot_iff G w root true).mp h).2.2
          simp [f,b]
        · have b := (canonical_reroot_iff G w root true).mpr ⟨simple,least,right⟩
          have f : canonicalCycleWord G (w ∘ turnIndex root false) = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            exact (Fin.not_lt.mpr (Fin.le_of_lt right)) ((canonical_reroot_iff G w root false).mp h).2.2
          simp [f,b]
      · have zero (back : Bool) : canonicalCycleWord G (w ∘ turnIndex a back) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          exact eq (inj (Fin.le_antisymm (least a) (((canonical_reroot_iff G w a back).mp h).2.1 root)))
        simp [zero,eq]
    simp only [per,capSum_single,simple,Bool.toNat_true]
  · have zero (a : Fin L) (back : Bool) : canonicalCycleWord G (w ∘ turnIndex a back) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact simple ((canonical_reroot_iff G w a back).mp h).1
    simp [zero,show simpleWord G w = false from Bool.eq_false_iff.mpr simple,sumMap_zero]

/-- Each canonical simple cycle has exactly two directions and L roots. -/
theorem rootedCycleCount_eq_twice_length_mul (G : SimpleGraphFin n) (hl : 3 ≤ L) :
    rootedCycleCount G L = (2*L) * unorientedCycleCount G L := by
  have hn : L ≠ 0 := by omega
  letI : NeZero L := ⟨hn⟩
  let words := allAssignments (List.finRange n) L
  let terms := fun (a : Fin L) (w : Fin L → Fin n) =>
    (canonicalCycleWord G (w ∘ turnIndex a false)).toNat +
    (canonicalCycleWord G (w ∘ turnIndex a true)).toNat
  have fixed (a : Fin L) (back : Bool) :
      (words.map (fun w => (canonicalCycleWord G (w ∘ turnIndex a back)).toNat)).sum =
      unorientedCycleCount G L := by
    rw [← countP_sumMap, unorientedCycleCount, dite_eq_right hn]
    exact (List.countP_map (p := canonicalCycleWord G) (f := fun w => w ∘ turnIndex a back)).symm.trans
      ((reroot_assignments (n := n) a back).countP_eq _)
  have fixedRoot (a : Fin L) : (words.map (terms a)).sum = 2 * unorientedCycleCount G L := by
    simp only [terms,sumMap_add,fixed,Nat.two_mul]
  calc
    rootedCycleCount G L = (words.map (fun w => ((List.finRange L).map (fun a => terms a w)).sum)).sum := by
      simp only [terms,canonical_placement_count G hl]
      exact countP_sumMap words _
    _ = ((List.finRange L).map (fun a => (words.map (terms a)).sum)).sum :=
      (sumMap_swap (List.finRange L) words terms).symm
    _ = (2*L) * unorientedCycleCount G L := by
      simp only [fixedRoot,capSum_const,List.length_finRange,Nat.mul_left_comm, Nat.mul_assoc]

/-- The full integer trace identity with an independently enumerated
unoriented simple-cycle count. -/
theorem nonbacktrackingTrace_eq_twice_length_mul_of_lt_twice_girth (G : SimpleGraphFin n)
    {g : Nat} (hl : 3 ≤ L) (short : L < 2*g) (girth : ∀ s < g, ¬ G.HasCycleOfLen s) :
    nonbacktrackingTrace G L = (2*L) * unorientedCycleCount G L :=
  (nonbacktrackingTrace_eq_rooted_of_lt_twice_girth G hl short girth).trans
    (rootedCycleCount_eq_twice_length_mul G hl)

/-- In particular the exact octagon multiplier is sixteen. -/
theorem nonbacktrackingTrace_eight_of_girth_six (G : SimpleGraphFin n)
    (girth : ∀ s < 6, ¬ G.HasCycleOfLen s) :
    nonbacktrackingTrace G 8 = 16 * unorientedCycleCount G 8 :=
  nonbacktrackingTrace_eq_twice_length_mul_of_lt_twice_girth G (by decide) (by decide) girth

theorem girth_six_of_bipartite_no_four (G : SimpleGraphFin n) (color : Fin n → Bool)
    (proper : ∀ u v, G.adj u v = true → color u ≠ color v) (noFour : ¬ G.HasCycleOfLen 4) :
    ∀ s < 6, ¬ G.HasCycleOfLen s := by
  intro s short cycle
  obtain ⟨hl,w,inj,walk⟩ := cycle
  have cutWalk : WalkEdges (cutGraph G color) w := (cutGraph_walk_iff G color w).mpr
    ⟨walk,fun i => proper _ _ (walk i)⟩
  have := cutGraph_cycle_even G color ⟨hl,w,inj,cutWalk⟩
  have eq : s = 4 := by omega
  exact noFour (eq ▸ ⟨hl,w,inj,walk⟩ : G.HasCycleOfLen 4)

theorem nonbacktrackingTrace_eight_of_bipartite_no_four (G : SimpleGraphFin n) (color : Fin n → Bool)
    (proper : ∀ u v, G.adj u v = true → color u ≠ color v) (noFour : ¬ G.HasCycleOfLen 4) :
    nonbacktrackingTrace G 8 = 16 * unorientedCycleCount G 8 :=
  nonbacktrackingTrace_eight_of_girth_six G (girth_six_of_bipartite_no_four G color proper noFour)

theorem bipartite_evenEight_is_cycle {G H : SimpleGraphFin n} (color : Fin n → Bool)
    (proper : ∀ u v, G.adj u v = true → color u ≠ color v) (noFour : ¬ G.HasCycleOfLen 4)
    (even : EvenSubgraph G H) (weight : edgeCount H = 8) : H.HasCycleOfLen 8 :=
  hasCycleOfLen_of_evenSubgraph_lt_twice_girth even weight (by decide)
    (fun k hk => girth_six_of_bipartite_no_four G color proper noFour k (by omega))

/-! ## Deleting an edge in the even-subgraph and marked-circuit polynomials -/

/-- Delete the indicated canonical undirected edge on the same vertex set. -/
def deleteEdge (G : SimpleGraphFin n) (d : Fin n × Fin n) : SimpleGraphFin n :=
  fromEdgeList ((edgeList G).filter (fun f => decide (f ≠ d)))

theorem mem_edgeList_deleteEdge (G : SimpleGraphFin n) (d f : Fin n × Fin n) :
    f ∈ edgeList (deleteEdge G d) ↔ f ∈ edgeList G ∧ f ≠ d := by
  let es := (edgeList G).filter (fun f => decide (f ≠ d))
  have nd : es.Nodup := (edgeList_nodup G).filter _
  have canon (e) (h : e ∈ es) := (mem_edgeList.mp (List.mem_filter.mp h).1).1
  change f ∈ edgeList (fromEdgeList es) ↔ _
  rw [(canonicalEdgeList_perm nd canon).mem_iff]
  simp [es]

private theorem edgeList_perm_deleteEdge (G : SimpleGraphFin n) (d : Fin n × Fin n)
    (hd : d ∈ edgeList G) : (edgeList G).Perm (d :: edgeList (deleteEdge G d)) := by
  have hnd : (d :: edgeList (deleteEdge G d)).Nodup := by
    simp [mem_edgeList_deleteEdge,edgeList_nodup]
  apply (List.perm_ext_iff_of_nodup (edgeList_nodup G) hnd).mpr
  intro f
  by_cases h : f = d <;> simp [h,hd,mem_edgeList_deleteEdge]

/-- Sum a function over all subsets of a list of distinct edges. Each branch
of the recursion fixes one edge absent or present. -/
private def sumEdgeSelections (es : List α) (score : List α → Nat) : Nat :=
  match es with
  | [] => score []
  | e :: t => sumEdgeSelections t score + sumEdgeSelections t (fun s => score (e :: s))

private theorem sumEdgeSelections_perm {a b : List α} (h : a.Perm b) (p : List α → Nat)
    (invariant : ∀ {x y}, x.Perm y → p x = p y) :
    sumEdgeSelections a p = sumEdgeSelections b p := by
  induction h generalizing p with
  | nil => rfl
  | cons e h ih =>
    simp only [sumEdgeSelections]
    rw [ih p invariant, ih _ (fun eq => invariant (eq.cons e))]
  | swap e f t =>
    simp only [sumEdgeSelections]
    have swap : (fun s => p (f :: e :: s)) = (fun s => p (e :: f :: s)) :=
      funext fun s => invariant (.swap e f s)
    rw [swap]
    omega
  | trans h j ih ij => exact (ih p invariant).trans (ij p invariant)

/-- The boundary of a single edge, as a Boolean vector of odd vertices. -/
def edgeBoundary (d : Fin n × Fin n) (v : Fin n) : Bool := decide (d.1 = v ∨ d.2 = v)

private def boundaryScore (b : Fin n → Bool) (k : Nat) (s : List (Fin n × Fin n)) : Nat :=
  (decide (s.length = k ∧ ∀ v, edgeDegree s v % 2 = (b v).toNat)).toNat

/-- Coefficient of weight `k` with specified odd-vertex boundary `b`.
The identically false boundary gives the ordinary even-subgraph enumerator. -/
def boundaryWeightCoeff (G : SimpleGraphFin n) (b : Fin n → Bool) (k : Nat) : Nat :=
  sumEdgeSelections (edgeList G) (boundaryScore b k)

private theorem boundaryScore_perm (b : Fin n → Bool) (k : Nat) {s t : List (Fin n × Fin n)}
    (h : s.Perm t) : boundaryScore b k s = boundaryScore b k t := by
  simp only [boundaryScore,h.length_eq,edgeDegree,h.countP_eq] <;> rfl

private theorem boundaryScore_cons (b : Fin n → Bool) (k : Nat) (e : Fin n × Fin n)
    (s : List (Fin n × Fin n)) : boundaryScore b (k+1) (e::s) =
    boundaryScore (fun v => b v ^^ edgeBoundary e v) k s := by
  have per (v : Fin n) : edgeDegree (e::s) v % 2 = (b v).toNat ↔
      edgeDegree s v % 2 = (b v ^^ edgeBoundary e v).toNat := by
    change ((e::s).countP (edgeBoundary · v)) % 2 = _ ↔ _
    rw [List.countP_cons]
    change (edgeDegree s v + (if edgeBoundary e v then 1 else 0)) % 2 = _ ↔ _
    cases b v <;> cases edgeBoundary e v <;> simp <;> omega
  simp only [boundaryScore,List.length_cons,Nat.add_left_inj,per]

/-- Edge deletion in the boundary generating functions. In positive weight
the second term counts selections after removing the distinguished edge,
which toggles both endpoint parities and drops the weight by one. -/
theorem boundaryWeightCoeff_delete (G : SimpleGraphFin n) (e : Fin n × Fin n)
    (edge : e ∈ edgeList G) (b : Fin n → Bool) (k : Nat) :
    boundaryWeightCoeff G b (k+1) = boundaryWeightCoeff (deleteEdge G e) b (k+1) +
      boundaryWeightCoeff (deleteEdge G e) (fun v => b v ^^ edgeBoundary e v) k := by
  unfold boundaryWeightCoeff
  rw [sumEdgeSelections_perm (edgeList_perm_deleteEdge G e edge) _ (boundaryScore_perm b (k+1))]
  simp only [sumEdgeSelections,boundaryScore_cons]

/-- In `Z_G = Z_{G-e} + z P_{uv,G-e}`, the second coefficient counts all
subgraphs of the deleted graph whose only odd vertices are the endpoints. -/
theorem evenWeightCoeff_delete (G : SimpleGraphFin n) (e : Fin n × Fin n)
    (edge : e ∈ edgeList G) (k : Nat) :
    boundaryWeightCoeff G (fun _ => false) (k+1) =
      boundaryWeightCoeff (deleteEdge G e) (fun _ => false) (k+1) +
      boundaryWeightCoeff (deleteEdge G e) (edgeBoundary e) k := by
  simpa using boundaryWeightCoeff_delete G e edge (fun _ => false) k

/-- Integer squarefree coefficient in the marked product for an ambient
graph. A support containing an unavailable edge has coefficient zero. -/
def graphMarkedCoeff (G : SimpleGraphFin n) (f : Fin n × Fin n) (s : List (Fin n × Fin n)) : Nat :=
  if s ⊆ edgeList G then markedCircuitCount s f else 0

/-- Specializing the variable of a deleted edge to zero commutes with the
marked product on the surviving monomials, including when the mark is deleted. -/
theorem graphMarkedCoeff_delete (G : SimpleGraphFin n) (d f : Fin n × Fin n)
    (s : List (Fin n × Fin n)) :
    graphMarkedCoeff (deleteEdge G d) f s = if d ∈ s then 0 else graphMarkedCoeff G f s := by
  have equiv : s ⊆ edgeList (deleteEdge G d) ↔ s ⊆ edgeList G ∧ d ∉ s := by
    constructor
    · intro h
      exact ⟨fun e he => ((mem_edgeList_deleteEdge G d e).mp (h he)).1,
        fun he => ((mem_edgeList_deleteEdge G d d).mp (h he)).2 rfl⟩
    · rintro ⟨h,hn⟩ e he
      exact (mem_edgeList_deleteEdge G d e).mpr ⟨h he, fun eq => hn (eq ▸ he)⟩
  by_cases hd : d ∈ s <;> simp [graphMarkedCoeff,equiv,hd]

private theorem markedBit_head (e : FilterEdge n) (t : List (FilterEdge n)) (b : Bool)
    (x : Fin t.length → Bool) : markedBit (e::t) (Fin.cases b x) e = b := by
  simp only [markedBit,List.mem_cons_self,↓reduceDIte]
  have idx : (⟨(e::t).idxOf e, List.idxOf_lt_length_of_mem List.mem_cons_self⟩ :
      Fin (e::t).length) = 0 := Fin.ext List.idxOf_cons_self
  rw [idx]
  rfl

private theorem markedBit_tail (e : FilterEdge n) (t : List (FilterEdge n)) (fresh : e ∉ t) (b : Bool)
    (x : Fin t.length → Bool) (f : FilterEdge n) (hf : f ∈ t) :
    markedBit (e::t) (Fin.cases b x) f = markedBit t x f := by
  have different : e ≠ f := fun h => fresh (h ▸ hf)
  have hf' : f ∈ e :: t := List.mem_cons_of_mem _ hf
  simp only [markedBit,hf,hf',↓reduceDIte]
  have idx : (⟨(e::t).idxOf f, List.idxOf_lt_length_of_mem hf'⟩ : Fin (e::t).length) =
      (⟨t.idxOf f, List.idxOf_lt_length_of_mem hf⟩ : Fin t.length).succ :=
    Fin.ext (by simp [List.idxOf_cons,different])
  rw [idx]
  rfl

private theorem evenWord_without_head (e : FilterEdge n) (t : List (FilterEdge n)) (fresh : e ∉ t)
    (x : Fin t.length → Bool) : isEvenWord (e::t) (Fin.cases false x) = isEvenWord t x := by
  have subset : (e::t).filter (markedBit (e::t) (Fin.cases false x)) = t.filter (markedBit t x) := by
    rw [List.filter_cons_of_neg (by rw [markedBit_head]; decide)]
    exact List.filter_congr (markedBit_tail e t fresh false x)
  simp [isEvenWord,subset]

private theorem markedCount_remove_even (e : FilterEdge n) (t : List (FilterEdge n)) (fresh : e ∉ t)
    (he : ∀ v, edgeDegree (e::t) v % 2 = 0) :
    markedCircuitCount (e::t) e = cubeCount (isEvenWord t) := by
  let s := e :: t
  have half := marked_count_half s he e List.mem_cons_self
  have split := cubeCount_split (isEvenWord s) (fun x => markedBit s x e)
  rw [← marked_count_reduced s he] at split
  have off : cubeCount (fun x => isEvenWord s x && !(markedBit s x e)) = cubeCount (isEvenWord t) := by
    change cubeCount (fun x => isEvenWord (e::t) (Fin.cases false x) &&
          !(markedBit (e::t) (Fin.cases false x) e)) +
        cubeCount (fun x => isEvenWord (e::t) (Fin.cases true x) &&
          !(markedBit (e::t) (Fin.cases true x) e)) = _
    simp only [markedBit_head,evenWord_without_head e t fresh,Bool.not_false,Bool.not_true,
      Bool.and_true,Bool.and_false,cubeCount_empty,Nat.add_zero]
  rw [off] at split
  change markedCircuitCount s e = _
  omega

/-- Opening a marked support at the mark gives its exact integer coefficient.
Only the endpoint-boundary sector survives. There its coefficient is the total
number of even subsets of the remaining support, including the empty subset. -/
theorem markedCircuitCount_remove_mark (e : Fin n × Fin n) (t : List (Fin n × Fin n)) (fresh : e ∉ t) :
    markedCircuitCount (e :: t) e =
      if ∀ v, edgeDegree t v % 2 = (edgeBoundary e v).toNat then 2 ^ cycleWordRank t else 0 := by
  have parity (v : Fin n) : edgeDegree (e::t) v % 2 = 0 ↔
      edgeDegree t v % 2 = (edgeBoundary e v).toNat := by
    change (List.countP (edgeBoundary · v) (e::t)) % 2 = 0 ↔ _
    rw [List.countP_cons]
    change (edgeDegree t v + (if edgeBoundary e v then 1 else 0)) % 2 = 0 ↔ _
    cases edgeBoundary e v <;> simp <;> omega
  split
  next yes =>
    exact (markedCount_remove_even e t fresh (fun v => (parity v).mpr (yes v))).trans (evenWord_count_pow_rank t)
  next no =>
    apply Nat.eq_zero_of_not_pos
    intro pos
    have even := (marked_positive_implies_even (e::t) e pos).2
    exact no (fun v => (parity v).mp (even v))

/-- The surviving marked monomial has odd coefficient precisely when its
deletion has the prescribed two-port boundary and trivial cycle space. -/
theorem markedCircuitCount_remove_mark_odd_iff (e : Fin n × Fin n) (t : List (Fin n × Fin n))
    (fresh : e ∉ t) : markedCircuitCount (e :: t) e % 2 = 1 ↔
      (∀ v, edgeDegree t v % 2 = (edgeBoundary e v).toNat) ∧ cycleWordRank t = 0 := by
  rw [markedCircuitCount_remove_mark e t fresh]
  split <;> rename_i h
  · cases cycleWordRank t <;> simp [h,Nat.pow_succ]
  · simp [h]

/-- An executable circuit indicator on unordered canonical edge supports.
The first edge can serve as the mark because an accepted circuit uses it. -/
private def selectedCircuit {n} (s : List (Fin n × Fin n)) : Bool :=
  if s.Nodup ∧ ∀ f ∈ s, f.1 < f.2 then
    match s with
    | [] => false
    | f :: t => decide (markedCircuitCount (f::t) f % 2 = 1)
  else false

private theorem selectedCircuit_cons_of_valid (e : Fin n × Fin n) (t : List (Fin n × Fin n))
    (valid : (e::t).Nodup ∧ ∀ f ∈ e::t, f.1 < f.2) :
    selectedCircuit (e::t) = decide (markedCircuitCount (e::t) e % 2 = 1) := by
  unfold selectedCircuit
  split
  · rfl
  · contradiction

private theorem selectedCircuit_iff (s : List (Fin n × Fin n)) :
    selectedCircuit s = true ↔ s.Nodup ∧ (∀ f ∈ s, f.1 < f.2) ∧ IsCircuitSupport s := by
  cases s with
  | nil =>
    simp [selectedCircuit, IsCircuitSupport]
    intro L h c _ p
    have len := congrArg List.length p
    simp [cyclicEdges] at len
    omega
  | cons e t =>
    by_cases valid : (e::t).Nodup ∧ ∀ f ∈ e::t, f.1 < f.2
    · rw [selectedCircuit_cons_of_valid _ _ valid,decide_eq_true_eq,
        markedCircuitCount_odd_iff_marked_circuit (e::t) valid.1 valid.2 e]
      exact ⟨fun h => ⟨valid.1,valid.2,h.2⟩,fun h => ⟨List.mem_cons_self,h.2.2⟩⟩
    · unfold selectedCircuit
      split
      · contradiction
      · exact ⟨by simp, fun h => False.elim (valid ⟨h.1,h.2.1⟩)⟩

private def cycleSupportScore (k : Nat) (s : List (Fin n × Fin n)) : Nat :=
  (decide (s.length = k) && selectedCircuit s).toNat

private theorem cycleSupportScore_perm (k : Nat) {s t : List (Fin n × Fin n)}
    (p : s.Perm t) : cycleSupportScore k s = cycleSupportScore k t := by
  have canon : (∀ f ∈ s, f.1 < f.2) ↔ ∀ f ∈ t, f.1 < f.2 := by simp only [p.mem_iff]
  have cir : IsCircuitSupport s ↔ IsCircuitSupport t := by
    constructor
    · rintro ⟨L,h,c,i,eq⟩; exact ⟨L,h,c,i,p.symm.trans eq⟩
    · rintro ⟨L,h,c,i,eq⟩; exact ⟨L,h,c,i,p.trans eq⟩
  have same : selectedCircuit s = true ↔ selectedCircuit t = true := by
    simp only [selectedCircuit_iff,p.nodup_iff,canon,cir]
  cases h : selectedCircuit s <;> cases j : selectedCircuit t <;> simp_all [cycleSupportScore,p.length_eq]

private def twoPortForestScore (e : Fin n × Fin n) (k : Nat) (s : List (Fin n × Fin n)) : Nat :=
  (decide (s.length = k ∧ (∀ v, edgeDegree s v % 2 = (edgeBoundary e v).toNat) ∧
    cycleWordRank s = 0)).toNat

/-- Unrooted, unoriented simple cycles counted by their edge supports.
Every subset of the canonical edge list is enumerated once. -/
def simpleCycleSupportCoeff (G : SimpleGraphFin n) (k : Nat) : Nat :=
  sumEdgeSelections (edgeList G) (cycleSupportScore k)

/-- Count weight-`k` selections having exactly the two port vertices odd and
trivial cycle space. Adjoining the missing edge closes exactly one simple cycle. -/
def twoPortForestCoeff (G : SimpleGraphFin n) (e : Fin n × Fin n) (k : Nat) : Nat :=
  sumEdgeSelections (edgeList G) (twoPortForestScore e k)

private theorem sumEdgeSelections_congr {p q : List α → Nat} (es : List α) (nd : es.Nodup)
    (agree : ∀ t, t.Nodup → t ⊆ es → p t = q t) : sumEdgeSelections es p = sumEdgeSelections es q := by
  induction es generalizing p q with
  | nil => exact agree [] (by simp) (by simp)
  | cons e es ih =>
    simp only [sumEdgeSelections]
    have nd' := List.nodup_cons.mp nd
    congr 1
    · exact ih nd'.2 (fun t nt sub => agree t nt (fun _ hm => List.mem_cons_of_mem _ (sub hm)))
    · apply ih nd'.2
      intro t nt sub
      exact agree (e::t) (List.nodup_cons.mpr ⟨fun he => nd'.1 (sub he),nt⟩)
        (List.cons_subset_cons e sub)

/-- Deletion recurrence for the unrooted single-cycle count. Relative to the
even-subgraph recurrence, the two-port correction retains only rank-zero
residual supports. -/
theorem simpleCycleSupportCoeff_delete (G : SimpleGraphFin n) (e : Fin n × Fin n)
    (edge : e ∈ edgeList G) (k : Nat) :
    simpleCycleSupportCoeff G (k+1) = simpleCycleSupportCoeff (deleteEdge G e) (k+1) +
      twoPortForestCoeff (deleteEdge G e) e k := by
  unfold simpleCycleSupportCoeff twoPortForestCoeff
  rw [sumEdgeSelections_perm (edgeList_perm_deleteEdge G e edge) _ (cycleSupportScore_perm (k+1))]
  simp only [sumEdgeSelections]
  congr 1
  apply sumEdgeSelections_congr _ (edgeList_nodup _)
  intro t nt sub
  have avoid : e ∉ t := fun he => ((mem_edgeList_deleteEdge G e e).mp (sub he)).2 rfl
  have valid : (e::t).Nodup ∧ ∀ f ∈ e::t, f.1 < f.2 := by
    refine ⟨List.nodup_cons.mpr ⟨avoid,nt⟩,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (mem_edgeList.mp edge).1
    · exact (mem_edgeList.mp (sub hf)).1
  simp [cycleSupportScore,selectedCircuit_cons_of_valid _ _ valid,twoPortForestScore,
    markedCircuitCount_remove_mark_odd_iff _ _ avoid]

private theorem sumEdgeSelections_pos_iff (es : List α) (p : List α → Nat) :
    0 < sumEdgeSelections es p ↔ ∃ s, s.Sublist es ∧ 0 < p s := by
  induction es generalizing p with
  | nil => simp [sumEdgeSelections]
  | cons e es ih =>
    simp only [sumEdgeSelections,Nat.add_pos_iff_pos_or_pos,ih]
    constructor
    · rintro (⟨s,hs,hp⟩ | ⟨s,hs,hp⟩)
      · exact ⟨s, hs.cons _, hp⟩
      · exact ⟨e::s, hs.cons_cons _, hp⟩
    · rintro ⟨s,hs,hp⟩
      rcases List.sublist_cons_iff.mp hs with h | ⟨t,rfl,h⟩
      · exact Or.inl ⟨s,h,hp⟩
      · exact Or.inr ⟨t,h,hp⟩

theorem simpleCycleSupportCoeff_pos_iff (G : SimpleGraphFin n) (k : Nat) :
    0 < simpleCycleSupportCoeff G k ↔ G.HasCycleOfLen k := by
  rw [simpleCycleSupportCoeff,sumEdgeSelections_pos_iff]
  constructor
  · rintro ⟨s,sub,score⟩
    have ok : s.length = k ∧ selectedCircuit s = true := by
      by_cases len : s.length = k <;> cases yes : selectedCircuit s <;> simp_all [cycleSupportScore]
    obtain ⟨L,hl,c,ic,p⟩ := (selectedCircuit_iff s).mp ok.2 |>.2.2
    have len : k = L := by simpa [cyclicEdges,ok.1] using p.length_eq
    rw [len]
    exact cycle_in_ambient (fromEdgeList_supported (fun _ h => sub.subset (p.mem_iff.mpr h)))
      (hasCycleOfLen_cyclicEdges hl ic)
  · rintro ⟨hk,c,ic,w⟩
    let es := cyclicEdges c
    let s := (edgeList G).filter (fun f => decide (f ∈ es))
    have incl : es ⊆ edgeList G := cycleEdges_in_host w
    have nd : s.Nodup := (edgeList_nodup G).filter _
    have p : s.Perm es := by
      apply (List.perm_ext_iff_of_nodup nd (cyclicEdges_nodup hk ic)).mpr
      intro f
      simp only [s,List.mem_filter,decide_eq_true_eq]
      exact and_iff_right_of_imp (fun h => incl h)
    have len : s.length = k := by simpa [es,cyclicEdges] using p.length_eq
    have ok : selectedCircuit s = true := (selectedCircuit_iff s).mpr
      ⟨nd,fun _ h => (mem_edgeList.mp (List.mem_filter.mp h).1).1,k,hk,c,ic,p⟩
    exact ⟨s,List.filter_sublist,by simp [cycleSupportScore,ok,len]⟩

/-! ## Prescribed low scales on local subgraphs -/

/-- At each rank-eligible modulus, shortening gives a nonempty divisible even word.
Its weight is bounded by the original capacity and by the capacity decrease from
discarding the excess rank, up to one pair of odd boundary vertices. -/
theorem exists_evenSubgraph_at_local_scale (R : SimpleGraphFin n) (k : Nat)
    (rank : 2^k ≤ edgeCount R - (n-1)) :
    ∃ H, EvenSubgraph R H ∧ 0 < edgeCount H ∧ edgeCount H % 2^k = 0 ∧
      edgeCount H ≤ edgeCapacity (edgeList R) ∧
      edgeCount H + (edgeCount R - (n-1) - 2^k) ≤ edgeCapacity (edgeList R) + 1 := by
  cases n with
  | zero =>
    have empty : edgeCount R = 0 := rfl
    have := Nat.two_pow_pos k
    omega
  | succ r =>
    simp only [Nat.add_one_sub_one] at rank ⊢
    let es := edgeList R
    have total : es.length = edgeCount R := edgeList_length R
    have canonical := edgeList_canonical R
    have simple : ∀ e ∈ es, e.1 ≠ e.2 := fun e he => Fin.ne_of_lt (canonical e he)
    obtain ⟨y, t, p, hy, _, enough⟩ := large_even_partition es (by
      intro s sub length
      obtain ⟨a, b, split, nonempty, ev, _⟩ := evenSelection_mod_pow s
        (fun e he => simple e (sub he)) 0 (by simpa using length)
      exact ⟨a, b, split, nonempty, ev⟩)
    obtain ⟨d, z, peel, size, boundary⟩ := even_edges_select_length y hy
      (edgeCount R - r - 2^k) (Nat.le_trans (Nat.sub_le _ _) (by simpa only [Nat.add_one_sub_one, total] using enough))
    let rest := z ++ t
    have partition : es.Perm (d ++ rest) := by
      simpa only [rest, List.append_assoc] using p.trans (peel.append_right t)
    have retained := partition.length_eq
    simp only [List.length_append, size, total] at retained
    have positive := Nat.two_pow_pos k
    have sub : rest ⊆ es := fun _ h => partition.mem_iff.mpr (List.mem_append_right d h)
    obtain ⟨a, b, pa, nonempty, ev, div⟩ := evenSelection_mod_pow rest
      (fun e he => simple e (sub he)) k (by omega)
    have aSub : a ⊆ es := fun _ he => sub (pa.mem_iff.mpr (List.mem_append_left b he))
    have aCanon := fun e he => canonical e (aSub (a := e) he)
    have cap := even_length_le_capacity pa (fun e he => simple e (sub he)) ev
    have prior := cap_append partition
    have short := capacity_remove partition simple boundary
    have restNd := (List.nodup_append.mp (partition.nodup_iff.mp (edgeList_nodup R))).2.1
    have aNd := (List.nodup_append.mp (pa.nodup_iff.mp restNd)).1
    refine ⟨fromEdgeList a, ⟨fromEdgeList_supported aSub, fun v => ?_⟩, ?_⟩
    · rw [degree_fromEdgeList aNd aCanon]
      exact ev v
    · rw [edgeCount_fromEdgeList aNd aCanon]
      exact ⟨List.length_pos_iff.mpr nonempty, div, by change _ ≤ edgeCapacity es; omega,
        by change _ ≤ edgeCapacity es + 1; omega⟩

/-- The two smallest positive multiples are forced when the capacity after
shortening is below three times the requested modulus. -/
theorem exists_evenSubgraph_two_local_scales (R : SimpleGraphFin n) (k : Nat)
    (rank : 2^k ≤ edgeCount R - (n-1))
    (cap : edgeCapacity (edgeList R) < 3 * 2^k ∨
      edgeCapacity (edgeList R) + 1 < edgeCount R - (n-1) + 2 * 2^k) :
    ∃ H, EvenSubgraph R H ∧ (edgeCount H = 2^k ∨ edgeCount H = 2^(k+1)) := by
  obtain ⟨H, even, pos, div, bound, trimmed⟩ := exists_evenSubgraph_at_local_scale R k rank
  have h := small_multiple pos (show edgeCount H < 3*2^k by omega) div
  exact ⟨H, even, by simpa only [Nat.pow_succ, Nat.mul_comm (2^k) 2] using h⟩

/-- With capacity below the second multiple (directly or after shortening),
the selected even word has exactly the prescribed weight. -/
theorem exists_evenSubgraph_exact_local_scale (R : SimpleGraphFin n) (k : Nat)
    (rank : 2^k ≤ edgeCount R - (n-1))
    (cap : edgeCapacity (edgeList R) < 2 * 2^k ∨
      edgeCapacity (edgeList R) + 1 < edgeCount R - (n-1) + 2^k) :
    ∃ H, EvenSubgraph R H ∧ edgeCount H = 2^k := by
  obtain ⟨H, even, pos, div, bound, trimmed⟩ := exists_evenSubgraph_at_local_scale R k rank
  have upper : edgeCount H < 2*2^k := by omega
  have h := small_multiple pos (show edgeCount H < 3*2^k by omega) div
  exact ⟨H, even, h.resolve_right (by omega)⟩

/-- Injective edge-preserving maps carry simple cycles to the host graph.
No adjacency reflection or spanning assumption is needed. -/
theorem hasCycleOfLen_of_embedding {r : Nat} {R : SimpleGraphFin r} {G : SimpleGraphFin n}
    (f : Fin r → Fin n) (injective : Function.Injective f)
    (supported : ∀ u v, R.adj u v = true → G.adj (f u) (f v) = true)
    {L : Nat} (cycle : R.HasCycleOfLen L) : G.HasCycleOfLen L := by
  obtain ⟨hl, c, inj, walk⟩ := cycle
  exact ⟨hl, f ∘ c, injective.comp inj, fun i => supported _ _ (walk i)⟩

/-- A rank-eligible embedded subgraph of small even-edge capacity supplies a
simple dyadic cycle. Only the girth in the local subgraph is required. -/
theorem hasSimpleDyadicCycle_of_local_capacity {r g : Nat} (G : SimpleGraphFin n)
    (R : SimpleGraphFin r) (f : Fin r → Fin n) (injective : Function.Injective f)
    (supported : ∀ u v, R.adj u v = true → G.adj (f u) (f v) = true) (k : Nat)
    (rank : 2^k ≤ edgeCount R - (r-1))
    (cap : edgeCapacity (edgeList R) < 2 * 2^k ∨
      edgeCapacity (edgeList R) + 1 < edgeCount R - (r-1) + 2^k)
    (girth : ∀ t, t < g → ¬ R.HasCycleOfLen t) (short : 2^k < 2*g) :
    G.HasCycleOfLen (2^k) := by
  obtain ⟨H, even, size⟩ := exists_evenSubgraph_exact_local_scale R k rank cap
  have cycle := hasCycleOfLen_of_evenSubgraph_lt_twice_girth even size (Nat.two_pow_pos k)
    (fun t ht => girth t (by omega))
  exact hasCycleOfLen_of_embedding f injective supported (cycle_in_ambient even.1 cycle)

/-- Edge capacity is at most the order in a subcubic graph. -/
theorem edgeCapacity_subcubic (R : SimpleGraphFin n) (subcubic : ∀ v, R.degree v ≤ 3) :
    edgeCapacity (edgeList R) ≤ n := by
  have bound := capSum_mono (List.finRange n) (fun v => edgeDegree (edgeList R) v / 2)
    (fun _ => 1) (by intro v; rw [edgeDegree_edgeList]; have := subcubic v; omega)
  simpa only [edgeCapacity, capSum_const, List.length_finRange, Nat.mul_one] using bound

/-- An embedded graph of girth at least five, capacity at most 15 and edge
surplus at least seven contains an octagon. -/
theorem hasEight_of_local_capacity {r : Nat} (G : SimpleGraphFin n) (R : SimpleGraphFin r)
    (f : Fin r → Fin n) (injective : Function.Injective f)
    (supported : ∀ u v, R.adj u v = true → G.adj (f u) (f v) = true)
    (edges : r + 7 ≤ edgeCount R) (cap : edgeCapacity (edgeList R) ≤ 15)
    (girth : ∀ t, t < 5 → ¬ R.HasCycleOfLen t) : G.HasCycleOfLen 8 := by
  have pos : 0 < r := by
    cases r with
    | zero => have empty : edgeCount R = 0 := rfl; omega
    | succ r => omega
  exact hasSimpleDyadicCycle_of_local_capacity G R f injective supported 3
    (by change 8 ≤ _; omega) (.inl (by change _ < 16; omega)) girth (by decide)

/-- The capacity bound for an octagon follows from subcubicity and local order. -/
theorem hasEight_of_local_subcubic {r : Nat} (G : SimpleGraphFin n) (R : SimpleGraphFin r)
    (f : Fin r → Fin n) (injective : Function.Injective f)
    (supported : ∀ u v, R.adj u v = true → G.adj (f u) (f v) = true)
    (order : r ≤ 15) (subcubic : ∀ v, R.degree v ≤ 3) (edges : r + 7 ≤ edgeCount R)
    (girth : ∀ t, t < 5 → ¬ R.HasCycleOfLen t) : G.HasCycleOfLen 8 :=
  hasEight_of_local_capacity G R f injective supported edges
    (Nat.le_trans (edgeCapacity_subcubic R subcubic) order) girth

/-- All cubic graphs of order fourteen and girth at least five contain an octagon. -/
theorem hasEight_of_fourteen_cubic (R : SimpleGraphFin 14)
    (cubic : ∀ v, R.degree v = 3) (girth : ∀ t, t < 5 → ¬ R.HasCycleOfLen t) :
    R.HasCycleOfLen 8 := by
  have lower := minDegree_edge_bound R 3 (fun v => Nat.le_of_eq (cubic v).symm)
  apply hasEight_of_local_subcubic R R id (fun _ _ h => h) (fun _ _ h => h) (by decide)
    (fun v => Nat.le_of_eq (cubic v)) _ girth
  omega

/-- At girth nine the corresponding prescribed weight is sixteen. -/
theorem hasSixteen_of_local_capacity {r : Nat} (G : SimpleGraphFin n) (R : SimpleGraphFin r)
    (f : Fin r → Fin n) (injective : Function.Injective f)
    (supported : ∀ u v, R.adj u v = true → G.adj (f u) (f v) = true)
    (rank : 16 ≤ edgeCount R - (r-1)) (cap : edgeCapacity (edgeList R) ≤ 31)
    (girth : ∀ t, t < 9 → ¬ R.HasCycleOfLen t) : G.HasCycleOfLen 16 :=
  hasSimpleDyadicCycle_of_local_capacity G R f injective supported 4 rank
    (.inl (by change _ < 32; omega)) girth (by decide)

/-! ## Opposite-color ports and the redundant bipartite parity check -/

/-- A bipartite graph of rank at least one less than an even dyadic modulus
admits a nonempty even word of exactly that weight below the second multiple. -/
theorem exists_evenSubgraph_exact_bipartite_scale (R : SimpleGraphFin n) (color : Fin n → Bool)
    (cross : ∀ u v, R.adj u v = true → color u ≠ color v) (k : Nat)
    (rank : 2^(k+1)-1 ≤ edgeCount R - (n-1))
    (cap : edgeCapacity (edgeList R) < 2 * 2^(k+1)) :
    ∃ H, EvenSubgraph R H ∧ edgeCount H = 2^(k+1) := by
  have two : 2 ≤ 2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  cases n with
  | zero => have empty : edgeCount R = 0 := rfl; omega
  | succ r =>
    let es := edgeList R
    have total : es.length = edgeCount R := edgeList_length R
    have crossE : ∀ t ∈ es, color t.1 ≠ color t.2 := fun t ht => cross _ _ (mem_edgeList.mp ht).2
    simp only [Nat.add_one_sub_one] at rank
    obtain ⟨a, b, part, ne, ev, div⟩ := evenSelection_bipartite_mod_pow es color crossE k (by omega)
    have sub : a ⊆ es := fun _ h => part.mem_iff.mpr (List.mem_append_left b h)
    have canon := fun t ht => edgeList_canonical R t (sub (a := t) ht)
    have nd := (List.nodup_append.mp (part.nodup_iff.mp (edgeList_nodup R))).1
    have even : EvenSubgraph R (fromEdgeList a) := ⟨fromEdgeList_supported sub, fun w => by
      rw [degree_fromEdgeList nd canon]; exact ev w⟩
    have len := even_length_le_capacity part (fun t ht => Fin.ne_of_lt (edgeList_canonical R t ht)) ev
    change edgeCapacity es < 2 * 2^(k+1) at cap
    have sizes := small_multiple (List.length_pos_iff.mpr ne) (show a.length < 3*2^(k+1) by omega) div
    exact ⟨fromEdgeList a, even, (edgeCount_fromEdgeList nd canon).trans (sizes.resolve_right (by omega))⟩

/-- A C4-free bipartite subgraph can force an octagon already at cycle rank
seven. This one-rank saving applies in particular to two degree-two ports. -/
theorem hasEight_of_bipartite_local_capacity (R : SimpleGraphFin n) (color : Fin n → Bool)
    (cross : ∀ u v, R.adj u v = true → color u ≠ color v) (noFour : ¬ R.HasCycleOfLen 4)
    (edges : n + 6 ≤ edgeCount R) (cap : edgeCapacity (edgeList R) ≤ 15) :
    R.HasCycleOfLen 8 := by
  have pos : 0 < n := by
    cases n with
    | zero => have empty : edgeCount R = 0 := rfl; omega
    | succ n => omega
  obtain ⟨H, even, sz⟩ := exists_evenSubgraph_exact_bipartite_scale R color cross 2
    (by change 7 ≤ _; omega) (by change _ < 16; omega)
  apply cycle_in_ambient even.1 (hasCycleOfLen_of_evenSubgraph_lt_twice_girth even sz (by decide) ?_)
  intro t short cyc
  have inCut : (cutGraph R color).HasCycleOfLen t := by
    apply cycle_in_ambient _ cyc
    intro u v edge
    simp [cutGraph, edge, cross u v edge]
  have parity := cutGraph_cycle_even R color inCut
  have lower := cyc.1
  have eq : t = 4 := by omega
  exact noFour (eq ▸ cyc)

/-- A bipartite order-fourteen graph with two degree-two ports and twelve
cubic vertices satisfies the dyadic conclusion on its own edges. -/
theorem hasFour_or_eight_of_bipartite_fourteen_two_ports (R : SimpleGraphFin 14)
    (color : Fin 14 → Bool) (cross : ∀ u v, R.adj u v = true → color u ≠ color v)
    (u v : Fin 14) (distinct : u ≠ v)
    (ports : R.degree u = 2 ∧ R.degree v = 2)
    (cubic : ∀ w, w ≠ u → w ≠ v → R.degree w = 3) :
    R.HasCycleOfLen 4 ∨ R.HasCycleOfLen 8 := by
  by_cases four : R.HasCycleOfLen 4
  · exact .inl four
  have deg (w : Fin 14) : R.degree w + ((if u = w then 1 else 0) + (if v = w then 1 else 0)) = 3 := by
    by_cases h : u = w
    · subst w; simp [ports, distinct.symm]
    by_cases h' : v = w
    · subst w; simp [ports, h]
    simp [h, h', cubic w (Ne.symm h) (Ne.symm h')]
  have sum : ((List.finRange 14).map
      (fun w => R.degree w + ((if u = w then 1 else 0) + (if v = w then 1 else 0)))).sum = 14*3 := by
    simp only [deg, capSum_const, List.length_finRange]
  rw [sumMap_add, sumMap_add, capSum_single, capSum_single, handshake] at sum
  apply Or.inr (hasEight_of_bipartite_local_capacity R color cross four (by omega) _)
  exact Nat.le_trans (edgeCapacity_subcubic R (fun w => by have := deg w; omega)) (by decide)

private theorem deleteEdge_supported (R : SimpleGraphFin n) (d : Fin n × Fin n) :
    ∀ u v, (deleteEdge R d).adj u v = true → R.adj u v = true :=
  fromEdgeList_supported (fun _ he => (List.mem_filter.mp he).1)

/-- Every edge deletion from a C4-free cubic bipartite graph of order fourteen
retains an octagon. This includes the Heawood graph in its incidence labeling. -/
theorem hasEight_deleteEdge_bipartite_fourteen (R : SimpleGraphFin 14)
    (color : Fin 14 → Bool) (cross : ∀ u v, R.adj u v = true → color u ≠ color v)
    (cubic : ∀ w, R.degree w = 3) (noFour : ¬ R.HasCycleOfLen 4)
    (d : Fin 14 × Fin 14) (edge : d ∈ edgeList R) : (deleteEdge R d).HasCycleOfLen 8 := by
  let H := deleteEdge R d
  have sub := deleteEdge_supported R d
  have lost := (edgeList_perm_deleteEdge R d edge).length_eq
  simp only [List.length_cons, edgeList_length] at lost
  have lower := minDegree_edge_bound R 3 (fun w => Nat.le_of_eq (cubic w).symm)
  have bound (w : Fin 14) : H.degree w ≤ 3 := by
    have relation : ∀ v ∈ List.finRange 14, H.adj w v = true → R.adj w v = true :=
      fun v _ h => sub w v h
    have h := List.countP_mono_left relation
    exact Nat.le_trans h (Nat.le_of_eq (cubic w))
  apply hasEight_of_bipartite_local_capacity H color (fun u v h => cross u v (sub u v h))
    (fun c => noFour (cycle_in_ambient sub c)) _ (Nat.le_trans (edgeCapacity_subcubic H bound) (by decide))
  change 14 + 6 ≤ edgeCount (deleteEdge R d)
  omega

/-- The Heawood graph as points 0–6 and translates of {0,1,3} in the other
vertex class. The labels match the incidence graph in the search track. -/
def heawoodIncidence : SimpleGraphFin 14 where
  adj u v :=
    let incident (p l : Fin 14) := decide (p.val < 7 ∧ 7 ≤ l.val ∧ (l.val-p.val)%7 ∈ [0,1,3])
    incident u v || incident v u
  symm u v := Bool.or_comm ..
  loopless u := by simp

/-- The local polynomial certificate gives an octagon in every one of the 21
single-edge deletions of the labeled Heawood graph. -/
theorem heawoodIncidence_deleteEdge_hasEight (d : Fin 14 × Fin 14) (edge : d ∈ edgeList heawoodIncidence) :
    (deleteEdge heawoodIncidence d).HasCycleOfLen 8 := by
  have cross : ∀ u v : Fin 14, heawoodIncidence.adj u v = true →
      decide (u.val < 7) ≠ decide (v.val < 7) := by decide
  have cubic : ∀ u, heawoodIncidence.degree u = 3 := by decide
  have noFour : ¬ heawoodIncidence.HasCycleOfLen 4 := by
    rw [hasCycleFour_iff_commonCount]
    decide
  exact hasEight_deleteEdge_bipartite_fourteen heawoodIncidence _ cross cubic noFour d edge

/-- The two-scale shortening bound includes both endpoints of the rank window.
At exact dyadic rank this also covers the modulus one octave below it. -/
theorem exists_evenSubgraph_two_scales_in_rank_window (R : SimpleGraphFin n) (k : Nat)
    (minimum : ∀ v, 3 ≤ R.degree v)
    (rankLower : 2^k ≤ edgeCount R - (n-1)) (rankUpper : edgeCount R - (n-1) ≤ 2*2^k) :
    ∃ H, EvenSubgraph R H ∧ (edgeCount H = 2^k ∨ edgeCount H = 2^(k+1)) := by
  cases n with
  | zero =>
    have empty : edgeCount R = 0 := rfl
    have := Nat.two_pow_pos k
    omega
  | succ r =>
    apply exists_evenSubgraph_two_local_scales R k rankLower
    right
    have simple := fun e he => Fin.ne_of_lt (edgeList_canonical R e he)
    have bound := capacity_minDegree (edgeList R) simple (by
      intro v; rw [edgeDegree_edgeList]; exact minimum v)
    rw [edgeList_length] at bound
    simp only [Nat.add_one_sub_one] at rankLower rankUpper ⊢
    have := Nat.two_pow_pos k
    omega

/-! ## Contracting a triangle-free edge in the even-subgraph polynomial -/

/-- Identify the second endpoint with the first. Its old label becomes isolated. -/
def mergeEndpoint (u v x : Fin n) := if x = v then u else x

def mergeEdge (u v : Fin n) (e : Fin n × Fin n) :=
  sortedEdge (mergeEndpoint u v e.1) (mergeEndpoint u v e.2)

def retainedEdges (G : SimpleGraphFin n) (u v : Fin n) :=
  (edgeList G).filter (fun e => e != (u,v))

/-- Contract the canonical edge (u,v), keeping the old label v as an isolate. -/
def contractedGraph (G : SimpleGraphFin n) (u v : Fin n) :=
  fromEdgeList ((retainedEdges G u v).map (mergeEdge u v))

/-- Lift a retained selection, choosing whether to restore the contracted edge. -/
def restoreEdge (u v : Fin n) (b : Bool) (s : List (Fin n × Fin n)) :=
  if b then (u,v)::s else s

private theorem mergeEndpoint_eq_cases {u v a c : Fin n}
    (h : mergeEndpoint u v a = mergeEndpoint u v c) :
    a=c ∨ (a=u ∧ c=v) ∨ (a=v ∧ c=u) := by
  unfold mergeEndpoint at h
  split at h <;> split at h <;> grind

private theorem retained_endpoints {G : SimpleGraphFin n} {u v : Fin n}
    (lt : u<v) {e : Fin n × Fin n} (he : e ∈ retainedEdges G u v) :
    e.1 < e.2 ∧ G.adj e.1 e.2 = true ∧ e ≠ (u,v) ∧
      mergeEndpoint u v e.1 ≠ mergeEndpoint u v e.2 := by
  obtain ⟨orig, diff⟩ := List.mem_filter.mp he
  have can := mem_edgeList.mp orig
  have ne : e ≠ (u,v) := bne_iff_ne.mp diff
  refine ⟨can.1,can.2,ne,?_⟩
  intro eq
  rcases mergeEndpoint_eq_cases eq with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (Fin.ne_of_lt can.1) h
  · exact ne (Prod.ext h₁ h₂)
  · have := can.1
    omega

private theorem merge_can {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    {e : Fin n × Fin n} (h : e ∈ retainedEdges G u v) :
    (mergeEdge u v e).1 < (mergeEdge u v e).2 := by
  have ne := (retained_endpoints lt h).2.2.2
  unfold mergeEdge sortedEdge
  split <;> simp_all <;> omega

private theorem merge_inj_retained {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    (noTriangle : ∀ z, G.adj u z = true → G.adj v z = true → False)
    {e f : Fin n × Fin n} (he : e ∈ retainedEdges G u v) (hf : f ∈ retainedEdges G u v)
    (eq : mergeEdge u v e = mergeEdge u v f) : e=f := by
  obtain ⟨ec,ea,_,ed⟩ := retained_endpoints lt he
  obtain ⟨fc,fa,_,_⟩ := retained_endpoints lt hf
  have lift {a b c d : Fin n} (ab : G.adj a b = true) (cd : G.adj c d = true)
      (diff : mergeEndpoint u v a ≠ mergeEndpoint u v b)
      (ac : mergeEndpoint u v a = mergeEndpoint u v c)
      (bd : mergeEndpoint u v b = mergeEndpoint u v d) : a=c := by
    rcases mergeEndpoint_eq_cases ac with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    all_goals
      rcases mergeEndpoint_eq_cases bd with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals first | exact False.elim (noTriangle _ ab cd) | exact False.elim (noTriangle _ cd ab) |
        simp [mergeEndpoint] at diff
  rcases sortedEdge_cases _ _ _ _ eq with ⟨a,b⟩ | ⟨a,b⟩
  · exact Prod.ext (lift ea fa ed a b) (lift ((G.symm ..).trans ea) ((G.symm ..).trans fa) (Ne.symm ed) b a)
  · have x := lift ea ((G.symm ..).trans fa) ed a b
    have y := lift ((G.symm ..).trans ea) fa (Ne.symm ed) b a
    omega

/-- No two retained edge coordinates coalesce when the contracted edge lies
in no triangle. The list is therefore the actual simple contraction support. -/
theorem contractedGraph_edgeList {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    (noTriangle : ∀ z, G.adj u z = true → G.adj v z = true → False) :
    (edgeList (contractedGraph G u v)).Perm ((retainedEdges G u v).map (mergeEdge u v)) := by
  have nd : (retainedEdges G u v).Nodup := (edgeList_nodup G).filter _
  apply canonicalEdgeList_perm
  · apply List.pairwise_map.mpr
    exact nd.imp_of_mem (fun he hf ne eq => ne (merge_inj_retained lt noTriangle he hf eq))
  · rintro _ he
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp he
    exact merge_can lt h

private theorem incidence_merge {u v a b z : Fin n} :
    ((mergeEdge u v (a,b)).1 = z ∨ (mergeEdge u v (a,b)).2 = z) ↔
      mergeEndpoint u v a = z ∨ mergeEndpoint u v b = z := by
  unfold mergeEdge sortedEdge
  split <;> simp [or_comm]

private theorem degree_cons_merge {e : Fin n × Fin n} {s : List (Fin n × Fin n)} (z : Fin n) :
    edgeDegree (e::s) z = edgeDegree s z + (if e.1=z ∨ e.2=z then 1 else 0) := by
  exact peelDegree (.refl _) z

/-- At the identified vertex the two old degrees add. The retired vertex has
degree zero, and every other degree is preserved. -/
theorem degree_merged_selection {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    (s : List (Fin n × Fin n)) (sub : s ⊆ retainedEdges G u v) (z : Fin n) :
    edgeDegree (s.map (mergeEdge u v)) z =
      if z=u then edgeDegree s u + edgeDegree s v else if z=v then 0 else edgeDegree s z := by
  induction s with
  | nil => simp [edgeDegree]
  | cons e tail ih =>
    have ⟨ec,_,diff,_⟩ := retained_endpoints lt (sub (List.mem_cons_self ..))
    have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨a,b⟩ := e
    simp only [List.map_cons,degree_cons_merge,rest,incidence_merge]
    by_cases hu : z=u
    · subst z
      simp only [↓reduceIte,mergeEndpoint]
      (repeat' split) <;> grind
    · by_cases hv : z=v
      · subst z
        have absent (x : Fin n) : mergeEndpoint u v x ≠ v := by
          unfold mergeEndpoint
          split <;> grind
        simp [hu,absent]
      · simp only [hu,hv,↓reduceIte]
        have a' : mergeEndpoint u v a = z ↔ a=z := by unfold mergeEndpoint; split <;> grind
        have b' : mergeEndpoint u v b = z ↔ b=z := by unfold mergeEndpoint; split <;> grind
        simp only [a',b']

private theorem even_selection_graph_iff {G : SimpleGraphFin n} {s : List (Fin n × Fin n)}
    (nd : s.Nodup) (sub : s ⊆ edgeList G) :
    EvenSubgraph G (fromEdgeList s) ↔ ∀ z, edgeDegree s z % 2 = 0 := by
  have deg (z) : (fromEdgeList s).degree z = edgeDegree s z :=
    degree_fromEdgeList nd (fun _ h => (mem_edgeList.mp (sub h)).1) z
  exact ⟨fun h z => (deg z) ▸ h.2 z, fun h => ⟨fromEdgeList_supported sub,fun z => (deg z) ▸ h z⟩⟩

private theorem contraction_support_data {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    (edge : G.adj u v = true) (noTriangle : ∀ z, G.adj u z = true → G.adj v z = true → False)
    {s : List (Fin n × Fin n)} (nd : s.Nodup) (sub : s ⊆ retainedEdges G u v) (b : Bool) :
    ((restoreEdge u v b s).Nodup ∧ restoreEdge u v b s ⊆ edgeList G) ∧
      ((s.map (mergeEdge u v)).Nodup ∧ (s.map (mergeEdge u v)) ⊆ edgeList (contractedGraph G u v)) := by
  have original : s ⊆ edgeList G := fun _ h => (List.mem_filter.mp (sub h)).1
  constructor
  · cases b
    · exact ⟨nd,original⟩
    · have absent : (u,v) ∉ s := fun h => (retained_endpoints lt (sub h)).2.2.1 rfl
      exact ⟨List.nodup_cons.mpr ⟨absent,nd⟩, List.cons_subset.mpr ⟨mem_edgeList.mpr ⟨lt,edge⟩,original⟩⟩
  · refine ⟨List.pairwise_map.mpr (nd.imp_of_mem (fun he hf ne eq =>
      ne (merge_inj_retained lt noTriangle (sub he) (sub hf) eq))), ?_⟩
    intro z h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (contractedGraph_edgeList lt noTriangle).mem_iff.mpr (List.mem_map.mpr ⟨e,sub he,rfl⟩)

/-- A contracted even selection lifts uniquely. Restore the original edge
precisely when the uncontracted retained selection is odd at v. -/
theorem contraction_even_lift_iff {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    (edge : G.adj u v = true) (noTriangle : ∀ z, G.adj u z = true → G.adj v z = true → False)
    {s : List (Fin n × Fin n)} (nd : s.Nodup) (sub : s ⊆ retainedEdges G u v) (b : Bool) :
    EvenSubgraph G (fromEdgeList (restoreEdge u v b s)) ↔
      EvenSubgraph (contractedGraph G u v) (fromEdgeList (s.map (mergeEdge u v))) ∧
      b.toNat = edgeDegree s v % 2 := by
  obtain ⟨⟨oldND,oldSub⟩,⟨newND,newSub⟩⟩ := contraction_support_data lt edge noTriangle nd sub b
  rw [even_selection_graph_iff oldND oldSub, even_selection_graph_iff newND newSub]
  have rd (z) : edgeDegree (restoreEdge u v b s) z =
      edgeDegree s z + (if z=u ∨ z=v then b.toNat else 0) := by
    cases b <;> simp [restoreEdge,degree_cons_merge,eq_comm]
  have tiny : b.toNat ≤ 1 := by cases b <;> decide
  have neq : v ≠ u := (Fin.ne_of_lt lt).symm
  simp only [rd, degree_merged_selection lt s sub]
  constructor
  · intro h
    have hu := h u
    have hv := h v
    simp only [true_or,or_true,↓reduceIte] at hu hv
    refine ⟨?_,by omega⟩
    intro z
    by_cases zu : z=u
    · simp only [zu,↓reduceIte]
      omega
    · by_cases zv : z=v
      · simp [zv,neq]
      · simpa [zu,zv] using h z
  · rintro ⟨h,bit⟩ z
    have hu := h u
    simp only [↓reduceIte] at hu
    by_cases zu : z=u
    · simp only [zu,true_or,↓reduceIte]
      omega
    · by_cases zv : z=v
      · simp only [zv,or_true,↓reduceIte]
        omega
      · simpa [zu,zv] using h z

/-- The two endpoints contribute the only possible unit of weight gained
in the unique even lift. This is a supportwise contraction identity. -/
theorem contraction_lift_weight {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    (edge : G.adj u v = true) (noTriangle : ∀ z, G.adj u z = true → G.adj v z = true → False)
    {s : List (Fin n × Fin n)} (nd : s.Nodup) (sub : s ⊆ retainedEdges G u v) (b : Bool) :
    edgeCount (fromEdgeList (restoreEdge u v b s)) =
      edgeCount (fromEdgeList (s.map (mergeEdge u v))) + b.toNat := by
  obtain ⟨⟨oldND,oldSub⟩,⟨newND,newSub⟩⟩ := contraction_support_data lt edge noTriangle nd sub b
  rw [edgeCount_fromEdgeList oldND (fun _ h => (mem_edgeList.mp (oldSub h)).1),
    edgeCount_fromEdgeList newND (fun _ h => (mem_edgeList.mp (newSub h)).1)]
  cases b <;> simp [restoreEdge]

/-- Every actual contracted even graph has a lifted even support. Once its
retained coordinates are chosen, the endpoint parity determines the unique
lift, including its weight. -/
theorem contracted_even_support_has_unique_lift {G H : SimpleGraphFin n} {u v : Fin n}
    (lt : u<v) (edge : G.adj u v = true)
    (noTriangle : ∀ z, G.adj u z = true → G.adj v z = true → False)
    (even : EvenSubgraph (contractedGraph G u v) H) :
    ∃ (s : List (Fin n × Fin n)) (b : Bool),
      s.Nodup ∧ s ⊆ retainedEdges G u v ∧ fromEdgeList (s.map (mergeEdge u v)) = H ∧
      EvenSubgraph G (fromEdgeList (restoreEdge u v b s)) ∧
      (∀ t, EvenSubgraph G (fromEdgeList (restoreEdge u v t s)) → t = b) ∧
      edgeCount (fromEdgeList (restoreEdge u v b s)) = edgeCount H + edgeDegree s v % 2 := by
  let s := (retainedEdges G u v).filter (fun e => (edgeList H).contains (mergeEdge u v e))
  have nd : s.Nodup := ((edgeList_nodup G).filter _).filter _
  have sub : s ⊆ retainedEdges G u v := fun _ h => (List.mem_filter.mp h).1
  have support : ∀ e, e ∈ s.map (mergeEdge u v) ↔ e ∈ edgeList H := by
    intro e
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact List.contains_iff_mem.mp (List.mem_filter.mp ha).2
    · intro h
      have ec := mem_edgeList.mp h
      have inGraph := (contractedGraph_edgeList lt noTriangle).mem_iff.mp
        (mem_edgeList.mpr ⟨ec.1,even.1 _ _ ec.2⟩)
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp inGraph
      exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,List.contains_iff_mem.mpr (eq ▸ h)⟩,eq⟩
  have same : fromEdgeList (s.map (mergeEdge u v)) = H := by
    conv => rhs; rw [← fromEdgeList_edgeList_eq H]
    unfold fromEdgeList
    congr 1
    funext a b
    simp only [support]
  let b := decide (edgeDegree s v % 2 = 1)
  have bit : b.toNat = edgeDegree s v % 2 := by
    by_cases h : edgeDegree s v % 2 = 1
    · simp [b,h]
    · simp [b,show edgeDegree s v % 2 = 0 by omega]
  have project : EvenSubgraph (contractedGraph G u v) (fromEdgeList (s.map (mergeEdge u v))) := same ▸ even
  refine ⟨s,b,nd,sub,same,(contraction_even_lift_iff lt edge noTriangle nd sub b).mpr ⟨project,bit⟩,?_,?_⟩
  · intro t he
    have ht := ((contraction_even_lift_iff lt edge noTriangle nd sub t).mp he).2
    have eq : t.toNat = b.toNat := ht.trans bit.symm
    exact (show ∀ x y : Bool, x.toNat = y.toNat → x=y by decide) t b eq
  · simpa only [same,bit] using contraction_lift_weight lt edge noTriangle nd sub b

private theorem selectionSum_map (es : List α) (f : α → β) (p : List β → Nat) :
    sumEdgeSelections (es.map f) p = sumEdgeSelections es (fun s => p (s.map f)) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,sumEdgeSelections,ih]

private theorem selectionSum_plus (es : List α) (p q : List α → Nat) :
    sumEdgeSelections es (fun s => p s + q s) = sumEdgeSelections es p + sumEdgeSelections es q := by
  induction es generalizing p q with
  | nil => rfl
  | cons e es ih =>
    change sumEdgeSelections es (fun s => p s + q s) +
      sumEdgeSelections es (fun s => p (e::s) + q (e::s)) = _
    rw [ih,ih (fun s => p (e::s)) (fun s => q (e::s))]
    simp only [sumEdgeSelections]
    omega

private theorem selectionSum_ext_on (es : List α) (p q : List α → Nat)
    (eq : ∀ s, s ⊆ es → p s = q s) : sumEdgeSelections es p = sumEdgeSelections es q := by
  induction es generalizing p q with
  | nil => exact eq [] (fun _ h => h)
  | cons e es ih =>
    simp only [sumEdgeSelections]
    rw [ih p q (fun s h => eq s (fun _ x => List.mem_cons_of_mem _ (h x)))]
    exact congrArg (_ + ·) (ih _ _ (fun s h => eq (e::s) (List.cons_subset_cons _ h)))

private theorem contracted_boundary_score {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    {s : List (Fin n × Fin n)} (sub : s ⊆ retainedEdges G u v) (k : Nat) :
    boundaryScore (fun _ => false) k (s.map (mergeEdge u v)) =
      boundaryScore (fun _ => false) k s + boundaryScore (edgeBoundary (u,v)) k s := by
  let old := ∀ z, edgeDegree s z % 2 = 0
  let ports := ∀ z, edgeDegree s z % 2 = (edgeBoundary (u,v) z).toNat
  let merged := ∀ z, edgeDegree (s.map (mergeEdge u v)) z % 2 = 0
  have ne : v ≠ u := (Fin.ne_of_lt lt).symm
  have apart : old → ports → False := by
    intro a b
    have x := a v
    have y := b v
    simp [edgeBoundary] at y
    omega
  have partition : merged ↔ old ∨ ports := by
    constructor
    · intro h
      have total := h u
      simp only [degree_merged_selection lt s sub,↓reduceIte] at total
      by_cases bit : edgeDegree s v % 2 = 0
      · left
        intro z
        by_cases zu : z=u
        · subst z; omega
        · by_cases zv : z=v
          · exact zv ▸ bit
          · simpa [degree_merged_selection lt s sub,zu,zv] using h z
      · right
        intro z
        by_cases zu : z=u
        · subst z; simp [edgeBoundary]; omega
        · by_cases zv : z=v
          · subst z; simp [edgeBoundary]; omega
          · have hz := h z
            simpa [degree_merged_selection lt s sub,edgeBoundary,zu,zv,Ne.symm zu,Ne.symm zv] using hz
    · rintro (h | h) z <;> rw [degree_merged_selection lt s sub]
      · by_cases zu : z=u
        · simp only [zu,↓reduceIte]; have := h u; have := h v; omega
        · by_cases zv : z=v
          · simp [zv,ne]
          · simpa [zu,zv] using h z
      · have hu := h u
        have hv := h v
        simp [edgeBoundary] at hu hv
        by_cases zu : z=u
        · simp only [zu,↓reduceIte]; omega
        · by_cases zv : z=v
          · simp [zv,ne]
          · simpa [edgeBoundary,zu,zv,Ne.symm zu,Ne.symm zv] using h z
  simp only [boundaryScore,List.length_map,Bool.toNat_false]
  change (decide (s.length = k ∧ merged)).toNat =
    (decide (s.length = k ∧ old)).toNat + (decide (s.length = k ∧ ports)).toNat
  by_cases len : s.length=k <;> by_cases a : old <;> by_cases b : ports <;>
    simp_all

/-- The even polynomial of the simple contraction is the sum of the even
and two-odd-port polynomials of the deletion, at the same weight. -/
theorem evenWeightCoeff_contract {G : SimpleGraphFin n} {u v : Fin n} (lt : u<v)
    (_edge : G.adj u v = true) (noTriangle : ∀ z, G.adj u z = true → G.adj v z = true → False)
    (k : Nat) :
    boundaryWeightCoeff (contractedGraph G u v) (fun _ => false) k =
      boundaryWeightCoeff (deleteEdge G (u,v)) (fun _ => false) k +
      boundaryWeightCoeff (deleteEdge G (u,v)) (edgeBoundary (u,v)) k := by
  have del : (edgeList (deleteEdge G (u,v))).Perm (retainedEdges G u v) := by
    apply (List.perm_ext_iff_of_nodup (edgeList_nodup _) ((edgeList_nodup G).filter _)).mpr
    intro e
    simp only [mem_edgeList_deleteEdge,List.mem_filter,bne_iff_ne]
  unfold boundaryWeightCoeff
  rw [sumEdgeSelections_perm (contractedGraph_edgeList lt noTriangle) _ (boundaryScore_perm _ _),
    selectionSum_map,sumEdgeSelections_perm del _ (boundaryScore_perm _ _),
    sumEdgeSelections_perm del _ (boundaryScore_perm _ _), ← selectionSum_plus]
  exact selectionSum_ext_on _ _ _ (fun _ sub => contracted_boundary_score lt sub k)

namespace BipartiteNecklace

/-- Five copies of K₃,₃ with their 0–3 edge replaced by a connector to the
next block. Rows list the connector first at each terminal. -/
private def rows : Array (List (Fin 30)) := #[
  [27,4,5], [3,4,5], [3,4,5], [6,1,2], [0,1,2], [0,1,2],
  [3,10,11], [9,10,11], [9,10,11], [12,7,8], [6,7,8], [6,7,8],
  [9,16,17], [15,16,17], [15,16,17], [18,13,14], [12,13,14], [12,13,14],
  [15,22,23], [21,22,23], [21,22,23], [24,19,20], [18,19,20], [18,19,20],
  [21,28,29], [27,28,29], [27,28,29], [0,25,26], [24,25,26], [24,25,26]
]

private def row (v : Fin 30) := rows[v.val]!

def graph : SimpleGraphFin 30 where
  adj u v := (row u).contains v
  symm := by decide
  loopless := by decide

theorem cubic : ∀ v, graph.degree v = 3 := by decide

theorem bipartite : ∀ u v, graph.adj u v = true →
    decide (u.val % 6 < 3) ≠ decide (v.val % 6 < 3) := by decide

theorem rank_scale : edgeCount graph = 45 ∧ (edgeCount graph - (30-1)).log2 = 4 := by
  have h := handshake graph
  rw [show graph.degree = (fun _ => 3) from funext cubic, capSum_const, List.length_finRange] at h
  have count : edgeCount graph = 45 := by omega
  rw [count]
  decide

theorem has_four : graph.HasCycleOfLen 4 :=
  hasCycleFour_of_commonCount graph (u := 1) (v := 2) (by decide) (by decide)

private def cyclicOrder : Array (Fin 30) := #[0,4,1,5,2,3,6,10,7,11,8,9,12,16,13,17,14,15,18,22,19,23,20,21,24,28,25,29,26,27]
private def vert (i : Fin 30) := cyclicOrder[i.val]!
private def inverseOrder : Array (Fin 30) := #[0,2,4,5,1,3,6,8,10,11,7,9,12,14,16,17,13,15,18,20,22,23,19,21,24,26,28,29,25,27]
private def idx (a : Fin 30) := inverseOrder[a.val]!
private def atOffset (s : Fin 30) (k : Nat) : Fin 30 := ⟨(s.val+k)%30, by omega⟩

private theorem vert_idx : ∀ a, vert (idx a) = a := by decide
private theorem idx_vert : ∀ i, idx (vert i) = i := by decide

private theorem span_from (s a : Fin 30) : ∃ j : Fin 30, vert (atOffset s j.val) = a := by
  refine ⟨⟨(30+(idx a).val-s.val)%30, by omega⟩, ?_⟩
  have offset : atOffset s ((30+(idx a).val-s.val)%30) = idx a := by
    apply Fin.ext
    simp only [atOffset]
    have := (idx a).isLt
    omega
  rw [offset,vert_idx]

private def pathStart (i j : Fin 30) : Fin 30 :=
  if (i.val+1)%30 = j.val then j else i

private theorem avoids (i j : Fin 30) (k : Fin 29) :
    (atOffset (pathStart i j) k.val,atOffset (pathStart i j) (k.val+1)) ≠ (i,j) ∧
    (atOffset (pathStart i j) k.val,atOffset (pathStart i j) (k.val+1)) ≠ (j,i) := by
  simp only [pathStart]
  split <;> constructor <;> intro eq <;> obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj eq <;>
    have v₁ := congrArg Fin.val eq₁ <;> have v₂ := congrArg Fin.val eq₂ <;>
    simp only [atOffset] at v₁ v₂ <;> omega

private theorem cycle_step : ∀ s (j : Fin 29),
    graph.adj (vert (atOffset s j.val)) (vert (atOffset s (j.val+1))) = true := by decide

/-- The explicit Hamilton cycle leaves a spanning path after any edge deletion. -/
theorem connected_after_deletion (u v a b : Fin 30) : EdgeAvoidingReach graph u v a b := by
  let s := pathStart (idx u) (idx v)
  have walk (j : Nat) (hj : j < 30) :
      EdgeAvoidingReach graph u v (vert (atOffset s 0)) (vert (atOffset s j)) := by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      let k : Fin 29 := ⟨j, by omega⟩
      have avoid := avoids (idx u) (idx v) k
      have lift (x y : Fin 30) (different : (atOffset s j,atOffset s (j+1)) ≠ (idx x,idx y)) :
          (vert (atOffset s j), vert (atOffset s (j+1))) ≠ (x,y) := by
        intro eq
        obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj eq
        exact different (Prod.ext (by rw [← eq₁, idx_vert]) (by rw [← eq₂, idx_vert]))
      exact .trans (ih (by omega)) (.edge (cycle_step s k) (lift u v avoid.1) (lift v u avoid.2))
  obtain ⟨i,rfl⟩ := span_from s a
  obtain ⟨j,rfl⟩ := span_from s b
  exact .trans (.symm (walk i.val i.isLt)) (walk j.val j.isLt)

private theorem row_perm (v : Fin 30) :
    ((List.finRange 30).filter (graph.adj v)).Perm (row v) := by decide +revert

private def bit (H : SimpleGraphFin 30) (u v : Fin 30) := if u ≤ v then H.adj u v else H.adj v u

private theorem degree_row (H : SimpleGraphFin 30) (he : EvenSubgraph graph H) (v : Fin 30) :
    H.degree v = ((row v).map (fun t => (bit H v t).toNat)).sum := by
  have sub : (List.finRange 30).countP (H.adj v) = ((List.finRange 30).filter (graph.adj v)).countP (H.adj v) := by
    rw [List.countP_filter]
    apply List.countP_congr
    intro t _
    cases h : H.adj v t with
    | false => simp
    | true => simp [he.1 v t h]
  have bit (t : Fin 30) : bit H v t = H.adj v t := by unfold bit; split <;> simp [H.symm t v]
  change (List.finRange 30).countP (H.adj v) = _
  rw [sub,(row_perm v).countP_eq]
  simp only [bit]
  induction row v with
  | nil => rfl
  | cons a s ih => cases h : H.adj v a <;> simp [h, ih, Nat.add_comm]


/-- The two external bits agree. A traversed block has four to six
active vertices, each of degree two. -/
private theorem block_table (p q a4 a5 b3 b4 b5 c3 c4 c5 : Bool) (da db dc dd de df : Nat)
    (h0 : da = p.toNat + (a4.toNat + a5.toNat))
    (h1 : db = b3.toNat + (b4.toNat + b5.toNat))
    (h2 : dc = c3.toNat + (c4.toNat + c5.toNat))
    (h3 : dd = q.toNat + (b3.toNat + c3.toNat))
    (h4 : de = a4.toNat + (b4.toNat + c4.toNat))
    (h5 : df = a5.toNat + (b5.toNat + c5.toNat))
    (e0 : da%2=0) (e1 : db%2=0) (e2 : dc%2=0) (e3 : dd%2=0) (e4 : de%2=0) (e5 : df%2=0) :
    p = q ∧ (p = true → 8 ≤ da + db + dc + dd + de + df ∧ da + db + dc + dd + de + df ≤ 12) := by
  subst da; subst db; subst dc; subst dd; subst de; subst df
  revert e0 e1 e2 e3 e4 e5
  decide +revert

/-- A marked connector forces all five blocks to be traversed. -/
theorem connector_interval (H : SimpleGraphFin 30) (he : EvenSubgraph graph H)
    (mark : H.adj 0 27 = true ∨ H.adj 3 6 = true ∨ H.adj 9 12 = true ∨
      H.adj 15 18 = true ∨ H.adj 21 24 = true) : 20 ≤ edgeCount H ∧ edgeCount H ≤ 30 := by
  have rowEq := degree_row H he
  have block0 := block_table
    (bit H 0 27) (bit H 3 6) (bit H 0 4) (bit H 0 5) (bit H 1 3)
    (bit H 1 4) (bit H 1 5) (bit H 2 3) (bit H 2 4) (bit H 2 5)
    (H.degree 0) (H.degree 1) (H.degree 2) (H.degree 3) (H.degree 4) (H.degree 5)
    (rowEq 0) (rowEq 1) (rowEq 2) (rowEq 3) (rowEq 4) (rowEq 5)
    (he.2 0) (he.2 1) (he.2 2) (he.2 3) (he.2 4) (he.2 5)
  have block1 := block_table
    (bit H 6 3) (bit H 9 12) (bit H 6 10) (bit H 6 11) (bit H 7 9)
    (bit H 7 10) (bit H 7 11) (bit H 8 9) (bit H 8 10) (bit H 8 11)
    (H.degree 6) (H.degree 7) (H.degree 8) (H.degree 9) (H.degree 10) (H.degree 11)
    (rowEq 6) (rowEq 7) (rowEq 8) (rowEq 9) (rowEq 10) (rowEq 11)
    (he.2 6) (he.2 7) (he.2 8) (he.2 9) (he.2 10) (he.2 11)
  have block2 := block_table
    (bit H 12 9) (bit H 15 18) (bit H 12 16) (bit H 12 17) (bit H 13 15)
    (bit H 13 16) (bit H 13 17) (bit H 14 15) (bit H 14 16) (bit H 14 17)
    (H.degree 12) (H.degree 13) (H.degree 14) (H.degree 15) (H.degree 16) (H.degree 17)
    (rowEq 12) (rowEq 13) (rowEq 14) (rowEq 15) (rowEq 16) (rowEq 17)
    (he.2 12) (he.2 13) (he.2 14) (he.2 15) (he.2 16) (he.2 17)
  have block3 := block_table
    (bit H 18 15) (bit H 21 24) (bit H 18 22) (bit H 18 23) (bit H 19 21)
    (bit H 19 22) (bit H 19 23) (bit H 20 21) (bit H 20 22) (bit H 20 23)
    (H.degree 18) (H.degree 19) (H.degree 20) (H.degree 21) (H.degree 22) (H.degree 23)
    (rowEq 18) (rowEq 19) (rowEq 20) (rowEq 21) (rowEq 22) (rowEq 23)
    (he.2 18) (he.2 19) (he.2 20) (he.2 21) (he.2 22) (he.2 23)
  have block4 := block_table
    (bit H 24 21) (bit H 27 0) (bit H 24 28) (bit H 24 29) (bit H 25 27)
    (bit H 25 28) (bit H 25 29) (bit H 26 27) (bit H 26 28) (bit H 26 29)
    (H.degree 24) (H.degree 25) (H.degree 26) (H.degree 27) (H.degree 28) (H.degree 29)
    (rowEq 24) (rowEq 25) (rowEq 26) (rowEq 27) (rowEq 28) (rowEq 29)
    (he.2 24) (he.2 25) (he.2 26) (he.2 27) (he.2 28) (he.2 29)
  have m0 : bit H 0 27 = true := by
    rcases mark with h | h | h | h | h
    · exact h
    · exact block0.1.trans h
    · exact block0.1.trans (block1.1.trans h)
    · exact block0.1.trans (block1.1.trans (block2.1.trans h))
    · exact block0.1.trans (block1.1.trans (block2.1.trans (block3.1.trans h)))
  have m1 : bit H 6 3 = true := block0.1.symm.trans m0
  have m2 : bit H 12 9 = true := block1.1.symm.trans m1
  have m3 : bit H 18 15 = true := block2.1.symm.trans m2
  have m4 : bit H 24 21 = true := block3.1.symm.trans m3
  obtain ⟨lo0,hi0⟩ := block0.2 m0
  obtain ⟨lo1,hi1⟩ := block1.2 m1
  obtain ⟨lo2,hi2⟩ := block2.2 m2
  obtain ⟨lo3,hi3⟩ := block3.2 m3
  obtain ⟨lo4,hi4⟩ := block4.2 m4
  have sum := handshake H
  change H.degree 0 + (H.degree 1 + (H.degree 2 + (H.degree 3 + (H.degree 4 + (H.degree 5 + (H.degree 6 + (H.degree 7 + (H.degree 8 + (H.degree 9 + (H.degree 10 + (H.degree 11 + (H.degree 12 + (H.degree 13 + (H.degree 14 + (H.degree 15 + (H.degree 16 + (H.degree 17 + (H.degree 18 + (H.degree 19 + (H.degree 20 + (H.degree 21 + (H.degree 22 + (H.degree 23 + (H.degree 24 + (H.degree 25 + (H.degree 26 + (H.degree 27 + (H.degree 28 + (H.degree 29 + (0)))))))))))))))))))))))))))))) = 2 * edgeCount H at sum
  omega

/-- No even support containing the marked connector has power-of-two size. -/
theorem marked_no_dyadic (H : SimpleGraphFin 30) (he : EvenSubgraph graph H)
    (mark : H.adj 0 27 = true) (k : Nat) : edgeCount H ≠ 2^k := by
  obtain ⟨lo,hi⟩ := connector_interval H he (.inl mark)
  intro eq
  rw [eq] at lo hi
  by_cases h : k ≤ 4
  · have bound : 2^k ≤ 2^4 := Nat.pow_le_pow_of_le (by decide) h
    omega
  · have bound : 2^5 ≤ 2^k := Nat.pow_le_pow_of_le (by decide) (by omega)
    omega

/-- A finite simple bipartite cubic graph remains connected after removing
any edge and has a prescribed edge absent from every dyadic even support. -/
theorem exists_bipartite_bridgeless_cubic_edge_without_dyadic_support :
    ∃ (G : SimpleGraphFin 30) (color : Fin 30 → Bool) (x y : Fin 30),
      (∀ u v, G.adj u v = true → color u ≠ color v) ∧ G.adj x y = true ∧
      (∀ v, G.degree v = 3) ∧ (∀ u v a b, EdgeAvoidingReach G u v a b) ∧
      ∀ H, EvenSubgraph G H → H.adj x y = true → ∀ k, edgeCount H ≠ 2^k :=
  ⟨graph, _, 0, 27, bipartite, by decide, cubic, connected_after_deletion, marked_no_dyadic⟩

end BipartiteNecklace

/-! ## Order fourteen with two opposite-color ports and mixed degrees -/

private theorem sideWeightSum (xs : List α) (test : α → Bool) (k : Nat) :
    (xs.map (fun x => if test x then k else 0)).sum = k * xs.countP test := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : test a <;> simp [h,ih,Nat.mul_add,Nat.add_comm]

private theorem pointWeightSum (x : Fin n) (k : Nat) :
    ((List.finRange n).map (fun y => if x = y then k else 0)).sum = k := by
  have h := capSum_single x
  have tally := sideWeightSum (List.finRange n) (fun y => decide (x=y)) 1
  have outcome := sideWeightSum (List.finRange n) (fun y => decide (x=y)) k
  simp only [decide_eq_true_eq,Nat.one_mul,h] at tally outcome
  rw [← tally, Nat.mul_one] at outcome
  exact outcome

private theorem sameBool_of_ne_third {a b c : Bool} (x : a ≠ c) (y : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- In a square-free bipartite graph, if all neighbors of `x` have degree
at least three except possibly one of degree two, its own color class has
at least twice as many vertices as its degree. -/
theorem twice_degree_le_color_class (G : SimpleGraphFin n) (color : Fin n → Bool)
    (cross : ∀ u v, G.adj u v = true → color u ≠ color v) (noFour : ¬ G.HasCycleOfLen 4)
    (x p : Fin n) (near : ∀ w, G.adj x w = true → 3 ≤ G.degree w + (if p=w then 1 else 0)) :
    2 * G.degree x ≤ (List.finRange n).countP (fun y => decide (color y = color x)) := by
  let vs := List.finRange n
  have transpose := sumMap_swap vs vs (fun y w => (G.adj x w && G.adj y w).toNat)
  have col (w : Fin n) : (vs.map (fun y => (G.adj x w && G.adj y w).toNat)).sum =
      if G.adj x w then G.degree w else 0 := by
    cases h : G.adj x w
    · simp [capSum_const]
    · simp only [Bool.true_and,↓reduceIte]
      have sym : (fun y => G.adj y w) = G.adj w := funext fun y => G.symm y w
      change (vs.map (fun y => ((fun z => G.adj z w) y).toNat)).sum = _
      rw [← countP_sumMap,sym]
      rfl
  have row (y : Fin n) : (vs.map (fun w => (G.adj x w && G.adj y w).toNat)).sum = commonCount G x y :=
    (countP_sumMap vs _).symm
  simp only [row,col] at transpose
  have point (y : Fin n) : commonCount G x y + (if x=y then 1 else 0) ≤
      (if x=y then G.degree x else 0) + (if color y=color x then 1 else 0) := by
    by_cases same : x=y
    · subst y; simp [commonCount,SimpleGraphFin.degree]
    have small : commonCount G x y ≤ 1 := by
      apply Nat.le_of_not_lt
      intro h
      exact noFour (hasCycleFour_of_commonCount G same h)
    by_cases eq : color y=color x
    · simpa [same,eq] using small
    · have zero : commonCount G x y = 0 := by
        apply List.countP_eq_zero.mpr
        intro w _ hw
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hw
        have i := cross x w a
        have j := cross y w b
        exact eq (sameBool_of_ne_third j i)
      simp [same,eq,zero]
  have upper := capSum_mono vs _ _ point
  rw [sumMap_add,sumMap_add,pointWeightSum,pointWeightSum] at upper
  have sameSide := sideWeightSum vs (fun y => decide (color y=color x)) 1
  simp only [decide_eq_true_eq,Nat.one_mul] at sameSide
  rw [sameSide,transpose] at upper
  have lower := capSum_mono vs (fun w => if G.adj x w then 3 else 0)
    (fun w => (if G.adj x w then G.degree w else 0) + (if p=w then 1 else 0))
    (fun w => by cases h : G.adj x w <;> simp [h,near w])
  rw [sumMap_add,pointWeightSum,sideWeightSum] at lower
  change 3 * G.degree x ≤ _ at lower
  change 2 * G.degree x ≤ vs.countP _
  omega

/-- All bipartite graphs of order fourteen with opposite degree-two ports
and every other degree at least three contain a square or an octagon. -/
theorem hasFour_or_eight_of_fourteen_mixed_two_ports (G : SimpleGraphFin 14)
    (color : Fin 14 → Bool) (cross : ∀ u v, G.adj u v = true → color u ≠ color v)
    (u v : Fin 14) (opposite : color u ≠ color v) (ports : G.degree u = 2 ∧ G.degree v = 2)
    (others : ∀ w, w ≠ u → w ≠ v → 3 ≤ G.degree w) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  by_cases four : G.HasCycleOfLen 4
  · exact Or.inl four
  have distinct : u ≠ v := fun h => opposite (congrArg color h)
  let vs := List.finRange 14
  let side := fun c : Bool => vs.countP (fun y => decide (color y=c))
  have each (x : Fin 14) : 2*G.degree x ≤ side (color x) := by
    let p := if color x=color u then v else u
    apply twice_degree_le_color_class G color cross four x p
    intro w hx
    have diff := cross x w hx
    by_cases wu : w=u
    · subst w; simp [p,diff,ports]
    by_cases wv : w=v
    · subst w
      have eq : color x=color u := sameBool_of_ne_third diff opposite
      simp [p,eq,ports]
    have := others w wu wv
    omega
  have degreeLower (w : Fin 14) : 3 ≤ G.degree w +
      ((if u=w then 1 else 0) + (if v=w then 1 else 0)) := by
    by_cases eu : u=w
    · subst w; simp [ports,distinct.symm]
    by_cases ev : v=w
    · subst w; simp [ports,eu]
    have := others w (Ne.symm eu) (Ne.symm ev)
    omega
  have total := lower_sumMap vs _ 3 degreeLower
  rw [sumMap_add,sumMap_add,pointWeightSum,pointWeightSum,handshake] at total
  have lower : 20 ≤ edgeCount G := by change 3*14 ≤ 2*edgeCount G + (1+1) at total; omega
  have balanced (c : Bool) : 7 ≤ side c := by
    apply Classical.byContradiction
    intro few
    have bound (w : Fin 14) (eq : color w=c) : G.degree w ≤ 3 := by
      have := each w
      rw [eq] at this
      omega
    let choose := fun w => decide (color w=c)
    have cc : ∀ f ∈ edgeList G, choose f.1 ≠ choose f.2 := by
      intro f hf
      have diff := cross _ _ (mem_edgeList.mp hf).2
      cases color f.1 <;> cases color f.2 <;> cases c <;> simp_all [choose]
    have mass := sum_one_side_edgeDegree (edgeList G) choose cc
    simp only [edgeDegree_edgeList,edgeList_length] at mass
    have limit := capSum_mono vs (fun w => if choose w then G.degree w else 0)
      (fun w => if choose w then 3 else 0) (by
        intro w
        by_cases eq : color w=c <;> simp [choose,eq,bound w])
    rw [sideWeightSum] at limit
    rw [← mass] at lower
    change 20 ≤ (vs.map (fun w => if choose w then G.degree w else 0)).sum at lower
    change _ ≤ 3 * side c at limit
    omega
  have sizes : side false + side true = 14 := by
    have split := List.length_eq_countP_add_countP (l:=vs) (fun w => decide (color w=false))
    have other : (fun w => decide (¬decide (color w=false) = true)) =
        (fun w => decide (color w=true)) := by funext w; cases color w <;> rfl
    rw [other] at split
    exact split.symm
  have classSeven (c : Bool) : side c = 7 := by
    have a := balanced false
    have b := balanced true
    cases c <;> omega
  apply hasFour_or_eight_of_bipartite_fourteen_two_ports G color cross u v distinct ports
  intro w wu wv
  have h := each w
  rw [classSeven] at h
  have := others w wu wv
  omega

end ErdosGyarfas.Algebraic
