namespace ErdosGyarfas

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- The degree of vertex `v` in `G` (number of adjacent vertices in `Fin n`). -/
def SimpleGraphFin.degree {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

/-- `G` contains a simple cycle of length `L` (with `L ≥ 3`):
    an injective cyclic ordering `c : Fin L → Fin n` where consecutive vertices
    (modulo `L`) are adjacent in `G`. -/
def SimpleGraphFin.HasCycleOfLen {n : Nat} (G : SimpleGraphFin n) (L : Nat) : Prop :=
  ∃ _ : 3 ≤ L, ∃ c : Fin L → Fin n,
    Function.Injective c ∧
    ∀ i : Fin L, G.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true

/-- The Erdős–Gyárfás Conjecture (1995):
    Every nonempty finite simple graph with minimum degree at least 3
    contains a simple cycle of length `2 ^ k` for some `k : Nat`
    (since `3 ≤ 2 ^ k`, necessarily `k ≥ 2`, i.e., lengths 4, 8, 16, 32, ...). -/
def ErdosGyarfasConjecture : Prop :=
  ∀ (n : Nat) (G : SimpleGraphFin n),
    0 < n →
    (∀ v : Fin n, 3 ≤ G.degree v) →
    ∃ k : Nat, G.HasCycleOfLen (2 ^ k)

end ErdosGyarfas
