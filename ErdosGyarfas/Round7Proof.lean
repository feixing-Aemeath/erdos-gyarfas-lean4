import ErdosGyarfas.Round7TW4Assembly
import ErdosGyarfas.Round7TW4ParallelTree
import ErdosGyarfas.Round7TW4Leaf
import ErdosGyarfas.Round7TW4Core
import ErdosGyarfas.Round7TW4Decomposition
import ErdosGyarfas.Round7TW4Degree
import ErdosGyarfas.Round7TW4Root
import ErdosGyarfas.Round7TW4Profiles
import ErdosGyarfas.Round7TW4Part1
import ErdosGyarfas.Round7TW4Part2
import ErdosGyarfas.Round7TW4Part3
import ErdosGyarfas.Round7TW4Part3Dispatch
import ErdosGyarfas.Round7TW4StarLeaves
import ErdosGyarfas.Round7TW4Operations

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof

open Round5Proof.Elimination Decomposition

namespace WidthFour

abbrev Target {n} (G : SimpleGraphFin n) :=
  G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32

theorem power_of_target {n} {G : SimpleGraphFin n} (h : Target G) :
    ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  rcases h with h | h | h | h
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩

/-- Closing the root is valid for any of the 2,334 original boundary states. -/
theorem target_of_realized_root {n} (G H : SimpleGraphFin n) (B : Fin 4 → Fin n)
    (I : Fin n → Prop) (r : Fin 2334) (states : Realizes H B I shape4 (RootCatalogue.raw r))
    (inj : Function.Injective B) (sep : ∀ i, ¬I (B i)) (minimum : ∀ v, 3≤G.degree v)
    (covers : union H (rootEdges G B)=G) : Target G := by
  let p := RootCatalogue.orientFor r
  let C := B ∘ RootCatalogue.orient p
  have same (z) : OnBag C z ↔ OnBag B z := by
    constructor
    · rintro ⟨i,e⟩
      exact ⟨_,e⟩
    · rintro ⟨i,e⟩
      obtain ⟨j,hj⟩ := RootCatalogue.orient_surjective p i
      exact ⟨j,(congrArg B hj).trans e⟩
  apply RootCatalogue.root_forces G H C I (RootCatalogue.groupFor r)
    (RootCatalogue.realize_template r states inj sep) (inj.comp (RootCatalogue.orient_injective p))
    (fun i => sep _) minimum
  rwa [RootCatalogue.rootEdges_congr G same]

/-- Close a tree of any number of certified branches on a shared four-vertex
separator. Each interior may itself contain an arbitrary number of vertices. -/
theorem target_of_parallel_branches {n} (G H : SimpleGraphFin n) (B : Fin 4 → Fin n)
    (I : Fin n → Prop) (branches : BoundaryTree.Pieces B I H) (minimum : ∀ v, 3≤G.degree v)
    (all : union H (rootEdges G B)=G) : Target G := by
  rcases branches.outcome with inside|⟨o,state⟩
  · exact BoundaryTree.cycle_mono (fun _ _ ed => all ▸ adj_union.mpr (.inl ed)) inside
  · let p := Units.inv4 (FullCatalogue.orientation o)
    let C := B ∘ RootCatalogue.orient p
    have sep (j) := fun h => branches.clean.separate _ h (show OnBag B (B j) from ⟨j,rfl⟩)
    have real := Units.base_of_oriented o state branches.clean.injective sep
    apply target_of_realized_root G H C I (Clash.baseIndex (FullCatalogue.baseOf o)) real
      (branches.clean.injective.comp (RootCatalogue.orient_injective p)) (fun i => sep _) minimum
    have same (z) : OnBag C z ↔ OnBag B z := by
      constructor
      · rintro ⟨i,e⟩; exact ⟨_,e⟩
      · rintro ⟨i,e⟩
        obtain ⟨j,hj⟩ := RootCatalogue.orient_surjective p i
        exact ⟨j,(congrArg B hj).trans e⟩
    rwa [RootCatalogue.rootEdges_congr G same]

/-- A decomposition invariant only has to furnish a realized catalogue state whenever
no target cycle has yet been found. Its boundary labels may be freely chosen. -/
def RootInvariant {n} (G : SimpleGraphFin n) : Prop :=
  ∀ {B I H}, Build G 4 .boundary B I H → Target G ∨
    ∃ (C : Fin 4 → Fin n) (r : Fin 2334), (∀ z, OnBag C z ↔ OnBag B z) ∧
      Function.Injective C ∧ Realizes H C I shape4 (RootCatalogue.raw r)

theorem target_of_root_invariant {n} (G : SimpleGraphFin n) (hn : 0<n)
    (minimum : ∀ v, 3≤G.degree v) (order : EliminationOrder G 4)
    (invariant : RootInvariant G) : Target G := by
  obtain ⟨B,I,H,built,_,_,covers⟩ := of_eliminationOrder G hn minimum order
  rcases invariant built with cycle | ⟨C,r,same,inj,real⟩
  · exact cycle
  · refine target_of_realized_root G H C I r real inj ?_ minimum ?_
    · intro i inside
      exact built.clean.separate (C i) inside ((same _).mp ⟨i,rfl⟩)
    · rwa [RootCatalogue.rootEdges_congr G same]

/-- A width-four elimination order induces a derivation using only the three
local operations certified by the boundary calculus. -/
theorem target_of_local_rules (par : AssemblyBase.Parallel) (att : AssemblyBase.Attaches)
    (ff : AssemblyBase.Forgets) {n} (G : SimpleGraphFin n) (hn : 0<n)
    (minimum : ∀ v, 3≤G.degree v) (order : EliminationOrder G 4) : Target G := by
  obtain ⟨B,I,H,built,_,_,covers⟩ := of_eliminationOrder G hn minimum order
  rcases Assembly.of_build par att ff built with ⟨l,good,cycle⟩|⟨o,r⟩
  · have inside : BoundaryTree.Cycle H := by
      rcases good with e|e|e|e
      · exact .inl (e ▸ cycle)
      · exact .inr (.inl (e ▸ cycle))
      · exact .inr (.inr (.inl (e ▸ cycle)))
      · exact .inr (.inr (.inr (e ▸ cycle)))
    exact BoundaryTree.cycle_mono (fun _ _ edge => covers ▸ adj_union.mpr (.inl edge)) inside
  · exact target_of_parallel_branches G H B I (.leaf built.clean o r) minimum covers

/-- In the remaining square-free case, a width-four graph of minimum degree three
has a vertex of degree exactly three. -/
theorem four_or_exists_degree_three {n} (G : SimpleGraphFin n) (hn : 0<n)
    (minimum : ∀ v, 3≤G.degree v) (order : EliminationOrder G 4) :
    G.HasCycleOfLen 4 ∨ ∃ v, G.degree v=3 := by
  by_cases h : ∃ v, G.degree v=3
  · exact .inr h
  · refine .inl (four_of_min_degree_four G hn (fun v => ?_) order)
    have := minimum v
    have neq : G.degree v ≠ 3 := fun e => h ⟨v,e⟩
    omega

/-- If every neighbor of the apex retains degree three when the apex is
deleted, the treewidth-three remainder already contains the claimed cycle. -/
theorem four_eight_or_sixteen_of_apex_with_high_neighbors {n} (G : SimpleGraphFin n)
    (v : Fin n) (minimum : ∀ a, 3≤G.degree a)
    (neighbors : ∀ a, G.adj v a=true → 4≤G.degree a)
    (width : EliminationOrder (Structural.deletionGraph G v) 3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 := by
  let vs := Structural.deletionVertices v
  have positive : 0<vs.length := by
    have h := minimum v
    have le : G.degree v ≤ n := by
      simpa [SimpleGraphFin.degree] using
        (List.countP_le_length (p:=G.adj v) (l:=List.finRange n))
    simp only [vs,Structural.deletionVertices,List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
    omega
  have d (i : Fin vs.length) : 3≤(Structural.deletionGraph G v).degree i := by
    have eq := Structural.degree_deletionGraph G v i
    have gm := minimum (vs.get i)
    change (Structural.deletionGraph G v).degree i + (G.adj v (vs.get i)).toNat=G.degree (vs.get i) at eq
    cases h : G.adj v (vs.get i) with
    | false => rw [h] at eq; simp only [Bool.toNat_false,Nat.add_zero] at eq; omega
    | true => have := neighbors _ h; rw [h] at eq; simp only [Bool.toNat_true] at eq; omega
  have nd : vs.Nodup := (List.nodup_finRange n).erase v
  have lift {l} (h : (Structural.deletionGraph G v).HasCycleOfLen l) :=
    Structural.lift_inducedOnList_cycle G vs nd h
  rcases Round5Proof.WidthThree.four_eight_or_sixteen _ positive d width with h|h|h
  · exact .inl (lift h)
  · exact .inr (.inl (lift h))
  · exact .inr (.inr (lift h))

/-- The order-106 cubic witness has treewidth exactly four, drops to width three
on deleting the displayed vertex, and needs length 32. -/
theorem treewidth_four_sharp : ∃ (G : SimpleGraphFin 106) (v : Fin 106),
    (∀ a, G.degree a=3) ∧ EliminationOrder (Structural.deletionGraph G v) 3 ∧
    EliminationOrder G 4 ∧ ¬EliminationOrder G 3 ∧ ¬G.HasCycleOfLen 4 ∧
    ¬G.HasCycleOfLen 8 ∧ ¬G.HasCycleOfLen 16 ∧ G.HasCycleOfLen 32 :=
  Round6Proof.ApexBarrier.cubic_deletion_obstruction

/-- A nonempty graph of minimum degree three and treewidth at most four contains
a simple cycle of one of the first four possible dyadic lengths. -/
theorem four_eight_sixteen_or_thirtytwo {n} (G : SimpleGraphFin n) (hn : 0<n)
    (minimum : ∀ v, 3≤G.degree v) (order : EliminationOrder G 4) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32 :=
  target_of_local_rules (@Clash.parallel_join) Attachment.all Forget.positive_all G hn minimum order

end WidthFour

export WidthFour (treewidth_four_sharp)

theorem erdos_gyarfas_of_treewidth_le_four {n} (G : SimpleGraphFin n) (hn : 0<n)
    (minimum : ∀ v, 3≤G.degree v) (order : EliminationOrder G 4) :
    ∃ k : Nat, G.HasCycleOfLen (2^k) :=
  WidthFour.power_of_target (WidthFour.four_eight_sixteen_or_thirtytwo G hn minimum order)

/-- Putting the deleted vertex last allows the apex to have arbitrary degree. -/
theorem four_eight_sixteen_or_thirtytwo_of_apex_treewidth_three {n} (G : SimpleGraphFin n)
    (v : Fin n) (minimum : ∀ a, 3≤G.degree a)
    (order : EliminationOrder (Structural.deletionGraph G v) 3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32 :=
  WidthFour.four_eight_sixteen_or_thirtytwo G (Nat.zero_lt_of_lt v.isLt) minimum
    (Round6Proof.ApexWidth.of_deletion G v order)

theorem four_eight_sixteen_or_thirtytwo_of_width_three_cubic_deletion {n} (G : SimpleGraphFin n)
    (v : Fin n) (minimum : ∀ a, 3≤G.degree a) (_cubic : G.degree v=3)
    (order : EliminationOrder (Structural.deletionGraph G v) 3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32 :=
  four_eight_sixteen_or_thirtytwo_of_apex_treewidth_three G v minimum order

end ErdosGyarfas.Round7Proof
