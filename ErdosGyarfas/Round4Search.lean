import ErdosGyarfas.Problem
import ErdosGyarfas.Counterexample
import ErdosGyarfas.Structural

namespace ErdosGyarfas.Round4Search

open Structural

/-- Restoring the root accounts for all dyadic cycles, regardless of the size or
degrees of the boundary. Cycles meeting the root give precisely the port paths. -/
theorem dyadic_completion_iff {n} (H : SimpleGraphFin n) (S : List (Fin n)) :
    (∃ k, (adjoinPorts H S).HasCycleOfLen (2^k)) ↔
      (∃ k, H.HasCycleOfLen (2^k)) ∨ HasDyadicPortPath H S := by
  let R := adjoinPortsRemainder H S
  constructor
  · rintro ⟨k,c⟩
    have hl : 3 ≤ 2^k := c.choose
    let d := 2^k-2
    have eq : d+2 = 2^k := by dsimp [d]; omega
    have hd : 0 < d := by dsimp [d]; omega
    rcases (R.cycle_iff_path hd).1 (eq ▸ c) with h | ⟨x,y,ne,hx,hy,p⟩
    · exact Or.inl ⟨k,eq ▸ h⟩
    · exact Or.inr ⟨k,d,x,y,hd,eq,ne,List.contains_iff_mem.mp hx,List.contains_iff_mem.mp hy,p⟩
  · rintro (⟨k,c⟩ | ⟨k,d,x,y,hd,eq,ne,hx,hy,p⟩)
    · have hl : 3 ≤ 2^k := c.choose
      let d := 2^k-2
      have eq : d+2 = 2^k := by dsimp [d]; omega
      have hd : 0 < d := by dsimp [d]; omega
      exact ⟨k,eq ▸ (R.cycle_iff_path hd).2 (Or.inl (eq ▸ c))⟩
    · exact ⟨k,eq ▸ (R.cycle_iff_path hd).2 (Or.inr
        ⟨x,y,ne,List.contains_iff_mem.mpr hx,List.contains_iff_mem.mpr hy,p⟩)⟩

/-- A certificate with at least three distinct ports suffices. Isolation of a
minimal counterexample and a degeneracy certificate are unnecessary in this direction. -/
theorem disproof_of_threePort_remainder {n} (H : SimpleGraphFin n) (S : List (Fin n))
    (distinct : S.Nodup) (size : 3 ≤ S.length)
    (boundary : ∀ x, 3 ≤ H.degree x + (S.contains x).toNat)
    (acyclicDyadic : ¬ ∃ k, H.HasCycleOfLen (2^k))
    (avoid : ¬ HasDyadicPortPath H S) : ¬ ErdosGyarfasConjecture := by
  intro eg
  have hmin (x : Fin (n+1)) : 3 ≤ (adjoinPorts H S).degree x := by
    refine Fin.cases ?_ (fun i => ?_) x
    · rwa [adjoinPorts_root_degree H S distinct]
    · rw [adjoinPorts_degree]
      exact boundary i
  exact ((dyadic_completion_iff H S).1 (eg _ _ (by omega) hmin)).elim acyclicDyadic avoid

variable {n : Nat} {H : SimpleGraphFin n} {S : List (Fin n)}

private def stationaryPath (H : SimpleGraphFin n) (x : Fin n) : BoundedPath H x x 0 where
  vertex _ := x
  source := rfl
  target := rfl
  injectiveOn := by intros; omega
  step := by intros; omega

/-- For any exterior simple path of length 0, 4, 12, 28, ...,
attachments at its two ends to distinct ports force a target port path.
Only the two chosen ports need be absent from the path. -/
theorem portPath_of_exterior_path {a b x y : Fin n} {d k : Nat}
    (P : BoundedPath H x y d) (scale : d+4 = 2^k)
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (ax : H.adj a x = true) (by' : H.adj b y = true)
    (freshA : ∀ i, i ≤ d → P.vertex i ≠ a) (freshB : ∀ i, i ≤ d → P.vertex i ≠ b) :
    HasDyadicPortPath H S := by
  let Q := P.extend b ((H.symm y b).trans by') freshB
  have free (i : Nat) (_ : i ≤ d+1) : Q.reverse.vertex i ≠ a := by
    change (if d+1-i ≤ d then P.vertex (d+1-i) else b) ≠ a
    split
    · exact freshA _ (by assumption)
    · exact ne.symm
  let T := Q.reverse.extend a ((H.symm x a).trans ax) free
  exact ⟨k,d+2,b,a,by omega,scale,ne.symm,hb,ha,⟨T⟩⟩

/-- A single exterior path constrains all of its boundary attachments,
even when the two ends coincide. -/
theorem same_port_of_exterior_path {a b x y : Fin n} {d k : Nat}
    (avoid : ¬ HasDyadicPortPath H S) (P : BoundedPath H x y d) (scale : d+4 = 2^k)
    (outside : ∀ i, i ≤ d → P.vertex i ∉ S) (ha : a ∈ S) (hb : b ∈ S)
    (ax : H.adj a x = true) (by' : H.adj b y = true) : a = b := by
  apply Classical.byContradiction
  intro ne
  exact avoid (portPath_of_exterior_path P scale ha hb ne ax by'
    (fun i hi e => outside i hi (e ▸ ha)) (fun i hi e => outside i hi (e ▸ hb)))

theorem portPath_of_common_neighbor {a b v : Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (ne : a ≠ b) (av : H.adj a v = true) (bv : H.adj b v = true) :
    HasDyadicPortPath H S := by
  apply portPath_of_exterior_path (stationaryPath H v) (k := 2) rfl ha hb ne av bv
  · rintro i hi e
    change v = a at e
    simp [e,H.loopless] at av
  · rintro i hi e
    change v = b at e
    simp [e,H.loopless] at bv

/-- A shared neighbor of two distinct ports is a simple two-edge port path. -/
def HasTwoEdgePortPath (H : SimpleGraphFin n) (S : List (Fin n)) : Prop :=
  ∃ a b x, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ H.adj a x = true ∧ H.adj b x = true

theorem HasTwoEdgePortPath.dyadic (h : HasTwoEdgePortPath H S) : HasDyadicPortPath H S := by
  obtain ⟨a,b,x,ha,hb,ne,ax,bx⟩ := h
  exact portPath_of_common_neighbor ha hb ne ax bx

private theorem atMostOne (avoid : ¬ HasTwoEdgePortPath H S) (nd : S.Nodup) (x : Fin n) :
    S.countP (H.adj x) ≤ 1 := by
  rw [List.countP_eq_length_filter]
  let ns := S.filter (H.adj x)
  apply Nat.le_of_not_gt
  intro large
  change 1 < ns.length at large
  let a := ns[0]'(by omega)
  let b := ns[1]'large
  have pick (z : Fin n) (mem : z ∈ ns) : z ∈ S ∧ H.adj z x = true := by
    have h := List.mem_filter.mp mem
    exact ⟨h.1,(H.symm _ _).trans h.2⟩
  have pa := pick a (List.getElem_mem ..)
  have pb := pick b (List.getElem_mem ..)
  have unique : ns.Nodup := nd.filter _
  have neq : a ≠ b := fun e => (by decide : (0:Nat) ≠ 1) (unique.getElem_inj.mp e)
  exact avoid ⟨a,b,x,pa.1,pb.1,neq,pa.2,pb.2⟩

private theorem portPerm (nd : S.Nodup) : ((List.finRange n).filter S.contains).Perm S := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) nd).2
  simp

private theorem degree_partition (nd : S.Nodup) (x : Fin n) :
    H.degree x = S.countP (H.adj x) + (ClusterContraction.outside S).countP (H.adj x) := by
  rw [← (portPerm nd).countP_eq (p := H.adj x)]
  exact List.countP_eq_countP_filter_add _ _ _

private theorem incoming_bound (avoid : ¬ HasTwoEdgePortPath H S) (nd : S.Nodup)
    (xs : List (Fin n)) : incidences H S xs ≤ xs.length := by
  rw [incidences_symm]
  induction xs with
  | nil => simp [incidences]
  | cons a t ih =>
    change S.countP (H.adj a) + incidences H t S ≤ t.length+1
    have := atMostOne avoid nd a
    omega

/-- Three boundary vertices of degree at least two need at least four distinct
external neighbors when no target path exists. The ports induce at most one edge. -/
theorem four_le_exterior_of_three_ports (nd : S.Nodup) (size : S.length = 3)
    (deg : ∀ a ∈ S, 2 ≤ H.degree a) (avoid : ¬ HasTwoEdgePortPath H S) :
    4 ≤ (ClusterContraction.outside S).length := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, S = [a,b,c] := by
    cases S with
    | nil => simp at size
    | cons a t =>
      cases t with
      | nil => simp at size
      | cons b u =>
        cases u with
        | nil => simp at size
        | cons c l => cases l <;> simp_all
  let S := [a,b,c]
  let T := ClusterContraction.outside S
  have bounded := incoming_bound avoid nd T
  change T.countP (H.adj a) + (T.countP (H.adj b) + (T.countP (H.adj c) + 0)) ≤ T.length at bounded
  have da := deg a (by simp)
  have db := deg b (by simp)
  have dc := deg c (by simp)
  have pa := degree_partition (H := H) nd a
  have pb := degree_partition (H := H) nd b
  have pc := degree_partition (H := H) nd c
  have ma := atMostOne avoid nd a
  have mb := atMostOne avoid nd b
  have mc := atMostOne avoid nd c
  change H.degree a = [a,b,c].countP (H.adj a) + T.countP (H.adj a) at pa
  change H.degree b = [a,b,c].countP (H.adj b) + T.countP (H.adj b) at pb
  change H.degree c = [a,b,c].countP (H.adj c) + T.countP (H.adj c) at pc
  simp only [List.countP_cons,List.countP_nil,H.loopless,H.symm b a,H.symm c a,H.symm c b,
    Bool.false_eq_true,ite_false,Nat.add_zero] at pa pb pc ma mb mc
  change 4 ≤ T.length
  cases h₁ : H.adj a b <;> cases h₂ : H.adj a c <;> cases h₃ : H.adj b c <;>
    simp_all only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Four vertices with minimum degree two contain a square. The finite
arithmetic lemma uses only the six possible adjacency bits. -/
theorem four_core_has_square (G : SimpleGraphFin 4) (deg : ∀ i, 2 ≤ G.degree i) :
    G.HasCycleOfLen 4 := by
  have bits : ∀ a b c d e f : Bool,
      2 ≤ a.toNat+b.toNat+c.toNat → 2 ≤ a.toNat+d.toNat+e.toNat →
      2 ≤ b.toNat+d.toNat+f.toNat → 2 ≤ c.toNat+e.toNat+f.toNat →
      (a=true ∧ d=true ∧ f=true ∧ c=true) ∨
      (a=true ∧ e=true ∧ f=true ∧ b=true) ∨ (b=true ∧ d=true ∧ e=true ∧ c=true) := by decide
  have h₀ := deg 0
  have h₁ := deg 1
  have h₂ := deg 2
  have h₃ := deg 3
  have verts : List.finRange 4 = [0,1,2,3] := by decide
  have flag (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  simp only [SimpleGraphFin.degree,verts,List.countP_cons,List.countP_nil,G.loopless,
    G.symm 1 0,G.symm 2 0,G.symm 2 1,G.symm 3 0,G.symm 3 1,G.symm 3 2,
    flag,Bool.toNat_false] at h₀ h₁ h₂ h₃
  rcases bits (G.adj 0 1) (G.adj 0 2) (G.adj 0 3) (G.adj 1 2) (G.adj 1 3) (G.adj 2 3)
    (by omega) (by omega) (by omega) (by omega) with ⟨a,d,f,c⟩ | ⟨a,e,f,b⟩ | ⟨b,d,e,c⟩
  · exact four_cycle_of_common_neighbors (a:=0) (b:=2) (x:=1) (y:=3)
      (by decide) (by decide) a ((G.symm ..).trans d) c f
  · exact four_cycle_of_common_neighbors (a:=0) (b:=3) (x:=1) (y:=2)
      (by decide) (by decide) a ((G.symm ..).trans e) b ((G.symm ..).trans f)
  · exact four_cycle_of_common_neighbors (a:=0) (b:=1) (x:=2) (y:=3)
      (by decide) (by decide) b d c e

/-- At order at most seven, the degree conditions alone force either an internal
square or a two-edge boundary path. No degeneracy or connectivity assumption is used. -/
theorem threePort_at_most_seven_square_or_two (nd : S.Nodup) (size : S.length = 3) (small : n ≤ 7)
    (boundary : ∀ x, 3 ≤ H.degree x + (S.contains x).toNat) :
    H.HasCycleOfLen 4 ∨ HasTwoEdgePortPath H S := by
  classical
  by_cases yes : HasTwoEdgePortPath H S
  · exact Or.inr yes
  left
  let T := ClusterContraction.outside S
  have lower := four_le_exterior_of_three_ports nd size (H := H) (fun a ha => by
    have h := boundary a
    simp [ha] at h
    omega) yes
  have split := (List.filter_append_perm S.contains (List.finRange n)).length_eq
  have lenS := (portPerm nd).length_eq
  have parts : S.length + T.length = n := by
    simpa only [T,ClusterContraction.outside,List.length_append,lenS,List.length_finRange] using split
  have len : T.length = 4 := by change 4 ≤ T.length at lower; omega
  have minCore (i : Fin T.length) : 2 ≤ (inducedOnList H T).degree i := by
    let x := T.get i
    have hmem : x ∈ T := List.get_mem ..
    have ext : x ∉ S := by simpa [T,ClusterContraction.outside,List.mem_finRange] using hmem
    have d := boundary x
    simp [ext] at d
    have part := degree_partition (H := H) nd x
    have cap := atMostOne yes nd x
    change H.degree x = S.countP (H.adj x) + T.countP (H.adj x) at part
    rw [degree_inducedOnList]
    change 2 ≤ T.countP (H.adj x)
    omega
  have core {m} (eq : m=4) (J : SimpleGraphFin m) (min : ∀ i, 2 ≤ J.degree i) : J.HasCycleOfLen 4 := by
    subst m
    exact four_core_has_square J min
  exact lift_inducedOnList_cycle H T ((List.nodup_finRange n).filter _) (core len _ minCore)

theorem threePort_at_most_seven (nd : S.Nodup) (size : S.length = 3) (small : n ≤ 7)
    (boundary : ∀ x, 3 ≤ H.degree x + (S.contains x).toNat) :
    H.HasCycleOfLen 4 ∨ HasDyadicPortPath H S :=
  (threePort_at_most_seven_square_or_two nd size small boundary).imp_right HasTwoEdgePortPath.dyadic

/-- The exterior neighbors chosen at the three vertices of a triangle are distinct
and independent in a square-free graph. Each is adjacent only to its own triangle
vertex. These six vertices therefore induce a triangle with three pendant edges. -/
theorem triangle_external_neighbors (squareFree : ¬ H.HasCycleOfLen 4)
    (t u : Fin 3 → Fin n) (ti : Function.Injective t)
    (triangle : ∀ i j, i ≠ j → H.adj (t i) (t j) = true)
    (attach : ∀ i, H.adj (t i) (u i) = true)
    (external : ∀ i j, u i ≠ t j) :
    Function.Injective u ∧ (∀ i j, i ≠ j → H.adj (t i) (u j) = false) ∧
      (∀ i j, i ≠ j → H.adj (u i) (u j) = false) := by
  have other : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by decide
  have cross (i j : Fin 3) (ne : i ≠ j) : H.adj (t i) (u j) = false := by
    cases edge : H.adj (t i) (u j)
    · rfl
    · obtain ⟨k,ik,jk⟩ := other i j
      exact False.elim (squareFree (four_cycle_of_common_neighbors (fun e => ne (ti e))
        (external j k) edge (attach j) (triangle i k ik) (triangle j k jk)))
  refine ⟨?_,cross,?_⟩
  · intro i j eq
    apply Classical.byContradiction
    intro ne
    have he := attach i
    rw [eq,cross i j ne] at he
    contradiction
  · intro i j ne
    cases edge : H.adj (u i) (u j)
    · rfl
    · exact False.elim (squareFree (four_cycle_of_common_neighbors (external j i).symm
        (external i j) (attach i) ((H.symm ..).trans edge) (triangle i j ne)
        ((H.symm ..).trans (attach j))))

/-- Unprocessed vertices neighboring at least one processed vertex. For a cubic
graph these are precisely the vertices whose residual degree is at most two. -/
def externalFrontier (H : SimpleGraphFin n) (removed : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun x => !removed.contains x && removed.any (H.adj x))

private theorem in_frontier {removed : List (Fin n)} {x : Fin n} :
    x ∈ externalFrontier H removed ↔ x ∉ removed ∧ ∃ y ∈ removed, H.adj x y = true := by
  simp [externalFrontier,List.mem_finRange,List.any_eq_true]

/-- Removing a triangle and one of its exterior neighbors leaves a frontier
of size at least the degree of that exterior neighbor plus one. In a cubic
graph this forces the sequential frontier to reach four. -/
theorem triangle_frontier_after_exterior (squareFree : ¬ H.HasCycleOfLen 4)
    (t u : Fin 3 → Fin n) (ti : Function.Injective t)
    (triangle : ∀ i j, i ≠ j → H.adj (t i) (t j) = true)
    (attach : ∀ i, H.adj (t i) (u i) = true) (external : ∀ i j, u i ≠ t j)
    (i : Fin 3) :
    H.degree (u i) + 1 ≤ (externalFrontier H (u i :: List.ofFn t)).length := by
  obtain ⟨ui,cross,apart⟩ := triangle_external_neighbors squareFree t u ti triangle attach external
  let A := (List.ofFn u).erase (u i)
  let B := (neighbors H (u i)).erase (t i)
  have und : (List.ofFn u).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro a b ha hb eq
    simp only [List.getElem_ofFn] at eq
    exact congrArg Fin.val (ui eq)
  have nnd : (neighbors H (u i)).Nodup := (List.nodup_finRange n).filter _
  have memA {x : Fin n} (hx : x ∈ A) : ∃ j, u j = x ∧ j ≠ i := by
    obtain ⟨ne,h⟩ := und.mem_erase_iff.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨j,rfl,fun e => ne (congrArg u e)⟩
  have memB {x : Fin n} (hx : x ∈ B) : x ≠ t i ∧ H.adj (u i) x = true := by
    obtain ⟨ne,h⟩ := nnd.mem_erase_iff.mp hx
    exact ⟨ne,(List.mem_filter.mp h).2⟩
  have nd : (A++B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨und.erase _,nnd.erase _,?_⟩
    intro x ax x' bx' eq
    obtain ⟨j,rfl,ne⟩ := memA ax
    have he := (memB bx').2
    rw [← eq,apart i j ne.symm] at he
    contradiction
  have sub : A++B ⊆ externalFrontier H (u i :: List.ofFn t) := by
    intro x hx
    apply in_frontier.mpr
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j,rfl,ne⟩ := memA hx
      refine ⟨?_,t j,List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩),(H.symm ..).trans (attach j)⟩
      simp only [List.mem_cons,List.mem_ofFn,not_or]
      exact ⟨fun e => ne (ui e),fun ⟨k,e⟩ => external j k e.symm⟩
    · obtain ⟨ne,edge⟩ := memB hx
      refine ⟨?_,u i,by simp,(H.symm ..).trans edge⟩
      simp only [List.mem_cons,List.mem_ofFn,not_or]
      refine ⟨fun e => by simp [e,H.loopless] at edge,?_⟩
      rintro ⟨j,rfl⟩
      by_cases eq : i=j
      · exact ne (congrArg t eq.symm)
      · have opp := (H.symm ..).trans edge
        rw [cross j i (Ne.symm eq)] at opp
        contradiction
  have aMem : u i ∈ List.ofFn u := List.mem_ofFn.mpr ⟨i,rfl⟩
  have bMem : t i ∈ neighbors H (u i) :=
    List.mem_filter.mpr ⟨List.mem_finRange _,(H.symm ..).trans (attach i)⟩
  have nLen : (neighbors H (u i)).length = H.degree (u i) := List.countP_eq_length_filter.symm
  have pos := List.length_pos_of_mem bMem
  have le := nd.length_le_of_subset sub
  simp only [A,B,List.length_append,List.length_erase_of_mem aMem,List.length_erase_of_mem bMem,
    List.length_ofFn,nLen] at le
  omega

private theorem edge_distinct {x y : Fin n} (e : H.adj x y = true) : x ≠ y := by
  rintro rfl
  simp [H.loopless] at e

private theorem near_erase {v p x : Fin n} :
    x ∈ (neighbors H v).erase p ↔ x ≠ p ∧ H.adj v x = true := by
  have nd : (neighbors H v).Nodup := (List.nodup_finRange n).filter _
  rw [nd.mem_erase_iff]
  simp [neighbors,List.mem_finRange]

private theorem near_erase_length {v p : Fin n} (e : H.adj v p = true) :
    ((neighbors H v).erase p).length + 1 = H.degree v := by
  have mem : p ∈ neighbors H v := by simp [neighbors,List.mem_finRange,e]
  have pos := List.length_pos_of_mem mem
  have eq : (neighbors H v).length = H.degree v := List.countP_eq_length_filter.symm
  rw [List.length_erase_of_mem mem]
  omega

private theorem frontier_transport (P Q : List (Fin n)) (same : ∀ x, x ∈ P ↔ x ∈ Q) :
    (externalFrontier H P).length ≤ (externalFrontier H Q).length := by
  have nd : (externalFrontier H P).Nodup := (List.nodup_finRange n).filter _
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨outside,y,hy,e⟩ := in_frontier.mp hx
  exact in_frontier.mpr ⟨fun h => outside ((same _).mpr h),y,(same _).mp hy,e⟩

/-- A small boundary after traversing the first edge forces its endpoints onto
a triangle whenever both have degree at least three. -/
theorem triangle_of_small_edge_frontier {r a : Fin n} (e : H.adj r a = true)
    (dr : 3 ≤ H.degree r) (da : 3 ≤ H.degree a)
    (small : (externalFrontier H [r,a]).length ≤ 3) :
    ∃ b, H.adj r b = true ∧ H.adj a b = true := by
  apply Classical.byContradiction
  intro none
  let A := (neighbors H r).erase a
  let B := (neighbors H a).erase r
  have nd : (A++B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨((List.nodup_finRange n).filter _).erase _,((List.nodup_finRange n).filter _).erase _,?_⟩
    rintro x hx y hy rfl
    exact none ⟨x,(near_erase.mp hx).2,(near_erase.mp hy).2⟩
  have sub : A++B ⊆ externalFrontier H [r,a] := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨ne,edge⟩ := near_erase.mp hx
      exact in_frontier.mpr ⟨by simp [ne,(edge_distinct edge).symm],r,by simp,(H.symm ..).trans edge⟩
    · obtain ⟨ne,edge⟩ := near_erase.mp hx
      exact in_frontier.mpr ⟨by simp [ne,(edge_distinct edge).symm],a,by simp,(H.symm ..).trans edge⟩
  have bound := nd.length_le_of_subset sub
  rw [List.length_append] at bound
  have hr : A.length + 1 = H.degree r := near_erase_length e
  have ha : B.length + 1 = H.degree a := near_erase_length ((H.symm ..).trans e)
  omega

private theorem frontier_two_extra (P : List (Fin n)) {v p a b : Fin n}
    (hv : v ∈ P) (edge : H.adj v p = true) (only : ∀ x ∈ P, H.adj v x = true → x = p)
    (ha : a ∈ externalFrontier H P) (hb : b ∈ externalFrontier H P) (ne : a ≠ b)
    (va : H.adj v a = false) (vb : H.adj v b = false) :
    H.degree v + 1 ≤ (externalFrontier H P).length := by
  let B := (neighbors H v).erase p
  have fresh {x} (e : H.adj v x = false) : x ∉ B := by
    intro h
    have he := (near_erase.mp h).2
    rw [e] at he
    contradiction
  have nd : (a::b::B).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨ne,fresh va⟩,fresh vb,((List.nodup_finRange n).filter _).erase _⟩
  have sub : a::b::B ⊆ externalFrontier H P := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    obtain ⟨notP,adj⟩ := near_erase.mp hx
    exact in_frontier.mpr ⟨fun h => notP (only _ h adj),v,hv,(H.symm ..).trans adj⟩
  have bound := nd.length_le_of_subset sub
  have eq : B.length + 1 = H.degree v := near_erase_length edge
  simp only [List.length_cons] at bound
  omega

private theorem net_three_prefix (squareFree : ¬ H.HasCycleOfLen 4)
    (t u : Fin 3 → Fin n) (ti : Function.Injective t)
    (tri : ∀ i j, i ≠ j → H.adj (t i) (t j) = true)
    (att : ∀ i, H.adj (t i) (u i) = true) (ext : ∀ i j, u i ≠ t j) :
    H.degree (u 0) + 1 ≤ (externalFrontier H [t 0,t 1,u 0]).length := by
  obtain ⟨ui,cross,apart⟩ := triangle_external_neighbors squareFree t u ti tri att ext
  have tne (i j : Fin 3) (h : i ≠ j) : t i ≠ t j := fun e => h (ti e)
  have une (i j : Fin 3) (h : i ≠ j) : u i ≠ u j := fun e => h (ui e)
  apply frontier_two_extra (v:=u 0) (p:=t 0) (a:=t 2) (b:=u 1)
    _ (by simp) ((H.symm ..).trans (att 0)) ?_ ?_ ?_ (ext 1 2).symm ?_ (apart 0 1 (by decide))
  · intro x hx he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rfl
    · rw [H.symm, cross 1 0 (by decide)] at he
      contradiction
    · simp [H.loopless] at he
  · apply in_frontier.mpr
    exact ⟨by simp [tne 2 0 (by decide),tne 2 1 (by decide),(ext 0 2).symm],
      t 0,by simp,tri 2 0 (by decide)⟩
  · apply in_frontier.mpr
    exact ⟨by simp [ext,une 1 0 (by decide)],t 1,by simp,(H.symm ..).trans (att 1)⟩
  · exact (H.symm ..).trans (cross 2 0 (by decide))

private theorem exterior_choice (t : Fin 3 → Fin n) (ti : Function.Injective t)
    (deg : ∀ x, 3 ≤ H.degree x) (i : Fin 3) :
    ∃ u, H.adj (t i) u = true ∧ ∀ j, u ≠ t j := by
  apply Classical.byContradiction
  intro none
  let T := List.ofFn t
  have nd : T.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro a b ha hb eq
    simp only [T,List.getElem_ofFn] at eq
    exact congrArg Fin.val (ti eq)
  have sub : neighbors H (t i) ⊆ T.erase (t i) := by
    intro x hx
    have edge := (List.mem_filter.mp hx).2
    apply nd.mem_erase_iff.mpr
    refine ⟨(edge_distinct edge).symm,?_⟩
    apply Classical.byContradiction
    intro h
    exact none ⟨x,edge,fun j eq => h (List.mem_ofFn.mpr ⟨j,eq.symm⟩)⟩
  have nnd : (neighbors H (t i)).Nodup := (List.nodup_finRange n).filter _
  have cap := nnd.length_le_of_subset sub
  have len : (neighbors H (t i)).length = H.degree (t i) := List.countP_eq_length_filter.symm
  have im : t i ∈ T := List.mem_ofFn.mpr ⟨i,rfl⟩
  simp only [len,List.length_erase_of_mem im,T,List.length_ofFn] at cap
  have := deg (t i)
  omega

private theorem marked_triangle_bounds (squareFree : ¬ H.HasCycleOfLen 4)
    (degree : ∀ v, 3 ≤ H.degree v) {r a b x : Fin n}
    (ra : H.adj r a = true) (rb : H.adj r b = true) (ab : H.adj a b = true)
    (rx : H.adj r x = true) (out : x ≠ r ∧ x ≠ a ∧ x ≠ b) :
    4 ≤ (externalFrontier H [r,a,x]).length ∧ 4 ≤ (externalFrontier H [r,a,b,x]).length := by
  let t : Fin 3 → Fin n := [r,a,b].get
  have nd : [r,a,b].Nodup := by simp [edge_distinct ra,edge_distinct rb,edge_distinct ab]
  have ti : Function.Injective t := fun _ _ e => Fin.ext (nd.getElem_inj.mp e)
  have index : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have tri (i j : Fin 3) (ne : i ≠ j) : H.adj (t i) (t j) = true := by
    rcases index i with rfl | rfl | rfl <;> rcases index j with rfl | rfl | rfl <;>
      first | exact (ne rfl).elim | exact ra | exact rb | exact ab | exact (H.symm ..).trans ra |
        exact (H.symm ..).trans rb | exact (H.symm ..).trans ab
  let pick := exterior_choice (H:=H) t ti degree
  let u (i : Fin 3) := if i = 0 then x else (pick i).choose
  have att (i : Fin 3) : H.adj (t i) (u i) = true := by
    by_cases eq : i=0
    · subst i; exact rx
    · simpa only [u,ite_eq_right eq] using (pick i).choose_spec.1
  have ext (i j : Fin 3) : u i ≠ t j := by
    by_cases eq : i=0
    · subst i
      rcases index j with rfl | rfl | rfl
      · exact out.1
      · exact out.2.1
      · exact out.2.2
    · simpa only [u,ite_eq_right eq] using (pick i).choose_spec.2 j
  have partialBound := net_three_prefix squareFree t u ti tri att ext
  have fullBound := triangle_frontier_after_exterior squareFree t u ti tri att ext 0
  change H.degree x + 1 ≤ (externalFrontier H [r,a,x]).length at partialBound
  change H.degree x + 1 ≤ (externalFrontier H [x,r,a,b]).length at fullBound
  have reorder := frontier_transport (H:=H) [x,r,a,b] [r,a,b,x] (fun y => by simp; grind)
  have := degree x
  constructor <;> omega

/-- Every connected four-vertex exploration in a square-free graph of minimum
degree three reaches an exterior frontier of size four by the fourth prefix.
For cubic graphs a sequential peel from a root is exactly such an exploration. -/
theorem four_prefix_frontier (squareFree : ¬ H.HasCycleOfLen 4) (degree : ∀ v, 3 ≤ H.degree v)
    {r a b c : Fin n} (ra : H.adj r a = true) (nextB : b ∈ externalFrontier H [r,a])
    (nextC : c ∈ externalFrontier H [r,a,b]) :
    4 ≤ (externalFrontier H [r,a]).length ∨ 4 ≤ (externalFrontier H [r,a,b]).length ∨
      4 ≤ (externalFrontier H [r,a,b,c]).length := by
  by_cases wide : 4 ≤ (externalFrontier H [r,a]).length
  · exact Or.inl wide
  right
  obtain ⟨z,rz,az⟩ := triangle_of_small_edge_frontier ra (degree r) (degree a) (by omega)
  have move {P Q : List (Fin n)} (h : 4 ≤ (externalFrontier H P).length)
      (s : ∀ v, v ∈ P ↔ v ∈ Q) : 4 ≤ (externalFrontier H Q).length :=
    Nat.le_trans h (frontier_transport _ _ s)
  by_cases eq : b=z
  · subst z
    right
    obtain ⟨out,w,hw,e⟩ := in_frontier.mp nextC
    have excluded : c ≠ r ∧ c ≠ a ∧ c ≠ b := by simpa using out
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (marked_triangle_bounds squareFree degree ra rz az ((H.symm ..).trans e) excluded).2
    · apply move (marked_triangle_bounds squareFree degree ((H.symm ..).trans ra) az rz
        ((H.symm ..).trans e) ⟨excluded.2.1,excluded.1,excluded.2.2⟩).2
      intro v; simp; grind
    · apply move (marked_triangle_bounds squareFree degree ((H.symm ..).trans rz)
        ((H.symm ..).trans az) ra ((H.symm ..).trans e) ⟨excluded.2.2,excluded.1,excluded.2.1⟩).2
      intro v; simp; grind
  · left
    obtain ⟨out,w,hw,e⟩ := in_frontier.mp nextB
    have excluded : b ≠ r ∧ b ≠ a := by simpa using out
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact (marked_triangle_bounds squareFree degree ra rz az ((H.symm ..).trans e)
        ⟨excluded.1,excluded.2,eq⟩).1
    · apply move (marked_triangle_bounds squareFree degree ((H.symm ..).trans ra) az rz
        ((H.symm ..).trans e) ⟨excluded.2,excluded.1,eq⟩).1
      intro v; simp; grind

/-- For a cubic vertex outside a processed set, the vertex-boundary test is
equivalent to having at most two neighbors in the residual induced graph. -/
theorem cubic_frontier_iff_eligible (P : List (Fin n)) {x : Fin n} (hx : x ∉ P)
    (cubic : H.degree x = 3) :
    x ∈ externalFrontier H P ↔ (ClusterContraction.outside P).countP (H.adj x) ≤ 2 := by
  let inside := (List.finRange n).filter P.contains
  have parts : H.degree x = inside.countP (H.adj x) + (ClusterContraction.outside P).countP (H.adj x) :=
    List.countP_eq_countP_filter_add _ _ _
  have mem (v : Fin n) : v ∈ inside ↔ v ∈ P := by simp [inside,List.mem_finRange]
  rw [in_frontier]
  constructor
  · rintro ⟨_,y,hy,adj⟩
    have p := List.countP_pos_iff.mpr (show ∃ v ∈ inside, H.adj x v = true from ⟨y,(mem _).mpr hy,adj⟩)
    omega
  · intro h
    have pos : 0 < inside.countP (H.adj x) := by omega
    obtain ⟨v,hv,adj⟩ := List.countP_pos_iff.mp pos
    exact ⟨hx,v,(mem _).mp hv,adj⟩

/-- All remaining vertices of residual degree at most two after removing a prefix. -/
def peelingFrontier (H : SimpleGraphFin n) (P : List (Fin n)) : List (Fin n) :=
  let outside := ClusterContraction.outside P
  outside.filter (fun x => decide (outside.countP (H.adj x) ≤ 2))

private theorem cubic_frontiers_perm (cubic : ∀ x, H.degree x = 3) (P : List (Fin n)) :
    (externalFrontier H P).Perm (peelingFrontier H P) := by
  have left : (externalFrontier H P).Nodup := (List.nodup_finRange n).filter _
  have right : (peelingFrontier H P).Nodup := ((List.nodup_finRange n).filter _).filter _
  apply (List.perm_ext_iff_of_nodup left right).mpr
  intro x
  by_cases inside : x ∈ P
  · simp [in_frontier,peelingFrontier,ClusterContraction.outside,inside]
  · rw [cubic_frontier_iff_eligible P inside (cubic x)]
    simp only [peelingFrontier,List.mem_filter,decide_eq_true_eq]
    have outside : x ∈ ClusterContraction.outside P := by simp [ClusterContraction.outside,inside,List.mem_finRange]
    simp [outside]

/-- The first three legal peeling choices after deletion of a root in a square-free
cubic graph force a deficient frontier of at least four vertices. -/
theorem cubic_peeling_four_prefix (squareFree : ¬ H.HasCycleOfLen 4) (cubic : ∀ x, H.degree x = 3)
    {r a b c : Fin n} (first : a ∈ peelingFrontier H [r]) (second : b ∈ peelingFrontier H [r,a])
    (third : c ∈ peelingFrontier H [r,a,b]) :
    4 ≤ (peelingFrontier H [r,a]).length ∨ 4 ≤ (peelingFrontier H [r,a,b]).length ∨
      4 ≤ (peelingFrontier H [r,a,b,c]).length := by
  have step (P) {x} (active : x ∈ peelingFrontier H P) : x ∈ externalFrontier H P :=
    (cubic_frontiers_perm cubic P).mem_iff.mpr active
  obtain ⟨_,y,hy,ay⟩ := in_frontier.mp (step _ first)
  have yr : y = r := by simpa using hy
  subst y
  have bounds := four_prefix_frontier squareFree (fun x => Nat.le_of_eq (cubic x).symm)
    ((H.symm ..).trans ay) (step _ second) (step _ third)
  simpa only [(cubic_frontiers_perm cubic _).length_eq] using bounds

/-- The two three-port pieces occurring in the series-parallel closure. -/
def triangle := Counterexample.graphOfEdges 3 [(0,1),(1,2),(2,0)]

def h7 := Counterexample.graphOfEdges 7
  [(0,5),(0,6),(1,3),(1,5),(2,4),(2,6),(3,4),(3,5),(4,6)]

theorem triangle_has_twoEdgePortPath : HasTwoEdgePortPath triangle [0,1,2] :=
  ⟨0,1,2,by decide,by decide,by decide,by decide,by decide⟩

theorem triangle_has_portPath : HasDyadicPortPath triangle [0,1,2] := triangle_has_twoEdgePortPath.dyadic

theorem h7_has_twoEdgePortPath : HasTwoEdgePortPath h7 [0,1,2] :=
  ⟨0,1,5,by decide,by decide,by decide,by decide,by decide⟩

theorem h7_has_portPath : HasDyadicPortPath h7 [0,1,2] := h7_has_twoEdgePortPath.dyadic

#print axioms dyadic_completion_iff
#print axioms disproof_of_threePort_remainder
#print axioms portPath_of_exterior_path
#print axioms same_port_of_exterior_path
#print axioms portPath_of_common_neighbor
#print axioms four_le_exterior_of_three_ports
#print axioms four_core_has_square
#print axioms threePort_at_most_seven_square_or_two
#print axioms threePort_at_most_seven
#print axioms cubic_peeling_four_prefix
#print axioms four_prefix_frontier
#print axioms cubic_frontier_iff_eligible
#print axioms triangle_of_small_edge_frontier
#print axioms triangle_frontier_after_exterior
#print axioms triangle_external_neighbors
#print axioms HasTwoEdgePortPath.dyadic
#print axioms triangle_has_twoEdgePortPath
#print axioms h7_has_twoEdgePortPath
#print axioms triangle_has_portPath
#print axioms h7_has_portPath

end ErdosGyarfas.Round4Search
