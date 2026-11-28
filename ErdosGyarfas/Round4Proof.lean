import ErdosGyarfas.Problem
import ErdosGyarfas.Structural
import ErdosGyarfas.Algebraic

namespace ErdosGyarfas.Round4Proof

open Structural

/-! ## Rooted cycle coefficients -/

namespace PortCoefficients

open Algebraic

private theorem singleton_cycle {m d} (H : SimpleGraphFin m) (a : Fin m) (hd : 0 < d) :
    (adjoinPorts H [a]).HasCycleOfLen (d+2) ↔ H.HasCycleOfLen (d+2) := by
  rw [(adjoinPortsRemainder H [a]).cycle_iff_path hd]
  constructor
  · rintro (hc | ⟨x,y,ne,hx,hy,_⟩)
    · exact hc
    · change [a].contains x = true at hx
      change [a].contains y = true at hy
      have ex : x = a := by simpa using List.contains_iff_mem.mp hx
      have ey : y = a := by simpa using List.contains_iff_mem.mp hy
      exact False.elim (ne (ex.trans ey.symm))
  · exact Or.inl

/-- With two possible root edges, every new cycle opens into a path with these endpoints. -/
theorem pair_cycle_iff {m d} (H : SimpleGraphFin m) (a b : Fin m) (ab : a ≠ b)
    (hd : 0 < d) : (adjoinPorts H [a,b]).HasCycleOfLen (d+2) ↔
      H.HasCycleOfLen (d+2) ∨ Nonempty (BoundedPath H a b d) := by
  rw [(adjoinPortsRemainder H [a,b]).cycle_iff_path hd]
  apply or_congr_right
  constructor
  · rintro ⟨x,y,ne,hx,hy,⟨P⟩⟩
    change [a,b].contains x = true at hx
    change [a,b].contains y = true at hy
    have ex : x=a ∨ x=b := by simpa using List.contains_iff_mem.mp hx
    have ey : y=a ∨ y=b := by simpa using List.contains_iff_mem.mp hy
    rcases ex with rfl | rfl <;> rcases ey with rfl | rfl
    · contradiction
    · exact ⟨P⟩
    · exact ⟨P.reverse⟩
    · contradiction
  · intro h
    refine ⟨a,b,ab,?_,?_,h⟩
    · exact List.contains_iff_mem.mpr (by simp)
    · exact List.contains_iff_mem.mpr (by simp)

private theorem delete_root_head {m} (H : SimpleGraphFin m) (a : Fin m) (S : List (Fin m))
    (fresh : a ∉ S) : deleteEdge (adjoinPorts H (a::S)) (0,a.succ) = adjoinPorts H S := by
  let D := deleteEdge (adjoinPorts H (a::S)) (0,a.succ)
  let A := adjoinPorts H S
  have membership (i j : Fin (m+1)) : (i,j) ∈ edgeList D ↔ (i,j) ∈ edgeList A := by
    rw [mem_edgeList_deleteEdge]
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
    · simp
    · simp only [mem_edgeList]
      change (((0 : Fin (m+1)) < y.succ ∧ (a::S).contains y = true) ∧
          ((0 : Fin (m+1)),y.succ) ≠ (0,a.succ)) ↔
          (0 : Fin (m+1)) < y.succ ∧ S.contains y = true
      by_cases e : y=a <;> simp [e,fresh,Fin.succ_pos]
    · simp
    · simp [A,adjoinPorts,Fin.succ_ne_zero]
  change D = A
  rw [← fromEdgeList_edgeList_eq D, ← fromEdgeList_edgeList_eq A]
  have eqAdj {G F : SimpleGraphFin (m+1)} (e : G.adj = F.adj) : G = F := by
    cases G; cases F; cases e; rfl
  apply eqAdj
  funext x y
  exact Bool.eq_iff_iff.mpr (by simp only [fromEdgeList_adj,membership])

/-- Deleting one root edge counts precisely the simple supports that used it. Other
root edges survive, so a single mark in a three-port graph permits either other port. -/
theorem delete_root_coefficient {m} (H : SimpleGraphFin m) (a : Fin m) (S : List (Fin m))
    (fresh : a ∉ S) (j : Nat) :
    simpleCycleSupportCoeff (adjoinPorts H (a::S)) (j+1) =
      simpleCycleSupportCoeff (adjoinPorts H S) (j+1) +
      twoPortForestCoeff (adjoinPorts H S) (0,a.succ) j := by
  have he : (0,a.succ) ∈ edgeList (adjoinPorts H (a::S)) :=
    mem_edgeList.mpr ⟨Fin.succ_pos _, List.contains_iff_mem.mpr List.mem_cons_self⟩
  simpa only [delete_root_head H a S fresh] using
    simpleCycleSupportCoeff_delete (adjoinPorts H (a::S)) _ he j

/-- A coefficient of the one-port completion tests a specified pair at any length
for which the interior graph has no cycle two edges longer. -/
theorem prescribed_path_iff_forestCoeff {m d} (H : SimpleGraphFin m) (a b : Fin m)
    (ab : a ≠ b) (hd : 0 < d) (noCycle : ¬ H.HasCycleOfLen (d+2)) :
    Nonempty (BoundedPath H a b d) ↔
      0 < twoPortForestCoeff (adjoinPorts H [b]) (0,a.succ) (d+1) := by
  have zero : simpleCycleSupportCoeff (adjoinPorts H [b]) (d+2) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact noCycle ((singleton_cycle H b hd).mp ((simpleCycleSupportCoeff_pos_iff _ _).mp h))
  have eq := delete_root_coefficient H a [b] (by simpa using ab) (d+1)
  rw [zero, Nat.zero_add] at eq
  rw [← eq, simpleCycleSupportCoeff_pos_iff, pair_cycle_iff H a b ab hd]
  simp [noCycle]

/-- A prescribed pair is isolated by allowing only its two root edges. Marking the
first edge then tests the parity of individual circuit supports of the target size. -/
theorem prescribed_path_iff_marked {m d} (H : SimpleGraphFin m) (a b : Fin m)
    (ab : a ≠ b) (hd : 0 < d) (noCycle : ¬ H.HasCycleOfLen (d+2)) :
    Nonempty (BoundedPath H a b d) ↔
      ∃ s : List (Fin (m+1) × Fin (m+1)), s.Nodup ∧
        s ⊆ edgeList (adjoinPorts H [a,b]) ∧ s.length = d+2 ∧
        markedCircuitCount s (0,a.succ) % 2 = 1 := by
  let G := adjoinPorts H [a,b]
  let mark : Fin (m+1) × Fin (m+1) := (0,a.succ)
  have noDeleted : ¬ (deleteEdge G mark).HasCycleOfLen (d+2) := by
    change ¬ (deleteEdge (adjoinPorts H (a::[b])) (0,a.succ)).HasCycleOfLen (d+2)
    rw [delete_root_head H a [b] (by simpa using ab),singleton_cycle H b hd]
    exact noCycle
  constructor
  · intro P
    obtain ⟨hl,c,inj,adj⟩ := (pair_cycle_iff H a b ab hd).mpr (Or.inr P)
    let s := cyclicEdges c
    have sub : s ⊆ edgeList G := by
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      have edge : G.adj (c i) (c (cyclicStep i)) = true := adj i
      have neq : c i ≠ c (cyclicStep i) := fun e =>
        Bool.false_ne_true (G.loopless _ ▸ (e ▸ edge))
      unfold sortedEdge
      split
      · exact mem_edgeList.mpr ⟨by assumption, edge⟩
      · exact mem_edgeList.mpr ⟨by omega, (G.symm _ _).trans edge⟩
    have nd : s.Nodup := cyclicEdges_nodup hl inj
    have hit : mark ∈ s := by
      apply Classical.byContradiction
      intro miss
      have keep : s ⊆ edgeList (deleteEdge G mark) := fun _ hf =>
        (mem_edgeList_deleteEdge G mark _).mpr ⟨sub hf,fun eq => miss (eq ▸ hf)⟩
      exact noDeleted (hasCycleOfLen_mono (fromEdgeList_supported keep)
        (hasCycleOfLen_cyclicEdges hl inj))
    exact ⟨s,nd,sub,by simp [s,cyclicEdges],
      (markedCircuitCount_odd_iff_marked_circuit s nd
        (fun _ hf => (mem_edgeList.mp (sub hf)).1) mark).mpr
        ⟨hit,d+2,hl,c,inj,List.Perm.refl _⟩⟩
  · rintro ⟨s,nd,sub,len,odd⟩
    obtain ⟨_,L,hl,c,inj,p⟩ := (markedCircuitCount_odd_iff_marked_circuit s nd
      (fun _ hf => (mem_edgeList.mp (sub hf)).1) mark).mp odd
    have el : d+2 = L := by simpa [len,cyclicEdges] using p.length_eq
    have hc : G.HasCycleOfLen L := hasCycleOfLen_mono
      (fromEdgeList_supported (fun _ hf => sub (p.mem_iff.mpr hf)))
      (hasCycleOfLen_cyclicEdges hl inj)
    exact ((pair_cycle_iff H a b ab hd).mp (el ▸ hc)).resolve_left noCycle

private theorem restrict_ports {m} {H : SimpleGraphFin m} {S T : List (Fin m)}
    {s : List (Fin (m+1) × Fin (m+1))} (sub : s ⊆ edgeList (adjoinPorts H S))
    (keep : ∀ x, (0,x.succ) ∈ s → x ∈ T) : s ⊆ edgeList (adjoinPorts H T) := by
  rintro ⟨i,j⟩
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j <;> intro he
  · exact False.elim ((Nat.lt_irrefl 0) (mem_edgeList.mp (sub he)).1)
  · exact mem_edgeList.mpr ⟨Fin.succ_pos _,List.contains_iff_mem.mpr (keep y he)⟩
  · have h := (mem_edgeList.mp (sub he)).1
    exact False.elim (Nat.not_lt_zero _ h)
  · have e := mem_edgeList.mp (sub he)
    exact mem_edgeList.mpr ⟨e.1,e.2⟩

private theorem cycle_of_support {n} {G : SimpleGraphFin n} {s : List (Fin n × Fin n)}
    (sub : s ⊆ edgeList G) (hs : IsCircuitSupport s) : G.HasCycleOfLen s.length := by
  obtain ⟨L,hl,c,inj,perm⟩ := hs
  have len : s.length = L := by simpa [cyclicEdges] using perm.length_eq
  exact len ▸ hasCycleOfLen_mono
    (fromEdgeList_supported (fun _ h => sub (perm.mem_iff.mpr h)))
    (hasCycleOfLen_cyclicEdges hl inj)

private theorem circuit_degree_le_two {n} {s : List (Fin n × Fin n)} (hs : IsCircuitSupport s)
    (v : Fin n) : edgeDegree s v ≤ 2 := by
  obtain ⟨L,_,c,inj,perm⟩ := hs
  unfold edgeDegree
  rw [perm.countP_eq,cyclicEdges,List.countP_map]
  let left := fun i : Fin L => decide (c i = v)
  let right := fun i : Fin L => decide (c (cyclicStep i) = v)
  have entry (i : Fin L) :
      decide ((sortedEdge (c i) (c (cyclicStep i))).1 = v ∨
        (sortedEdge (c i) (c (cyclicStep i))).2 = v) = (left i || right i) := by
    unfold sortedEdge
    split <;> simp [left,right,or_comm]
  have bound (xs : List (Fin L)) : xs.countP (fun i => left i || right i) ≤
      xs.countP left + xs.countP right := by
    induction xs with
    | nil => simp
    | cons a tail ih =>
      cases hl : left a <;> cases hr : right a <;> simp [hl,hr] <;> omega
  have one (f : Fin L → Fin n) (fi : Function.Injective f) :
      (List.finRange L).countP (fun i => decide (f i = v)) ≤ 1 := by
    rw [List.countP_eq_length_filter]
    let F := (List.finRange L).filter (fun i => decide (f i = v))
    by_cases hit : ∃ i, f i = v
    · obtain ⟨i,hi⟩ := hit
      have nd : F.Nodup := (List.nodup_finRange _).filter _
      have sub : F ⊆ [i] := fun {_} h => by
        simp only [List.mem_singleton]
        exact fi ((of_decide_eq_true (List.mem_filter.mp h).2).trans hi.symm)
      exact nd.length_le_of_subset sub
    · have emp : F = [] := List.filter_eq_nil_iff.mpr (fun i _ h => hit ⟨i,of_decide_eq_true h⟩)
      change F.length ≤ 1
      simp [emp]
  have l : (List.finRange L).countP left ≤ 1 := one c inj
  have r : (List.finRange L).countP right ≤ 1 := one (c ∘ cyclicStep)
    (fun _ _ e => cyclicStep_injective L (inj e))
  have b := bound (List.finRange L)
  change (List.finRange L).countP (fun i => decide ((sortedEdge (c i) (c (cyclicStep i))).1 = v ∨
    (sortedEdge (c i) (c (cyclicStep i))).2 = v)) ≤ 2
  simp only [entry]
  omega

/-- In the full port completion, requiring the second root edge in each odd marked
support isolates exactly the prescribed pair, regardless of how many ports are present. -/
theorem prescribed_path_iff_two_marks {m d} (H : SimpleGraphFin m) (S : List (Fin m))
    {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) (hd : 0 < d)
    (noCycle : ¬ H.HasCycleOfLen (d+2)) :
    Nonempty (BoundedPath H a b d) ↔
      ∃ s : List (Fin (m+1) × Fin (m+1)), s.Nodup ∧ s ⊆ edgeList (adjoinPorts H S) ∧
        s.length = d+2 ∧ (0,b.succ) ∈ s ∧ markedCircuitCount s (0,a.succ) % 2 = 1 := by
  rw [prescribed_path_iff_marked H a b ab hd noCycle]
  constructor
  · rintro ⟨s,nd,sub,len,odd⟩
    have pair (x : Fin m) (hit : (0,x.succ) ∈ s) : x = a ∨ x = b := by
      have e : [a,b].contains x = true := (mem_edgeList.mp (sub hit)).2
      simpa using List.contains_iff_mem.mp e
    refine ⟨s,nd,restrict_ports sub (fun x hit => (pair x hit).elim (fun e => e ▸ ha)
      (fun e => e ▸ hb)),len,?_,odd⟩
    apply Classical.byContradiction
    intro miss
    have cut : s ⊆ edgeList (adjoinPorts H [a]) := restrict_ports sub (fun x hit => by
      rcases pair x hit with rfl | rfl
      · simp
      · exact False.elim (miss hit))
    have cs := ((markedCircuitCount_odd_iff_marked_circuit s nd
      (fun _ hf => (mem_edgeList.mp (sub hf)).1) _).mp odd).2
    exact noCycle ((singleton_cycle H a hd).mp (len ▸ cycle_of_support cut cs))
  · rintro ⟨s,nd,sub,len,markB,odd⟩
    obtain ⟨markA,cs⟩ := (markedCircuitCount_odd_iff_marked_circuit s nd
      (fun _ hf => (mem_edgeList.mp (sub hf)).1) _).mp odd
    refine ⟨s,nd,restrict_ports sub ?_,len,odd⟩
    intro x hit
    apply Classical.byContradiction
    intro notPair
    have sep : x ≠ a ∧ x ≠ b := by simpa using notPair
    let es : List (Fin (m+1) × Fin (m+1)) := [(0,a.succ),(0,b.succ),(0,x.succ)]
    let inc := s.filter fun e => decide (e.1 = 0 ∨ e.2 = 0)
    have ns : es.Nodup := by simp [es,ab,Ne.symm sep.1,Ne.symm sep.2]
    have three : es ⊆ inc := by
      intro e he
      simp only [es,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [inc,markA,markB,hit]
    have upper := circuit_degree_le_two cs 0
    have lower : 3 ≤ inc.length := ns.length_le_of_subset three
    change 3 ≤ (s.filter _).length at lower
    rw [← List.countP_eq_length_filter] at lower
    change 3 ≤ edgeDegree s 0 at lower
    omega

private def interiorOn {m} (H : SimpleGraphFin m) (vs : List (Fin (m+1))) : SimpleGraphFin m where
  adj u v := vs.contains u.succ && vs.contains v.succ && H.adj u v
  symm u v := by rw [H.symm u v,Bool.and_comm (vs.contains u.succ)]
  loopless u := by simp [H.loopless]

private theorem interior_short {m L} (H : SimpleGraphFin m) (vs : List (Fin (m+1)))
    (short : vs.length < L) : ¬ (interiorOn H vs).HasCycleOfLen L := by
  rintro ⟨_,c,inj,walk⟩
  let xs := (List.finRange L).map (fun i => (c i).succ)
  have nd : xs.Nodup := (List.nodup_finRange _).map _
    (fun _ _ ne eq => ne (inj (Fin.succ_inj.mp eq)))
  have sub : xs ⊆ vs := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (walk i)).1).1
  have bound := nd.length_le_of_subset sub
  simp [xs] at bound
  omega

private theorem completion_interior_mono {m} (H : SimpleGraphFin m) (S : List (Fin m))
    (vs : List (Fin (m+1))) :
    edgeList (adjoinPorts (interiorOn H vs) S) ⊆ edgeList (adjoinPorts H S) := by
  rintro ⟨i,j⟩
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j <;> intro he
  · exact False.elim ((Nat.lt_irrefl 0) (mem_edgeList.mp he).1)
  · exact mem_edgeList.mpr ⟨(mem_edgeList.mp he).1,(mem_edgeList.mp he).2⟩
  · exact mem_edgeList.mpr ⟨(mem_edgeList.mp he).1,(mem_edgeList.mp he).2⟩
  · obtain ⟨lt,adj⟩ := mem_edgeList.mp he
    exact mem_edgeList.mpr ⟨lt,(Bool.and_eq_true_iff.mp adj).2⟩

private theorem endpoints_in_order {n L} (c : Fin L → Fin n) {e}
    (he : e ∈ cyclicEdges c) :
    e.1 ∈ (List.finRange L).map c ∧ e.2 ∈ (List.finRange L).map c := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  have member (j : Fin L) : c j ∈ (List.finRange L).map c :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  unfold sortedEdge
  split <;> exact ⟨member _,member _⟩

/-- A prescribed pair is detected even when the interior has unrelated cycles at
the tested length. In each direction one can restrict the interior to the at most
`d+1` nonroot vertices of the witness. -/
theorem prescribed_path_iff_two_marks_unrestricted {m d} (H : SimpleGraphFin m)
    (S : List (Fin m)) {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) (hd : 0 < d) :
    Nonempty (BoundedPath H a b d) ↔
      ∃ s : List (Fin (m+1) × Fin (m+1)), s.Nodup ∧ s ⊆ edgeList (adjoinPorts H S) ∧
        s.length = d+2 ∧ (0,b.succ) ∈ s ∧ markedCircuitCount s (0,a.succ) % 2 = 1 := by
  constructor
  · rintro ⟨P⟩
    let vs := (List.range (d+1)).map (fun i => (P.vertex i).succ)
    have contain (i : Nat) (hi : i ≤ d) : vs.contains (P.vertex i).succ = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
    let Q : BoundedPath (interiorOn H vs) a b d := { P with
      step := fun i hi => by
        change (_ && _ && _) = true
        rw [contain i (by omega),contain (i+1) (by omega),P.step i hi]
        rfl }
    have short : vs.length < d+2 := by simp [vs]
    obtain ⟨s,nd,sub,len,hit,odd⟩ := (prescribed_path_iff_two_marks (interiorOn H vs) S
      ha hb ab hd (interior_short H vs short)).mp ⟨Q⟩
    exact ⟨s,nd,fun {_} h => completion_interior_mono H S vs (sub h),len,hit,odd⟩
  · rintro ⟨s,nd,sub,len,hit,odd⟩
    obtain ⟨_,L,_,c,_,perm⟩ := (markedCircuitCount_odd_iff_marked_circuit s nd
      (fun _ h => (mem_edgeList.mp (sub h)).1) _).mp odd
    let all := (List.finRange L).map c
    let vs := all.erase 0
    have root : 0 ∈ all := (endpoints_in_order c (perm.mem_iff.mp hit)).1
    have short : vs.length < d+2 := by
      have hL : d+2 = L := by simpa [cyclicEdges,len] using perm.length_eq
      simp [vs,List.length_erase_of_mem root,all]; omega
    have keep : s ⊆ edgeList (adjoinPorts (interiorOn H vs) S) := by
      rintro ⟨i,j⟩
      refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j <;> intro he
      · exact mem_edgeList.mpr ⟨(mem_edgeList.mp (sub he)).1,(mem_edgeList.mp (sub he)).2⟩
      · exact mem_edgeList.mpr ⟨(mem_edgeList.mp (sub he)).1,(mem_edgeList.mp (sub he)).2⟩
      · exact mem_edgeList.mpr ⟨(mem_edgeList.mp (sub he)).1,(mem_edgeList.mp (sub he)).2⟩
      · obtain ⟨lt,adj⟩ := mem_edgeList.mp (sub he)
        obtain ⟨hx,hy⟩ := endpoints_in_order c (perm.mem_iff.mp he)
        have mem (z : Fin m) (hz : z.succ ∈ all) : vs.contains z.succ = true :=
          List.contains_iff_mem.mpr ((List.mem_erase_of_ne (Fin.succ_ne_zero z)).mpr hz)
        exact mem_edgeList.mpr ⟨lt,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨mem x hx,mem y hy⟩,adj⟩⟩
    obtain ⟨Q⟩ := (prescribed_path_iff_two_marks (interiorOn H vs) S ha hb ab hd
      (interior_short H vs short)).mpr ⟨s,nd,keep,len,hit,odd⟩
    exact ⟨{ Q with step := fun i hi => (Bool.and_eq_true_iff.mp (Q.step i hi)).2 }⟩

/-- The three-port target is equivalent to finding a dyadic-sized marked monomial
with its second root edge specified in the original completion. -/
theorem dyadicPortPath_iff_two_marks {m} (H : SimpleGraphFin m) (S : List (Fin m)) :
    HasDyadicPortPath H S ↔ ∃ k d a b, 0 < d ∧ d+2 = 2^k ∧ a ≠ b ∧ a ∈ S ∧ b ∈ S ∧
      ∃ s : List (Fin (m+1) × Fin (m+1)), s.Nodup ∧ s ⊆ edgeList (adjoinPorts H S) ∧
        s.length = 2^k ∧ (0,b.succ) ∈ s ∧ markedCircuitCount s (0,a.succ) % 2 = 1 := by
  constructor
  · rintro ⟨k,d,a,b,hd,len,ab,ha,hb,P⟩
    refine ⟨k,d,a,b,hd,len,ab,ha,hb,?_⟩
    rw [←len]
    exact (prescribed_path_iff_two_marks_unrestricted H S ha hb ab hd).mp P
  · rintro ⟨k,d,a,b,hd,len,ab,ha,hb,cert⟩
    refine ⟨k,d,a,b,hd,len,ab,ha,hb,(prescribed_path_iff_two_marks_unrestricted H S ha hb ab hd).mpr ?_⟩
    simpa only [len] using cert

/-- A dyadic even selection carrying two specified spokes yields the required path
below the sum of the host girth and the length of its shortest cycle through the first
spoke. This threshold can exceed twice the host girth. -/
theorem prescribed_path_of_marked_girth {m d g tau} (H : SimpleGraphFin m)
    (S : List (Fin m)) {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b)
    (hd : 0 < d)
    (s : List (Fin (m+1) × Fin (m+1))) (nd : s.Nodup)
    (sub : s ⊆ edgeList (adjoinPorts H S)) (size : s.length = d+2)
    (even : ∀ v, edgeDegree s v % 2 = 0) (markA : (0,a.succ) ∈ s) (markB : (0,b.succ) ∈ s)
    (markedLower : ∀ L, HasMarkedCycleOfLen (adjoinPorts H S) (0,a.succ) L → tau ≤ L)
    (girthLower : ∀ L, (adjoinPorts H S).HasCycleOfLen L → g ≤ L)
    (small : d+2 < tau+g) : Nonempty (BoundedPath H a b d) := by
  have h := marked_girth_forces_circuit (adjoinPorts H S) s nd sub even (0,a.succ) markA
    tau g markedLower girthLower (by omega)
  exact (prescribed_path_iff_two_marks_unrestricted H S ha hb ab hd).mpr
    ⟨s,nd,sub,size,markB,by rw [h.2]⟩

end PortCoefficients

/-! ## Peeling from three boundary vertices -/

namespace Frontier

variable {n : Nat} {H : SimpleGraphFin n} {S : List (Fin n)}

/-- A shared open neighbor provides the first possible dyadic port path. -/
theorem path_of_common_neighbor {a b x : Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (ne : a ≠ b) (ax : H.adj a x = true) (bx : H.adj b x = true) :
    HasDyadicPortPath H S := by
  have axn : a ≠ x := by rintro rfl; simp [H.loopless] at ax
  have bxn : b ≠ x := by rintro rfl; simp [H.loopless] at bx
  refine ⟨2,2,a,b,by decide,rfl,ne,ha,hb,⟨{
    vertex := fun i => if i = 0 then a else if i = 1 then x else b
    source := rfl
    target := rfl
    injectiveOn := ?_
    step := ?_ }⟩⟩
  · intro i j hi hj he
    by_cases iz : i=0 <;> by_cases io : i=1 <;>
      by_cases jz : j=0 <;> by_cases jo : j=1 <;> simp_all <;> omega
  · intro i hi
    obtain rfl | rfl : i=0 ∨ i=1 := by omega
    · simpa using ax
    · simpa using (H.symm x b).trans bx

/-- In the absence of a target path, distinct ports have disjoint open neighborhoods. -/
theorem disjoint_port_neighbors (avoid : ¬ HasDyadicPortPath H S)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    ∀ x ∈ neighbors H a, x ∉ neighbors H b := by
  intro x hx hy
  exact avoid (path_of_common_neighbor ha hb ne (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2)

/-- If two ports are adjacent, each is the other's only port neighbor. -/
theorem adjacent_ports_form_matching (avoid : ¬ HasDyadicPortPath H S)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (ab : H.adj a b = true) :
    (∀ x ∈ S, H.adj a x = true → x = b) ∧ (∀ x ∈ S, H.adj b x = true → x = a) := by
  constructor
  · intro x hx ax
    exact Classical.byContradiction fun ne =>
      avoid (path_of_common_neighbor hx hb ne ((H.symm _ _).trans ax) ((H.symm _ _).trans ab))
  · intro x hx bx
    exact Classical.byContradiction fun ne =>
      avoid (path_of_common_neighbor hx ha ne ((H.symm _ _).trans bx) ab)

/-- Only degree-two ports can start a legal peeling order. -/
theorem low_vertex_is_port
    (hdeg : ∀ i, 3 ≤ H.degree i + (S.contains i).toNat) {x : Fin n} (low : H.degree x ≤ 2) :
    x ∈ S ∧ H.degree x = 2 := by
  have d := hdeg x
  by_cases h : x ∈ S
  · exact ⟨h,by simp [h] at d; omega⟩
  · simp [h] at d
    omega

/-- A nonempty three-port remainder always has an available port to peel. -/
theorem exists_first_port (hd : TwoDegenerate H) (hn : 0 < n)
    (hdeg : ∀ i, 3 ≤ H.degree i + (S.contains i).toNat) :
    ∃ a ∈ S, H.degree a = 2 := by
  obtain ⟨i,hi⟩ := hd _ (List.nodup_finRange n) (by simpa using hn)
  exact ⟨_,low_vertex_is_port hdeg hi⟩

/-- In an independent port set, each port has two distinct exterior neighbors. -/
theorem independent_port_neighbors
    (hdeg : ∀ i, 3 ≤ H.degree i + (S.contains i).toNat)
    (indep : ∀ a ∈ S, ∀ b ∈ S, H.adj a b = false) {a : Fin n} (ha : a ∈ S) :
    ∃ x y, x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ H.adj a x = true ∧ H.adj a y = true := by
  let vs := neighbors H a
  have he : vs.length = H.degree a := List.countP_eq_length_filter.symm
  have degree := hdeg a
  simp [ha] at degree
  have hl : 1 < vs.length := by omega
  let x := vs[0]'(by omega)
  let y := vs[1]'hl
  have nd : vs.Nodup := (List.nodup_finRange n).filter _
  have mx : x ∈ vs := List.getElem_mem ..
  have my : y ∈ vs := List.getElem_mem ..
  have ax : H.adj a x = true := (List.mem_filter.mp mx).2
  have ay : H.adj a y = true := (List.mem_filter.mp my).2
  exact ⟨x,y,fun e => (by decide : (0:Nat) ≠ 1) (nd.getElem_inj.mp e),
    fun hx => Bool.noConfusion ((indep a ha x hx).symm.trans ax),
    fun hy => Bool.noConfusion ((indep a ha y hy).symm.trans ay),ax,ay⟩

/-- After one deletion, the newly deficient survivors are exactly the former cubic neighbors. -/
theorem deficient_after_delete (H : SimpleGraphFin n) (a : Fin n)
    (i : Fin (deletionVertices a).length) :
    (deletionGraph H a).degree i ≤ 2 ↔
      H.degree ((deletionVertices a).get i) ≤ 2 ∨
        (H.degree ((deletionVertices a).get i) = 3 ∧ H.adj a ((deletionVertices a).get i) = true) := by
  have he := degree_deletionGraph H a i
  cases edge : H.adj a ((deletionVertices a).get i) <;> rw [edge] at he <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, and_false, or_false,
      and_true] at he ⊢ <;> omega

/-- Number of vertices currently eligible for a degree-at-most-two peel. -/
def size (H : SimpleGraphFin n) : Nat :=
  (List.finRange n).countP fun x => decide (H.degree x ≤ 2)

private theorem count_disjoint {α : Type} (xs : List α) (p q : α → Bool)
    (disjoint : ∀ x, p x = true → q x = false) :
    xs.countP (fun x => p x || q x) = xs.countP p + xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [hx,disjoint x hx,ih, Nat.add_right_comm]
    · cases hq : q x <;> simp [hx,hq,ih,Nat.add_assoc]

/-- Exact frontier balance. Peeling one eligible vertex removes it from the frontier
and adds one new frontier vertex per cubic neighbor in the current graph. -/
theorem size_after_peel (H : SimpleGraphFin n) (a : Fin n) (low : H.degree a ≤ 2) :
    size (deletionGraph H a) + 1 = size H +
      (neighbors H a).countP (fun x => decide (H.degree x = 3)) := by
  let xs := deletionVertices a
  let old (v : Fin n) := decide (H.degree v ≤ 2)
  let new (v : Fin n) := H.adj a v && decide (H.degree v = 3)
  have allEq : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem <;> simp [List.get_eq_getElem]
  have after : size (deletionGraph H a) = xs.countP (fun v => old v || new v) := by
    apply Eq.trans _ (congrArg (List.countP (fun v => old v || new v)) allEq)
    unfold size
    rw [List.countP_map]
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,old,new]
    simpa only [and_comm] using deficient_after_delete H a i
  have disjoint (v : Fin n) (hv : old v = true) : new v = false := by
    have hl : H.degree v ≤ 2 := of_decide_eq_true hv
    simp [new, show H.degree v ≠ 3 by omega]
  rw [after, count_disjoint xs old new disjoint]
  have perm := List.perm_cons_erase (List.mem_finRange a)
  have p := perm.countP_eq old
  change size H = (a::xs).countP old at p
  have q := perm.countP_eq new
  change _ = (a::xs).countP new at q
  have he : (neighbors H a).countP (fun v => decide (H.degree v = 3)) =
      (List.finRange n).countP new := by
    rw [neighbors,List.countP_filter]
    simp only [new,Bool.and_comm]
  rw [he, q, p]
  simp only [List.countP_cons]
  have oa : old a = true := decide_eq_true low
  have na : new a = false := by simp [new,H.loopless]
  simp [oa,na,Nat.add_assoc,Nat.add_comm]

/-- The active frontier grows by at most one per legal single-vertex deletion. -/
theorem size_after_peel_le (H : SimpleGraphFin n) (a : Fin n) (low : H.degree a ≤ 2) :
    size (deletionGraph H a) ≤ size H + 1 := by
  have bal := size_after_peel H a low
  have cap : (neighbors H a).countP (fun v => decide (H.degree v = 3)) ≤ (neighbors H a).length :=
    List.countP_le_length
  have len : (neighbors H a).length = H.degree a := List.countP_eq_length_filter.symm
  omega

/-- Every vertex sees at most one member of any duplicate-free list of ports. -/
theorem port_neighbor_count_le_one (avoid : ¬ HasDyadicPortPath H S) (T : List (Fin n))
    (nd : T.Nodup) (sub : T ⊆ S) (x : Fin n) : T.countP (H.adj x) ≤ 1 := by
  rw [List.countP_eq_length_filter]
  let ns := T.filter (H.adj x)
  apply Nat.le_of_not_gt
  intro large
  change 1 < ns.length at large
  let u := ns[0]'(by omega)
  let v := ns[1]'large
  have unique : ns.Nodup := nd.filter _
  have ne : u ≠ v := fun eq => (by decide : (0:Nat) ≠ 1) (unique.getElem_inj.mp eq)
  have prop (z : Fin n) (hz : z ∈ ns) : z ∈ S ∧ H.adj z x = true := by
    have h := List.mem_filter.mp hz
    exact ⟨sub h.1,(H.symm _ _).trans h.2⟩
  have pu := prop u (List.getElem_mem ..)
  have pv := prop v (List.getElem_mem ..)
  exact avoid (path_of_common_neighbor pu.1 pv.1 ne pu.2 pv.2)

/-- After stripping the entire marked set, every unmarked vertex has lost at most one
neighbor if no two ports have a target path. Some exterior cubic vertex must have
lost exactly one neighbor and now has degree two. -/
theorem exists_exterior_cubic (hd : TwoDegenerate H)
    (boundary : ∀ x, 3 ≤ H.degree x + (S.contains x).toNat)
    (avoid : ¬ HasDyadicPortPath H S) (exterior : ∃ w, w ∉ S) :
    ∃ x, x ∉ S ∧ H.degree x = 3 ∧
      ((List.finRange n).filter S.contains).countP (H.adj x) = 1 ∧
      (ClusterContraction.outside S).countP (H.adj x) = 2 := by
  let inside := (List.finRange n).filter S.contains
  let outside := ClusterContraction.outside S
  obtain ⟨w,hw⟩ := exterior
  have hw' : w ∈ outside := by simp [outside,ClusterContraction.outside,List.mem_finRange,hw]
  obtain ⟨i,lo⟩ := hd outside ((List.nodup_finRange n).filter _) (List.length_pos_of_mem hw')
  let x := outside.get i
  have hx : x ∈ outside := List.get_mem ..
  have nonport : x ∉ S := by simpa [outside,ClusterContraction.outside,List.mem_finRange] using hx
  have min := boundary x
  simp [nonport] at min
  have sum : H.degree x = inside.countP (H.adj x) + outside.countP (H.adj x) :=
    List.countP_eq_countP_filter_add _ _ _
  have hi : inside.countP (H.adj x) ≤ 1 := port_neighbor_count_le_one avoid inside
    ((List.nodup_finRange n).filter _) (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2) x
  change outside.countP (H.adj x) ≤ 2 at lo
  exact ⟨x,nonport,by omega,show inside.countP (H.adj x) = 1 by omega,
    show outside.countP (H.adj x) = 2 by omega⟩

/-- A pendant cycle forces a port path of length two. Its only unrestricted
vertex is placed first in the cyclic ordering. -/
theorem pendant_cycle_has_port_path {L : Nat} (C : CycleOrdering H L)
    (hdeg : ∀ x, 3 ≤ H.degree x + (S.contains x).toNat)
    (pendant : ∀ i : Fin L, 0 < i.val → H.degree (C.vertex i) ≤ 2) :
    HasDyadicPortPath H S := by
  have hL := C.length_ge
  let a : Fin L := ⟨1,by omega⟩
  let b : Fin L := ⟨2,by omega⟩
  have port (i : Fin L) (hi : 0 < i.val) : C.vertex i ∈ S :=
    (low_vertex_is_port hdeg (pendant i hi)).1
  by_cases long : 3 < L
  · let d : Fin L := ⟨3,long⟩
    have hab : EdgeContraction.next a = b := Fin.ext (by simp [a,b,EdgeContraction.next_val]; omega)
    have hbd : EdgeContraction.next b = d := Fin.ext (by simp [b,d,EdgeContraction.next_val]; omega)
    apply path_of_common_neighbor (port a (by decide : 0 < 1)) (port d (by decide : 0 < 3))
      (fun eq => (by decide : (1:Nat) ≠ 3) (congrArg Fin.val (C.injective eq)))
      (by simpa [hab] using C.step a)
    exact (H.symm _ _).trans (by simpa [hbd] using C.step b)
  · let z : Fin L := ⟨0,by omega⟩
    have hza : EdgeContraction.next z = a := Fin.ext (by simp [z,a,EdgeContraction.next_val]; omega)
    have hbz : EdgeContraction.next b = z := Fin.ext (by simp [b,z,EdgeContraction.next_val]; omega)
    exact path_of_common_neighbor (port a (by decide : 0 < 1)) (port b (by decide : 0 < 2))
      (fun eq => (by decide : (1:Nat) ≠ 2) (congrArg Fin.val (C.injective eq)))
      ((H.symm _ _).trans (by simpa [hza] using C.step z)) (by simpa [hbz] using C.step b)

/-- If all the ports have one color, the opposite color extends the coloring over the new root. -/
theorem bipartite_adjoin_of_monochromatic (H : SimpleGraphFin n) (S : List (Fin n))
    (color : Fin n → Bool) (proper : ∀ x y, H.adj x y = true → color y = !color x)
    (b : Bool) (mono : ∀ x ∈ S, color x = b) : IsBipartite (adjoinPorts H S) := by
  let f : Fin (n+1) → Bool := Fin.cases (!b) color
  refine ⟨f,fun x y => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
  · intro h; contradiction
  · intro h
    change S.contains j = true at h
    simpa [f] using mono j (List.contains_iff_mem.mp h)
  · intro h
    change S.contains i = true at h
    simp [f,mono i (List.contains_iff_mem.mp h)]
  · exact proper i j

/-- Every coloring of a bipartite remainder of a globally minimal completion
gives opposite colors to some pair of ports. -/
theorem minimal_completion_has_mixed_ports (H : SimpleGraphFin n) (S : List (Fin n))
    (minimal : MinimalCounterexample (adjoinPorts H S)) (a : Fin n) (_ha : a ∈ S)
    (color : Fin n → Bool) (proper : ∀ x y, H.adj x y = true → color y = !color x) :
    ∃ b ∈ S, color b ≠ color a := by
  apply Classical.byContradiction
  intro none
  exact minimal.nonbipartite (bipartite_adjoin_of_monochromatic H S color proper (color a)
    (fun x hx => Classical.byContradiction (fun ne => none ⟨x,hx,ne⟩)))

/-- Every target path in a bipartite remainder must join ports of the same color. -/
theorem dyadic_path_endpoints_same_color {x y : Fin n} {d k : Nat} (P : BoundedPath H x y d)
    (target : d+2 = 2^k) (color : Fin n → Bool)
    (proper : ∀ u v, H.adj u v = true → color v = !color u) : color y = color x := by
  have parity (i : Nat) (hi : i ≤ d) :
      color (P.vertex i) = if i % 2 = 0 then color x else !color x := by
    induction i with
    | zero => simp [P.source]
    | succ i ih =>
      rw [proper _ _ (P.step i (by omega)), ih (by omega)]
      by_cases h : i%2=0
      · simp [h, show (i+1)%2 ≠ 0 by omega]
      · simp [h, show (i+1)%2 = 0 by omega]
  have even : d%2=0 := by
    cases k with
    | zero => simp at target
    | succ k => rw [Nat.pow_succ] at target; omega
  simpa [P.target,even] using parity d (Nat.le_refl _)

private theorem first_vertex {x y : Fin n} {xs : List (Fin n)} (p : SegmentWalk H x xs y) :
    xs[0]?.getD y = x := by cases p <;> rfl

private theorem consecutive_vertices {x y : Fin n} {xs : List (Fin n)} (p : SegmentWalk H x xs y)
    (i : Nat) (hi : i < xs.length) : H.adj (xs[i]?.getD y) (xs[i+1]?.getD y) = true := by
  induction p generalizing i with
  | nil => simp at hi
  | step e tail ih =>
    cases i with
    | zero => simpa [first_vertex tail] using e
    | succ i => exact ih i (by simpa using hi)

private def path_of_walk {x y : Fin n} {xs : List (Fin n)} (p : SegmentWalk H x xs y)
    (nd : (xs ++ [y]).Nodup) : BoundedPath H x y xs.length where
  vertex i := xs[i]?.getD y
  source := first_vertex p
  target := by simp
  injectiveOn := by
    have eqn (i : Nat) (hi : i ≤ xs.length) : xs[i]?.getD y =
        (xs ++ [y])[i]'(by simp; omega) := by
      by_cases h : i < xs.length
      · simp [h, List.getElem_append_left h]
      · obtain rfl : i = xs.length := by omega
        simp
    intro i j hi hj he
    rw [eqn i hi,eqn j hj] at he
    exact nd.getElem_inj.mp he
  step := consecutive_vertices p

/-- A simple path of length a power of two with only its endpoints marked. -/
def HasDyadicLengthPortPath (H : SimpleGraphFin n) (S : List (Fin n)) : Prop :=
  ∃ k a b, 2 ≤ k ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
    ∃ P : BoundedPath H a b (2^k), ∀ i, 0 < i → i < 2^k → P.vertex i ∉ S

private theorem fuse_ports (nd : S.Nodup) (card : S.length = 3)
    (bound : ∀ x, 3 ≤ H.degree x + (S.contains x).toNat)
    (noH : ∀ k : Nat, ¬H.HasCycleOfLen (2^k)) (avoid : ¬HasDyadicPortPath H S)
    (smaller : ∀ m, m < n+1 → ∀ G : SimpleGraphFin m, 0 < m →
      (∀ v, 3 ≤ G.degree v) → ∃ k : Nat, G.HasCycleOfLen (2^k)) :
    HasDyadicLengthPortPath H S := by
  let outside := ClusterContraction.outside S
  have exclusive (x : Fin n) : S.countP (H.adj x) ≤ 1 :=
    port_neighbor_count_le_one avoid S nd (fun _ h => h) x
  have ext (v : Fin n) (hv : v ∈ S) : 1 ≤ outside.countP (H.adj v) := by
    let inside := (List.finRange n).filter S.contains
    have split : H.degree v = inside.countP (H.adj v) + outside.countP (H.adj v) :=
      List.countP_eq_countP_filter_add _ _ _
    have hi : inside.countP (H.adj v) ≤ 1 := port_neighbor_count_le_one avoid inside
      ((List.nodup_finRange n).filter _) (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2) v
    have d := bound v
    simp [hv] at d
    omega
  have inc (xs : List (Fin n)) (sub : xs ⊆ S) : xs.length ≤ incidences H xs outside := by
    induction xs with
    | nil => simp [incidences]
    | cons a tail ih =>
      have ha := ext a (sub (by simp))
      have ht := ih (fun _ h => sub (by simp [h]))
      change tail.length+1 ≤ outside.countP (H.adj a) + incidences H tail outside
      omega
  let Q := ClusterContraction.graph H S
  have minQ (i) : 3 ≤ Q.degree i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show Q.degree 0 = incidences H S outside from
        ClusterContraction.degree_root_of_unique H S (fun x _ => exclusive x)]
      simpa [card] using inc S (fun _ h => h)
    · rw [show Q.degree j.succ = H.degree (outside.get j) from
        ClusterContraction.degree_outside_of_unique H S nd (fun x _ => exclusive x) j]
      have mem : outside.get j ∈ outside := List.get_mem ..
      have hn : outside.get j ∉ S := by
        simpa [outside,ClusterContraction.outside,List.mem_finRange] using mem
      have h := bound (outside.get j)
      have miss : S.contains (outside.get j) = false := Bool.eq_false_iff.mpr
        (fun he => hn (List.contains_iff_mem.mp he))
      rw [miss] at h
      exact h
  have lt : outside.length < n := by
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show 0 < S.length by omega)
    have h : outside.length < (List.finRange n).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨a,List.mem_finRange _,by simp [ha]⟩
    simpa using h
  obtain ⟨k,hc⟩ := smaller (outside.length+1) (by omega) Q (by omega) minQ
  obtain ⟨p⟩ := (ClusterContraction.lift_or_passage H S hc).resolve_left (noH k)
  have ne : p.entry ≠ p.exitPort := fun e => noH k (p.close_same H hc.choose e.symm)
  have nodup : ((p.entry::p.inner) ++ [p.exitPort]).Nodup := by
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,List.pairwise_append.mpr ⟨p.nodup,by simp,?_⟩⟩
    · simpa [ne] using (fun h => p.exterior p.entry h p.entry_mem : p.entry ∉ p.inner)
    · intro x hx y hy eq
      obtain rfl : y = p.exitPort := by simpa using hy
      exact p.exterior _ hx (eq ▸ p.exit_mem)
  let P := path_of_walk p.walk nodup
  have len : (p.entry::p.inner).length = 2^k := p.length_eq
  have hk : 2 ≤ k := by
    have hl := hc.choose
    by_cases small : k=0 ∨ k=1
    · rcases small with rfl|rfl <;> contradiction
    · omega
  let QP : BoundedPath H p.entry p.exitPort (2^k) := {
    vertex := P.vertex
    source := P.source
    target := (congrArg P.vertex len.symm).trans P.target
    injectiveOn := fun {_ _} hi hj e => P.injectiveOn (by omega) (by omega) e
    step := fun i hi => P.step i (by omega) }
  refine ⟨k,p.entry,p.exitPort,hk,p.entry_mem,p.exit_mem,ne, QP,?_⟩
  intro i hi hil
  have before : i < (p.entry::p.inner).length := by omega
  have vertex : QP.vertex i =
      (p.entry::p.inner)[i]'before := by
    change ((p.entry::p.inner)[i]?).getD p.exitPort = _
    simp only [List.getElem?_eq_getElem before, Option.getD_some]
  rw [vertex]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact p.exterior _ (List.getElem_mem ..)

/-- Identifying the three ports in a globally minimal completion forces a dyadic-length
path in its remainder, with no further ports in its interior. -/
theorem minimal_completion_has_dyadic_length_path (minimal : MinimalCounterexample (adjoinPorts H S))
    (nd : S.Nodup) (card : S.length = 3) : HasDyadicLengthPortPath H S := by
  let R := adjoinPortsRemainder H S
  apply fuse_ports nd card (fun x => by simpa only [adjoinPorts_degree] using minimal.minDegree x.succ)
    _ _ minimal.smaller_hasPower
  · exact fun k hc => minimal.noPower ⟨k,hasCycleOfLen_of_embedding R.embed R.injective
      (fun u v h => (R.adjEq u v).symm.trans h) hc⟩
  · rintro ⟨k,d,a,b,hd,he,ne,ha,hb,p⟩
    apply minimal.noPower
    refine ⟨k,he ▸ ((R.cycle_iff_path hd).mpr (.inr ⟨a,b,ne,?_,?_,p⟩))⟩
    · exact List.contains_iff_mem.mpr ha
    · exact List.contains_iff_mem.mpr hb

/-- On the input graph's own labels, every cubic deletion from a globally minimal
counterexample has a dyadic-length path between two ports avoiding the third. -/
theorem minimal_deletion_has_dyadic_length_path {G : SimpleGraphFin n}
    (minimal : MinimalCounterexample G) (v : Fin n) (hv : G.degree v = 3) :
    HasDyadicLengthPortPath (deletionGraph G v) (deletionPorts G v) := by
  obtain ⟨nd,card,_,noH,degrees,avoid⟩ := minimal.cubic_deletion_boundary v hv
  refine fuse_ports nd card ?_ (fun k c => noH ⟨k,c⟩) avoid ?_
  · intro x
    obtain ⟨lo,eq⟩ := degrees x
    by_cases hx : x ∈ deletionPorts G v
    · simp [hx]; omega
    · have neq : (deletionGraph G v).degree x ≠ 2 := fun e => hx (eq.mp e).1
      simp [hx]; omega
  · intro m hm
    have hl : (deletionVertices v).length = n-1 := by simp [deletionVertices]
    exact minimal.smaller_hasPower m (by have := v.isLt; omega)

/-- Gapless independent detours along an open chain realize every intermediate
length as a simple path when the final endpoint is fresh. -/
theorem open_chain_interval {a b : Fin n} {base L : Nat} {gains pool}
    (chain : RouteChain H a b base gains pool) (nd : (pool ++ [b]).Nodup)
    (gapless : GaplessGains gains) (lo : base ≤ L) (hi : L ≤ base+gains.sum) :
    Nonempty (BoundedPath H a b L) := by
  obtain ⟨xs,p,sub,hs⟩ := chain.realize (gapless.realize (d := L-base) (by omega))
  have eq : xs.length = L := by omega
  rw [← eq]
  exact ⟨path_of_walk p (nd.sublist (sub.append_right [b]))⟩

/-- A gapless route cascade whose total gains cover its base length always
contains a dyadic-minus-two path between its distinct marked endpoints. -/
theorem port_path_of_open_cascade {a b : Fin n} {base : Nat} {gains pool}
    (chain : RouteChain H a b base gains pool) (nd : (pool ++ [b]).Nodup)
    (gapless : GaplessGains gains) (start : 0 < base) (span : base ≤ gains.sum)
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) : HasDyadicPortPath H S := by
  let k := (base+1).log2+1
  have above : base+1 < 2^k := Nat.lt_log2_self
  have below : 2^k ≤ 2*(base+1) := by
    have h := Nat.log2_self_le (Nat.succ_ne_zero base)
    change 2^(base+1).log2 ≤ base+1 at h
    dsimp [k]
    rw [Nat.pow_succ]
    omega
  exact ⟨k,2^k-2,a,b,by omega,by omega,ne,ha,hb,
    open_chain_interval chain nd gapless (by omega) (by omega)⟩

/-- A chain of any positive number of triangles with private tips supplies the
required path between its two end ports. Extra edges in the host are allowed. -/
theorem port_path_of_triangle_chain {m : Nat} (hm : 0 < m) (v tip : Nat → Fin n)
    (edges : ∀ j, j < m → H.adj (v j) (v (j+1)) = true ∧ H.adj (v j) (tip j) = true ∧
      H.adj (tip j) (v (j+1)) = true)
    (nd : (triangleSlots v tip 0 m ++ [v m]).Nodup)
    (ha : v 0 ∈ S) (hb : v m ∈ S) (ne : v 0 ≠ v m) : HasDyadicPortPath H S := by
  have build (r i : Nat) (hi : i+r ≤ m) : RouteChain H (v i) (v (i+r)) r
      (List.replicate r 1) (triangleSlots v tip i r) := by
    induction r generalizing i with
    | zero => simpa [triangleSlots] using (RouteChain.nil (G := H) (v i))
    | succ r ih =>
      obtain ⟨edge,up,down⟩ := edges i (by omega)
      have short : SegmentWalk H (v i) [v i] (v (i+1)) := .step edge (.nil _)
      have long : SegmentWalk H (v i) [v i,tip i] (v (i+1)) := .step up (.step down (.nil _))
      have next := RouteChain.cons (gain := 1) short long (by simp : [v i].Sublist [v i,tip i])
        (List.Sublist.refl _) rfl (ih (i+1) (by omega))
      simpa [triangleSlots,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next
  have gap (r : Nat) : GaplessGains (List.replicate r 1) := by
    induction r with
    | zero => trivial
    | succ r ih => simpa [List.replicate_succ,GaplessGains] using ih
  have c := build m 0 (by omega)
  simp only [Nat.zero_add] at c
  exact port_path_of_open_cascade c nd (gap m) hm (by simp [List.sum_replicate_nat]) ha hb ne

end Frontier

/-! ## Graphs of treewidth at most two -/

namespace CactusPorts

/-- The suffix closed by a chord at a path endpoint contains the path's last edge. -/
theorem suffix_edge_cycle {n l : Nat} {H : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath H x y l) {p : Nat} (hp : p+1 < l)
    (chord : H.adj y (P.vertex p) = true) :
    HasEdgeCycle H y (P.vertex (l-1)) (l-p+1) := by
  let L := l-p+1
  have hL : 3 ≤ L := by dsimp [L]; omega
  let index (i : Nat) := if i = 0 then l else p+i-1
  have valid (i : Fin L) : index i.val ≤ l := by
    have hi := i.isLt
    dsimp [index,L] at *
    split <;> omega
  refine ⟨hL,fun i => P.vertex (index i.val),?_,?_,Or.inl ⟨?_,?_⟩⟩
  · intro i j eq
    have e := P.injectiveOn (valid i) (valid j) eq
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    dsimp [L,index] at *
    split at e <;> split at e <;> omega
  · intro i
    have hi := i.isLt
    change H.adj (P.vertex (index i.val)) (P.vertex (index ((i.val+1)%L))) = true
    by_cases hz : i.val = 0
    · simp [index,hz,Nat.mod_eq_of_lt (show 1 < L by omega),P.target,chord]
    by_cases hs : i.val+1 < L
    · rw [Nat.mod_eq_of_lt hs]
      simp only [index,ite_eq_right hz,ite_eq_right (Nat.succ_ne_zero i.val)]
      have ha : p+i.val-1 < l := by dsimp [L] at hs; omega
      rw [show p+(i.val+1)-1 = (p+i.val-1)+1 by omega]
      exact P.step _ ha
    · have he : i.val+1 = L := by omega
      simp only [he,Nat.mod_self,index,ite_eq_right hz,ite_eq_left rfl]
      have ha : p+i.val-1 = l-1 := by dsimp [L] at he; omega
      rw [ha]
      simpa [show l-1+1=l by omega] using P.step (l-1) (by omega)
  · simpa [index] using P.target
  · change P.vertex (index (L-1)) = P.vertex (l-1)
    simp only [index,ite_eq_right (show L-1≠0 by omega)]
    congr 1
    dsimp [L]
    omega

private theorem degree_le_of_neighbor_subset {n} (H : SimpleGraphFin n) (y : Fin n)
    (candidates : List (Fin n)) (cover : ∀ z, H.adj y z = true → z ∈ candidates) :
    H.degree y ≤ candidates.length := by
  have hd : (neighbors H y).Nodup := (List.nodup_finRange n).filter _
  have hs : neighbors H y ⊆ candidates := fun {_} hz => cover _ (List.mem_filter.mp hz).2
  simpa [neighbors,SimpleGraphFin.degree,List.countP_eq_length_filter] using hd.length_le_of_subset hs

private theorem exists_end_chord {n l} {H : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath H x y l) (long : IsLongestPath P) (hd : 2 ≤ H.degree y) :
    ∃ p, p+1 < l ∧ H.adj y (P.vertex p) = true := by
  apply Classical.byContradiction
  intro no
  have bound := degree_le_of_neighbor_subset H y [P.vertex (l-1)] (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := longest_endpoint_neighbors_on_path P long z hz
    have h : i = l-1 := by
      apply Classical.byContradiction
      intro e
      exact no ⟨i,by omega,hz⟩
    simp [h])
  simp at bound
  omega

/-- In particular this applies to every cactus, where an edge is on at most one
simple cycle. The weaker hypothesis permits distinct cycles of the same length. -/
theorem longest_endpoint_degree_le_two {n l} {H : SimpleGraphFin n} {x y : Fin n}
    (P : BoundedPath H x y l) (long : IsLongestPath P)
    (uniqueLength : ∀ u v i j, HasEdgeCycle H u v i → HasEdgeCycle H u v j → i = j) :
    H.degree y ≤ 2 := by
  by_cases hd : 2 ≤ H.degree y
  · obtain ⟨p,hp,ep⟩ := exists_end_chord P long hd
    apply degree_le_of_neighbor_subset H y [P.vertex (l-1),P.vertex p]
    intro z hz
    obtain ⟨i,hi,rfl⟩ := longest_endpoint_neighbors_on_path P long z hz
    by_cases e : i+1 < l
    · have eq := uniqueLength _ _ _ _ (suffix_edge_cycle P hp ep) (suffix_edge_cycle P e hz)
      have ir : i = p := by omega
      simp [ir]
    · have ir : i = l-1 := by omega
      simp [ir]
  · omega

private def via_neighbor {n} {H : SimpleGraphFin n} {a z b : Fin n}
    (az : H.adj a z = true) (zb : H.adj z b = true) (ab : a ≠ b) :
    BoundedPath H a b 2 where
  vertex i := if i=0 then a else if i=1 then z else b
  source := rfl
  target := rfl
  injectiveOn := by
    have h₁ : a ≠ z := by rintro rfl; simp [H.loopless] at az
    have h₂ : z ≠ b := by rintro rfl; simp [H.loopless] at zb
    intro i j hi hj eq
    split at eq <;> split at eq <;> (try split at eq) <;> (try split at eq) <;> grind
  step := by
    intro i hi
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl | rfl
    · exact az
    · exact zb

/-- One rotation gives a two-edge path between distinct ports whenever all longest
path endpoints have degree at most two. No other restriction on the host is needed. -/
theorem port_path_of_low_longest_endpoints {n} (H : SimpleGraphFin n) (S : List (Fin n))
    (hn : 0 < n) (boundary : ∀ v, 3 ≤ H.degree v + (S.contains v).toNat)
    (low : ∀ {l x y} (P : BoundedPath H x y l), IsLongestPath P → H.degree y ≤ 2) :
    ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ Nonempty (BoundedPath H a b 2) := by
  have minDeg (v : Fin n) : 2 ≤ H.degree v := by
    have h := boundary v
    cases e : S.contains v <;> rw [e] at h <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;> omega
  have port (v : Fin n) (hl : H.degree v ≤ 2) : v ∈ S := by
    apply List.contains_iff_mem.mp
    have h := boundary v
    cases e : S.contains v
    · rw [e] at h
      simp only [Bool.toNat_false] at h
      omega
    · rfl
  obtain ⟨l,x,y,P,long⟩ := exists_longest_path H hn
  obtain ⟨p,hp,e⟩ := exists_end_chord P long (minDeg y)
  have er := (H.symm _ _).trans e
  have rotated : IsLongestPath (P.rotate p hp er) := longest_rotate P long p hp er
  have ne : y ≠ P.vertex (p+1) := by
    intro eq
    have he := P.injectiveOn (Nat.le_refl l) (Nat.le_of_lt hp) (P.target.trans eq)
    omega
  exact ⟨y,P.vertex (p+1),ne,port y (low P long),port _ (low (P.rotate p hp er) rotated),
    ⟨via_neighbor e (P.step p (by omega)) ne⟩⟩

/-- All cactus graphs satisfying the three-port boundary condition have a length-two
port path. It suffices that all simple cycles through a fixed edge have equal length. -/
theorem port_path_of_unique_cycle_length_per_edge {n} (H : SimpleGraphFin n)
    (S : List (Fin n)) (hn : 0 < n) (boundary : ∀ v, 3 ≤ H.degree v + (S.contains v).toNat)
    (uniqueLength : ∀ u v i j, HasEdgeCycle H u v i → HasEdgeCycle H u v j → i = j) :
    HasDyadicPortPath H S := by
  obtain ⟨a,b,ne,ha,hb,p⟩ := port_path_of_low_longest_endpoints H S hn boundary
    (fun P h => longest_endpoint_degree_le_two P h uniqueLength)
  exact ⟨2,2,a,b,by decide,by decide,ne,ha,hb,p⟩

end CactusPorts

namespace SeriesParallelPorts

/-- The terminal incidences and short-path spectrum used at a two-terminal separator. -/
structure Profile where
  a : Nat
  b : Nat
  da : Nat
  db : Nat
  ma : Nat
  mb : Nat
  mask : Nat
  marks : Nat
deriving DecidableEq

private def joinsAt (m t k : Nat) : Bool :=
  (List.range (k-1)).any fun i => m.testBit (i+1) && t.testBit (k-(i+1))

private def seriesMask (m t : Nat) : Nat :=
  (List.range 8).foldl (fun w k => if joinsAt m t k then w+2^k else w) 0

private def series (l r : Profile) : Option Profile :=
  if l.b = r.a ∧ l.marks+r.marks+l.b+l.a+r.b ≤ 3 ∧ l.mb+r.ma ≤ 1 ∧
      3 ≤ l.db+r.da+l.b then
    some ⟨l.a,r.b,l.da,r.db,l.ma,r.mb,seriesMask l.mask r.mask,l.marks+r.marks+l.b⟩
  else none

private def parallel (l r : Profile) : Option Profile :=
  if l.a=r.a ∧ l.b=r.b ∧ l.a+l.b+l.marks+r.marks ≤ 3 ∧ l.ma+r.ma ≤ 1 ∧
      l.mb+r.mb ≤ 1 ∧ !(l.mask.testBit 1 && r.mask.testBit 1) ∧
      !(joinsAt l.mask r.mask 4) ∧ !(joinsAt l.mask r.mask 8) then
    some ⟨l.a,l.b,min 3 (l.da+r.da),min 3 (l.db+r.db),l.ma+r.ma,l.mb+r.mb,
      l.mask ||| r.mask,l.marks+r.marks⟩
  else none

-- BEGIN SP CATALOGUE
private def catalogue : List Profile := [
  ⟨0,0,1,1,0,0,2,0⟩,
  ⟨0,0,1,1,0,0,24,1⟩,
  ⟨0,0,1,1,0,0,96,3⟩,
  ⟨0,0,1,1,0,0,112,2⟩,
  ⟨0,0,1,1,0,0,128,3⟩,
  ⟨0,0,1,1,0,0,136,3⟩,
  ⟨0,0,1,1,0,0,152,3⟩,
  ⟨0,0,1,1,0,0,176,3⟩,
  ⟨0,0,1,1,0,0,192,3⟩,
  ⟨0,0,1,1,0,0,200,2⟩,
  ⟨0,0,1,1,0,0,200,3⟩,
  ⟨0,0,1,1,0,0,224,2⟩,
  ⟨0,0,1,1,0,0,224,3⟩,
  ⟨0,0,1,1,0,0,240,3⟩,
  ⟨0,0,1,1,0,1,144,3⟩,
  ⟨0,0,1,1,0,1,200,3⟩,
  ⟨0,0,1,1,0,1,224,3⟩,
  ⟨0,0,1,1,1,0,144,3⟩,
  ⟨0,0,1,1,1,0,200,3⟩,
  ⟨0,0,1,1,1,0,224,3⟩,
  ⟨0,0,1,1,1,1,4,1⟩,
  ⟨0,0,1,1,1,1,8,2⟩,
  ⟨0,0,1,2,0,0,56,2⟩,
  ⟨0,0,1,2,0,0,100,3⟩,
  ⟨0,0,1,2,0,0,176,3⟩,
  ⟨0,0,1,2,0,0,196,3⟩,
  ⟨0,0,1,2,0,0,204,3⟩,
  ⟨0,0,1,2,0,0,216,3⟩,
  ⟨0,0,1,2,0,0,224,3⟩,
  ⟨0,0,1,2,0,0,228,2⟩,
  ⟨0,0,1,2,0,1,12,1⟩,
  ⟨0,0,1,2,0,1,48,3⟩,
  ⟨0,0,1,2,0,1,56,2⟩,
  ⟨0,0,1,2,0,1,112,2⟩,
  ⟨0,0,1,2,0,1,120,3⟩,
  ⟨0,0,1,2,0,1,176,3⟩,
  ⟨0,0,1,2,0,1,192,3⟩,
  ⟨0,0,1,2,0,1,216,3⟩,
  ⟨0,0,1,2,0,1,224,3⟩,
  ⟨0,0,1,2,0,1,228,3⟩,
  ⟨0,0,1,2,0,1,240,3⟩,
  ⟨0,0,1,2,1,0,200,3⟩,
  ⟨0,0,1,2,1,1,228,3⟩,
  ⟨0,0,1,3,0,0,204,3⟩,
  ⟨0,0,1,3,0,1,56,2⟩,
  ⟨0,0,1,3,0,1,100,3⟩,
  ⟨0,0,1,3,0,1,120,3⟩,
  ⟨0,0,1,3,0,1,176,3⟩,
  ⟨0,0,1,3,0,1,204,3⟩,
  ⟨0,0,1,3,0,1,216,3⟩,
  ⟨0,0,1,3,0,1,224,3⟩,
  ⟨0,0,1,3,0,1,228,2⟩,
  ⟨0,0,1,3,0,1,228,3⟩,
  ⟨0,0,1,3,0,1,240,3⟩,
  ⟨0,0,1,3,1,1,112,3⟩,
  ⟨0,0,1,3,1,1,200,3⟩,
  ⟨0,0,2,1,0,0,56,2⟩,
  ⟨0,0,2,1,0,0,100,3⟩,
  ⟨0,0,2,1,0,0,176,3⟩,
  ⟨0,0,2,1,0,0,196,3⟩,
  ⟨0,0,2,1,0,0,204,3⟩,
  ⟨0,0,2,1,0,0,216,3⟩,
  ⟨0,0,2,1,0,0,224,3⟩,
  ⟨0,0,2,1,0,0,228,2⟩,
  ⟨0,0,2,1,0,1,200,3⟩,
  ⟨0,0,2,1,1,0,12,1⟩,
  ⟨0,0,2,1,1,0,48,3⟩,
  ⟨0,0,2,1,1,0,56,2⟩,
  ⟨0,0,2,1,1,0,112,2⟩,
  ⟨0,0,2,1,1,0,120,3⟩,
  ⟨0,0,2,1,1,0,176,3⟩,
  ⟨0,0,2,1,1,0,192,3⟩,
  ⟨0,0,2,1,1,0,216,3⟩,
  ⟨0,0,2,1,1,0,224,3⟩,
  ⟨0,0,2,1,1,0,228,3⟩,
  ⟨0,0,2,1,1,0,240,3⟩,
  ⟨0,0,2,1,1,1,228,3⟩,
  ⟨0,0,2,2,0,0,98,3⟩,
  ⟨0,0,2,2,0,0,114,2⟩,
  ⟨0,0,2,2,0,0,216,3⟩,
  ⟨0,0,2,2,0,1,216,3⟩,
  ⟨0,0,2,2,0,1,236,3⟩,
  ⟨0,0,2,2,0,1,240,3⟩,
  ⟨0,0,2,2,1,0,216,3⟩,
  ⟨0,0,2,2,1,0,236,3⟩,
  ⟨0,0,2,2,1,0,240,3⟩,
  ⟨0,0,2,2,1,1,6,1⟩,
  ⟨0,0,2,2,1,1,24,3⟩,
  ⟨0,0,2,2,1,1,28,2⟩,
  ⟨0,0,2,2,1,1,56,2⟩,
  ⟨0,0,2,2,1,1,224,3⟩,
  ⟨0,0,2,2,1,1,240,3⟩,
  ⟨0,0,2,3,0,0,102,3⟩,
  ⟨0,0,2,3,0,1,28,2⟩,
  ⟨0,0,2,3,0,1,50,3⟩,
  ⟨0,0,2,3,0,1,102,3⟩,
  ⟨0,0,2,3,0,1,114,2⟩,
  ⟨0,0,2,3,1,1,60,3⟩,
  ⟨0,0,2,3,1,1,114,3⟩,
  ⟨0,0,2,3,1,1,120,3⟩,
  ⟨0,0,2,3,1,1,216,3⟩,
  ⟨0,0,2,3,1,1,236,3⟩,
  ⟨0,0,2,3,1,1,240,3⟩,
  ⟨0,0,3,1,0,0,204,3⟩,
  ⟨0,0,3,1,1,0,56,2⟩,
  ⟨0,0,3,1,1,0,100,3⟩,
  ⟨0,0,3,1,1,0,120,3⟩,
  ⟨0,0,3,1,1,0,176,3⟩,
  ⟨0,0,3,1,1,0,204,3⟩,
  ⟨0,0,3,1,1,0,216,3⟩,
  ⟨0,0,3,1,1,0,224,3⟩,
  ⟨0,0,3,1,1,0,228,2⟩,
  ⟨0,0,3,1,1,0,228,3⟩,
  ⟨0,0,3,1,1,0,240,3⟩,
  ⟨0,0,3,1,1,1,112,3⟩,
  ⟨0,0,3,1,1,1,200,3⟩,
  ⟨0,0,3,2,0,0,102,3⟩,
  ⟨0,0,3,2,1,0,28,2⟩,
  ⟨0,0,3,2,1,0,50,3⟩,
  ⟨0,0,3,2,1,0,102,3⟩,
  ⟨0,0,3,2,1,0,114,2⟩,
  ⟨0,0,3,2,1,1,60,3⟩,
  ⟨0,0,3,2,1,1,114,3⟩,
  ⟨0,0,3,2,1,1,120,3⟩,
  ⟨0,0,3,2,1,1,216,3⟩,
  ⟨0,0,3,2,1,1,236,3⟩,
  ⟨0,0,3,2,1,1,240,3⟩,
  ⟨0,1,1,1,0,0,112,2⟩,
  ⟨0,1,1,1,0,0,200,2⟩,
  ⟨0,1,1,1,1,0,2,0⟩,
  ⟨0,1,1,1,1,1,4,1⟩,
  ⟨0,1,1,2,0,0,228,2⟩,
  ⟨0,1,2,1,0,0,228,2⟩,
  ⟨0,1,2,2,1,0,114,2⟩,
  ⟨0,1,3,1,1,0,56,2⟩,
  ⟨0,1,3,1,1,0,228,2⟩,
  ⟨1,0,1,1,0,0,112,2⟩,
  ⟨1,0,1,1,0,0,200,2⟩,
  ⟨1,0,1,1,0,1,2,0⟩,
  ⟨1,0,1,1,1,1,4,1⟩,
  ⟨1,0,1,2,0,0,228,2⟩,
  ⟨1,0,1,3,0,1,56,2⟩,
  ⟨1,0,1,3,0,1,228,2⟩,
  ⟨1,0,2,1,0,0,228,2⟩,
  ⟨1,0,2,2,0,1,114,2⟩,
  ⟨1,1,1,1,1,1,2,0⟩]

private def bucket : Nat → List Profile
  | 5 => [⟨0,0,1,1,0,0,2,0⟩, ⟨0,0,1,1,0,0,24,1⟩, ⟨0,0,1,1,0,0,96,3⟩, ⟨0,0,1,1,0,0,112,2⟩, ⟨0,0,1,1,0,0,128,3⟩, ⟨0,0,1,1,0,0,136,3⟩, ⟨0,0,1,1,0,0,152,3⟩, ⟨0,0,1,1,0,0,176,3⟩, ⟨0,0,1,1,0,0,192,3⟩, ⟨0,0,1,1,0,0,200,2⟩, ⟨0,0,1,1,0,0,200,3⟩, ⟨0,0,1,1,0,0,224,2⟩, ⟨0,0,1,1,0,0,224,3⟩, ⟨0,0,1,1,0,0,240,3⟩, ⟨0,0,1,1,0,1,144,3⟩, ⟨0,0,1,1,0,1,200,3⟩, ⟨0,0,1,1,0,1,224,3⟩, ⟨0,0,1,1,1,0,144,3⟩, ⟨0,0,1,1,1,0,200,3⟩, ⟨0,0,1,1,1,0,224,3⟩, ⟨0,0,1,1,1,1,4,1⟩, ⟨0,0,1,1,1,1,8,2⟩]
  | 6 => [⟨0,0,1,2,0,0,56,2⟩, ⟨0,0,1,2,0,0,100,3⟩, ⟨0,0,1,2,0,0,176,3⟩, ⟨0,0,1,2,0,0,196,3⟩, ⟨0,0,1,2,0,0,204,3⟩, ⟨0,0,1,2,0,0,216,3⟩, ⟨0,0,1,2,0,0,224,3⟩, ⟨0,0,1,2,0,0,228,2⟩, ⟨0,0,1,2,0,1,12,1⟩, ⟨0,0,1,2,0,1,48,3⟩, ⟨0,0,1,2,0,1,56,2⟩, ⟨0,0,1,2,0,1,112,2⟩, ⟨0,0,1,2,0,1,120,3⟩, ⟨0,0,1,2,0,1,176,3⟩, ⟨0,0,1,2,0,1,192,3⟩, ⟨0,0,1,2,0,1,216,3⟩, ⟨0,0,1,2,0,1,224,3⟩, ⟨0,0,1,2,0,1,228,3⟩, ⟨0,0,1,2,0,1,240,3⟩, ⟨0,0,1,2,1,0,200,3⟩, ⟨0,0,1,2,1,1,228,3⟩]
  | 7 => [⟨0,0,1,3,0,0,204,3⟩, ⟨0,0,1,3,0,1,56,2⟩, ⟨0,0,1,3,0,1,100,3⟩, ⟨0,0,1,3,0,1,120,3⟩, ⟨0,0,1,3,0,1,176,3⟩, ⟨0,0,1,3,0,1,204,3⟩, ⟨0,0,1,3,0,1,216,3⟩, ⟨0,0,1,3,0,1,224,3⟩, ⟨0,0,1,3,0,1,228,2⟩, ⟨0,0,1,3,0,1,228,3⟩, ⟨0,0,1,3,0,1,240,3⟩, ⟨0,0,1,3,1,1,112,3⟩, ⟨0,0,1,3,1,1,200,3⟩]
  | 9 => [⟨0,0,2,1,0,0,56,2⟩, ⟨0,0,2,1,0,0,100,3⟩, ⟨0,0,2,1,0,0,176,3⟩, ⟨0,0,2,1,0,0,196,3⟩, ⟨0,0,2,1,0,0,204,3⟩, ⟨0,0,2,1,0,0,216,3⟩, ⟨0,0,2,1,0,0,224,3⟩, ⟨0,0,2,1,0,0,228,2⟩, ⟨0,0,2,1,0,1,200,3⟩, ⟨0,0,2,1,1,0,12,1⟩, ⟨0,0,2,1,1,0,48,3⟩, ⟨0,0,2,1,1,0,56,2⟩, ⟨0,0,2,1,1,0,112,2⟩, ⟨0,0,2,1,1,0,120,3⟩, ⟨0,0,2,1,1,0,176,3⟩, ⟨0,0,2,1,1,0,192,3⟩, ⟨0,0,2,1,1,0,216,3⟩, ⟨0,0,2,1,1,0,224,3⟩, ⟨0,0,2,1,1,0,228,3⟩, ⟨0,0,2,1,1,0,240,3⟩, ⟨0,0,2,1,1,1,228,3⟩]
  | 10 => [⟨0,0,2,2,0,0,98,3⟩, ⟨0,0,2,2,0,0,114,2⟩, ⟨0,0,2,2,0,0,216,3⟩, ⟨0,0,2,2,0,1,216,3⟩, ⟨0,0,2,2,0,1,236,3⟩, ⟨0,0,2,2,0,1,240,3⟩, ⟨0,0,2,2,1,0,216,3⟩, ⟨0,0,2,2,1,0,236,3⟩, ⟨0,0,2,2,1,0,240,3⟩, ⟨0,0,2,2,1,1,6,1⟩, ⟨0,0,2,2,1,1,24,3⟩, ⟨0,0,2,2,1,1,28,2⟩, ⟨0,0,2,2,1,1,56,2⟩, ⟨0,0,2,2,1,1,224,3⟩, ⟨0,0,2,2,1,1,240,3⟩]
  | 11 => [⟨0,0,2,3,0,0,102,3⟩, ⟨0,0,2,3,0,1,28,2⟩, ⟨0,0,2,3,0,1,50,3⟩, ⟨0,0,2,3,0,1,102,3⟩, ⟨0,0,2,3,0,1,114,2⟩, ⟨0,0,2,3,1,1,60,3⟩, ⟨0,0,2,3,1,1,114,3⟩, ⟨0,0,2,3,1,1,120,3⟩, ⟨0,0,2,3,1,1,216,3⟩, ⟨0,0,2,3,1,1,236,3⟩, ⟨0,0,2,3,1,1,240,3⟩]
  | 13 => [⟨0,0,3,1,0,0,204,3⟩, ⟨0,0,3,1,1,0,56,2⟩, ⟨0,0,3,1,1,0,100,3⟩, ⟨0,0,3,1,1,0,120,3⟩, ⟨0,0,3,1,1,0,176,3⟩, ⟨0,0,3,1,1,0,204,3⟩, ⟨0,0,3,1,1,0,216,3⟩, ⟨0,0,3,1,1,0,224,3⟩, ⟨0,0,3,1,1,0,228,2⟩, ⟨0,0,3,1,1,0,228,3⟩, ⟨0,0,3,1,1,0,240,3⟩, ⟨0,0,3,1,1,1,112,3⟩, ⟨0,0,3,1,1,1,200,3⟩]
  | 14 => [⟨0,0,3,2,0,0,102,3⟩, ⟨0,0,3,2,1,0,28,2⟩, ⟨0,0,3,2,1,0,50,3⟩, ⟨0,0,3,2,1,0,102,3⟩, ⟨0,0,3,2,1,0,114,2⟩, ⟨0,0,3,2,1,1,60,3⟩, ⟨0,0,3,2,1,1,114,3⟩, ⟨0,0,3,2,1,1,120,3⟩, ⟨0,0,3,2,1,1,216,3⟩, ⟨0,0,3,2,1,1,236,3⟩, ⟨0,0,3,2,1,1,240,3⟩]
  | 21 => [⟨0,1,1,1,0,0,112,2⟩, ⟨0,1,1,1,0,0,200,2⟩, ⟨0,1,1,1,1,0,2,0⟩, ⟨0,1,1,1,1,1,4,1⟩]
  | 22 => [⟨0,1,1,2,0,0,228,2⟩]
  | 25 => [⟨0,1,2,1,0,0,228,2⟩]
  | 26 => [⟨0,1,2,2,1,0,114,2⟩]
  | 29 => [⟨0,1,3,1,1,0,56,2⟩, ⟨0,1,3,1,1,0,228,2⟩]
  | 37 => [⟨1,0,1,1,0,0,112,2⟩, ⟨1,0,1,1,0,0,200,2⟩, ⟨1,0,1,1,0,1,2,0⟩, ⟨1,0,1,1,1,1,4,1⟩]
  | 38 => [⟨1,0,1,2,0,0,228,2⟩]
  | 39 => [⟨1,0,1,3,0,1,56,2⟩, ⟨1,0,1,3,0,1,228,2⟩]
  | 41 => [⟨1,0,2,1,0,0,228,2⟩]
  | 42 => [⟨1,0,2,2,0,1,114,2⟩]
  | 53 => [⟨1,1,1,1,1,1,2,0⟩]
  | _ => []

private def member (p : Profile) : Bool :=
  (bucket (((p.a*2+p.b)*4+p.da)*4+p.db)).contains p

private theorem member_sound (p : Profile) (h : member p = true) : p ∈ catalogue := by
  have allBuckets : ∀ i : Fin 64, (bucket i.val).all catalogue.contains = true := by decide
  let k := ((p.a*2+p.b)*4+p.da)*4+p.db
  have hp : p ∈ bucket k := List.contains_iff_mem.mp h
  by_cases hk : k < 64
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp (allBuckets ⟨k,hk⟩) p hp)
  · have empty : bucket k = [] := by
      have he : k = (k-64)+64 := by omega
      rw [he]
      rfl
    simp [empty] at hp

private def row (p : Profile) : Bool :=
  catalogue.all fun q => (series p q).all member && (parallel p q).all member

private theorem row0 : row ⟨0,0,1,1,0,0,2,0⟩ = true := by decide
private theorem row1 : row ⟨0,0,1,1,0,0,24,1⟩ = true := by decide
private theorem row2 : row ⟨0,0,1,1,0,0,96,3⟩ = true := by decide
private theorem row3 : row ⟨0,0,1,1,0,0,112,2⟩ = true := by decide
private theorem row4 : row ⟨0,0,1,1,0,0,128,3⟩ = true := by decide
private theorem row5 : row ⟨0,0,1,1,0,0,136,3⟩ = true := by decide
private theorem row6 : row ⟨0,0,1,1,0,0,152,3⟩ = true := by decide
private theorem row7 : row ⟨0,0,1,1,0,0,176,3⟩ = true := by decide
private theorem row8 : row ⟨0,0,1,1,0,0,192,3⟩ = true := by decide
private theorem row9 : row ⟨0,0,1,1,0,0,200,2⟩ = true := by decide
private theorem row10 : row ⟨0,0,1,1,0,0,200,3⟩ = true := by decide
private theorem row11 : row ⟨0,0,1,1,0,0,224,2⟩ = true := by decide
private theorem row12 : row ⟨0,0,1,1,0,0,224,3⟩ = true := by decide
private theorem row13 : row ⟨0,0,1,1,0,0,240,3⟩ = true := by decide
private theorem row14 : row ⟨0,0,1,1,0,1,144,3⟩ = true := by decide
private theorem row15 : row ⟨0,0,1,1,0,1,200,3⟩ = true := by decide
private theorem row16 : row ⟨0,0,1,1,0,1,224,3⟩ = true := by decide
private theorem row17 : row ⟨0,0,1,1,1,0,144,3⟩ = true := by decide
private theorem row18 : row ⟨0,0,1,1,1,0,200,3⟩ = true := by decide
private theorem row19 : row ⟨0,0,1,1,1,0,224,3⟩ = true := by decide
private theorem row20 : row ⟨0,0,1,1,1,1,4,1⟩ = true := by decide
private theorem row21 : row ⟨0,0,1,1,1,1,8,2⟩ = true := by decide
private theorem row22 : row ⟨0,0,1,2,0,0,56,2⟩ = true := by decide
private theorem row23 : row ⟨0,0,1,2,0,0,100,3⟩ = true := by decide
private theorem row24 : row ⟨0,0,1,2,0,0,176,3⟩ = true := by decide
private theorem row25 : row ⟨0,0,1,2,0,0,196,3⟩ = true := by decide
private theorem row26 : row ⟨0,0,1,2,0,0,204,3⟩ = true := by decide
private theorem row27 : row ⟨0,0,1,2,0,0,216,3⟩ = true := by decide
private theorem row28 : row ⟨0,0,1,2,0,0,224,3⟩ = true := by decide
private theorem row29 : row ⟨0,0,1,2,0,0,228,2⟩ = true := by decide
private theorem row30 : row ⟨0,0,1,2,0,1,12,1⟩ = true := by decide
private theorem row31 : row ⟨0,0,1,2,0,1,48,3⟩ = true := by decide
private theorem row32 : row ⟨0,0,1,2,0,1,56,2⟩ = true := by decide
private theorem row33 : row ⟨0,0,1,2,0,1,112,2⟩ = true := by decide
private theorem row34 : row ⟨0,0,1,2,0,1,120,3⟩ = true := by decide
private theorem row35 : row ⟨0,0,1,2,0,1,176,3⟩ = true := by decide
private theorem row36 : row ⟨0,0,1,2,0,1,192,3⟩ = true := by decide
private theorem row37 : row ⟨0,0,1,2,0,1,216,3⟩ = true := by decide
private theorem row38 : row ⟨0,0,1,2,0,1,224,3⟩ = true := by decide
private theorem row39 : row ⟨0,0,1,2,0,1,228,3⟩ = true := by decide
private theorem row40 : row ⟨0,0,1,2,0,1,240,3⟩ = true := by decide
private theorem row41 : row ⟨0,0,1,2,1,0,200,3⟩ = true := by decide
private theorem row42 : row ⟨0,0,1,2,1,1,228,3⟩ = true := by decide
private theorem row43 : row ⟨0,0,1,3,0,0,204,3⟩ = true := by decide
private theorem row44 : row ⟨0,0,1,3,0,1,56,2⟩ = true := by decide
private theorem row45 : row ⟨0,0,1,3,0,1,100,3⟩ = true := by decide
private theorem row46 : row ⟨0,0,1,3,0,1,120,3⟩ = true := by decide
private theorem row47 : row ⟨0,0,1,3,0,1,176,3⟩ = true := by decide
private theorem row48 : row ⟨0,0,1,3,0,1,204,3⟩ = true := by decide
private theorem row49 : row ⟨0,0,1,3,0,1,216,3⟩ = true := by decide
private theorem row50 : row ⟨0,0,1,3,0,1,224,3⟩ = true := by decide
private theorem row51 : row ⟨0,0,1,3,0,1,228,2⟩ = true := by decide
private theorem row52 : row ⟨0,0,1,3,0,1,228,3⟩ = true := by decide
private theorem row53 : row ⟨0,0,1,3,0,1,240,3⟩ = true := by decide
private theorem row54 : row ⟨0,0,1,3,1,1,112,3⟩ = true := by decide
private theorem row55 : row ⟨0,0,1,3,1,1,200,3⟩ = true := by decide
private theorem row56 : row ⟨0,0,2,1,0,0,56,2⟩ = true := by decide
private theorem row57 : row ⟨0,0,2,1,0,0,100,3⟩ = true := by decide
private theorem row58 : row ⟨0,0,2,1,0,0,176,3⟩ = true := by decide
private theorem row59 : row ⟨0,0,2,1,0,0,196,3⟩ = true := by decide
private theorem row60 : row ⟨0,0,2,1,0,0,204,3⟩ = true := by decide
private theorem row61 : row ⟨0,0,2,1,0,0,216,3⟩ = true := by decide
private theorem row62 : row ⟨0,0,2,1,0,0,224,3⟩ = true := by decide
private theorem row63 : row ⟨0,0,2,1,0,0,228,2⟩ = true := by decide
private theorem row64 : row ⟨0,0,2,1,0,1,200,3⟩ = true := by decide
private theorem row65 : row ⟨0,0,2,1,1,0,12,1⟩ = true := by decide
private theorem row66 : row ⟨0,0,2,1,1,0,48,3⟩ = true := by decide
private theorem row67 : row ⟨0,0,2,1,1,0,56,2⟩ = true := by decide
private theorem row68 : row ⟨0,0,2,1,1,0,112,2⟩ = true := by decide
private theorem row69 : row ⟨0,0,2,1,1,0,120,3⟩ = true := by decide
private theorem row70 : row ⟨0,0,2,1,1,0,176,3⟩ = true := by decide
private theorem row71 : row ⟨0,0,2,1,1,0,192,3⟩ = true := by decide
private theorem row72 : row ⟨0,0,2,1,1,0,216,3⟩ = true := by decide
private theorem row73 : row ⟨0,0,2,1,1,0,224,3⟩ = true := by decide
private theorem row74 : row ⟨0,0,2,1,1,0,228,3⟩ = true := by decide
private theorem row75 : row ⟨0,0,2,1,1,0,240,3⟩ = true := by decide
private theorem row76 : row ⟨0,0,2,1,1,1,228,3⟩ = true := by decide
private theorem row77 : row ⟨0,0,2,2,0,0,98,3⟩ = true := by decide
private theorem row78 : row ⟨0,0,2,2,0,0,114,2⟩ = true := by decide
private theorem row79 : row ⟨0,0,2,2,0,0,216,3⟩ = true := by decide
private theorem row80 : row ⟨0,0,2,2,0,1,216,3⟩ = true := by decide
private theorem row81 : row ⟨0,0,2,2,0,1,236,3⟩ = true := by decide
private theorem row82 : row ⟨0,0,2,2,0,1,240,3⟩ = true := by decide
private theorem row83 : row ⟨0,0,2,2,1,0,216,3⟩ = true := by decide
private theorem row84 : row ⟨0,0,2,2,1,0,236,3⟩ = true := by decide
private theorem row85 : row ⟨0,0,2,2,1,0,240,3⟩ = true := by decide
private theorem row86 : row ⟨0,0,2,2,1,1,6,1⟩ = true := by decide
private theorem row87 : row ⟨0,0,2,2,1,1,24,3⟩ = true := by decide
private theorem row88 : row ⟨0,0,2,2,1,1,28,2⟩ = true := by decide
private theorem row89 : row ⟨0,0,2,2,1,1,56,2⟩ = true := by decide
private theorem row90 : row ⟨0,0,2,2,1,1,224,3⟩ = true := by decide
private theorem row91 : row ⟨0,0,2,2,1,1,240,3⟩ = true := by decide
private theorem row92 : row ⟨0,0,2,3,0,0,102,3⟩ = true := by decide
private theorem row93 : row ⟨0,0,2,3,0,1,28,2⟩ = true := by decide
private theorem row94 : row ⟨0,0,2,3,0,1,50,3⟩ = true := by decide
private theorem row95 : row ⟨0,0,2,3,0,1,102,3⟩ = true := by decide
private theorem row96 : row ⟨0,0,2,3,0,1,114,2⟩ = true := by decide
private theorem row97 : row ⟨0,0,2,3,1,1,60,3⟩ = true := by decide
private theorem row98 : row ⟨0,0,2,3,1,1,114,3⟩ = true := by decide
private theorem row99 : row ⟨0,0,2,3,1,1,120,3⟩ = true := by decide
private theorem row100 : row ⟨0,0,2,3,1,1,216,3⟩ = true := by decide
private theorem row101 : row ⟨0,0,2,3,1,1,236,3⟩ = true := by decide
private theorem row102 : row ⟨0,0,2,3,1,1,240,3⟩ = true := by decide
private theorem row103 : row ⟨0,0,3,1,0,0,204,3⟩ = true := by decide
private theorem row104 : row ⟨0,0,3,1,1,0,56,2⟩ = true := by decide
private theorem row105 : row ⟨0,0,3,1,1,0,100,3⟩ = true := by decide
private theorem row106 : row ⟨0,0,3,1,1,0,120,3⟩ = true := by decide
private theorem row107 : row ⟨0,0,3,1,1,0,176,3⟩ = true := by decide
private theorem row108 : row ⟨0,0,3,1,1,0,204,3⟩ = true := by decide
private theorem row109 : row ⟨0,0,3,1,1,0,216,3⟩ = true := by decide
private theorem row110 : row ⟨0,0,3,1,1,0,224,3⟩ = true := by decide
private theorem row111 : row ⟨0,0,3,1,1,0,228,2⟩ = true := by decide
private theorem row112 : row ⟨0,0,3,1,1,0,228,3⟩ = true := by decide
private theorem row113 : row ⟨0,0,3,1,1,0,240,3⟩ = true := by decide
private theorem row114 : row ⟨0,0,3,1,1,1,112,3⟩ = true := by decide
private theorem row115 : row ⟨0,0,3,1,1,1,200,3⟩ = true := by decide
private theorem row116 : row ⟨0,0,3,2,0,0,102,3⟩ = true := by decide
private theorem row117 : row ⟨0,0,3,2,1,0,28,2⟩ = true := by decide
private theorem row118 : row ⟨0,0,3,2,1,0,50,3⟩ = true := by decide
private theorem row119 : row ⟨0,0,3,2,1,0,102,3⟩ = true := by decide
private theorem row120 : row ⟨0,0,3,2,1,0,114,2⟩ = true := by decide
private theorem row121 : row ⟨0,0,3,2,1,1,60,3⟩ = true := by decide
private theorem row122 : row ⟨0,0,3,2,1,1,114,3⟩ = true := by decide
private theorem row123 : row ⟨0,0,3,2,1,1,120,3⟩ = true := by decide
private theorem row124 : row ⟨0,0,3,2,1,1,216,3⟩ = true := by decide
private theorem row125 : row ⟨0,0,3,2,1,1,236,3⟩ = true := by decide
private theorem row126 : row ⟨0,0,3,2,1,1,240,3⟩ = true := by decide
private theorem row127 : row ⟨0,1,1,1,0,0,112,2⟩ = true := by decide
private theorem row128 : row ⟨0,1,1,1,0,0,200,2⟩ = true := by decide
private theorem row129 : row ⟨0,1,1,1,1,0,2,0⟩ = true := by decide
private theorem row130 : row ⟨0,1,1,1,1,1,4,1⟩ = true := by decide
private theorem row131 : row ⟨0,1,1,2,0,0,228,2⟩ = true := by decide
private theorem row132 : row ⟨0,1,2,1,0,0,228,2⟩ = true := by decide
private theorem row133 : row ⟨0,1,2,2,1,0,114,2⟩ = true := by decide
private theorem row134 : row ⟨0,1,3,1,1,0,56,2⟩ = true := by decide
private theorem row135 : row ⟨0,1,3,1,1,0,228,2⟩ = true := by decide
private theorem row136 : row ⟨1,0,1,1,0,0,112,2⟩ = true := by decide
private theorem row137 : row ⟨1,0,1,1,0,0,200,2⟩ = true := by decide
private theorem row138 : row ⟨1,0,1,1,0,1,2,0⟩ = true := by decide
private theorem row139 : row ⟨1,0,1,1,1,1,4,1⟩ = true := by decide
private theorem row140 : row ⟨1,0,1,2,0,0,228,2⟩ = true := by decide
private theorem row141 : row ⟨1,0,1,3,0,1,56,2⟩ = true := by decide
private theorem row142 : row ⟨1,0,1,3,0,1,228,2⟩ = true := by decide
private theorem row143 : row ⟨1,0,2,1,0,0,228,2⟩ = true := by decide
private theorem row144 : row ⟨1,0,2,2,0,1,114,2⟩ = true := by decide
private theorem row145 : row ⟨1,1,1,1,1,1,2,0⟩ = true := by decide

private theorem closed : catalogue.all row = true := by
  simp only [catalogue, List.all_cons, List.all_nil, Bool.true_and,
    row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111, row112, row113, row114, row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125, row126, row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, row137, row138, row139, row140, row141, row142, row143, row144, row145]

private theorem noComplete : catalogue.all (fun p => decide
    (¬(3 ≤ p.da+p.a ∧ 3 ≤ p.db+p.b))) = true := by decide

private theorem leafMarkCount : catalogue.all (fun p => decide
    (2 ≤ p.da → 3 ≤ p.db+p.b → 2 ≤ p.marks+p.b)) = true := by decide
-- END SP CATALOGUE

/-- A piece of an edge-rooted series/parallel decomposition. Positive spectrum bits
carry ordinary simple paths in the ambient graph, with their interiors in the piece. -/
structure Piece {n : Nat} (H : SimpleGraphFin n) where
  a : Fin n
  b : Fin n
  na : List (Fin n)
  nb : List (Fin n)
  interior : List (Fin n)
  mask : Nat
  distinct : (a::b::interior).Nodup
  na_nd : na.Nodup
  nb_nd : nb.Nodup
  adjA : ∀ z ∈ na, H.adj a z = true
  adjB : ∀ z ∈ nb, H.adj b z = true
  path : ∀ k, mask.testBit k = true →
    ∃ P : BoundedPath H a b k, ∀ i, 0 < i → i < k → P.vertex i ∈ interior

/-- The lists specify actual local incidences. At a series join, the old pole
becomes interior and all its incident edges must have been accounted for. -/
inductive Decomposition {n : Nat} (H : SimpleGraphFin n) : Piece H → Prop where
  | edge (p : Piece H) (inc : p.na=[p.b] ∧ p.nb=[p.a] ∧ p.interior=[] ∧ p.mask=2) :
      Decomposition H p
  | series (p l r : Piece H) (left : Decomposition H l) (right : Decomposition H r)
      (term : p.a=l.a ∧ p.b=r.b ∧ l.b=r.a)
      (inc : p.na=l.na ∧ p.nb=r.nb ∧ p.interior=l.interior++r.interior++[l.b])
      (allJoint : ∀ z, H.adj l.b z = true → z ∈ l.nb++r.na)
      (separate : (l.nb++r.na).Nodup) (route : p.mask=seriesMask l.mask r.mask) :
      Decomposition H p
  | parallel (p l r : Piece H) (left : Decomposition H l) (right : Decomposition H r)
      (term : p.a=l.a ∧ p.b=l.b ∧ l.a=r.a ∧ l.b=r.b)
      (inc : p.na=l.na++r.na ∧ p.nb=l.nb++r.nb ∧ p.interior=l.interior++r.interior)
      (single : ¬(l.mask.testBit 1 = true ∧ r.mask.testBit 1 = true))
      (route : p.mask=l.mask ||| r.mask) : Decomposition H p

private def stats {n} {H : SimpleGraphFin n} (S : List (Fin n)) (p : Piece H) : Profile :=
  ⟨(S.contains p.a).toNat,(S.contains p.b).toNat,min 3 p.na.length,min 3 p.nb.length,
   p.na.countP S.contains,p.nb.countP S.contains,p.mask,p.interior.countP S.contains⟩

private theorem mark_cons {n} (S xs : List (Fin n)) (z : Fin n) :
    (z::xs).countP S.contains = xs.countP S.contains + (S.contains z).toNat := by
  simp only [List.countP_cons]
  cases S.contains z <;> rfl

private theorem total_marks {n} {H : SimpleGraphFin n} (S : List (Fin n)) (p : Piece H) :
    (stats S p).marks+(stats S p).a+(stats S p).b ≤ S.length := by
  let vs := p.a::p.b::p.interior
  have nd : (vs.filter S.contains).Nodup := p.distinct.filter _
  have sub : vs.filter S.contains ⊆ S := fun {_} hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2
  have h := nd.length_le_of_subset sub
  rw [←List.countP_eq_length_filter] at h
  change (p.a::p.b::p.interior).countP S.contains ≤ S.length at h
  rw [mark_cons,mark_cons] at h
  dsimp only [stats]
  omega

/-- A simple two-edge path joining distinct marked vertices. -/
def TwoEdgePortPath {n} (H : SimpleGraphFin n) (S : List (Fin n)) : Prop :=
  ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ Nonempty (BoundedPath H a b 2)

theorem TwoEdgePortPath.dyadic {n H} {S : List (Fin n)} (p : TwoEdgePortPath H S) :
    HasDyadicPortPath H S := by
  obtain ⟨a,b,ne,ha,hb,path⟩ := p
  exact ⟨2,2,a,b,by decide,rfl,ne,ha,hb,path⟩

private theorem count_marked_neighbors {n} {H : SimpleGraphFin n} {S : List (Fin n)}
    (avoid : ¬TwoEdgePortPath H S) (v : Fin n) (xs : List (Fin n)) (nd : xs.Nodup)
    (adj : ∀ z ∈ xs, H.adj v z = true) : xs.countP S.contains ≤ 1 := by
  rw [List.countP_eq_length_filter]
  let T := xs.filter S.contains
  apply Nat.le_of_not_gt
  intro hi
  change 1 < T.length at hi
  let a := T[0]'(by omega)
  let b := T[1]'hi
  have prop (z) (hz : z ∈ T) : z ∈ S ∧ H.adj v z = true := by
    obtain ⟨mem,mark⟩ := List.mem_filter.mp hz
    exact ⟨List.contains_iff_mem.mp mark,adj z mem⟩
  have pa := prop a (List.getElem_mem ..)
  have pb := prop b (List.getElem_mem ..)
  have tn : T.Nodup := nd.filter _
  have ne : a ≠ b := fun eq => (by decide : (0:Nat) ≠ 1) (tn.getElem_inj.mp eq)
  exact avoid ⟨a,b,ne,pa.1,pb.1,⟨CactusPorts.via_neighbor ((H.symm _ _).trans pa.2) pb.2 ne⟩⟩

private theorem absentJoin {n k} {H : SimpleGraphFin n} (l r : Piece H)
    (a : l.a=r.a) (b : l.b=r.b) (dis : ∀ x ∈ l.interior, ∀ y ∈ r.interior, x≠y)
    (hk : 3 ≤ k) (none : ¬H.HasCycleOfLen k) : joinsAt l.mask r.mask k = false := by
  apply Bool.eq_false_iff.mpr
  intro c
  obtain ⟨i,hi,good⟩ := List.any_eq_true.mp c
  have h := List.mem_range.mp hi
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨P,pi⟩ := l.path (i+1) u
  have q := r.path (k-(i+1)) v
  rw [←a,←b] at q
  obtain ⟨Q,qi⟩ := q
  have sep : InternallyDisjoint P Q := by
    intro j t jp jh tp th
    apply dis _ (pi _ jp jh) _
    exact qi _ tp th
  have eq : (i+1)+(k-(i+1)) = k := by omega
  exact none (eq ▸ cycle_of_disjoint_paths P Q sep (by omega) (by omega) (by omega))

private theorem series_member {l r p : Profile} (hl : l ∈ catalogue) (hr : r ∈ catalogue)
    (h : series l r = some p) : p ∈ catalogue := by
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp closed l hl) r hr)).1
  rw [h] at ok
  exact member_sound p ok

private theorem parallel_member {l r p : Profile} (hl : l ∈ catalogue) (hr : r ∈ catalogue)
    (h : parallel l r = some p) : p ∈ catalogue := by
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp closed l hl) r hr)).2
  rw [h] at ok
  exact member_sound p ok

private theorem classified {n} {H : SimpleGraphFin n} {S : List (Fin n)} (len : S.length ≤ 3)
    (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8) (avoid : ¬TwoEdgePortPath H S)
    {p : Piece H} (D : Decomposition H p) : stats S p ∈ catalogue := by
  induction D with
  | edge p inc =>
    obtain ⟨na,nb,inside,mask⟩ := inc
    simp only [stats,na,nb,inside,mask,List.countP_cons,List.countP_nil,List.length_singleton]
    cases S.contains p.a <;> cases S.contains p.b <;> decide
  | series p l r _ _ term inc cover separate route il ir =>
    apply series_member il ir
    obtain ⟨a,b,mid⟩ := term
    obtain ⟨na,nb,ins⟩ := inc
    have nt := Nat.le_trans (total_marks S p) len
    simp only [stats,ins,a,b,List.countP_append,mark_cons,List.countP_nil,Nat.zero_add] at nt
    have adj (z) (hz : z ∈ l.nb++r.na) : H.adj l.b z = true := by
      rcases List.mem_append.mp hz with hz|hz
      · exact l.adjB z hz
      · exact mid ▸ r.adjA z hz
    have mn := count_marked_neighbors avoid l.b _ separate adj
    rw [List.countP_append] at mn
    have dg := CactusPorts.degree_le_of_neighbor_subset H l.b _ cover
    rw [List.length_append] at dg
    have bd := boundary l.b
    have deg : 3 ≤ min 3 l.nb.length + min 3 r.na.length + (S.contains l.b).toNat := by omega
    dsimp only [series,stats]
    rw [←mid]
    have total : l.interior.countP S.contains + r.interior.countP S.contains +
        (S.contains l.b).toNat + (S.contains l.a).toNat + (S.contains r.b).toNat ≤ 3 := by
      omega
    rw [ite_eq_left ⟨rfl,total,mn,deg⟩]
    simp only [na,nb,ins,a,b,route,List.countP_append,mark_cons,List.countP_nil,Nat.zero_add]
  | parallel p l r _ _ term inc single route il ir =>
    apply parallel_member il ir
    obtain ⟨a,b,aa,bb⟩ := term
    obtain ⟨na,nb,ins⟩ := inc
    have nt := Nat.le_trans (total_marks S p) len
    simp only [stats,ins,a,b,List.countP_append] at nt
    have atA := count_marked_neighbors avoid p.a _ p.na_nd p.adjA
    have atB := count_marked_neighbors avoid p.b _ p.nb_nd p.adjB
    rw [na,List.countP_append] at atA
    rw [nb,List.countP_append] at atB
    have ndup := (List.nodup_cons.mp (List.nodup_cons.mp p.distinct).2).2
    rw [ins] at ndup
    have dis := (List.nodup_append.mp ndup).2.2
    have ax := absentJoin l r aa bb dis (by decide : 3≤4) h4
    have bx := absentJoin l r aa bb dis (by decide : 3≤8) h8
    dsimp only [parallel,stats]
    have total : (S.contains l.a).toNat + (S.contains l.b).toNat +
        l.interior.countP S.contains + r.interior.countP S.contains ≤ 3 := by omega
    have nod : (!(l.mask.testBit 1 && r.mask.testBit 1)) = true := by
      cases u : l.mask.testBit 1 <;> cases v : r.mask.testBit 1 <;> simp_all
    rw [ite_eq_left ⟨congrArg (fun z => (S.contains z).toNat) aa,
      congrArg (fun z => (S.contains z).toNat) bb,total,atA,atB,nod,by simp [ax],by simp [bx]⟩]
    simp only [na,nb,ins,a,b,route,List.countP_append,List.length_append]
    congr 2 <;> omega

/-- A completed two-terminal network with at most three marked ports always has a
dyadic port path if it avoids squares and octagons and has the boundary degrees. -/
theorem two_edge_port_path {n} {H : SimpleGraphFin n} {S : List (Fin n)} (len : S.length ≤ 3)
    (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8) {p : Piece H} (D : Decomposition H p)
    (da : H.degree p.a ≤ p.na.length) (db : H.degree p.b ≤ p.nb.length) :
    TwoEdgePortPath H S := by
  apply Classical.byContradiction
  intro avoid
  have haveState := classified len boundary h4 h8 avoid D
  have no := of_decide_eq_true (List.all_eq_true.mp noComplete _ haveState)
  have ha := boundary p.a
  have hb := boundary p.b
  apply no
  dsimp [stats]
  omega

theorem port_path {n} {H : SimpleGraphFin n} {S : List (Fin n)} (len : S.length ≤ 3)
    (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8) {p : Piece H} (D : Decomposition H p)
    (da : H.degree p.a ≤ p.na.length) (db : H.degree p.b ≤ p.nb.length) :
    HasDyadicPortPath H S := (two_edge_port_path len boundary h4 h8 D da db).dyadic

/-- A pendant block under the same avoidance assumptions must contribute at least
two marked vertices other than its unique outside attachment, the first pole. -/
theorem two_marks_off_attachment_of_no_two {n} {H : SimpleGraphFin n} {S : List (Fin n)}
    (len : S.length ≤ 3) (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8) (avoid : ¬TwoEdgePortPath H S)
    {p : Piece H} (D : Decomposition H p) (first : 2 ≤ p.na.length)
    (second : H.degree p.b ≤ p.nb.length) : 2 ≤ (p.b::p.interior).countP S.contains := by
  have hs := classified len boundary h4 h8 avoid D
  have h := of_decide_eq_true (List.all_eq_true.mp leafMarkCount _ hs)
  have hb := boundary p.b
  dsimp [stats] at h
  have hh := h (by omega) (by omega)
  rwa [mark_cons]

theorem two_marks_off_attachment {n} {H : SimpleGraphFin n} {S : List (Fin n)}
    (len : S.length ≤ 3) (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8) (avoid : ¬HasDyadicPortPath H S)
    {p : Piece H} (D : Decomposition H p) (first : 2 ≤ p.na.length)
    (second : H.degree p.b ≤ p.nb.length) : 2 ≤ (p.b::p.interior).countP S.contains :=
  two_marks_off_attachment_of_no_two len boundary h4 h8 (fun path => avoid path.dyadic) D first second

end SeriesParallelPorts


/-! ## Algebraic size and parity at the root -/

/-- Remove vertex zero from a spanning edge selection, retaining the original labels. -/
def rootRestriction {m} (Y : SimpleGraphFin (m+1)) : SimpleGraphFin m where
  adj i j := Y.adj i.succ j.succ
  symm i j := Y.symm i.succ j.succ
  loopless i := Y.loopless i.succ

def selectedPorts {m} (Y : SimpleGraphFin (m+1)) : List (Fin m) :=
  (List.finRange m).filter fun i => Y.adj 0 i.succ

private theorem root_degree_count {m} (Y : SimpleGraphFin (m+1)) :
    Y.degree 0 = (List.finRange m).countP (fun i => Y.adj 0 i.succ) := by
  simp [SimpleGraphFin.degree, List.finRange_succ, List.countP_map, Y.loopless, Function.comp_def]

theorem selectedPorts_length {m} (Y : SimpleGraphFin (m+1)) :
    (selectedPorts Y).length = Y.degree 0 := by
  rw [root_degree_count, List.countP_eq_length_filter]
  rfl

theorem degree_rootRestriction {m} (Y : SimpleGraphFin (m+1)) (u : Fin m) :
    (rootRestriction Y).degree u + (Y.adj 0 u.succ).toNat = Y.degree u.succ := by
  unfold SimpleGraphFin.degree
  rw [List.finRange_succ, List.countP_cons, List.countP_map, Y.symm u.succ 0]
  cases Y.adj 0 u.succ <;> rfl

private theorem sum_with_bits {α} (xs : List α) (f : α → Nat) (b : α → Bool) :
    (xs.map (fun x => f x + (b x).toNat)).sum = (xs.map f).sum + xs.countP b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hb : b x <;> simp [hb, ih] <;> omega

/-- The number of removed edges is the degree at the root, for every selection. -/
theorem edgeCount_rootRestriction {m} (Y : SimpleGraphFin (m+1)) :
    Algebraic.edgeCount (rootRestriction Y) + Y.degree 0 = Algebraic.edgeCount Y := by
  have h := Algebraic.handshake Y
  rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map] at h
  change Y.degree 0 + ((List.finRange m).map (fun x => Y.degree x.succ)).sum = _ at h
  rw [List.map_congr_left (fun i _ => (degree_rootRestriction Y i).symm),
    sum_with_bits, ← root_degree_count, Algebraic.handshake] at h
  omega

/-- At a cubic root the boundary of an even selection is empty or consists of two
different marked vertices. The restriction loses exactly the selected root edges. -/
theorem evenSelection_boundary {m} (H : SimpleGraphFin m) (S : List (Fin m))
    (nd : S.Nodup) (three : S.length = 3) (Y : SimpleGraphFin (m+1))
    (ev : Algebraic.EvenSubgraph (adjoinPorts H S) Y) :
    (selectedPorts Y).Nodup ∧ selectedPorts Y ⊆ S ∧
    ((selectedPorts Y).length = 0 ∨ (selectedPorts Y).length = 2) ∧
    (∀ i j, (rootRestriction Y).adj i j = true → H.adj i j = true) ∧
    (∀ i, (rootRestriction Y).degree i % 2 = 1 ↔ i ∈ selectedPorts Y) ∧
    Algebraic.edgeCount (rootRestriction Y) + (selectedPorts Y).length = Algebraic.edgeCount Y := by
  have cap : Y.degree 0 ≤ (adjoinPorts H S).degree 0 :=
    List.countP_mono_left (fun i _ e => ev.1 0 i e)
  rw [adjoinPorts_root_degree H S nd, three] at cap
  have parity := ev.2 0
  refine ⟨(List.nodup_finRange _).filter _, ?_, ?_, fun i j e => ev.1 i.succ j.succ e, ?_, ?_⟩
  · intro i hi
    exact List.contains_iff_mem.mp (ev.1 0 i.succ (List.mem_filter.mp hi).2)
  · rw [selectedPorts_length]; omega
  · intro i
    have e := degree_rootRestriction Y i
    have hi := ev.2 i.succ
    simp only [selectedPorts, List.mem_filter, List.mem_finRange, true_and]
    cases ok : Y.adj 0 i.succ <;> simp [ok] at e ⊢ <;> omega
  · rw [selectedPorts_length, edgeCount_rootRestriction]

/-- The rank argument guarantees a dyadic selection, with an explicit alternative
for whether its boundary at the three prescribed ports vanishes. -/
theorem exists_dyadic_selection_boundary {m} (H : SimpleGraphFin m) (S : List (Fin m))
    (nd : S.Nodup) (three : S.length = 3) (deg : ∀ i, 3 ≤ H.degree i + (S.contains i).toNat) :
    ∃ k, 2 ≤ k ∧ ∃ Y, Algebraic.EvenSubgraph (adjoinPorts H S) Y ∧
      Algebraic.edgeCount Y = 2^k ∧
      ((selectedPorts Y = [] ∧ Algebraic.EvenSubgraph H (rootRestriction Y) ∧
        Algebraic.edgeCount (rootRestriction Y) = 2^k) ∨
       (∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ selectedPorts Y = [a,b] ∧
         (∀ i, (rootRestriction Y).degree i % 2 = 1 ↔ i = a ∨ i = b) ∧
         Algebraic.edgeCount (rootRestriction Y) + 2 = 2^k)) := by
  have minimum (w : Fin (m+1)) : 3 ≤ (adjoinPorts H S).degree w := by
    refine Fin.cases ?_ (fun i => ?_) w
    · rw [adjoinPorts_root_degree H S nd, three]; exact Nat.le_refl _
    · rw [adjoinPorts_degree]; exact deg i
  obtain ⟨k,hk,Y,ev,size⟩ := Algebraic.exists_evenSubgraph_pow_two _ (by omega) minimum
  obtain ⟨distinct,sub,len,supp,odd,mass⟩ := evenSelection_boundary H S nd three Y ev
  refine ⟨k,hk,Y,ev,size,?_⟩
  rcases len with h | h
  · have empty := List.length_eq_zero_iff.mp h
    refine Or.inl ⟨empty,⟨supp,fun i => ?_⟩,by omega⟩
    have miss := odd i
    simp [empty] at miss
    omega
  · obtain ⟨a,b,ab⟩ : ∃ a b, selectedPorts Y = [a,b] := by
      generalize he : selectedPorts Y = l at h ⊢
      cases l with
      | nil => simp at h
      | cons a l =>
        cases l with
        | nil => simp at h
        | cons b l => cases l <;> simp_all
    rw [ab] at distinct sub
    exact Or.inr ⟨a,b,by simpa using distinct,sub (by simp),sub (by simp),ab,
      fun i => by simpa [ab] using odd i,by omega⟩

private theorem path_of_completed_cycle {m k} (H : SimpleGraphFin m) (S : List (Fin m))
    (free : ¬ H.HasCycleOfLen (2^k)) (c : (adjoinPorts H S).HasCycleOfLen (2^k)) :
    HasDyadicPortPath H S := by
  have hl := c.choose
  let d := 2^k-2
  have hd : 0 < d := by dsimp [d]; omega
  have eq : d+2 = 2^k := by dsimp [d]; omega
  rcases ((adjoinPortsRemainder H S).cycle_iff_path hd).1 (eq ▸ c) with h | ⟨x,y,ne,hx,hy,p⟩
  · exact False.elim (free (eq ▸ h))
  · exact ⟨k,d,x,y,hd,eq,ne,List.contains_iff_mem.mp hx,List.contains_iff_mem.mp hy,p⟩

/-- A rank-eligible local piece of the completion below twice its girth
forces a port path whenever the remainder omits this single dyadic length. -/
theorem portPath_of_local_capacity {m r g} (H : SimpleGraphFin m) (S : List (Fin m))
    (R : SimpleGraphFin r) (f : Fin r → Fin (m+1)) (inj : Function.Injective f)
    (sub : ∀ u v, R.adj u v = true → (adjoinPorts H S).adj (f u) (f v) = true) (k : Nat)
    (rank : 2^k ≤ Algebraic.edgeCount R - (r-1))
    (cap : Algebraic.edgeCapacity (Algebraic.edgeList R) < 2 * 2^k ∨
      Algebraic.edgeCapacity (Algebraic.edgeList R) + 1 < Algebraic.edgeCount R - (r-1) + 2^k)
    (girth : ∀ t, t < g → ¬ R.HasCycleOfLen t) (short : 2^k < 2*g)
    (free : ¬ H.HasCycleOfLen (2^k)) : HasDyadicPortPath H S :=
  path_of_completed_cycle H S free
    (Algebraic.hasSimpleDyadicCycle_of_local_capacity _ R f inj sub k rank cap girth short)

/-! ## Face counts and short cycles -/

/-- The face data used by Euler's argument. In a connected spherical rotation
system of minimum degree two, face walks never immediately reverse an edge. -/
structure SphereFaceData {n} (H : SimpleGraphFin n) where
  lengths : List Nat
  euler : n + lengths.length = Algebraic.edgeCount H + 2
  incidences : lengths.sum = 2 * Algebraic.edgeCount H
  facialWalk : ∀ d ∈ lengths, 0 < d ∧ ∃ f : Nat → Fin n, f 0 = f d ∧
    (∀ i, i < d → H.adj (f i) (f (i+1)) = true) ∧
    (∀ i, i+2 ≤ d → f i ≠ f (i+2))

private theorem face_sum_ge (xs : List Nat) (g : Nat) (lo : ∀ d ∈ xs, g ≤ d) :
    g * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := lo x (by simp)
    have ht := ih (fun d hd => lo d (by simp [hd]))
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem port_degree_budget {m} (H : SimpleGraphFin m) (S : List (Fin m)) (nd : S.Nodup)
    (deg : ∀ i, 3 ≤ H.degree i + (S.contains i).toNat) :
    3*m ≤ 2*Algebraic.edgeCount H + S.length := by
  have bound (xs : List (Fin m)) :
      3*xs.length ≤ (xs.map (fun i => H.degree i + (S.contains i).toNat)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => have := deg x; simp only [List.length_cons, Nat.mul_succ,
        List.map_cons, List.sum_cons]; omega
  have perm : ((List.finRange m).filter S.contains).Perm S := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) nd).2
    simp
  have h := bound (List.finRange m)
  simpa only [List.length_finRange, sum_with_bits, Algebraic.handshake,
    List.countP_eq_length_filter, perm.length_eq] using h

/-- Even five unit degree deficits are insufficient for a spherical graph of
girth six. Every such three-port remainder has a triangle, square or pentagon. -/
theorem short_cycle_of_sphere_ports {m} (H : SimpleGraphFin m) (S : List (Fin m))
    (nd : S.Nodup) (few : S.length ≤ 5)
    (deg : ∀ i, 3 ≤ H.degree i + (S.contains i).toNat) (F : SphereFaceData H) :
    ∃ t, 3 ≤ t ∧ t ≤ 5 ∧ H.HasCycleOfLen t := by
  apply Classical.byContradiction
  intro avoid
  have long (d : Nat) (hd : d ∈ F.lengths) : 6 ≤ d := by
    obtain ⟨pos,f,cl,steps,nb⟩ := F.facialWalk d hd
    obtain ⟨s,le,c⟩ := Algebraic.simpleCycle_of_nonbacktracking_segment H f 0 d pos
      (by simpa using cl) (by simpa using steps) (by simpa using nb)
    have hl := c.choose
    have : ¬ s ≤ 5 := fun h => avoid ⟨s,hl,h,c⟩
    omega
  have count := face_sum_ge F.lengths 6 long
  rw [F.incidences] at count
  have euler := F.euler
  have budget := port_degree_budget H S nd deg
  omega

/-- A bipartite spherical three-port remainder already contains a square,
regardless of the colors of the three ports. -/
theorem four_of_bipartite_sphere_ports {m} (H : SimpleGraphFin m) (S : List (Fin m))
    (nd : S.Nodup) (few : S.length ≤ 5)
    (deg : ∀ i, 3 ≤ H.degree i + (S.contains i).toNat)
    (bip : IsBipartite H) (F : SphereFaceData H) : H.HasCycleOfLen 4 := by
  obtain ⟨t,lo,hi,c⟩ := short_cycle_of_sphere_ports H S nd few deg F
  have even := bip.cycle_even c
  have eq : t = 4 := by omega
  exact eq ▸ c

/-! ## Triangle shortcuts on a dyadic port path -/

/-- Skip the two distinct intermediate vertices of nonoverlapping two-edge arcs
when the corresponding chords exist. The arcs may share an endpoint. -/
theorem shorten_by_two_chords {n L : Nat} {H : SimpleGraphFin n} {a b : Fin n}
    (P : BoundedPath H a b L) (i j : Nat) (apart : i+2 ≤ j) (bound : j+2 ≤ L)
    (ei : H.adj (P.vertex i) (P.vertex (i+2)) = true)
    (ej : H.adj (P.vertex j) (P.vertex (j+2)) = true) : Nonempty (BoundedPath H a b (L-2)) := by
  let f (t : Nat) := if t ≤ i then t else if t < j then t+1 else t+2
  have limited (t : Nat) (h : t ≤ L-2) : f t ≤ L := by
    dsimp [f]; split <;> first | omega | (split <;> omega)
  refine ⟨⟨fun t => P.vertex (f t),by simpa [f] using P.source,?_,?_,?_⟩⟩
  · have eq : f (L-2) = L := by dsimp [f]; split <;> first | omega | (split <;> omega)
    rw [eq]; exact P.target
  · intro s t hs ht e
    have h := P.injectiveOn (limited s hs) (limited t ht) e
    dsimp [f] at h
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
  · intro t ht
    by_cases ti : t < i
    · simpa [f,show t ≤ i by omega,show t+1 ≤ i by omega] using P.step t (by omega)
    by_cases ie : t = i
    · subst t; simpa [f,show ¬i+1 ≤ i by omega,show i+1 < j by omega] using ei
    by_cases tj : t+1 < j
    · simpa [f,show ¬t ≤ i by omega,show ¬t+1 ≤ i by omega,show t < j by omega,tj]
        using P.step (t+1) (by omega)
    by_cases je : t+1 = j
    · have e : f t = j := by simp [f,show ¬t ≤ i by omega,show t < j by omega,je]
      have h : f (t+1) = j+2 := by simp [f,je,show ¬j ≤ i by omega]
      simpa only [e,h] using ej
    · simpa [f,show ¬t ≤ i by omega,show ¬t+1 ≤ i by omega,show ¬t < j by omega,
        show ¬t+1 < j by omega] using P.step (t+2) (by omega)

/-- On a dyadic-length path between distinct ports, two triangle shortcuts
force either a square or a path exactly two edges shorter. -/
theorem at_most_one_triangle_shortcut {n k : Nat} {H : SimpleGraphFin n} {S : List (Fin n)}
    {a b : Fin n} (P : BoundedPath H a b (2^k)) (ne : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (square : ¬ H.HasCycleOfLen 4) (avoid : ¬ HasDyadicPortPath H S) :
    ∀ i j, i+2 ≤ 2^k → j+2 ≤ 2^k →
      H.adj (P.vertex i) (P.vertex (i+2)) = true →
      H.adj (P.vertex j) (P.vertex (j+2)) = true → i = j := by
  have impossible (i j : Nat) (order : i < j) (bound : j+2 ≤ 2^k)
      (ei : H.adj (P.vertex i) (P.vertex (i+2)) = true)
      (ej : H.adj (P.vertex j) (P.vertex (j+2)) = true) : False := by
    by_cases close : i+1 = j
    · subst j
      have e₁ := P.step i (by omega)
      have e₂ := P.step (i+2) (by omega)
      have distinct {s t : Nat} (hs : s ≤ 2^k) (ht : t ≤ 2^k) (h : s ≠ t) :
          P.vertex s ≠ P.vertex t := fun eq => h (P.injectiveOn hs ht eq)
      exact square (four_cycle_of_common_neighbors (a := P.vertex i) (b := P.vertex (i+3))
        (x := P.vertex (i+1)) (y := P.vertex (i+2))
        (distinct (by omega) (by omega) (by omega)) (distinct (by omega) (by omega) (by omega))
        e₁ ((H.symm _ _).trans ej) ei ((H.symm _ _).trans e₂))
    · exact avoid ⟨k,2^k-2,a,b,by omega,by omega,ne,ha,hb,
        shorten_by_two_chords P i j (by omega) bound ei ej⟩
  intro i j hi hj ei ej
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (impossible i j h hj ei ej)
  · exact h
  · exact False.elim (impossible j i h hi ej ei)

/-- Every cubic deletion of a globally minimal counterexample has a port path
of dyadic length, with no internal port and at most one triangle shortcut. -/
theorem minimal_deletion_sparse_shortcuts {n} {G : SimpleGraphFin n}
    (minimal : MinimalCounterexample G) (v : Fin n) (cubic : G.degree v = 3) :
    let H := deletionGraph G v
    let S := deletionPorts G v
    ∃ k a b, 2 ≤ k ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ P : BoundedPath H a b (2^k),
      (∀ i, 0 < i → i < 2^k → P.vertex i ∉ S) ∧
      (∀ i j, i+2 ≤ 2^k → j+2 ≤ 2^k →
        H.adj (P.vertex i) (P.vertex (i+2)) = true →
        H.adj (P.vertex j) (P.vertex (j+2)) = true → i = j) := by
  obtain ⟨k,a,b,hk,ha,hb,ne,P,off⟩ := Frontier.minimal_deletion_has_dyadic_length_path minimal v cubic
  obtain ⟨_,_,_,free,_,avoid⟩ := minimal.cubic_deletion_boundary v cubic
  exact ⟨k,a,b,hk,ha,hb,ne,P,off,
    at_most_one_triangle_shortcut P ne ha hb (fun h => free ⟨2,h⟩) avoid⟩

/-- Two disjoint off-attachment sets that each need two marks exhaust more
than a three-port budget. This count applies to leaf blocks of any order. -/
theorem four_marks_of_disjoint_ends {n} (S xs ys : List (Fin n))
    (ndx : xs.Nodup) (ndy : ys.Nodup) (sep : ∀ x ∈ xs, x ∉ ys)
    (left : 2 ≤ xs.countP S.contains) (right : 2 ≤ ys.countP S.contains) : 4 ≤ S.length := by
  have both : (xs ++ ys).Nodup := List.nodup_append.mpr
    ⟨ndx,ndy, fun x hx y hy e => sep x hx (e ▸ hy)⟩
  have marks : ((xs++ys).filter S.contains).Nodup := both.filter _
  have sub : (xs++ys).filter S.contains ⊆ S :=
    fun {_} h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have h := marks.length_le_of_subset sub
  rw [← List.countP_eq_length_filter, List.countP_append] at h
  omega

/-- A local three-port result already suffices for the original input graph,
without minimizing over graphs outside the class in question. -/
theorem hasPower_of_port_remainder {n} (G : SimpleGraphFin n) (v : Fin n)
    (localRule : (∀ k : Nat, ¬ (deletionGraph G v).HasCycleOfLen (2^k)) →
      HasDyadicPortPath (deletionGraph G v) (deletionPorts G v)) :
    ∃ k : Nat, G.HasCycleOfLen (2^k) := by
  let R := deletionRemainder G v
  by_cases internal : ∃ k : Nat, (deletionGraph G v).HasCycleOfLen (2^k)
  · obtain ⟨k,c⟩ := internal
    exact ⟨k,Structural.hasCycleOfLen_of_embedding R.embed R.injective
      (fun i j h => (R.adjEq i j).symm.trans h) c⟩
  · obtain ⟨k,d,a,b,hd,eq,ne,ha,hb,P⟩ := localRule (fun k c => internal ⟨k,c⟩)
    exact ⟨k,eq ▸ (R.cycle_iff_path hd).2 (.inr ⟨a,b,ne,mem_deletionPorts.mp ha,
      mem_deletionPorts.mp hb,P⟩)⟩

theorem deletion_restores_minimum {n} (G : SimpleGraphFin n) (v : Fin n)
    (deg : ∀ x, 3 ≤ G.degree x) (i : Fin (deletionVertices v).length) :
    3 ≤ (deletionGraph G v).degree i + ((deletionPorts G v).contains i).toNat := by
  have eq : (deletionPorts G v).contains i = G.adj v ((deletionVertices v).get i) := by
    apply Bool.eq_iff_iff.mpr
    exact List.contains_iff_mem.trans mem_deletionPorts
  rw [eq, degree_deletionGraph]
  exact deg _

namespace SeriesParallelPorts

/-- Vertex and incidence data for a two-terminal subgraph. -/
structure Region {n : Nat} (H : SimpleGraphFin n) where
  a : Fin n
  b : Fin n
  na : List (Fin n)
  nb : List (Fin n)
  interior : List (Fin n)
  distinct : (a::b::interior).Nodup
  na_nd : na.Nodup
  nb_nd : nb.Nodup
  adjA : ∀ z ∈ na, H.adj a z = true
  adjB : ∀ z ∈ nb, H.adj b z = true

/-- A two-terminal decomposition using incidences, vertex lists and joins alone. -/
inductive Raw {n} (H : SimpleGraphFin n) : Region H → Prop where
  | edge (p : Region H) (inc : p.na=[p.b] ∧ p.nb=[p.a] ∧ p.interior=[]) : Raw H p
  | series (p l r : Region H) (left : Raw H l) (right : Raw H r)
      (term : p.a=l.a ∧ p.b=r.b ∧ l.b=r.a)
      (inc : p.na=l.na ∧ p.nb=r.nb ∧ p.interior=l.interior++r.interior++[l.b])
      (allJoint : ∀ z, H.adj l.b z = true → z ∈ l.nb++r.na)
      (separate : (l.nb++r.na).Nodup) : Raw H p
  | parallel (p l r : Region H) (left : Raw H l) (right : Raw H r)
      (term : p.a=l.a ∧ p.b=l.b ∧ l.a=r.a ∧ l.b=r.b)
      (inc : p.na=l.na++r.na ∧ p.nb=l.nb++r.nb ∧ p.interior=l.interior++r.interior) : Raw H p

private def packFlags (f : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).foldl (fun w i => if f i then w+2^i else w) 0

private theorem packed_flags (f : Nat → Bool) (n : Nat) :
    packFlags f n < 2^n ∧ ∀ i, (packFlags f n).testBit i = true → i < n ∧ f i = true := by
  induction n with
  | zero => simp [packFlags]
  | succ n ih =>
    have next : packFlags f (n+1) = if f n then packFlags f n + 2^n else packFlags f n := by
      simp [packFlags,List.range_succ,List.foldl_append]
    have cap : packFlags f (n+1) < 2^(n+1) := by
      rw [next,Nat.pow_succ]
      split <;> have := ih.1 <;> omega
    refine ⟨cap,?_⟩
    intro i bit
    have hi : i < n+1 := by
      apply Nat.lt_of_not_ge
      intro hn
      have e := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      have q := Nat.ge_two_pow_of_testBit bit
      omega
    refine ⟨hi,?_⟩
    rw [next] at bit
    split at bit
    · rename_i flag
      by_cases h : i=n
      · exact h ▸ flag
      · have lt : i<n := by omega
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt lt] at bit
        exact (ih.2 i bit).2
    · exact (ih.2 i bit).2

private theorem series_bits {l r k : Nat} (h : (seriesMask l r).testBit k = true) :
    ∃ u v, 0 < u ∧ 0 < v ∧ u+v=k ∧ l.testBit u=true ∧ r.testBit v=true := by
  have e := ((packed_flags (joinsAt l r) 8).2 k h).2
  obtain ⟨i,hi,hbits⟩ := List.any_eq_true.mp e
  have lt := List.mem_range.mp hi
  have parts := Bool.and_eq_true_iff.mp hbits
  exact ⟨i+1,k-(i+1),by omega,by omega,by omega,parts⟩

variable {n : Nat} {H : SimpleGraphFin n}

private def concatenate {a b c : Fin n} {u v : Nat}
    (P : BoundedPath H a b u) (Q : BoundedPath H b c v) (hu : 0 < u)
    (sep : ∀ i j, i<u → j≤v → P.vertex i ≠ Q.vertex j) :
    BoundedPath H a c (u+v) where
  vertex t := if t < u then P.vertex t else Q.vertex (t-u)
  source := by simpa [hu] using P.source
  target := by simpa [show ¬u+v<u by omega] using Q.target
  injectiveOn := by
    intro i j hi hj eq
    by_cases a : i<u <;> by_cases b : j<u
    · simp [a,b] at eq
      exact P.injectiveOn (by omega) (by omega) eq
    · simp [a,b] at eq
      exact False.elim (sep i (j-u) a (by omega) eq)
    · simp [a,b] at eq
      exact False.elim (sep j (i-u) b (by omega) eq.symm)
    · simp [a,b] at eq
      have h := Q.injectiveOn (by omega) (by omega) eq
      omega
  step i hi := by
    by_cases a : i+1 < u
    · simpa [a,show i<u by omega] using P.step i (by omega)
    · by_cases b : i < u
      · have joint : i+1=u := by omega
        have h := P.step i b
        rw [joint,P.target] at h
        simpa [b,a,joint,Q.source] using h
      · have h := Q.step (i-u) (by omega)
        simpa [a,b, show i+1-u = (i-u)+1 by omega] using h

private def decorate (p : Region H) (m : Nat) (paths : ∀ k, m.testBit k=true →
    ∃ P : BoundedPath H p.a p.b k, ∀ i, 0<i → i<k → P.vertex i ∈ p.interior) : Piece H where
  a := p.a
  b := p.b
  na := p.na
  nb := p.nb
  interior := p.interior
  distinct := p.distinct
  na_nd := p.na_nd
  nb_nd := p.nb_nd
  adjA := p.adjA
  adjB := p.adjB
  mask := m
  path := paths

private structure Compiled (p : Region H) where
  mask : Nat
  path : ∀ k, mask.testBit k = true →
    ∃ P : BoundedPath H p.a p.b k, ∀ i, 0<i → i<k → P.vertex i ∈ p.interior
  direct : mask.testBit 1 = true → p.b ∈ p.na
  valid : Decomposition H (decorate p mask path)

private theorem joined_path {a b c : Fin n} {A B : List (Fin n)} {u v : Nat}
    (whole : (a :: c :: (A++B++[b])).Nodup) (hu : 0<u) (_hv : 0<v)
    (P : BoundedPath H a b u) (left : ∀ i, 0<i → i<u → P.vertex i ∈ A)
    (Q : BoundedPath H b c v) (right : ∀ i, 0<i → i<v → Q.vertex i ∈ B) :
    ∃ J : BoundedPath H a c (u+v), ∀ i, 0<i → i<u+v → J.vertex i ∈ A++B++[b] := by
  have separate : ∀ x ∈ a::A, x ∉ b::c::B := by
    intro x hx hy
    simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,not_or] at whole
    simp only [List.mem_cons] at hx hy
    grind
  have sep (i j : Nat) (hi : i<u) (hj : j≤v) : P.vertex i ≠ Q.vertex j := by
    have l : P.vertex i ∈ a::A := by
      by_cases iz : i=0
      · simp [iz,P.source]
      · exact List.mem_cons_of_mem _ (left i (by omega) hi)
    have r : Q.vertex j ∈ b::c::B := by
      by_cases jz : j=0
      · simp [jz,Q.source]
      · by_cases je : j=v
        · simp [je,Q.target]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (right j (by omega) (by omega)))
    exact fun e => separate _ l (e ▸ r)
  refine ⟨concatenate P Q hu sep,?_⟩
  intro i lo hi
  change (if i<u then P.vertex i else Q.vertex (i-u)) ∈ _
  by_cases il : i<u
  · simp [il, left i lo il]
  · rw [ite_eq_right il]
    by_cases eq : i=u
    · simp [eq,Q.source]
    · simp [right (i-u) (by omega) (by omega)]

private theorem compile {p : Region H} (D : Raw H p) : Nonempty (Compiled p) := by
  induction D with
  | edge p inc =>
    obtain ⟨na,nb,interior⟩ := inc
    have edge : H.adj p.a p.b = true := p.adjA p.b (by simp [na])
    have ne : p.a ≠ p.b := fun e => (List.nodup_cons.mp p.distinct).1 (by simp [e])
    let P : BoundedPath H p.a p.b 1 := {
      vertex := fun i => if i=0 then p.a else p.b
      source := rfl
      target := rfl
      injectiveOn := by
        intro i j hi hj eq
        by_cases iz : i=0 <;> by_cases jz : j=0 <;> simp_all <;> omega
      step := by
        intro i hi
        have e : i=0 := by omega
        simpa [e] using edge }
    have paths (k : Nat) (bit : (2:Nat).testBit k=true) :
        ∃ Q : BoundedPath H p.a p.b k, ∀ i, 0<i → i<k → Q.vertex i ∈ p.interior := by
      change ((2^1:Nat).testBit k)=true at bit
      obtain rfl : k=1 := (of_decide_eq_true ((Nat.testBit_two_pow (n:=1) (m:=k)).symm.trans bit)).symm
      exact ⟨P,fun _ _ _ => by omega⟩
    exact ⟨⟨2,paths,fun _ => by simp [na],.edge _ ⟨na,nb,interior,rfl⟩⟩⟩
  | series p l r _ _ term inc allJoint separate il ir =>
    obtain ⟨L⟩ := il
    obtain ⟨R⟩ := ir
    let m := seriesMask L.mask R.mask
    have paths (k : Nat) (bit : m.testBit k=true) :
        ∃ P : BoundedPath H p.a p.b k, ∀ i, 0<i → i<k → P.vertex i ∈ p.interior := by
      obtain ⟨u,v,hu,hv,rfl,left,right⟩ := series_bits bit
      obtain ⟨P,lp⟩ := L.path u left
      have rhs := R.path v right
      rw [←term.2.2] at rhs
      obtain ⟨Q,rp⟩ := rhs
      have whole := p.distinct
      rw [term.1,term.2.1,inc.2.2] at whole ⊢
      exact joined_path whole hu hv P lp Q rp
    have direct (bit : m.testBit 1=true) : p.b ∈ p.na := by
      obtain ⟨u,v,hu,hv,eq,_,_⟩ := series_bits bit
      omega
    exact ⟨⟨m,paths,direct,.series _ _ _ L.valid R.valid term inc allJoint separate rfl⟩⟩
  | parallel p l r _ _ term inc il ir =>
    obtain ⟨L⟩ := il
    obtain ⟨R⟩ := ir
    let m := L.mask ||| R.mask
    have paths (k : Nat) (bit : m.testBit k=true) :
        ∃ P : BoundedPath H p.a p.b k, ∀ i, 0<i → i<k → P.vertex i ∈ p.interior := by
      rw [term.1,term.2.1,inc.2.2]
      rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or _ _ _).symm.trans bit) with useL|useR
      · obtain ⟨P,inside⟩ := L.path k useL
        exact ⟨P,fun i lo hi => List.mem_append_left _ (inside i lo hi)⟩
      · rw [term.2.2.1,term.2.2.2]
        obtain ⟨P,inside⟩ := R.path k useR
        exact ⟨P,fun i lo hi => List.mem_append_right _ (inside i lo hi)⟩
    have direct (bit : m.testBit 1=true) : p.b ∈ p.na := by
      rw [term.2.1,inc.1]
      rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or _ _ _).symm.trans bit) with useL|useR
      · exact List.mem_append_left _ (L.direct useL)
      · rw [term.2.2.2]
        exact List.mem_append_right _ (R.direct useR)
    have single : ¬(L.mask.testBit 1=true ∧ R.mask.testBit 1=true) := by
      intro both
      have nd := p.na_nd
      rw [inc.1] at nd
      exact (List.nodup_append.mp nd).2.2 _ (L.direct both.1) _ (R.direct both.2) term.2.2.2
    exact ⟨⟨m,paths,direct,.parallel _ _ _ L.valid R.valid term inc single rfl⟩⟩

/-- Every ordinary decomposition supplies its certified short paths with exactly
the same terminal, incidence and interior lists. -/
theorem Raw.realize {p : Region H} (tree : Raw H p) :
    ∃ q : Piece H, Decomposition H q ∧ q.a=p.a ∧ q.b=p.b ∧
      q.na=p.na ∧ q.nb=p.nb ∧ q.interior=p.interior := by
  obtain ⟨c⟩ := compile tree
  exact ⟨_,c.valid,rfl,rfl,rfl,rfl,rfl⟩

/-- A completed two-terminal decomposition forces a two-edge port path. -/
theorem Raw.two_edge_port_path {p : Region H} (tree : Raw H p) {S : List (Fin n)}
    (len : S.length ≤ 3) (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8)
    (da : H.degree p.a ≤ p.na.length) (db : H.degree p.b ≤ p.nb.length) :
    TwoEdgePortPath H S := by
  obtain ⟨c⟩ := compile tree
  exact SeriesParallelPorts.two_edge_port_path len boundary h4 h8 c.valid da db

/-- A completed two-terminal decomposition satisfies the dyadic port-path conclusion. -/
theorem Raw.port_path {p : Region H} (tree : Raw H p) {S : List (Fin n)}
    (len : S.length ≤ 3) (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8)
    (da : H.degree p.a ≤ p.na.length) (db : H.degree p.b ≤ p.nb.length) :
    HasDyadicPortPath H S := by
  obtain ⟨c⟩ := compile tree
  exact SeriesParallelPorts.port_path len boundary h4 h8 c.valid da db

/-- With at most three ports, each pendant two-terminal block must contain two
ports away from its attachment in the absence of a two-edge port path. -/
theorem Raw.two_marks_off_attachment {p : Region H} (tree : Raw H p) {S : List (Fin n)}
    (len : S.length ≤ 3) (boundary : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬H.HasCycleOfLen 4) (h8 : ¬H.HasCycleOfLen 8) (avoid : ¬TwoEdgePortPath H S)
    (first : 2 ≤ p.na.length) (second : H.degree p.b ≤ p.nb.length) :
    2 ≤ (p.b::p.interior).countP S.contains := by
  obtain ⟨c⟩ := compile tree
  exact two_marks_off_attachment_of_no_two len boundary h4 h8 avoid c.valid first second

end SeriesParallelPorts

namespace SeriesParallelPorts

/-- The two cases in a connected graph's block tree: a whole block, or two
leaf blocks with disjoint vertices away from their attachment points. -/
inductive BlockEnds {n} (H : SimpleGraphFin n) : Prop where
  | whole (p : Region H) (piece : Raw H p)
      (first : H.degree p.a ≤ p.na.length) (second : H.degree p.b ≤ p.nb.length) : BlockEnds H
  | leaves (p q : Region H) (left : Raw H p) (right : Raw H q)
      (pa : 2 ≤ p.na.length) (pb : H.degree p.b ≤ p.nb.length)
      (qa : 2 ≤ q.na.length) (qb : H.degree q.b ≤ q.nb.length)
      (apart : ∀ x ∈ p.b::p.interior, x ∉ q.b::q.interior) : BlockEnds H

theorem two_edge_path_of_blocks {n} (H : SimpleGraphFin n) (S : List (Fin n))
    (blocks : BlockEnds H) (few : S.length ≤ 3)
    (deg : ∀ z, 3 ≤ H.degree z + (S.contains z).toNat)
    (h4 : ¬ H.HasCycleOfLen 4) (h8 : ¬ H.HasCycleOfLen 8) : TwoEdgePortPath H S := by
  cases blocks with
  | whole p piece pa pb => exact piece.two_edge_port_path few deg h4 h8 pa pb
  | leaves p q left right pa pb qa qb apart =>
    apply Classical.byContradiction
    intro no
    have hp := left.two_marks_off_attachment few deg h4 h8 no pa pb
    have hq := right.two_marks_off_attachment few deg h4 h8 no qa qb
    have := four_marks_of_disjoint_ends S _ _ (List.nodup_cons.mp p.distinct).2
      (List.nodup_cons.mp q.distinct).2 apart hp hq
    omega

/-- On the original input graph, a cubic deletion with this series/parallel
block decomposition forces a square or an octagon. -/
theorem four_or_eight_of_cubic_deletion {n} (G : SimpleGraphFin n) (v : Fin n)
    (minimum : ∀ x, 3 ≤ G.degree x) (cubic : G.degree v = 3)
    (blocks : BlockEnds (deletionGraph G v)) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  let H := deletionGraph G v
  let R := deletionRemainder G v
  have lift {k} (c : H.HasCycleOfLen k) : G.HasCycleOfLen k :=
    Structural.hasCycleOfLen_of_embedding R.embed R.injective (fun i j h => (R.adjEq i j).symm.trans h) c
  by_cases h4 : H.HasCycleOfLen 4
  · exact .inl (lift h4)
  by_cases h8 : H.HasCycleOfLen 8
  · exact .inr (lift h8)
  have few := (deletionPorts_length G v).trans cubic
  obtain ⟨a,b,ne,ha,hb,P⟩ := two_edge_path_of_blocks H (deletionPorts G v) blocks
    (Nat.le_of_eq few) (deletion_restores_minimum G v minimum) h4 h8
  exact .inl ((R.cycle_iff_path (d := 2) (by decide)).2 (.inr
    ⟨a,b,ne,mem_deletionPorts.mp ha,mem_deletionPorts.mp hb,P⟩))

end SeriesParallelPorts

end ErdosGyarfas.Round4Proof
