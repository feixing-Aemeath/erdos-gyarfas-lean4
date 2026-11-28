import ErdosGyarfas.Round7TW4Catalogue
import ErdosGyarfas.Round7TW4Decomposition

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.RootCatalogue

open Decomposition

private def active (m : Fin 64) (i j : Fin 4) : Bool :=
  (Round6Proof.LinearModels.root 4 m.val).adj i.val j.val

private def rootDegree (m : Fin 64) (i : Fin 4) := (List.finRange 4).countP (active m i)

private def bits : List Bool → Nat
  | [] => 0
  | b::bs => 2*bits bs + b.toNat

private theorem bits_lt (bs : List Bool) : bits bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [bits,Nat.pow_succ] <;> omega

private theorem bits_at (bs : List Bool) (i : Nat) (hi : i < bs.length) :
    (bits bs).testBit i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [bits,Nat.testBit_zero,Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ]
      have e : bits (b::bs)/2 = bits bs := by cases b <;> simp [bits] <;> omega
      exact e ▸ ih i (by simpa using hi)

private theorem encode {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) :
    ∃ m : Fin 64, ∀ i j, active m i j = G.adj (B i) (B j) := by
  let flags := [G.adj (B 0) (B 1),G.adj (B 0) (B 2),G.adj (B 0) (B 3),
                G.adj (B 1) (B 2),G.adj (B 1) (B 3),G.adj (B 2) (B 3)]
  let m : Fin 64 := ⟨bits flags,bits_lt flags⟩
  have h0 : m.val.testBit 0 = G.adj (B 0) (B 1) := bits_at flags 0 (by simp [flags])
  have h1 : m.val.testBit 1 = G.adj (B 0) (B 2) := bits_at flags 1 (by simp [flags])
  have h2 : m.val.testBit 2 = G.adj (B 0) (B 3) := bits_at flags 2 (by simp [flags])
  have h3 : m.val.testBit 3 = G.adj (B 1) (B 2) := bits_at flags 3 (by simp [flags])
  have h4 : m.val.testBit 4 = G.adj (B 1) (B 3) := bits_at flags 4 (by simp [flags])
  have h5 : m.val.testBit 5 = G.adj (B 2) (B 3) := bits_at flags 5 (by simp [flags])
  refine ⟨m,?_⟩
  intro i j
  have splitIndex (t : Fin 4) : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases splitIndex i with rfl|rfl|rfl|rfl <;> rcases splitIndex j with rfl|rfl|rfl|rfl <;>
    first | exact (G.loopless _).symm | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
          | exact h0.trans (G.symm _ _) | exact h1.trans (G.symm _ _) | exact h2.trans (G.symm _ _)
          | exact h3.trans (G.symm _ _) | exact h4.trans (G.symm _ _) | exact h5.trans (G.symm _ _)

/-- Adding root edges depends only on the set of exposed vertices. -/
theorem rootEdges_congr {n} (G : SimpleGraphFin n) {B C : Fin 4 → Fin n}
    (same : ∀ z, OnBag B z ↔ OnBag C z) : rootEdges G B = rootEdges G C := by
  apply graph_eq
  intro a b
  simp only [adj_root,same]

private theorem degree_root {n} {G : SimpleGraphFin n} {B : Fin 4 → Fin n} {m}
    (encoding : ∀ i j, active m i j = G.adj (B i) (B j)) (i : Fin 4) :
    (rootEdges G B).degree (B i) ≤ rootDegree m i := by
  let known := ((List.finRange 4).filter (active m i)).map B
  have sub : (List.finRange n).filter ((rootEdges G B).adj (B i)) ⊆ known := by
    intro b hb
    obtain ⟨edge,_,j,rfl⟩ := adj_root.mp (List.mem_filter.mp hb).2
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,(encoding i j).trans edge⟩,rfl⟩
  have le := List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) sub
  simpa [known, SimpleGraphFin.degree,rootDegree,List.countP_eq_length_filter] using le

private abbrev Bond := Fin 4 × Fin 4

private theorem edge_forest {n} {G : SimpleGraphFin n} {B : Fin 4 → Fin n} (es : List Bond)
    (edges : ∀ p ∈ es, G.adj (B p.1) (B p.2) = true) :
    Forest G B (fun _ => False) ⟨es,0⟩ es.length := by
  induction es with
  | nil => exact Forest.empty _ _ _
  | cons p es ih =>
    have left := Forest.edge (I:=fun _ => False) p.1 p.2 (edges p List.mem_cons_self)
    have right := ih (fun q h => edges q (List.mem_cons_of_mem _ h))
    have combined := left.join right (fun _ h => h.elim) (fun _ => id) (fun _ => id) (by simp)
    have reduced := combined.interior_mono (J:=fun _ => False) (fun _ h => h.elim id id)
    simpa [Shape.union,Nat.add_comm] using reduced

private def initShape : Option (Fin 27) → Shape 4
  | none => ⟨[],0⟩
  | some h => shape4 h

private def sourceCheck (s : State 4 27) (l : Nat) : Option (Fin 27) → Bool
  | none => decide (l=0)
  | some h => decide (l<32) && (s.mask h).testBit l

private inductive Cert where
  | low (i : Fin 4)
  | cycle (h : Option (Fin 27)) (length : Nat) (edges : List Bond) (ops : List Move) (start : Fin 4)
deriving Inhabited

private def check (s : State 4 27) (m : Fin 64) : Cert → Bool
  | .low i => decide ((s.deg i).val + rootDegree m i < 3)
  | .cycle h l es ops i =>
    sourceCheck s l h && es.all (fun p => active m p.1 p.2) &&
      match moves ops ((initShape h).union ⟨es,0⟩) with
      | none => false
      | some t => decide (t.arcs=[(i,i)] ∧ t.used.testBit i.val=false ∧
          (l+es.length=4 ∨ l+es.length=8 ∨ l+es.length=16 ∨ l+es.length=32))

private theorem source_sound {n G B I s} (r : @Realizes n 4 27 G B I shape4 s) {h l}
    (v : sourceCheck s l h=true) : Forest G B I (initShape h) l := by
  cases h with
  | none =>
    obtain rfl : l=0 := of_decide_eq_true v
    exact Forest.empty _ _ _
  | some h =>
    obtain ⟨hl,bit⟩ := Bool.and_eq_true_iff.mp v
    exact r.paths h l (of_decide_eq_true hl) bit

private theorem check_sound {n} (G H : SimpleGraphFin n) (B : Fin 4 → Fin n) (I : Fin n → Prop)
    (inj : Function.Injective B) (sep : ∀ j, ¬I (B j)) (minimum : ∀ v, 3 ≤ G.degree v)
    (all : union H (rootEdges G B) = G) {s m} (r : Realizes H B I shape4 s)
    (encoding : ∀ i j, active m i j = G.adj (B i) (B j)) (c : Cert) (h : check s m c=true) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32 := by
  cases c with
  | low i =>
    have d := r.degree i
    have few : (s.deg i).val + rootDegree m i < 3 := of_decide_eq_true h
    have cap := degree_root encoding i
    have combined := degree_union_le H (rootEdges G B) (B i)
    rw [all] at combined
    have minD := minimum (B i)
    omega
  | cycle f l es ops i =>
    obtain ⟨h12,result⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨src,ed⟩ := Bool.and_eq_true_iff.mp h12
    have graphMap : ∀ u v, H.adj u v=true → G.adj u v=true := by
      intro u v e
      exact all ▸ adj_union.mpr (Or.inl e)
    have paths := (source_sound r src).mapGraph graphMap
    have concrete := edge_forest (B:=B) es (fun p hp =>
      (encoding p.1 p.2).symm.trans (List.all_eq_true.mp ed p hp))
    have joined := paths.join concrete (fun _ _ h => h) sep (fun _ => id) (by simp)
    cases run : moves ops ((initShape f).union ⟨es,0⟩) with
    | none => simp [run] at result
    | some t =>
      simp only [run,decide_eq_true_eq] at result
      obtain ⟨one,free,target⟩ := result
      have big : 3 ≤ l+es.length := by omega
      have c := (moves_sound inj joined run).close i one free big
      rcases target with k|k|k|k
      · exact .inl (k ▸ c)
      · exact .inr (.inl (k ▸ c))
      · exact .inr (.inr (.inl (k ▸ c)))
      · exact .inr (.inr (.inr (k ▸ c)))

-- BEGIN ROOT CELLS
private def pool : Array Cert := #[
  .low 0,
  .low 1,
  .low 3,
  .low 2,
  .cycle none 0 [(0,2),(0,3),(1,2),(1,3)] [.flip,.fuse,.swap,.fuse,.flip,.fuse] 3,
  .cycle none 0 [(0,1),(0,3),(1,2),(2,3)] [.flip,.fuse,.flip,.fuse,.fuse] 3,
  .cycle none 0 [(0,1),(0,2),(1,3),(2,3)] [.flip,.fuse,.flip,.fuse,.flip,.fuse] 3,
  .cycle (some 12) 2 [(0,1),(0,2)] [.swap,.fuse,.flip,.fuse] 2,
  .cycle (some 12) 3 [(1,2)] [.flip,.fuse] 2,
  .cycle (some 16) 3 [(1,3)] [.flip,.fuse] 3,
  .cycle (some 20) 3 [(2,3)] [.flip,.fuse] 3,
  .cycle (some 16) 6 [(0,1),(0,3)] [.swap,.fuse,.flip,.fuse] 3,
  .cycle (some 12) 2 [(1,3),(2,3)] [.flip,.fuse,.flip,.fuse] 3,
  .cycle (some 0) 3 [(0,1)] [.flip,.fuse] 1,
  .cycle (some 12) 6 [(0,1),(0,2)] [.swap,.fuse,.flip,.fuse] 2,
  .cycle (some 20) 5 [(0,1),(0,3),(1,2)] [.rotate,.flip,.fuse,.flip,.fuse,.fuse] 3,
  .cycle (some 12) 6 [(1,3),(2,3)] [.flip,.fuse,.flip,.fuse] 3,
  .cycle (some 4) 7 [(0,2)] [.flip,.fuse] 2,
  .cycle (some 4) 6 [(0,1),(1,2)] [.flip,.fuse,.fuse] 2,
  .cycle (some 4) 6 [(0,3),(2,3)] [.flip,.fuse,.flip,.fuse] 3,
  .cycle (some 2) 7 [(0,1)] [.flip,.fuse] 1,
  .cycle (some 20) 6 [(0,2),(0,3)] [.swap,.fuse,.flip,.fuse] 3,
  .cycle (some 14) 6 [(0,1),(0,2)] [.swap,.fuse,.flip,.fuse] 2,
  .cycle (some 25) 6 [(0,3),(1,2)] [.flip,.rotate,.flip,.swap,.fuse,.fuse,.fuse] 0,
  .cycle (some 25) 6 [(0,1),(2,3)] [.rotate,.swap,.fuse,.flip,.swap,.fuse,.fuse] 2,
  .cycle (some 2) 15 [(0,1)] [.flip,.fuse] 1,
  .cycle (some 20) 2 [(0,2),(0,3)] [.swap,.fuse,.flip,.fuse] 3,
  .cycle (some 24) 6 [(0,3),(1,2)] [.flip,.swap,.rotate,.fuse,.flip,.fuse,.fuse] 3,
  .cycle (some 24) 6 [(0,2),(1,3)] [.rotate,.swap,.fuse,.flip,.swap,.fuse,.fuse] 1,
  .cycle (some 20) 2 [(1,2),(1,3)] [.swap,.fuse,.flip,.fuse] 3,
  .cycle (some 18) 14 [(0,1),(0,3)] [.swap,.fuse,.flip,.fuse] 3,
  .cycle (some 2) 14 [(0,2),(1,2)] [.flip,.fuse,.flip,.fuse] 2,
  .cycle (some 26) 14 [(0,2),(1,3)] [.flip,.rotate,.flip,.swap,.fuse,.fuse,.fuse] 0,
  .cycle (some 4) 3 [(0,2)] [.flip,.fuse] 2,
  .cycle (some 12) 7 [(1,2)] [.flip,.fuse] 2,
  .cycle (some 20) 7 [(2,3)] [.flip,.fuse] 3,
  .cycle (some 0) 7 [(0,1)] [.flip,.fuse] 1,
  .cycle (some 8) 15 [(0,3)] [.flip,.fuse] 3,
  .cycle (some 4) 15 [(0,2)] [.flip,.fuse] 2]

private def indices : Array (Array Nat) := #[
  #[0,0,0,1,0,1,1,1,0,0,0,2,0,3,1,2,0,0,0,3,0,3,1,3,0,0,0,2,0,3,4,4,0,0,0,1,0,1,1,1,0,0,0,2,0,5,1,5,0,0,0,6,0,3,1,6,0,0,0,6,0,5,4,6],
  #[0,3,1,7,1,3,1,7,0,8,8,8,8,8,8,8,0,3,9,9,3,3,9,9,0,8,8,8,8,8,8,8,0,10,1,10,1,10,1,10,0,8,8,8,8,8,8,8,0,9,9,9,9,9,9,9,0,8,8,8,8,8,8,8],
  #[0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,11],
  #[0,0,0,1,0,1,1,1,0,0,0,2,0,3,1,7,0,0,0,3,0,3,1,3,0,0,0,7,0,3,4,7,0,0,0,1,0,1,1,1,0,0,0,7,0,5,1,7,0,0,0,7,0,3,1,7,0,0,0,7,0,12,12,7],
  #[0,0,0,1,0,1,1,1,0,0,0,2,0,13,1,13,0,0,0,13,0,3,1,13,0,0,0,13,0,13,4,13,0,0,0,1,0,1,1,1,0,0,0,13,0,13,1,13,0,0,0,13,0,13,1,13,0,0,0,13,0,13,4,13],
  #[0,0,0,1,0,1,1,1,0,0,0,14,0,15,1,14,0,0,0,14,0,3,1,14,0,0,0,14,0,15,4,14,0,0,0,1,0,1,1,1,0,0,0,14,0,15,1,14,0,0,0,14,0,16,1,14,0,0,0,14,0,16,16,14],
  #[0,0,0,17,0,3,1,17,0,0,0,17,0,18,17,17,0,0,0,17,0,3,17,17,0,0,0,17,0,18,17,17,0,0,0,17,0,19,1,17,0,0,0,17,0,18,17,17,0,0,0,17,0,19,17,17,0,0,0,17,0,18,17,17],
  #[0,0,0,20,0,20,1,20,0,0,0,20,0,20,21,20,0,0,0,20,0,20,21,20,0,0,0,20,0,20,21,20,0,0,0,20,0,20,1,20,0,0,0,20,0,20,21,20,0,0,0,20,0,20,21,20,0,0,0,20,0,20,21,20],
  #[0,0,0,1,0,1,1,1,0,0,0,22,0,23,1,22,0,0,0,22,0,3,1,22,0,0,0,22,0,23,23,22,0,0,0,1,0,1,1,1,0,0,0,22,0,24,1,22,0,0,0,22,0,24,1,22,0,0,0,22,0,24,23,22],
  #[0,0,0,25,0,3,1,25,0,0,0,25,0,25,17,25,0,0,0,25,0,3,17,25,0,0,0,25,0,25,17,25,0,0,0,25,0,25,1,25,0,0,0,25,0,25,17,25,0,0,0,25,0,25,17,25,0,0,0,25,0,25,17,25],
  #[0,3,1,2,1,3,1,26,0,2,2,2,27,27,26,26,0,3,28,28,3,3,26,26,0,29,28,28,27,27,26,26,0,10,1,10,1,10,1,10,0,10,10,10,10,10,10,10,0,10,10,10,10,10,10,10,0,10,10,10,10,10,10,10],
  #[0,0,0,14,0,30,1,14,0,0,0,14,0,30,31,14,0,0,0,14,0,30,32,14,0,0,0,14,0,30,31,14,0,0,0,14,0,30,1,14,0,0,0,14,0,30,31,14,0,0,0,14,0,30,32,14,0,0,0,14,0,30,31,14],
  #[0,3,1,33,1,3,1,33,0,34,33,33,34,34,33,33,0,3,33,33,3,3,33,33,0,34,33,33,34,34,33,33,0,35,1,33,1,35,1,33,0,34,33,33,34,34,33,33,0,35,33,33,35,35,33,33,0,34,33,33,34,34,33,33],
  #[0,3,1,2,1,3,1,36,0,2,2,2,37,36,38,36,0,3,38,36,3,3,38,36,0,36,38,36,37,36,38,36,0,36,1,36,1,36,1,36,0,36,38,36,37,36,38,36,0,36,38,36,37,36,38,36,0,36,38,36,37,36,38,36]]

private def witness (s : Fin 14) (e : Fin 64) : Cert :=
  pool[((indices[s.val]?.getD #[])[e.val]?).getD 0]?.getD (.low 0)

private def combine (q : Fin 4) (j : Fin 16) : Fin 64 := ⟨q.val*16+j.val,by omega⟩

private def page (s : Fin 14) (q : Fin 4) :=
  (List.finRange 16).all (fun j => check (template s) (combine q j) (witness s (combine q j)))

private theorem page0_0 : page 0 0=true := by decide +kernel
private theorem page0_1 : page 0 1=true := by decide +kernel
private theorem page0_2 : page 0 2=true := by decide +kernel
private theorem page0_3 : page 0 3=true := by decide +kernel
private theorem page1_0 : page 1 0=true := by decide +kernel
private theorem page1_1 : page 1 1=true := by decide +kernel
private theorem page1_2 : page 1 2=true := by decide +kernel
private theorem page1_3 : page 1 3=true := by decide +kernel
private theorem page2_0 : page 2 0=true := by decide +kernel
private theorem page2_1 : page 2 1=true := by decide +kernel
private theorem page2_2 : page 2 2=true := by decide +kernel
private theorem page2_3 : page 2 3=true := by decide +kernel
private theorem page3_0 : page 3 0=true := by decide +kernel
private theorem page3_1 : page 3 1=true := by decide +kernel
private theorem page3_2 : page 3 2=true := by decide +kernel
private theorem page3_3 : page 3 3=true := by decide +kernel
private theorem page4_0 : page 4 0=true := by decide +kernel
private theorem page4_1 : page 4 1=true := by decide +kernel
private theorem page4_2 : page 4 2=true := by decide +kernel
private theorem page4_3 : page 4 3=true := by decide +kernel
private theorem page5_0 : page 5 0=true := by decide +kernel
private theorem page5_1 : page 5 1=true := by decide +kernel
private theorem page5_2 : page 5 2=true := by decide +kernel
private theorem page5_3 : page 5 3=true := by decide +kernel
private theorem page6_0 : page 6 0=true := by decide +kernel
private theorem page6_1 : page 6 1=true := by decide +kernel
private theorem page6_2 : page 6 2=true := by decide +kernel
private theorem page6_3 : page 6 3=true := by decide +kernel
private theorem page7_0 : page 7 0=true := by decide +kernel
private theorem page7_1 : page 7 1=true := by decide +kernel
private theorem page7_2 : page 7 2=true := by decide +kernel
private theorem page7_3 : page 7 3=true := by decide +kernel
private theorem page8_0 : page 8 0=true := by decide +kernel
private theorem page8_1 : page 8 1=true := by decide +kernel
private theorem page8_2 : page 8 2=true := by decide +kernel
private theorem page8_3 : page 8 3=true := by decide +kernel
private theorem page9_0 : page 9 0=true := by decide +kernel
private theorem page9_1 : page 9 1=true := by decide +kernel
private theorem page9_2 : page 9 2=true := by decide +kernel
private theorem page9_3 : page 9 3=true := by decide +kernel
private theorem page10_0 : page 10 0=true := by decide +kernel
private theorem page10_1 : page 10 1=true := by decide +kernel
private theorem page10_2 : page 10 2=true := by decide +kernel
private theorem page10_3 : page 10 3=true := by decide +kernel
private theorem page11_0 : page 11 0=true := by decide +kernel
private theorem page11_1 : page 11 1=true := by decide +kernel
private theorem page11_2 : page 11 2=true := by decide +kernel
private theorem page11_3 : page 11 3=true := by decide +kernel
private theorem page12_0 : page 12 0=true := by decide +kernel
private theorem page12_1 : page 12 1=true := by decide +kernel
private theorem page12_2 : page 12 2=true := by decide +kernel
private theorem page12_3 : page 12 3=true := by decide +kernel
private theorem page13_0 : page 13 0=true := by decide +kernel
private theorem page13_1 : page 13 1=true := by decide +kernel
private theorem page13_2 : page 13 2=true := by decide +kernel
private theorem page13_3 : page 13 3=true := by decide +kernel
private theorem checked : ∀ s q, page s q=true
  | 0,0 => page0_0
  | 0,1 => page0_1
  | 0,2 => page0_2
  | 0,3 => page0_3
  | 1,0 => page1_0
  | 1,1 => page1_1
  | 1,2 => page1_2
  | 1,3 => page1_3
  | 2,0 => page2_0
  | 2,1 => page2_1
  | 2,2 => page2_2
  | 2,3 => page2_3
  | 3,0 => page3_0
  | 3,1 => page3_1
  | 3,2 => page3_2
  | 3,3 => page3_3
  | 4,0 => page4_0
  | 4,1 => page4_1
  | 4,2 => page4_2
  | 4,3 => page4_3
  | 5,0 => page5_0
  | 5,1 => page5_1
  | 5,2 => page5_2
  | 5,3 => page5_3
  | 6,0 => page6_0
  | 6,1 => page6_1
  | 6,2 => page6_2
  | 6,3 => page6_3
  | 7,0 => page7_0
  | 7,1 => page7_1
  | 7,2 => page7_2
  | 7,3 => page7_3
  | 8,0 => page8_0
  | 8,1 => page8_1
  | 8,2 => page8_2
  | 8,3 => page8_3
  | 9,0 => page9_0
  | 9,1 => page9_1
  | 9,2 => page9_2
  | 9,3 => page9_3
  | 10,0 => page10_0
  | 10,1 => page10_1
  | 10,2 => page10_2
  | 10,3 => page10_3
  | 11,0 => page11_0
  | 11,1 => page11_1
  | 11,2 => page11_2
  | 11,3 => page11_3
  | 12,0 => page12_0
  | 12,1 => page12_1
  | 12,2 => page12_2
  | 12,3 => page12_3
  | 13,0 => page13_0
  | 13,1 => page13_1
  | 13,2 => page13_2
  | 13,3 => page13_3
private theorem cell (s : Fin 14) (e : Fin 64) :
    check (template s) e (witness s e)=true := by
  let q : Fin 4 := ⟨e.val/16,by have := e.isLt; omega⟩
  let j : Fin 16 := ⟨e.val%16,Nat.mod_lt _ (by decide)⟩
  have eq : combine q j=e := Fin.ext (by dsimp [combine,q,j]; omega)
  exact eq ▸ List.all_eq_true.mp (checked s q) j (List.mem_finRange _)

-- END ROOT CELLS

/-- All boundary-edge completions of any of the fourteen common root templates
either miss a degree requirement or contain one of the four target cycles. -/
theorem root_forces {n} (G H : SimpleGraphFin n) (C : Fin 4 → Fin n) (I : Fin n → Prop)
    (s : Fin 14) (real : Realizes H C I shape4 (template s)) (inj : Function.Injective C)
    (sep : ∀ i, ¬I (C i)) (minimum : ∀ z, 3≤G.degree z) (all : union H (rootEdges G C)=G) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32 := by
  obtain ⟨m,encoding⟩ := encode G C
  exact check_sound G H C I inj sep minimum all real encoding _ (cell s m)


end ErdosGyarfas.Round7Proof.WidthFour.RootCatalogue
