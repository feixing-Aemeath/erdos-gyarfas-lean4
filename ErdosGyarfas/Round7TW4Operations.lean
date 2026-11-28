import ErdosGyarfas.Round7TW4Incidence
import ErdosGyarfas.Round7TW4Decomposition

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Operations

open Decomposition

/-- A certified lookup may skip some shape products. Every accepted entry really
concatenates to the specified output shape. -/
structure ProductLookup {w k} (shapes : Fin k → Shape w) where
  forest : Fin k → Fin k → Fin k → Bool
  sound : ∀ i j h, forest i j h=true → compose (shapes i) (shapes j) = some (.forest (shapes h))

def directLookup {w k} (shapes : Fin k → Shape w) : ProductLookup shapes :=
  ⟨fun i j h => decide (compose (shapes i) (shapes j) = some (.forest (shapes h))),
    fun _ _ _ e => of_decide_eq_true e⟩

def lookup5 : ProductLookup shape5 where
  forest i j h := decide (Incidence.code i.val j.val=h.val+2)
  sound i j h yes := by
    rw [Incidence.correct,of_decide_eq_true yes]
    simp [Incidence.decode,h.isLt]

/-- For each output shape, the certificate may nominate only those products
needed for its claimed bits. Direct reuse of either input is always available. -/
def supplied {w k sh} (table : @ProductLookup w k sh) (s t : State w k)
    (h : Fin k) : List (Fin k × Fin k) → Nat
  | [] => s.mask h ||| t.mask h
  | (i,j)::ps =>
    let rest := supplied table s t h ps
    if table.forest i j h then convolution (s.mask i) (t.mask j) ||| rest else rest

private theorem supply_sound {n w k sh} (table : @ProductLookup w k sh)
    {H K : SimpleGraphFin n} {B : Fin w → Fin n} {I J} {s t : State w k}
    (lhs : Realizes H B I sh s) (rhs : Realizes K B J sh t)
    (cleanL : Clean B I H) (cleanR : Clean B J K) (away : Disjoint I J)
    (h) (ps) (l) (hl : l<32) (present : (supplied table s t h ps).testBit l=true) :
    Forest (union H K) B (fun z => I z ∨ J z) (sh h) l := by
  have leL (i j) (e : H.adj i j=true) : (union H K).adj i j=true := adj_union.mpr (.inl e)
  have leR (i j) (e : K.adj i j=true) : (union H K).adj i j=true := adj_union.mpr (.inr e)
  induction ps with
  | nil =>
    rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans present) with p|p
    · exact ((lhs.paths h l hl p).mapGraph leL).interior_mono (fun _ => Or.inl)
    · exact ((rhs.paths h l hl p).mapGraph leR).interior_mono (fun _ => Or.inr)
  | cons pair ps ih =>
    obtain ⟨i,j⟩ := pair
    simp only [supplied] at present
    split at present
    · next ok =>
      rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans present) with hit|tail
      · exact forest_of_convolution lhs rhs leL leR cleanL.injective away
          (fun z hz => cleanL.separate _ hz ⟨z,rfl⟩) (fun z hz => cleanR.separate _ hz ⟨z,rfl⟩)
          i j (table.sound i j h ok) hit
      · exact ih tail
    · exact ih present

def subsetBits (a b : Nat) := (a &&& b)==a

theorem subsetBits_bit {a b} (inc : subsetBits a b=true) (j : Nat) (ha : a.testBit j=true) :
    b.testBit j=true := by
  have eq : a &&& b=a := eq_of_beq inc
  have atj := congrArg (fun n : Nat => n.testBit j) eq
  simpa [ha] using atj

private theorem degree_join {a b c x y z : Nat} (h : c≤a+b) (l : min 3 a≤x)
    (r : min 3 b≤y) (cap : min 3 (x+y) ≤ z) : min 3 c ≤ z := by omega

/-- A successful sparse closure certificate may omit any unneeded input paths.
All graph operations below use actual edges of the input pieces. -/
theorem join_sound {n w k sh} (table : @ProductLookup w k sh)
    {H K : SimpleGraphFin n} {B : Fin w → Fin n} {I J} {s t out : State w k}
    (lhs : Realizes H B I sh s) (rhs : Realizes K B J sh t)
    (cleanL : Clean B I H) (cleanR : Clean B J K) (away : Disjoint I J)
    (take : Fin k → List (Fin k × Fin k))
    (cap : ∀ i, min 3 ((s.deg i).val+(t.deg i).val) ≤ (out.deg i).val)
    (subset : ∀ h, subsetBits (out.mask h) (supplied table s t h (take h))=true) :
    Realizes (union H K) B (fun z => I z ∨ J z) sh out :=
  ⟨fun i => degree_join (degree_union_le H K _) (lhs.degree i) (rhs.degree i) (cap i),
    fun h l hl bit => supply_sound table lhs rhs cleanL cleanR away h (take h) l hl
      (subsetBits_bit (subset h) l bit)⟩

/-- Under face substitution an old label becomes the last label exactly at
the slot vacated by the newly introduced vertex. -/
def faceSlot (i a : Fin 4) : Fin 5 := if a=i then Fin.last 4 else a.castSucc

private def down (i : Fin 4) (j : Fin 5) : Fin 4 := if h : j.val<4 then ⟨j.val,h⟩ else i
private def strip (j : Fin 5) : Fin 4 := down 0 j

private theorem onFace {n} (B : Fin 4 → Fin n) (x : Fin n) (i j : Fin 4) :
    Round5Proof.Elimination.replace B i x j = extended B x (faceSlot i j) := by
  by_cases e : j=i
  · subst j; simp only [Round5Proof.Elimination.replace,faceSlot,ite_true]; exact (extended_last B x).symm
  · simp [Round5Proof.Elimination.replace,faceSlot,e]

-- BEGIN FACE DATA
def sourceFace (i : Fin 4) (h : Fin 111) : Nat :=
  (((#[0x7d7f57d3f47cff37cbf27effafedfa7c7f17c3ffe01f9fe3f97ff987dff6fddffe99fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7ff397ff187fef77fed67ff7b7ff5a7ffffffffffffffffffffffffffffffffffffff1ffe2ffc3ffe3ff07d7ffa7ff57ffaffd1f3ffe5ffcdffe7ff27ffffffffffffffffff,0x7ffffded5a7fffffffffffffffffffffef77fff6fd9ffce5fffe3f87ffffffffffffff9fe6fffff2ff3f27febfabffffd3fd7d1ffffffffffffffffffc7ff87ff17ff8ffc1f,0x7ffffffffffffffded5a7ffffffffffffffce5f8fe1ffffffffffffffef77fff6fd9ffffff5fd5f4fffa47fffffffffffffffffff9fe6fffff2ff3f27fe3f8bffffc3fc7c1f] : Array Nat)[i.val]?.getD 0) >>> (5*h.val)) &&& 31

def unproject (h : Fin 27) (b : Bool) : Fin 111 :=
  ⟨(((#[0x78802b566c57911e2c37cf5db94a8d09d2e5498f121c281,0x9cc8bbd76e5b992e549850603f54a5426386cd181c3460a] : Array Nat)[b.toNat]?.getD 0) >>> (7*h.val) &&& 127)%111,Nat.mod_lt _ (by decide)⟩
-- END FACE DATA

private def liftMiddle (i : Fin 4) (h : Fin 111) (j : Fin 27) : Shape 5 :=
  ⟨(shape4 j).arcs.map (fun (a,b) => (faceSlot i a,faceSlot i b)),(shape5 h).used⟩

private def liftCell (i : Fin 4) (h : Fin 111) : Bool :=
  if hh : sourceFace i h < 27 then
    let j : Fin 27 := ⟨sourceFace i h,hh⟩
    decide (compose (liftMiddle i h j) ⟨[],0⟩ = some (.forest (shape5 h))) &&
    (List.finRange 4).all (fun a => !(shape4 j).used.testBit a.val || (shape5 h).used.testBit (faceSlot i a).val)
  else true

private def projectCell (h : Fin 27) (b : Bool) : Bool :=
  let s := shape5 (unproject h b)
  let t := shape4 h
  decide (s.arcs.map (fun (a,b) => (strip a,strip b))=t.arcs) &&
    s.arcs.all (fun (a,b) => decide (a.val<4 ∧ b.val<4)) &&
    (List.finRange 4).all (fun a => !s.used.testBit a.val || t.used.testBit a.val)

-- BEGIN FACE CHECKS
private theorem lf0_0 : (List.range 20).all (fun j => liftCell 0 ⟨(0+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf0_20 : (List.range 20).all (fun j => liftCell 0 ⟨(20+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf0_40 : (List.range 20).all (fun j => liftCell 0 ⟨(40+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf0_60 : (List.range 20).all (fun j => liftCell 0 ⟨(60+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf0_80 : (List.range 20).all (fun j => liftCell 0 ⟨(80+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf0_100 : (List.range 11).all (fun j => liftCell 0 ⟨(100+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem l0 (h : Fin 111) : liftCell 0 h=true := by
  have cap := h.isLt
  by_cases e : h.val<20
  · have eq : (⟨(0+(h.val-0))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (0+(h.val-0))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf0_0 (h.val-0) (List.mem_range.mpr (by omega))
  by_cases e : h.val<40
  · have eq : (⟨(20+(h.val-20))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (20+(h.val-20))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf0_20 (h.val-20) (List.mem_range.mpr (by omega))
  by_cases e : h.val<60
  · have eq : (⟨(40+(h.val-40))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (40+(h.val-40))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf0_40 (h.val-40) (List.mem_range.mpr (by omega))
  by_cases e : h.val<80
  · have eq : (⟨(60+(h.val-60))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (60+(h.val-60))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf0_60 (h.val-60) (List.mem_range.mpr (by omega))
  by_cases e : h.val<100
  · have eq : (⟨(80+(h.val-80))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (80+(h.val-80))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf0_80 (h.val-80) (List.mem_range.mpr (by omega))
  by_cases e : h.val<111
  · have eq : (⟨(100+(h.val-100))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (100+(h.val-100))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf0_100 (h.val-100) (List.mem_range.mpr (by omega))
  omega
private theorem lf1_0 : (List.range 20).all (fun j => liftCell 1 ⟨(0+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf1_20 : (List.range 20).all (fun j => liftCell 1 ⟨(20+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf1_40 : (List.range 20).all (fun j => liftCell 1 ⟨(40+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf1_60 : (List.range 20).all (fun j => liftCell 1 ⟨(60+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf1_80 : (List.range 20).all (fun j => liftCell 1 ⟨(80+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf1_100 : (List.range 11).all (fun j => liftCell 1 ⟨(100+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem l1 (h : Fin 111) : liftCell 1 h=true := by
  have cap := h.isLt
  by_cases e : h.val<20
  · have eq : (⟨(0+(h.val-0))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (0+(h.val-0))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf1_0 (h.val-0) (List.mem_range.mpr (by omega))
  by_cases e : h.val<40
  · have eq : (⟨(20+(h.val-20))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (20+(h.val-20))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf1_20 (h.val-20) (List.mem_range.mpr (by omega))
  by_cases e : h.val<60
  · have eq : (⟨(40+(h.val-40))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (40+(h.val-40))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf1_40 (h.val-40) (List.mem_range.mpr (by omega))
  by_cases e : h.val<80
  · have eq : (⟨(60+(h.val-60))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (60+(h.val-60))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf1_60 (h.val-60) (List.mem_range.mpr (by omega))
  by_cases e : h.val<100
  · have eq : (⟨(80+(h.val-80))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (80+(h.val-80))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf1_80 (h.val-80) (List.mem_range.mpr (by omega))
  by_cases e : h.val<111
  · have eq : (⟨(100+(h.val-100))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (100+(h.val-100))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf1_100 (h.val-100) (List.mem_range.mpr (by omega))
  omega
private theorem lf2_0 : (List.range 20).all (fun j => liftCell 2 ⟨(0+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf2_20 : (List.range 20).all (fun j => liftCell 2 ⟨(20+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf2_40 : (List.range 20).all (fun j => liftCell 2 ⟨(40+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf2_60 : (List.range 20).all (fun j => liftCell 2 ⟨(60+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf2_80 : (List.range 20).all (fun j => liftCell 2 ⟨(80+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf2_100 : (List.range 11).all (fun j => liftCell 2 ⟨(100+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem l2 (h : Fin 111) : liftCell 2 h=true := by
  have cap := h.isLt
  by_cases e : h.val<20
  · have eq : (⟨(0+(h.val-0))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (0+(h.val-0))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf2_0 (h.val-0) (List.mem_range.mpr (by omega))
  by_cases e : h.val<40
  · have eq : (⟨(20+(h.val-20))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (20+(h.val-20))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf2_20 (h.val-20) (List.mem_range.mpr (by omega))
  by_cases e : h.val<60
  · have eq : (⟨(40+(h.val-40))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (40+(h.val-40))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf2_40 (h.val-40) (List.mem_range.mpr (by omega))
  by_cases e : h.val<80
  · have eq : (⟨(60+(h.val-60))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (60+(h.val-60))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf2_60 (h.val-60) (List.mem_range.mpr (by omega))
  by_cases e : h.val<100
  · have eq : (⟨(80+(h.val-80))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (80+(h.val-80))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf2_80 (h.val-80) (List.mem_range.mpr (by omega))
  by_cases e : h.val<111
  · have eq : (⟨(100+(h.val-100))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (100+(h.val-100))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf2_100 (h.val-100) (List.mem_range.mpr (by omega))
  omega
private theorem lf3_0 : (List.range 20).all (fun j => liftCell 3 ⟨(0+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf3_20 : (List.range 20).all (fun j => liftCell 3 ⟨(20+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf3_40 : (List.range 20).all (fun j => liftCell 3 ⟨(40+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf3_60 : (List.range 20).all (fun j => liftCell 3 ⟨(60+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf3_80 : (List.range 20).all (fun j => liftCell 3 ⟨(80+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem lf3_100 : (List.range 11).all (fun j => liftCell 3 ⟨(100+j)%111,Nat.mod_lt _ (by decide)⟩)=true := by decide +kernel
private theorem l3 (h : Fin 111) : liftCell 3 h=true := by
  have cap := h.isLt
  by_cases e : h.val<20
  · have eq : (⟨(0+(h.val-0))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (0+(h.val-0))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf3_0 (h.val-0) (List.mem_range.mpr (by omega))
  by_cases e : h.val<40
  · have eq : (⟨(20+(h.val-20))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (20+(h.val-20))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf3_20 (h.val-20) (List.mem_range.mpr (by omega))
  by_cases e : h.val<60
  · have eq : (⟨(40+(h.val-40))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (40+(h.val-40))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf3_40 (h.val-40) (List.mem_range.mpr (by omega))
  by_cases e : h.val<80
  · have eq : (⟨(60+(h.val-60))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (60+(h.val-60))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf3_60 (h.val-60) (List.mem_range.mpr (by omega))
  by_cases e : h.val<100
  · have eq : (⟨(80+(h.val-80))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (80+(h.val-80))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf3_80 (h.val-80) (List.mem_range.mpr (by omega))
  by_cases e : h.val<111
  · have eq : (⟨(100+(h.val-100))%111,Nat.mod_lt _ (by decide)⟩ : Fin 111) = h := Fin.ext (by change (100+(h.val-100))%111=h.val; omega)
    exact eq ▸ List.all_eq_true.mp lf3_100 (h.val-100) (List.mem_range.mpr (by omega))
  omega
private theorem liftChecked (i : Fin 4) (h : Fin 111) : liftCell i h=true := by
  match i with
  | 0 => exact l0 h
  | 1 => exact l1 h
  | 2 => exact l2 h
  | 3 => exact l3 h
private theorem pc0 : ∀ b, projectCell 0 b=true := by decide +kernel
private theorem pc1 : ∀ b, projectCell 1 b=true := by decide +kernel
private theorem pc2 : ∀ b, projectCell 2 b=true := by decide +kernel
private theorem pc3 : ∀ b, projectCell 3 b=true := by decide +kernel
private theorem pc4 : ∀ b, projectCell 4 b=true := by decide +kernel
private theorem pc5 : ∀ b, projectCell 5 b=true := by decide +kernel
private theorem pc6 : ∀ b, projectCell 6 b=true := by decide +kernel
private theorem pc7 : ∀ b, projectCell 7 b=true := by decide +kernel
private theorem pc8 : ∀ b, projectCell 8 b=true := by decide +kernel
private theorem pc9 : ∀ b, projectCell 9 b=true := by decide +kernel
private theorem pc10 : ∀ b, projectCell 10 b=true := by decide +kernel
private theorem pc11 : ∀ b, projectCell 11 b=true := by decide +kernel
private theorem pc12 : ∀ b, projectCell 12 b=true := by decide +kernel
private theorem pc13 : ∀ b, projectCell 13 b=true := by decide +kernel
private theorem pc14 : ∀ b, projectCell 14 b=true := by decide +kernel
private theorem pc15 : ∀ b, projectCell 15 b=true := by decide +kernel
private theorem pc16 : ∀ b, projectCell 16 b=true := by decide +kernel
private theorem pc17 : ∀ b, projectCell 17 b=true := by decide +kernel
private theorem pc18 : ∀ b, projectCell 18 b=true := by decide +kernel
private theorem pc19 : ∀ b, projectCell 19 b=true := by decide +kernel
private theorem pc20 : ∀ b, projectCell 20 b=true := by decide +kernel
private theorem pc21 : ∀ b, projectCell 21 b=true := by decide +kernel
private theorem pc22 : ∀ b, projectCell 22 b=true := by decide +kernel
private theorem pc23 : ∀ b, projectCell 23 b=true := by decide +kernel
private theorem pc24 : ∀ b, projectCell 24 b=true := by decide +kernel
private theorem pc25 : ∀ b, projectCell 25 b=true := by decide +kernel
private theorem pc26 : ∀ b, projectCell 26 b=true := by decide +kernel
private theorem projectChecked (h : Fin 27) (b : Bool) : projectCell h b=true := by
  match h with
  | 0 => exact pc0 b
  | 1 => exact pc1 b
  | 2 => exact pc2 b
  | 3 => exact pc3 b
  | 4 => exact pc4 b
  | 5 => exact pc5 b
  | 6 => exact pc6 b
  | 7 => exact pc7 b
  | 8 => exact pc8 b
  | 9 => exact pc9 b
  | 10 => exact pc10 b
  | 11 => exact pc11 b
  | 12 => exact pc12 b
  | 13 => exact pc13 b
  | 14 => exact pc14 b
  | 15 => exact pc15 b
  | 16 => exact pc16 b
  | 17 => exact pc17 b
  | 18 => exact pc18 b
  | 19 => exact pc19 b
  | 20 => exact pc20 b
  | 21 => exact pc21 b
  | 22 => exact pc22 b
  | 23 => exact pc23 b
  | 24 => exact pc24 b
  | 25 => exact pc25 b
  | 26 => exact pc26 b
  | ⟨j+27,h⟩ => omega
-- END FACE CHECKS

def liftState (i : Fin 4) (s : State 4 27) : State 5 111 where
  deg j := if j=i.castSucc then 0 else s.deg (down i j)
  mask h := if h=0 then 1 else
    if e : sourceFace i h < 27 then s.mask ⟨sourceFace i h,e⟩ else 0

theorem lift_sound {n H B x I s} (i : Fin 4)
    (r : @Realizes n 4 27 H (Round5Proof.Elimination.replace B i x) I shape4 s)
    (clean : Clean (Round5Proof.Elimination.replace B i x) I H)
    (inj : Function.Injective (extended B x)) (fresh : ∀ z, I z → ¬ OnBag (extended B x) z) :
    Realizes H (extended B x) I shape5 (liftState i s) := by
  let D := extended B x
  have unoccupied (a : Fin 4) : faceSlot i a ≠ i.castSucc := by
    intro h
    by_cases e : a=i <;> simp [faceSlot,e] at h
    · have t := congrArg Fin.val h; simp at t; omega
    · exact e (Fin.ext (congrArg (fun a : Fin 5 => a.val) h))
  constructor
  · intro a
    by_cases ea : a=i.castSucc
    · subst a
      have no (z) : H.adj (D i.castSucc) z=false := by
        cases e : H.adj (D i.castSucc) z with
        | false => rfl
        | true =>
          rcases (clean.supports _ _ e).1 with ⟨b,eq⟩|h
          · exact False.elim (unoccupied b (inj (((onFace B x i b).symm).trans eq)))
          · exact False.elim (fresh _ h ⟨_,rfl⟩)
      change min 3 ((List.finRange n).countP (H.adj (D i.castSucc))) ≤ _
      simp [no,liftState]
    · have old : faceSlot i (down i a) = a := by
        apply Fin.ext
        by_cases h : a.val<4
        · have ne : (⟨a.val,h⟩ : Fin 4)≠i := fun e => ea (Fin.ext (congrArg (fun z : Fin 4 => z.val) e))
          simp [down,h,faceSlot,ne]
        · have e : a.val=4 := by have := a.isLt; omega
          simp [down,faceSlot,e]; rfl
      have eq := (onFace B x i (down i a)).trans (congrArg (extended B x) old)
      simpa [liftState,ea,eq] using r.degree (down i a)
  · intro h l hl bit
    by_cases empty : h=0
    · subst h
      have len : l=0 := by
        change (1:Nat).testBit l=true at bit
        change (2^0 : Nat).testBit l=true at bit
        exact (of_decide_eq_true (Nat.testBit_two_pow.symm.trans bit)).symm
      exact len.symm ▸ Forest.empty H (extended B x) I
    · by_cases ok : sourceFace i h<27
      · let j : Fin 27 := ⟨sourceFace i h,ok⟩
        have old : (s.mask j).testBit l=true := by simpa [liftState,empty,ok,j] using bit
        have test := liftChecked i h
        simp only [liftCell,dite_eq_left ok,Bool.and_eq_true] at test
        have sc (a) : ¬I (D a) := fun hi => fresh _ hi ⟨a,rfl⟩
        have shifted : Forest H D I (liftMiddle i h j) l := by
          apply (r.paths j l hl old).rebase (faceSlot i) inj sc
            (fun a b _ => ⟨onFace B x i a,onFace B x i b⟩) rfl
          intro z hz
          apply hz.imp_right
          rintro ⟨a,m,eq⟩
          have yes := List.all_eq_true.mp test.2 a (List.mem_finRange a)
          exact ⟨faceSlot i a,by change (shape5 h).used.testBit (faceSlot i a).val=true; simpa [m,j] using yes,(onFace B x i a).symm.trans eq⟩
        have done := compose_forest_sound shifted (Forest.empty H D (fun _ => False)) inj
          (fun _ _ q => q) sc (fun _ q => q) (of_decide_eq_true test.1)
        exact done.interior_mono (fun _ q => q.elim id False.elim)
      · simp [liftState,empty,ok] at bit

def projectState (s : State 5 111) : State 4 27 where
  deg i := s.deg i.castSucc
  mask h := s.mask (unproject h false) ||| s.mask (unproject h true)

theorem project_sound {n H B x I s}
    (r : @Realizes n 5 111 H (extended B x) I shape5 s)
    (clean : Clean (extended B x) I H) :
    Realizes H B (fun z => z=x ∨ I z) shape4 (projectState s) := by
  have diff (i : Fin 4) : B i≠x := by
    intro e
    have same := clean.injective ((extended_at B x i).trans (e.trans (extended_last B x).symm))
    have v := congrArg Fin.val same; simp at v; omega
  have proj (h : Fin 27) (b : Bool) (l : Nat) (hl : l<32) (bit : (s.mask (unproject h b)).testBit l=true) :
      Forest H B (fun z => z=x ∨ I z) (shape4 h) l := by
    have row := projectChecked h b
    simp only [projectCell,Bool.and_eq_true] at row
    have old (j : Fin 5) (lo : j.val<4) : extended B x j=B (strip j) := by simp [extended,strip,down,lo]
    apply (r.paths _ _ hl bit).rebase strip
      (fun a c e => Fin.ext (congrArg (fun t : Fin 5 => t.val)
        (clean.injective ((extended_at B x a).trans (e.trans (extended_at B x c).symm))))) (fun j q => q.elim (diff j)
        (fun v => clean.separate _ v ⟨j.castSucc,extended_at B x j⟩))
    · intro j k mem
      obtain ⟨ja,ka⟩ := of_decide_eq_true (List.all_eq_true.mp row.1.2 (j,k) mem)
      exact ⟨old j ja,old k ka⟩
    · exact of_decide_eq_true row.1.1
    · rintro z (hi|⟨j,hj,rfl⟩)
      · exact .inl (.inr hi)
      · by_cases lo : j.val<4
        · let k : Fin 4 := ⟨j.val,lo⟩
          have m := List.all_eq_true.mp row.2 k (List.mem_finRange k)
          exact .inr ⟨k,by simpa [k,hj] using m,by simp [extended,k,lo]⟩
        · exact .inl (.inl (by simp [extended,lo]))
  refine ⟨fun j => by simpa [projectState] using r.degree j.castSucc,?_⟩
  intro h l hl bit
  exact (Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans bit)).elim (proj h false l hl) (proj h true l hl)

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

private def encodeSpokes {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) (x : Fin n) : Fin 16 :=
  let fs := List.ofFn fun j => G.adj (B j) x
  ⟨bits fs, by simpa [fs] using bits_lt fs⟩

private theorem encodeSpokes_at {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) (x : Fin n) (j : Fin 4) :
    (encodeSpokes G B x).val.testBit j.val = G.adj (B j) x := by
  let f := fun i => G.adj (B i) x
  have lo : j.val < (List.ofFn f).length := by simp
  exact (bits_at _ _ lo).trans (List.getElem_ofFn (f := f) lo)

private def spokeMask (m : Fin 16) (s : Shape 5) : Nat :=
  if s=⟨[],0⟩ then 1 else
  match s.arcs with
  | [(a,b)] =>
    if s.used=0 ∧ a.val<4 ∧ b=Fin.last 4 ∧ m.val.testBit a.val=true then 2 else
    if s.used=16 ∧ a.val<4 ∧ b.val<4 ∧ m.val.testBit a.val=true ∧ m.val.testBit b.val=true then 4 else 0
  | _ => 0

/-- The star on five boundary vertices before any face is attached. -/
def starState (m : Fin 16) : State 5 111 where
  deg a :=
    let d := if a.val<4 then (m.val.testBit a.val).toNat else
      ((List.finRange 4).filter (fun i => m.val.testBit i.val)).length
    ⟨min 3 d, by omega⟩
  mask h := spokeMask m (shape5 h)

private theorem singleton_length {i l : Nat} (h : (2^i).testBit l=true) : l=i :=
  (of_decide_eq_true (Nat.testBit_two_pow.symm.trans h)).symm

private theorem two_edges {n w G B I} (a b c : Fin w) (inj : Function.Injective B)
    (e : G.adj (B a) (B b)=true) (f : G.adj (B b) (B c)=true) :
    @Forest n w G B I ⟨[(a,c)],1 <<< b.val⟩ 2 := by
  let u := Forest.edge (I := fun _ => False) a b e
  let v := Forest.edge (I := fun _ => False) b c f
  have z := u.join v (fun _ bad _ => bad) (fun _ bad => bad) (fun _ bad => bad)
    (by simp)
  have done := move_sound inj z (op := Move.fuse)
    (show move ((⟨[(a,b)],0⟩ : Shape w).union ⟨[(b,c)],0⟩) .fuse = some ⟨[(a,c)],1 <<< b.val⟩ by
      simp [move,Shape.union])
  exact done.interior_mono (fun _ q => q.elim False.elim False.elim)

private theorem spoke_forest {n G B x} {m : Fin 16}
    (inj : Function.Injective (extended B x))
    (edge : ∀ a : Fin 4, m.val.testBit a.val=true → (star G B x).adj (B a) x=true)
    (s : Shape 5) {l} (bit : (spokeMask m s).testBit l=true) :
    @Forest n 5 (star G B x) (extended B x) (fun _ => False) s l := by
  by_cases empty : s=⟨[],0⟩
  · subst s
    change (2^0 : Nat).testBit l=true at bit
    exact (singleton_length bit).symm ▸ Forest.empty _ _ _
  · unfold spokeMask at bit
    rw [ite_eq_right empty] at bit
    split at bit
    · next a b pairs =>
      split at bit
      · next h =>
        obtain ⟨m0,la,rfl,active⟩ := h
        have shape : s=⟨[(a,Fin.last 4)],0⟩ := by cases s; simp_all
        have p : (star G B x).adj (extended B x a) (extended B x (Fin.last 4)) = true := by
          rw [extended_last]; simpa only [extended,dite_eq_left la] using edge ⟨a.val,la⟩ active
        change (2^1 : Nat).testBit l=true at bit
        exact shape.symm ▸ (singleton_length bit).symm ▸ Forest.edge a (Fin.last 4) p
      · split at bit
        · next h =>
          obtain ⟨m0,la,lb,ea,eb⟩ := h
          have shape : s=⟨[(a,b)],16⟩ := by cases s; simp_all
          have p : (star G B x).adj (extended B x a) (extended B x (Fin.last 4)) = true := by
            rw [extended_last]; simpa only [extended,dite_eq_left la] using edge ⟨a.val,la⟩ ea
          have q : (star G B x).adj (extended B x (Fin.last 4)) (extended B x b) = true := by
            rw [(star G B x).symm]
            rw [extended_last]; simpa only [extended,dite_eq_left lb] using edge ⟨b.val,lb⟩ eb
          change (2^2 : Nat).testBit l=true at bit
          exact shape.symm ▸ (singleton_length bit).symm ▸ two_edges a (Fin.last 4) b inj p q
        · simp at bit
    · simp at bit

theorem star_sound {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) (x : Fin n)
    (inj : Function.Injective (extended B x)) :
    ∃ m : Fin 16, Realizes (star G B x) (extended B x) (fun _ => False) shape5 (starState m) := by
  let m := encodeSpokes G B x
  let H := star G B x
  have flag (i : Fin 4) : m.val.testBit i.val = G.adj (B i) x := encodeSpokes_at ..
  have diff (j : Fin 4) : B j ≠ x := by
    intro e
    have es := inj ((extended_at B x j).trans (e.trans (extended_last B x).symm))
    have v := congrArg Fin.val es; simp at v; omega
  have edge (j : Fin 4) (h : m.val.testBit j.val=true) : H.adj (B j) x = true :=
    adj_star.mpr ⟨(flag j).symm.trans h,.inr ⟨rfl,⟨j,rfl⟩⟩⟩
  have center : H.degree x ≤ ((List.finRange 4).filter (fun j => m.val.testBit j.val)).length := by
    let pool := ((List.finRange 4).filter (fun j => m.val.testBit j.val)).map B
    have incl : (List.finRange n).filter (H.adj x) ⊆ pool := by
      intro z hz
      obtain ⟨adj,sp⟩ := adj_star.mp (List.mem_filter.mp hz).2
      rcases sp with ⟨_,j,rfl⟩|⟨rfl,j,e⟩
      · exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,(flag j).trans ((G.symm _ _).trans adj)⟩,rfl⟩
      · exact False.elim (diff j e)
    have h := List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _) incl
    simpa [SimpleGraphFin.degree,List.countP_eq_length_filter,pool] using h
  have port (j : Fin 4) : H.degree (B j) ≤ (m.val.testBit j.val).toNat := by
    let pool := if m.val.testBit j.val then [x] else []
    have incl : (List.finRange n).filter (H.adj (B j)) ⊆ pool := by
      intro z hz
      obtain ⟨adj,sp⟩ := adj_star.mp (List.mem_filter.mp hz).2
      rcases sp with ⟨e,_⟩|⟨rfl,_⟩
      · exact False.elim (diff j e)
      · simp [pool,(flag j).trans adj]
    have h := List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _) incl
    change ((List.finRange n).countP (H.adj (B j))) ≤ _
    rw [List.countP_eq_length_filter]
    cases e : m.val.testBit j.val <;> simpa [pool,e] using h
  have mono (a b : Nat) (ab : a ≤ b) : min 3 a ≤ min 3 b := by omega
  refine ⟨m,?_,fun h l _ bit => spoke_forest inj edge (shape5 h) bit⟩
  intro j
  by_cases lo : j.val<4
  · have h : (star G B x).degree (B ⟨j.val,lo⟩) ≤ (m.val.testBit j.val).toNat := port _
    simp only [starState,extended,dite_eq_left lo,ite_eq_left lo]
    exact mono _ _ h
  · have h : (star G B x).degree x ≤ ((List.finRange 4).filter (fun j => m.val.testBit j.val)).length := center
    simp only [starState,extended,dite_eq_right lo,ite_eq_right lo]
    exact mono _ _ h

def emptyState : State 4 27 := ⟨fun _ => 0,fun _ => 0⟩

theorem empty_sound {n} (B : Fin 4 → Fin n) :
    Realizes (zero n) B (fun _ => False) shape4 emptyState := by
  refine ⟨fun i => ?_,by intro h l hl bit; simp [emptyState] at bit⟩
  simp [SimpleGraphFin.degree,zero,emptyState]

end ErdosGyarfas.Round7Proof.WidthFour.Operations
