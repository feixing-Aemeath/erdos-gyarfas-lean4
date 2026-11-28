import ErdosGyarfas.Problem
import ErdosGyarfas.Round5Proof
import ErdosGyarfas.Round6Proof

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour

open Structural

/-- Endpoint pairs in a chosen order and the boundary vertices allowed in their interiors. -/
structure Shape (w : Nat) where
  arcs : List (Fin w × Fin w)
  used : Nat
deriving DecidableEq, Repr

-- BEGIN INCIDENCE SHAPES
/-- The 27 shapes in the independent width-4 engine's index order. -/
def shape4 (h : Fin 27) : Shape 4 :=
  (#[⟨[(0,1)],0⟩,
    ⟨[(0,1)],4⟩,
    ⟨[(0,1)],8⟩,
    ⟨[(0,1)],12⟩,
    ⟨[(0,2)],0⟩,
    ⟨[(0,2)],2⟩,
    ⟨[(0,2)],8⟩,
    ⟨[(0,2)],10⟩,
    ⟨[(0,3)],0⟩,
    ⟨[(0,3)],2⟩,
    ⟨[(0,3)],4⟩,
    ⟨[(0,3)],6⟩,
    ⟨[(1,2)],0⟩,
    ⟨[(1,2)],1⟩,
    ⟨[(1,2)],8⟩,
    ⟨[(1,2)],9⟩,
    ⟨[(1,3)],0⟩,
    ⟨[(1,3)],1⟩,
    ⟨[(1,3)],4⟩,
    ⟨[(1,3)],5⟩,
    ⟨[(2,3)],0⟩,
    ⟨[(2,3)],1⟩,
    ⟨[(2,3)],2⟩,
    ⟨[(2,3)],3⟩,
    ⟨[(0,1),(2,3)],0⟩,
    ⟨[(0,2),(1,3)],0⟩,
    ⟨[(0,3),(1,2)],0⟩] : Array (Shape 4))[h.val]?.getD ⟨[],0⟩

/-- The 111 shapes in the independent width-5 engine's index order. -/
def shape5 (h : Fin 111) : Shape 5 :=
  (#[⟨[],0⟩,
    ⟨[(0,1)],0⟩,
    ⟨[(0,1),(2,3)],0⟩,
    ⟨[(0,1),(2,4)],0⟩,
    ⟨[(0,1),(3,4)],0⟩,
    ⟨[(0,1)],4⟩,
    ⟨[(0,1),(3,4)],4⟩,
    ⟨[(0,1)],8⟩,
    ⟨[(0,1),(2,4)],8⟩,
    ⟨[(0,1)],12⟩,
    ⟨[(0,1)],16⟩,
    ⟨[(0,1),(2,3)],16⟩,
    ⟨[(0,1)],20⟩,
    ⟨[(0,1)],24⟩,
    ⟨[(0,1)],28⟩,
    ⟨[(0,2)],0⟩,
    ⟨[(0,2),(1,3)],0⟩,
    ⟨[(0,2),(1,4)],0⟩,
    ⟨[(0,2),(3,4)],0⟩,
    ⟨[(0,2)],2⟩,
    ⟨[(0,2),(3,4)],2⟩,
    ⟨[(0,2)],8⟩,
    ⟨[(0,2),(1,4)],8⟩,
    ⟨[(0,2)],10⟩,
    ⟨[(0,2)],16⟩,
    ⟨[(0,2),(1,3)],16⟩,
    ⟨[(0,2)],18⟩,
    ⟨[(0,2)],24⟩,
    ⟨[(0,2)],26⟩,
    ⟨[(0,3)],0⟩,
    ⟨[(0,3),(1,2)],0⟩,
    ⟨[(0,3),(1,4)],0⟩,
    ⟨[(0,3),(2,4)],0⟩,
    ⟨[(0,3)],2⟩,
    ⟨[(0,3),(2,4)],2⟩,
    ⟨[(0,3)],4⟩,
    ⟨[(0,3),(1,4)],4⟩,
    ⟨[(0,3)],6⟩,
    ⟨[(0,3)],16⟩,
    ⟨[(0,3),(1,2)],16⟩,
    ⟨[(0,3)],18⟩,
    ⟨[(0,3)],20⟩,
    ⟨[(0,3)],22⟩,
    ⟨[(0,4)],0⟩,
    ⟨[(0,4),(1,2)],0⟩,
    ⟨[(0,4),(1,3)],0⟩,
    ⟨[(0,4),(2,3)],0⟩,
    ⟨[(0,4)],2⟩,
    ⟨[(0,4),(2,3)],2⟩,
    ⟨[(0,4)],4⟩,
    ⟨[(0,4),(1,3)],4⟩,
    ⟨[(0,4)],6⟩,
    ⟨[(0,4)],8⟩,
    ⟨[(0,4),(1,2)],8⟩,
    ⟨[(0,4)],10⟩,
    ⟨[(0,4)],12⟩,
    ⟨[(0,4)],14⟩,
    ⟨[(1,2)],0⟩,
    ⟨[(1,2),(3,4)],0⟩,
    ⟨[(1,2)],1⟩,
    ⟨[(1,2),(3,4)],1⟩,
    ⟨[(1,2)],8⟩,
    ⟨[(1,2)],9⟩,
    ⟨[(1,2)],16⟩,
    ⟨[(1,2)],17⟩,
    ⟨[(1,2)],24⟩,
    ⟨[(1,2)],25⟩,
    ⟨[(1,3)],0⟩,
    ⟨[(1,3),(2,4)],0⟩,
    ⟨[(1,3)],1⟩,
    ⟨[(1,3),(2,4)],1⟩,
    ⟨[(1,3)],4⟩,
    ⟨[(1,3)],5⟩,
    ⟨[(1,3)],16⟩,
    ⟨[(1,3)],17⟩,
    ⟨[(1,3)],20⟩,
    ⟨[(1,3)],21⟩,
    ⟨[(1,4)],0⟩,
    ⟨[(1,4),(2,3)],0⟩,
    ⟨[(1,4)],1⟩,
    ⟨[(1,4),(2,3)],1⟩,
    ⟨[(1,4)],4⟩,
    ⟨[(1,4)],5⟩,
    ⟨[(1,4)],8⟩,
    ⟨[(1,4)],9⟩,
    ⟨[(1,4)],12⟩,
    ⟨[(1,4)],13⟩,
    ⟨[(2,3)],0⟩,
    ⟨[(2,3)],1⟩,
    ⟨[(2,3)],2⟩,
    ⟨[(2,3)],3⟩,
    ⟨[(2,3)],16⟩,
    ⟨[(2,3)],17⟩,
    ⟨[(2,3)],18⟩,
    ⟨[(2,3)],19⟩,
    ⟨[(2,4)],0⟩,
    ⟨[(2,4)],1⟩,
    ⟨[(2,4)],2⟩,
    ⟨[(2,4)],3⟩,
    ⟨[(2,4)],8⟩,
    ⟨[(2,4)],9⟩,
    ⟨[(2,4)],10⟩,
    ⟨[(2,4)],11⟩,
    ⟨[(3,4)],0⟩,
    ⟨[(3,4)],1⟩,
    ⟨[(3,4)],2⟩,
    ⟨[(3,4)],3⟩,
    ⟨[(3,4)],4⟩,
    ⟨[(3,4)],5⟩,
    ⟨[(3,4)],6⟩,
    ⟨[(3,4)],7⟩] : Array (Shape 5))[h.val]?.getD ⟨[],0⟩

-- END INCIDENCE SHAPES
/-- Upper bounds on truncated degrees and lower bounds on achievable length sets. -/
structure State (w k : Nat) where
  deg : Fin w → Fin 4
  mask : Fin k → Nat

/-- An arc can be traversed in either direction, using the same internal vertices. -/
structure Strand {n w} (G : SimpleGraphFin n) (B : Fin w → Fin n) where
  src : Fin w
  dst : Fin w
  middle : List (Fin n)
  forward : SegmentWalk G (B src) (B src :: middle) (B dst)
  backward : SegmentWalk G (B dst) (B dst :: middle.reverse) (B src)

namespace Strand

def ends {n w G B} (p : @Strand n w G B) := (p.src,p.dst)

def flip {n w G B} (p : @Strand n w G B) : Strand G B :=
  ⟨p.dst,p.src,p.middle.reverse,p.backward,by simpa using p.forward⟩

def fuse {n w G B} (p q : @Strand n w G B) (h : p.dst = q.src) : Strand G B :=
  { src := p.src, dst := q.dst, middle := p.middle ++ B q.src :: q.middle
    forward := by
      have f : SegmentWalk G (B p.src) (B p.src :: p.middle) (B q.src) := h ▸ p.forward
      exact f.append q.forward
    backward := by
      have f : SegmentWalk G (B q.dst) (B q.dst :: q.middle.reverse) (B p.dst) := h.symm ▸ q.backward
      simpa [List.append_assoc, h] using f.append p.backward }

end Strand

private def mids {n w G B} (xs : List (@Strand n w G B)) := xs.flatMap Strand.middle

/-- Each path contributes one more edge than its number of internal vertices. -/
private def weight {n w G B} (xs : List (@Strand n w G B)) := (mids xs).length + xs.length

private structure Admissible {n w G B} (I : Fin n → Prop) (used : Nat)
    (xs : List (@Strand n w G B)) : Prop where
  simple : (mids xs).Nodup
  inside : ∀ z ∈ mids xs, I z ∨ ∃ i, used.testBit i.val = true ∧ B i = z
  boundary : ∀ i, B i ∈ mids xs → used.testBit i.val = true

/-- Simultaneous paths of the advertised shape and total length. For a matching of
distinct endpoints outside the reserved set these are vertex-disjoint simple paths. -/
def Forest {n w} (G : SimpleGraphFin n) (B : Fin w → Fin n) (I : Fin n → Prop)
    (s : Shape w) (l : Nat) : Prop :=
  ∃ xs : List (Strand G B), xs.map Strand.ends = s.arcs ∧ weight xs = l ∧
    Admissible I s.used xs

structure Realizes {n w k} (G : SimpleGraphFin n) (B : Fin w → Fin n) (I : Fin n → Prop)
    (shapes : Fin k → Shape w) (s : State w k) : Prop where
  degree : ∀ i, min 3 (G.degree (B i)) ≤ (s.deg i).val
  paths : ∀ h l, l < 32 → (s.mask h).testBit l = true → Forest G B I (shapes h) l

theorem weaken_sound {n w k G B I shapes} {s t : State w k}
    (r : @Realizes n w k G B I shapes s) (deg : ∀ i, (s.deg i).val ≤ (t.deg i).val)
    (mask : ∀ h l, l < 32 → (t.mask h).testBit l = true → (s.mask h).testBit l = true) :
    Realizes G B I shapes t :=
  ⟨fun i => Nat.le_trans (r.degree i) (deg i),fun h l hl m => r.paths h l hl (mask h l hl m)⟩

theorem forget_degree {n w k G B I shapes} {s : State w k}
    (r : @Realizes n w k G B I shapes s) (i : Fin w) (hd : 3 ≤ G.degree (B i)) :
    (s.deg i).val = 3 := by
  have bound := r.degree i
  rw [Nat.min_eq_left hd] at bound
  have := (s.deg i).isLt
  omega

def Shape.union {w} (a b : Shape w) : Shape w := ⟨a.arcs ++ b.arcs,a.used ||| b.used⟩

private theorem oneBit {i j : Nat} : ((1 : Nat) <<< i).testBit j = decide (i=j) := by
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow

/-- A short program describes the orientation and ordering of compressed arcs
and identifies exactly the vertices at which paths are concatenated. -/
inductive Move where
  | flip | swap | rotate | fuse
deriving DecidableEq, Repr

def move {w} (s : Shape w) (op : Move) : Option (Shape w) :=
  match op, s.arcs with
  | .flip, (a,b)::xs => some ⟨(b,a)::xs,s.used⟩
  | .swap, a::b::xs => some ⟨b::a::xs,s.used⟩
  | .rotate, a::xs => some ⟨xs++[a],s.used⟩
  | .fuse, (a,b)::(c,d)::xs =>
    if b=c ∧ s.used.testBit b.val=false then some ⟨(a,d)::xs,s.used ||| (1 <<< b.val)⟩ else none
  | _,_ => none

def moves {w} (ops : List Move) (s : Shape w) : Option (Shape w) :=
  ops.foldlM move s

private theorem admissible_reorder {n w G B I used} {xs ys : List (@Strand n w G B)}
    (old : Admissible I used xs) (same : (mids ys).Perm (mids xs)) : Admissible I used ys :=
  ⟨same.nodup_iff.mpr old.simple, fun v hv => old.inside v (same.mem_iff.mp hv),
    fun i hi => old.boundary i (same.mem_iff.mp hi)⟩

private theorem weight_reorder {n w G B} {xs ys : List (@Strand n w G B)}
    (same : (mids ys).Perm (mids xs)) (count : ys.length = xs.length) : weight ys = weight xs := by
  simp only [weight,same.length_eq,count]

private theorem fuse_admissible {n w G B I used} {p q : @Strand n w G B} {xs}
    (inj : Function.Injective B) (old : Admissible I used (p::q::xs))
    (eq : p.dst=q.src) (available : used.testBit p.dst.val=false) :
    Admissible I (used ||| (1 <<< p.dst.val)) (p.fuse q eq :: xs) := by
  let before := mids (p::q::xs)
  have newOrder : (mids (p.fuse q eq :: xs)).Perm (B p.dst :: before) := by
    change ((p.middle ++ B q.src :: q.middle) ++ mids xs).Perm (B p.dst :: (p.middle ++ (q.middle ++ mids xs)))
    rw [List.append_assoc, List.cons_append,eq]
    exact List.perm_middle
  have absent : B p.dst ∉ before := fun h => Bool.noConfusion (available.symm.trans (old.boundary _ h))
  have retained (i : Fin w) (h : used.testBit i.val = true) :
      (used ||| (1 <<< p.dst.val)).testBit i.val = true := by simp [Nat.testBit_or,h]
  have fresh : (used ||| (1 <<< p.dst.val)).testBit p.dst.val = true := by simp [Nat.testBit_or]
  refine ⟨newOrder.nodup_iff.mpr (List.nodup_cons.mpr ⟨absent,old.simple⟩),?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp (newOrder.mem_iff.mp hv) with he|hold
    · exact .inr ⟨_,fresh,he.symm⟩
    · exact (old.inside _ hold).imp_right (fun ⟨i,h,e⟩ => ⟨i,retained i h,e⟩)
  · intro i hi
    rcases List.mem_cons.mp (newOrder.mem_iff.mp hi) with he|hold
    · exact (inj he).symm ▸ fresh
    · exact retained _ (old.boundary _ hold)

theorem move_sound {n w G B I s t l} (inj : Function.Injective B)
    (real : @Forest n w G B I s l) {op} (ok : move s op = some t) : Forest G B I t l := by
  obtain ⟨xs,shape,size,legal⟩ := real
  obtain ⟨arcs,U⟩ := s
  simp only at shape; subst arcs
  cases op with
  | flip =>
    cases xs with
    | nil => contradiction
    | cons p rest =>
      cases ok
      have perm : (mids (p.flip::rest)).Perm (mids (p::rest)) :=
        (List.reverse_perm p.middle).append_right _
      exact ⟨_,rfl,(weight_reorder perm rfl).trans size,admissible_reorder legal perm⟩
  | swap =>
    cases xs with
    | nil => contradiction
    | cons p rest =>
      cases rest with
      | nil => contradiction
      | cons q rest =>
        cases ok
        have perm : (mids (q::p::rest)).Perm (mids (p::q::rest)) :=
          List.perm_append_comm_assoc _ _ _
        exact ⟨_,rfl,(weight_reorder perm rfl).trans size,admissible_reorder legal perm⟩
  | rotate =>
    cases xs with
    | nil => contradiction
    | cons p rest =>
      cases ok
      have perm : (mids (rest++[p])).Perm (mids (p::rest)) := by
        simp only [mids,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        exact List.perm_append_comm
      exact ⟨_,by simp [Strand.ends],(weight_reorder perm (by simp)).trans size,admissible_reorder legal perm⟩
  | fuse =>
    cases xs with
    | nil => contradiction
    | cons p rest =>
      cases rest with
      | nil => contradiction
      | cons q rest =>
        simp only [move,List.map_cons,Strand.ends] at ok
        split at ok
        · rename_i yes
          cases ok
          obtain ⟨eq,free⟩ := yes
          refine ⟨_,rfl,?_,fuse_admissible inj legal eq free⟩
          simpa only [weight,mids,Strand.fuse,List.flatMap_cons,List.length_append,List.length_cons] using
            (show weight (p.fuse q eq::rest)=l by
              simp only [weight,mids,Strand.fuse,List.flatMap_cons,List.length_append,List.length_cons] at size ⊢
              omega)
        · contradiction

theorem moves_sound {n w G B I s t l} (inj : Function.Injective B)
    (real : @Forest n w G B I s l) {ops} (ok : moves ops s = some t) : Forest G B I t l := by
  induction ops generalizing s with
  | nil => cases ok; exact real
  | cons op ops ih =>
    cases h : move s op with
    | none => simp [moves,List.foldlM_cons,h] at ok
    | some u => apply ih (move_sound inj real h); simpa [moves,List.foldlM_cons,h] using ok

private theorem walk_mono {n} {G H : SimpleGraphFin n}
    (le : ∀ a b, G.adj a b=true → H.adj a b=true) {a b vs}
    (p : SegmentWalk G a vs b) : SegmentWalk H a vs b := by
  induction p with
  | nil => exact .nil _
  | step h _ ih => exact .step (le _ _ h) ih

private def Strand.mapGraph {n w G H B} (p : @Strand n w G B)
    (le : ∀ a b, G.adj a b=true → H.adj a b=true) : Strand H B :=
  ⟨p.src,p.dst,p.middle,walk_mono le p.forward,walk_mono le p.backward⟩

theorem Forest.mapGraph {n w G H B I s l} (r : @Forest n w G B I s l)
    (le : ∀ a b, G.adj a b=true → H.adj a b=true) : Forest H B I s l := by
  obtain ⟨xs,sh,sz,old⟩ := r
  let f := fun x : Strand G B => x.mapGraph le
  have h : mids (xs.map f) = mids xs := by
    simp only [mids,List.flatMap_map]; rfl
  refine ⟨xs.map f,?_,?_,?_⟩
  · rw [List.map_map]
    exact sh
  · simpa only [weight,h,List.length_map] using sz
  · exact ⟨h ▸ old.simple,fun _ hv => old.inside _ (h ▸ hv),fun _ hv => old.boundary _ (h ▸ hv)⟩

/-- Combine two simultaneous collections on disjoint private vertices. Their
reserved boundary sets must be disjoint. The endpoint matching is normalized
by the incidence moves before the resulting profile is stored. -/
theorem Forest.join {n w G B I J a b l r}
    (left : @Forest n w G B I a l) (right : Forest G B J b r)
    (ij : ∀ z, I z → ¬J z) (ib : ∀ i, ¬I (B i)) (_jb : ∀ i, ¬J (B i))
    (bits : ∀ i : Fin w, a.used.testBit i.val=true → b.used.testBit i.val=false) :
    Forest G B (fun z => I z ∨ J z) (a.union b) (l+r) := by
  obtain ⟨xs,sa,wa,A⟩ := left
  obtain ⟨ys,sb,wb,C⟩ := right
  have disj (z) (hx : z ∈ mids xs) (hy : z ∈ mids ys) : False := by
    rcases A.inside z hx with hi|⟨i,h,rfl⟩
    · rcases C.inside z hy with hj|⟨j,_,rfl⟩
      · exact ij z hi hj
      · exact ib j hi
    · exact Bool.noConfusion ((bits i h).symm.trans (C.boundary i hy))
  have eq : mids (xs++ys)=mids xs++mids ys := List.flatMap_append
  refine ⟨xs++ys,by simp [Shape.union,sa,sb],?_,?_⟩
  · simp only [weight,eq,List.length_append] at wa wb ⊢; omega
  · refine ⟨eq ▸ List.nodup_append.mpr ⟨A.simple,C.simple,fun z hx _ hy e => disj z hx (e ▸ hy)⟩,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp (eq ▸ hz) with hx|hy
      · rcases A.inside z hx with i|⟨j,h,e⟩
        · exact .inl (.inl i)
        · exact .inr ⟨j,by simp [Shape.union,Nat.testBit_or,h],e⟩
      · rcases C.inside z hy with j|⟨k,h,e⟩
        · exact .inl (.inr j)
        · exact .inr ⟨k,by simp [Shape.union,Nat.testBit_or,h],e⟩
    · intro i hi
      rcases List.mem_append.mp (eq ▸ hi) with hx|hy
      · simp [Shape.union,Nat.testBit_or,A.boundary i hx]
      · simp [Shape.union,Nat.testBit_or,C.boundary i hy]

theorem Forest.close {n w G B I s l} (r : @Forest n w G B I s l)
    (i : Fin w) (one : s.arcs=[(i,i)]) (free : s.used.testBit i.val=false)
    (large : 3 ≤ l) : G.HasCycleOfLen l := by
  obtain ⟨xs,shape,sz,A⟩ := r
  rw [one] at shape
  cases xs with
  | nil => contradiction
  | cons p tail =>
    cases tail with
    | cons q qs => simp at shape
    | nil =>
      obtain ⟨src,dst⟩ : p.src = i ∧ p.dst = i := by simpa [Strand.ends] using shape
      have loop : SegmentWalk G (B i) (B i::p.middle) (B i) := by simpa [src,dst] using p.forward
      have nd : p.middle.Nodup := by simpa [mids] using A.simple
      have absent : B i ∉ p.middle := fun h => Bool.noConfusion
        (free.symm.trans (A.boundary i (by simpa [mids] using h)))
      have len : (B i::p.middle).length=l := by simpa [weight,mids] using sz
      exact len ▸ loop.toCycle (List.nodup_cons.mpr ⟨absent,nd⟩) (len.symm ▸ large)

theorem Forest.empty {n w} (G : SimpleGraphFin n) (B : Fin w → Fin n) (I : Fin n → Prop) :
    Forest G B I ⟨[],0⟩ 0 :=
  ⟨[],rfl,rfl,⟨List.nodup_nil,by simp [mids],by simp [mids]⟩⟩

theorem Forest.edge {n w G B I} (a b : Fin w) (e : G.adj (B a) (B b) = true) :
    @Forest n w G B I ⟨[(a,b)],0⟩ 1 := by
  let p : Strand G B := ⟨a,b,[],.step e (.nil _),.step ((G.symm _ _).trans e) (.nil _)⟩
  exact ⟨[p],rfl,rfl,⟨List.nodup_nil,by simp [mids,p],by simp [mids,p]⟩⟩

private theorem move_labels {n w v G B} (C : Fin v → Fin n) (f : Fin w → Fin v)
    (xs : List (@Strand n w G B))
    (ends : ∀ p ∈ xs, B p.src=C (f p.src) ∧ B p.dst=C (f p.dst)) :
    ∃ ys : List (Strand G C),
      ys.map Strand.ends = (xs.map Strand.ends).map (fun (i,j) => (f i,f j)) ∧
      mids ys = mids xs ∧ ys.length=xs.length := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨left,right⟩ := ends p List.mem_cons_self
    let q : Strand G C := {
      src := f p.src, dst := f p.dst, middle := p.middle
      forward := by rw [←left,←right]; exact p.forward
      backward := by rw [←right,←left]; exact p.backward }
    obtain ⟨ys,h,m,k⟩ := ih (fun b hb => ends b (List.mem_cons_of_mem _ hb))
    exact ⟨q::ys,by simp only [List.map_cons,h]; rfl,
      by change p.middle ++ mids ys = p.middle ++ mids xs; rw [m],by simp [k]⟩

/-- Change the boundary and the private domain. This covers both introducing a
vacant boundary slot and projecting away a boundary label that is not an endpoint. -/
theorem Forest.rebase {n w v G B I s l} {C : Fin v → Fin n} {J} {t : Shape v}
    (real : @Forest n w G B I s l) (f : Fin w → Fin v) (cinj : Function.Injective C)
    (separator : ∀ j, ¬J (C j))
    (ends : ∀ i j, (i,j) ∈ s.arcs → B i=C (f i) ∧ B j=C (f j))
    (out : s.arcs.map (fun (a,b) => (f a,f b)) = t.arcs)
    (scope : ∀ z, I z ∨ (∃ i, s.used.testBit i.val=true ∧ B i=z) →
      J z ∨ (∃ j, t.used.testBit j.val=true ∧ C j=z)) : Forest G C J t l := by
  obtain ⟨xs,sh,sz,A⟩ := real
  obtain ⟨ys,h,m,k⟩ := move_labels C f xs (fun p hp => ends _ _
    (sh ▸ List.mem_map.mpr ⟨p,hp,rfl⟩))
  have on (z) (hz : z ∈ mids ys) := scope z (A.inside z (m ▸ hz))
  refine ⟨ys,(h.trans (congrArg _ sh)).trans out,?_,m ▸ A.simple,on,?_⟩
  · simpa only [weight,m,k] using sz
  · intro i hi
    rcases on _ hi with bad|⟨j,yes,eq⟩
    · exact False.elim (separator i bad)
    · exact cinj eq ▸ yes

/-- Enlarge the private vertex set without changing any boundary data. -/
theorem Forest.interior_mono {n w G B I J s l} (r : @Forest n w G B I s l)
    (sub : ∀ v, I v → J v) : Forest G B J s l := by
  obtain ⟨xs,sh,sz,A⟩ := r
  exact ⟨xs,sh,sz,A.simple,fun z h => (A.inside z h).imp_left (sub z),A.boundary⟩

/-- A branch may relabel its boundary and simultaneously weaken its profiles. -/
theorem weaken_relabel_sound {n w k G B I} {shapes : Fin k → Shape w} {s t : State w k}
    (r : @Realizes n w k G B I shapes s) (p q : Fin w → Fin w)
    (pq : ∀ i, p (q i)=i) (bij : Function.Injective p) (binj : Function.Injective B)
    (sep : ∀ i, ¬I (B i)) (index : Fin k → Fin k)
    (deg : ∀ i, (s.deg (p i)).val ≤ (t.deg i).val)
    (bits : ∀ h l, l<32 → (t.mask h).testBit l=true → (s.mask (index h)).testBit l=true)
    (arcs : ∀ h, (shapes (index h)).arcs.map (fun (i,j) => (q i,q j)) = (shapes h).arcs)
    (used : ∀ h i, (shapes (index h)).used.testBit i.val=true → (shapes h).used.testBit (q i).val=true) :
    Realizes G (B ∘ p) I shapes t := by
  refine ⟨fun i => Nat.le_trans (r.degree (p i)) (deg i),?_⟩
  intro h l hl bit
  apply (r.paths _ l hl (bits h l hl bit)).rebase q (binj.comp bij) (fun i => sep (p i))
    (fun i j _ => ⟨by simp [pq],by simp [pq]⟩) (arcs h)
  intro z hz
  exact hz.imp_right (fun ⟨i,hi,e⟩ => ⟨q i,used _ _ hi,by simpa [pq] using e⟩)

/-- An incidence product either leaves a matching, or yields one closed circuit. -/
inductive Product (w : Nat) where
  | forest (shape : Shape w)
  | cycle
deriving DecidableEq, Repr

private def secondFlip : List Move := [.swap,.flip,.swap]

private def orientJoin {w} (p q : Fin w × Fin w) (used : Nat) : Option (List Move) :=
  if p.2=q.1 ∧ !used.testBit p.2.val then some [.fuse] else
  if p.1=q.1 ∧ !used.testBit p.1.val then some [.flip,.fuse] else
  if p.2=q.2 ∧ !used.testBit p.2.val then some (secondFlip ++ [.fuse]) else
  if p.1=q.2 ∧ !used.testBit p.1.val then some (.flip :: secondFlip ++ [.fuse]) else none

private def fusePlan {w} (s : Shape w) : Option (List Move) :=
  let n := s.arcs.length
  (List.range n).findSome? fun i =>
    (List.range (n-1)).findSome? fun j => do
      let p ← s.arcs[i]?
      let q ← s.arcs[(i+1+j)%n]?
      let tail ← orientJoin p q s.used
      return (List.replicate i .rotate) ++ (List.replicate j [Move.swap,.rotate]).flatten ++ tail

private def sortedPlan {w} (s : Shape w) : List Move :=
  match s.arcs with
  | [p] => if p.2 < p.1 then [.flip] else []
  | [p,q] =>
    (if p.2 < p.1 then [Move.flip] else []) ++
    (if q.2 < q.1 then secondFlip else []) ++
    (if min q.1 q.2 < min p.1 p.2 then [.swap] else [])
  | _ => []

private def plan {w} : Nat → Shape w → List Move
  | 0,s => sortedPlan s
  | k+1,s =>
    match fusePlan s with
    | none => sortedPlan s
    | some ops => match moves ops s with
      | none => []
      | some t => ops ++ plan k t

private def openMatching {w} (s : Shape w) : Bool :=
  let ends := s.arcs.flatMap fun (a,b) => [a,b]
  decide ends.Nodup && ends.all (fun i => !s.used.testBit i.val)

/-- Read off the normalized result. A loop plus another component is ineligible. -/
private def readProduct {w} (s : Shape w) : Option (Product w) :=
  match s.arcs with
  | [(a,b)] =>
    if a=b then (if s.used.testBit a.val then none else some .cycle)
    else if openMatching s then some (.forest s) else none
  | _ => if openMatching s then some (.forest s) else none

/-- Binary symbolic forest composition. It only returns a cycle when all selected
arcs form one loop. A returned forest is an oriented canonical representative. -/
def compose {w} (s t : Shape w) : Option (Product w) := do
  if (s.used &&& t.used) ≠ 0 then none else
    let u := s.union t
    let v ← moves (plan u.arcs.length u) u
    readProduct v

private theorem read_forest {w} {s t : Shape w} (ok : readProduct s = some (.forest t)) : s=t := by
  unfold readProduct at ok
  split at ok <;> (repeat' split at ok) <;> simp_all

private theorem read_cycle {w} {s : Shape w} (ok : readProduct s = some .cycle) :
    ∃ i, s.arcs=[(i,i)] ∧ s.used.testBit i.val=false := by
  unfold readProduct at ok
  split at ok
  · next a b eq =>
      split at ok
      · next ab =>
          subst b
          split at ok
          · contradiction
          · exact ⟨a,eq,by cases e : s.used.testBit a.val <;> simp_all⟩
      · split at ok <;> simp_all
  · split at ok <;> simp_all

private theorem common_product {n w G B I J s t a b} {result : Product w}
    (left : @Forest n w G B I s a) (right : Forest G B J t b)
    (inj : Function.Injective B) (ij : ∀ z, I z → ¬J z)
    (ib : ∀ i, ¬I (B i)) (jb : ∀ i, ¬J (B i)) (ok : compose s t = some result) :
    ∃ v, Forest G B (fun z => I z ∨ J z) v (a+b) ∧ readProduct v = some result := by
  unfold compose at ok
  split at ok
  · contradiction
  · next dis =>
      have eq : s.used &&& t.used = 0 := by simpa using dis
      have bits (i : Fin w) (h : s.used.testBit i.val=true) : t.used.testBit i.val=false := by
        have e := congrArg (fun m : Nat => m.testBit i.val) eq
        simpa [Nat.testBit_and,h] using e
      let u := s.union t
      cases mv : moves (plan u.arcs.length u) u with
      | none =>
        change (moves (plan u.arcs.length u) u >>= readProduct) = some result at ok
        simp [mv] at ok
      | some v =>
        refine ⟨v,moves_sound inj (left.join right ij ib jb bits) mv,?_⟩
        change (moves (plan u.arcs.length u) u >>= readProduct) = some result at ok
        simpa [mv] using ok

theorem compose_forest_sound {n w G B I J s t a b v}
    (left : @Forest n w G B I s a) (right : Forest G B J t b)
    (inj : Function.Injective B) (ij : ∀ z, I z → ¬J z)
    (ib : ∀ i, ¬I (B i)) (jb : ∀ i, ¬J (B i)) (ok : compose s t = some (.forest v)) :
    Forest G B (fun z => I z ∨ J z) v (a+b) := by
  obtain ⟨out,real,h⟩ := common_product left right inj ij ib jb ok
  exact read_forest h ▸ real

theorem compose_cycle_sound {n w G B I J s t a b}
    (left : @Forest n w G B I s a) (right : Forest G B J t b)
    (inj : Function.Injective B) (ij : ∀ z, I z → ¬J z)
    (ib : ∀ i, ¬I (B i)) (jb : ∀ i, ¬J (B i)) (ok : compose s t = some .cycle)
    (large : 3 ≤ a+b) : G.HasCycleOfLen (a+b) := by
  obtain ⟨_,real,h⟩ := common_product left right inj ij ib jb ok
  obtain ⟨i,one,free⟩ := read_cycle h
  exact real.close i one free large

private def convolutionLoop (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if a.testBit n then (b <<< n) ||| convolutionLoop a b n else convolutionLoop a b n

/-- Length sets under concatenation, truncating each input to the profile window.
The output retains bit 32 for detecting a 32-cycle. -/
def convolution (a b : Nat) := convolutionLoop a (b &&& (2^32-1)) 32

private theorem convolutionLoop_spec {a b n l} :
    (convolutionLoop a b n).testBit l=true ↔
      ∃ x y, x<n ∧ a.testBit x=true ∧ b.testBit y=true ∧ x+y=l := by
  induction n with
  | zero => simp [convolutionLoop]
  | succ n ih =>
    cases e : a.testBit n with
    | false =>
      simp only [convolutionLoop,e,Bool.false_eq_true,ite_false,ih]
      constructor
      · rintro ⟨x,y,h,p,q,s⟩; exact ⟨x,y,by omega,p,q,s⟩
      · rintro ⟨x,y,h,p,q,s⟩
        have ne : x≠n := fun h => Bool.noConfusion (e.symm.trans (h ▸ p))
        exact ⟨x,y,by omega,p,q,s⟩
    | true =>
      simp only [convolutionLoop,e,ite_true,Nat.testBit_or,Bool.or_eq_true_iff,
        Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨le,h⟩|⟨x,y,h,p,q,s⟩)
        · exact ⟨n,l-n,by omega,e,h,by omega⟩
        · exact ⟨x,y,by omega,p,q,s⟩
      · rintro ⟨x,y,h,p,q,s⟩
        by_cases eq : x=n
        · subst x; exact .inl ⟨by omega,by simpa [←s] using q⟩
        · exact .inr ⟨x,y,by omega,p,q,s⟩

theorem convolution_spec {a b l} :
    (convolution a b).testBit l=true ↔ ∃ x y, x<32 ∧ y<32 ∧
      a.testBit x=true ∧ b.testBit y=true ∧ x+y=l := by
  simp only [convolution,convolutionLoop_spec,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,h,p,⟨q,k⟩,s⟩; exact ⟨x,y,h,k,p,q,s⟩
  · rintro ⟨x,y,h,k,p,q,s⟩; exact ⟨x,y,h,p,⟨q,k⟩,s⟩

/-- A single symbolic join entry supplies a whole length set through convolution. -/
theorem forest_of_convolution {n w k m} {H K G : SimpleGraphFin n} {B : Fin w → Fin n}
    {I J a b} {left : State w k} {right : State w m}
    (lhs : Realizes H B I a left) (rhs : Realizes K B J b right)
    (subL : ∀ i j, H.adj i j=true → G.adj i j=true) (subR : ∀ i j, K.adj i j=true → G.adj i j=true)
    (inj : Function.Injective B) (ij : ∀ z, I z → ¬J z) (ib : ∀ i, ¬I (B i)) (jb : ∀ i, ¬J (B i))
    (x : Fin k) (y : Fin m) {t l} (kind : compose (a x) (b y) = some (.forest t))
    (bit : (convolution (left.mask x) (right.mask y)).testBit l=true) :
    Forest G B (fun z => I z ∨ J z) t l := by
  obtain ⟨i,j,li,lj,bi,bj,len⟩ := convolution_spec.mp bit
  exact len ▸ compose_forest_sound ((lhs.paths x i li bi).mapGraph subL)
    ((rhs.paths y j lj bj).mapGraph subR) inj ij ib jb kind

theorem cycle_of_convolution {n w k m} {H K G : SimpleGraphFin n} {B : Fin w → Fin n}
    {I J a b} {left : State w k} {right : State w m}
    (lhs : Realizes H B I a left) (rhs : Realizes K B J b right)
    (subL : ∀ i j, H.adj i j=true → G.adj i j=true) (subR : ∀ i j, K.adj i j=true → G.adj i j=true)
    (inj : Function.Injective B) (ij : ∀ z, I z → ¬J z) (ib : ∀ i, ¬I (B i)) (jb : ∀ i, ¬J (B i))
    (x : Fin k) (y : Fin m) {l} (kind : compose (a x) (b y) = some .cycle)
    (bit : (convolution (left.mask x) (right.mask y)).testBit l=true) (large : 3≤l) :
    G.HasCycleOfLen l := by
  obtain ⟨i,j,li,lj,bi,bj,rfl⟩ := convolution_spec.mp bit
  exact compose_cycle_sound ((lhs.paths x i li bi).mapGraph subL)
    ((rhs.paths y j lj bj).mapGraph subR) inj ij ib jb kind large

end ErdosGyarfas.Round7Proof.WidthFour
