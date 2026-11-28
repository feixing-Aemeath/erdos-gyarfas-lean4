import ErdosGyarfas.Round7SearchWitnessModels
import ErdosGyarfas.Round7SearchWitnessTransfer

set_option Elab.async false
namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models

def Wins {n} (G : SimpleGraphFin n) :=
  G.HasCycleOfLen 3 ∨ G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16

/-- The selected labels map bijectively onto the boundary. The model contains
every owned edge, and every edge it displays exists in the ambient graph. -/
structure Real {n w} (G : SimpleGraphFin n) (B : Fin w → Fin n) (I : Fin n → Prop)
    (E : Fin n → Fin n → Prop) (keep : Nat → Bool) (m : Model) where
  name : Nat → Fin n
  inj : ∀ i<m.size, ∀ j<m.size, name i=name j → i=j
  boundary : ∀ x, (∃ i<m.size, keep i=true ∧ name i=x) ↔ x∈List.ofFn B
  inside : ∀ i<m.size, keep i=false → I (name i)
  sound : ∀ i<m.size, ∀ j<m.size, m.adj i j=true → G.adj (name i) (name j)=true
  cover : ∀ a b, G.adj a b=true → E a b → ImageEdge m name a b

namespace Real
variable {n w : Nat} {G : SimpleGraphFin n} {B : Fin w → Fin n}
  {I I' : Fin n → Prop} {E E' : Fin n → Fin n → Prop} {m q : Model} {keep : Nat → Bool}

def weaken (c : Real G B I E keep m) (hi : ∀ x, I x→I' x) (he : ∀ x y,E' x y→E x y) :
    Real G B I' E' keep m :=
  {c with inside := fun i h k => hi _ (c.inside i h k),cover := fun a b h e => c.cover a b h (he a b e)}

private def emptyChart (c : Real G B I E keep m) :
    Chart G (Fin.elim0 : Fin 0 → Fin n) (fun _ => True) E m :=
  ⟨c.name,Nat.zero_le _,fun i => i.elim0,c.inj,fun _ _ _ => trivial,c.sound,c.cover⟩

theorem enough (c : Real G B I E keep m) {i : Nat} (hi : i<m.size)
    (all : ∀ y, G.adj (c.name i) y=true → E (c.name i) y) :
    G.degree (c.name i) ≤ degree m i := c.emptyChart.enough hi all

private theorem walk (c : Real G B I E keep m) (a z : Nat) (xs : List Nat)
    (h : ((a::xs).zip (xs++[z])).all (fun ij => m.adj ij.1 ij.2) = true)
    (ok : ∀ i∈a::xs,i<m.size) (last : z<m.size) :
    Structural.SegmentWalk G (c.name a) ((a::xs).map c.name) (c.name z) := by
  induction xs generalizing a with
  | nil => exact .step (c.sound _ (ok _ (by simp)) _ last (by simpa using h)) (.nil _)
  | cons b ys ih =>
    simp only [List.cons_append,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
    exact .step (c.sound _ (ok _ (by simp)) _ (ok _ (by simp)) h.1)
      (ih b h.2 (fun j hj => ok j (List.mem_cons_of_mem _ hj)))

theorem wins (c : Real G B I E keep m) {vs : List Nat} (h : goodCycle m vs=true) : Wins G := by
  simp only [goodCycle,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨len,nd⟩,bound⟩,edges⟩ := h
  have lengths : vs.length=3 ∨ vs.length=4 ∨ vs.length=8 ∨ vs.length=16 := by simpa using len
  cases vs with
  | nil => simp at lengths
  | cons a xs =>
    have path := c.walk a a xs (List.all_eq_true.mpr (by simpa using edges)) bound (bound _ (by simp))
    have nd' : ((a::xs).map c.name).Nodup := List.pairwise_map.mpr (nd.imp_of_mem
      (fun hi hj ne eq => ne (c.inj _ (bound _ hi) _ (bound _ hj) eq)))
    have length : 3≤((a::xs).map c.name).length := by rw [List.length_map]; omega
    have cyc := path.toCycle nd' length
    rw [List.length_map] at cyc
    rcases lengths with e|e|e|e
    · exact .inl (e ▸ cyc)
    · exact .inr (.inl (e ▸ cyc))
    · exact .inr (.inr (.inl (e ▸ cyc)))
    · exact .inr (.inr (.inr (e ▸ cyc)))

def rename (c : Real G B I E keep m) (ren : List Nat) (good : goodIso w keep m q ren=true) :
    Real G B I E (keepFirst w) q := by
  obtain ⟨valid,head⟩ := Bool.and_eq_true_iff.mp good
  simp only [Iso,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨size,len⟩,nd⟩,bound⟩,onto⟩,_⟩,adj⟩ := valid
  let f := fun i : Nat => ren[i]?.getD 0
  have mem (i) (hi : i<q.size) : f i∈ren := by
    have lt : i<ren.length := by omega
    simp [f,List.getElem?_eq_getElem lt]
  have fi (i) (hi : i<q.size) (j) (hj : j<q.size) (eq : f i=f j) : i=j := by
    have lt : i<ren.length := by omega
    have lt' : j<ren.length := by omega
    exact nd.getElem_inj.mp (by simpa [f,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt'] using eq)
  have sur (i) (hi : i<m.size) : ∃ j<q.size, f j=i := by
    obtain ⟨j,eq⟩ := List.get_of_mem (List.contains_iff_mem.mp (onto i hi))
    exact ⟨j.val,by have := j.isLt; omega,by simpa [f,List.getElem?_eq_getElem j.isLt,List.get_eq_getElem] using eq⟩
  have face (i) (hi : i<q.size) : keep (f i)=keepFirst w i :=
    beq_iff_eq.mp (List.all_eq_true.mp head i (List.mem_range.mpr hi))
  refine ⟨c.name ∘ f,fun i hi j hj eq => fi _ hi _ hj (c.inj _ (bound _ (mem i hi)) _ (bound _ (mem j hj)) eq),?_,?_,?_,?_⟩
  · intro x
    rw [←c.boundary]
    constructor
    · rintro ⟨i,hi,sel,eq⟩
      exact ⟨f i,bound _ (mem i hi),(face i hi).trans sel,eq⟩
    · rintro ⟨i,hi,sel,eq⟩
      obtain ⟨j,hj,fj⟩ := sur i hi
      exact ⟨j,hj,(face j hj).symm.trans (fj ▸ sel),by simpa [Function.comp,fj] using eq⟩
  · intro i hi sel
    exact c.inside _ (bound _ (mem _ hi)) ((face _ hi).trans sel)
  · intro i hi j hj e
    exact c.sound _ (bound _ (mem i hi)) _ (bound _ (mem j hj)) ((adj i hi j hj).trans e)
  · intro a b ab owned
    obtain ⟨i,hi,j,hj,ia,jb,edge⟩ := c.cover a b ab owned
    obtain ⟨u,hu,ui⟩ := sur i hi
    obtain ⟨v,hv,vj⟩ := sur j hj
    refine ⟨u,hu,v,hv,(congrArg c.name ui).trans ia,(congrArg c.name vj).trans jb,?_⟩
    rw [← adj u hu v hv]
    change m.adj (f u) (f v)=true
    rwa [ui,vj]

variable {D : Fin 6 → Fin n} {A : Fin 5 → Fin n} {J P : Model}
    {Jin Pin : Fin n → Prop} {Je Pe : Fin n → Fin n → Prop}

def merge (left : Real G D Jin Je (keepFirst 6) J) (right : Real G A Pin Pe (keepFirst 5) P)
    (e : Placement) (limJ : 6≤J.size) (limP : 5≤P.size)
    (equal : ∀ i<5,right.name i=left.name (e.f i))
    (fresh : ∀ z, Pin z → z∉List.ofFn D) (disjoint : ∀ z,Jin z→Pin z→False) :
    Real G D (fun z => Jin z ∨ Pin z) (fun a b => Je a b ∨ Pe a b) (keepFirst 6) (mergeModel J P e) := by
  let size := J.size+(P.size-5)
  let lab := fun i : Nat => if i<J.size then left.name i else right.name (i-J.size+5)
  have bounded {i} (hi:i<size) (use : fromP J e i=true) : backP J e i<P.size := by
    change decide (_ ∨ _) = true at use
    have h := of_decide_eq_true use
    unfold backP; split <;> dsimp [size] at hi <;> omega
  have l {i} (h : i<J.size) : lab i=left.name i := by simp [lab,h]
  have r {i} (hi:i<size) (use : fromP J e i=true) : lab i=right.name (backP J e i) := by
    have t := of_decide_eq_true (p:=(_ ∨ _)) use
    by_cases x : i<J.size
    · obtain ⟨within,small⟩ := t.resolve_right (Nat.not_le.mpr x)
      rw [l x]
      simp only [backP,within,ite_true,equal _ small,e.fg within]
    · have le := Nat.le_of_not_gt x
      simp [lab,x,backP,show ¬i<6 by omega]
  have mapped {i} (hi:i<P.size) : moveP J e i<size := by
    by_cases h : i<5
    · have := e.fb (i:=i) (by omega); dsimp [moveP,size]; rw [ite_eq_left h]; omega
    · dsimp [moveP,size]; rw [ite_eq_right h]; omega
  have included {i} (hi:i<P.size) : fromP J e (moveP J e i)=true := by
    by_cases h : i<5
    · have z : i<6 := by omega
      simp [fromP,moveP,h,e.fb z,e.gf z]
    · simp [fromP,moveP,h]
  have back {i} (hi:i<P.size) : backP J e (moveP J e i)=i := by
    by_cases h : i<5
    · have z : i<6 := by omega
      simp [backP,moveP,h,e.fb z,e.gf z]
    · have nh : ¬J.size+(i-5)<6 := by omega
      simp only [backP,moveP,h,ite_false,nh]
      omega
  have rp {i} (hi:i<P.size) : lab (moveP J e i)=right.name i := by
    rw [r (mapped hi) (included hi),back hi]
  have cross {a b} (ha:a<J.size) (hb:b<size) (lo:J.size≤b) (eq : lab a=lab b) : False := by
    have bn : ¬b<J.size := by omega
    have bi : Pin (right.name (b-J.size+5)) := right.inside _ (by dsimp [size] at hb; omega)
      (by simp [keepFirst])
    rw [l ha,show lab b=right.name (b-J.size+5) by simp [lab,bn]] at eq
    by_cases head : a<6
    · exact fresh _ (eq ▸ bi) ((left.boundary _).mp ⟨a,ha,decide_eq_true head,eq⟩)
    · exact disjoint _ (left.inside _ ha (by simp [keepFirst,head])) (eq ▸ bi)
  refine ⟨lab,?_,?_,?_,?_,?_⟩
  · intro a ha b hb eq
    by_cases x : a<J.size <;> by_cases y : b<J.size
    · exact left.inj _ x _ y (by simpa [lab,x,y] using eq)
    · exact (cross x hb (by omega) eq).elim
    · exact (cross y ha (by omega) eq.symm).elim
    · have h := right.inj (a-J.size+5) (by change a<size at ha; dsimp [size] at ha; omega)
          (b-J.size+5) (by change b<size at hb; dsimp [size] at hb; omega) (by simpa [lab,x,y] using eq)
      omega
  · intro z
    rw [←left.boundary]
    constructor
    · rintro ⟨i,_,flag,eq⟩
      have small := of_decide_eq_true (p:=i<6) flag
      exact ⟨i,by omega,flag,by simpa [lab,show i<J.size by omega] using eq⟩
    · rintro ⟨i,hi,flag,eq⟩
      exact ⟨i,by change i<size; dsimp [size]; omega,flag,(l hi).trans eq⟩
  · intro i hi flag
    by_cases small : i<J.size
    · exact .inl (by rw [l small]; exact left.inside _ small flag)
    · right
      change i<size at hi
      simp only [lab,small,ite_false]
      exact right.inside _ (by dsimp [size] at hi; omega) (by simp [keepFirst])
  · intro a ha b hb arc
    rcases Bool.or_eq_true_iff.mp arc with larc|rarc
    · obtain ⟨bounds,edge⟩ := Bool.and_eq_true_iff.mp larc
      obtain ⟨ax,bx⟩ := of_decide_eq_true (p:=(_ ∧ _)) bounds
      rw [l ax,l bx]
      exact left.sound _ ax _ bx edge
    · obtain ⟨bounds,edge⟩ := Bool.and_eq_true_iff.mp rarc
      obtain ⟨ax,bx⟩ := Bool.and_eq_true_iff.mp bounds
      rw [r ha ax,r hb bx]
      exact right.sound _ (bounded ha ax) _ (bounded hb bx) edge
  · intro a b ab own
    rcases own with h|h
    · obtain ⟨i,hi,j,hj,ia,jb,edge⟩ := left.cover _ _ ab h
      exact ⟨i,by change i<size; dsimp [size]; omega,j,by change j<size; dsimp [size]; omega,
        (l hi).trans ia,(l hj).trans jb,Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hi,hj⟩,edge⟩))⟩
    · obtain ⟨i,hi,j,hj,ia,jb,edge⟩ := right.cover _ _ ab h
      refine ⟨moveP J e i,mapped hi,moveP J e j,mapped hj,(rp hi).trans ia,(rp hj).trans jb,?_⟩
      apply Bool.or_eq_true_iff.mpr; right
      simp only [included hi,included hj,Bool.true_and,back hi,back hj]
      exact edge

end Real
end ErdosGyarfas.Round7Search.Transfer
