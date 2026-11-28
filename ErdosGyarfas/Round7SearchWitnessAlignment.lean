import ErdosGyarfas.Round7SearchWitnessCharts
import ErdosGyarfas.Round7SearchWitnessLex

set_option Elab.async false
namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models

theorem capP (p : Fin 33) : 5≤(Pshape p).size := by
  unfold Pshape
  repeat' split
  all_goals decide

theorem capJ (j : Fin 98) : 6≤(Jshape j).size := by
  unfold Jshape
  repeat' split
  all_goals decide

private theorem pVoid {i j : Nat} (a : i<(Pshape 0).size) (b : j<(Pshape 0).size) :
    (Pshape 0).adj i j=false :=
  (by decide : ∀i j:Fin 5,(Pshape 0).adj i.val j.val=false) ⟨i,a⟩ ⟨j,b⟩

private theorem jVoid {i j : Nat} (a : i<(Jshape 0).size) (b : j<(Jshape 0).size) :
    (Jshape 0).adj i j=false :=
  (by decide : ∀i j:Fin 6,(Jshape 0).adj i.val j.val=false) ⟨i,a⟩ ⟨j,b⟩

namespace Real
variable {n w : Nat} {G : SimpleGraphFin n} {D : Fin 6 → Fin n} {A : Fin 5 → Fin n}
    {Jin Pin : Fin n → Prop} {Je Pe : Fin n → Fin n → Prop}

private def vacant (B : Fin w → Fin n) (positive : 0<w) (inj : Function.Injective B)
    (m : Model) (size : m.size=w) (void : ∀ i<m.size,∀ j<m.size,m.adj i j=false) :
    Real G B (fun _=>False) (fun _ _=>False) (keepFirst w) m := by
  let f (i : Nat) : Fin n := if h : i<w then B ⟨i,h⟩ else B ⟨0,positive⟩
  have atB (i : Nat) (h : i<w) : f i=B ⟨i,h⟩ := by simp [f,h]
  refine ⟨f,?_,?_,?_,?_,fun _ _ _ h=>h.elim⟩
  · intro i hi j hj eq
    rw [atB _ (by omega),atB _ (by omega)] at eq
    exact congrArg Fin.val (inj eq)
  · intro x
    constructor
    · rintro ⟨i,hi,_,eq⟩
      exact List.mem_ofFn.mpr ⟨⟨i,by omega⟩,(atB _ (by omega)).symm.trans eq⟩
    · intro mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact ⟨i.val,size ▸ i.isLt,decide_eq_true i.isLt,atB _ i.isLt⟩
  · intro i hi h
    have : i<w := by omega
    simp [keepFirst,this] at h
  · intro i hi j hj h
    rw [void _ hi _ hj] at h
    contradiction

def vacantP (B : Fin 5→Fin n) (inj : Function.Injective B) :
    Real G B (fun _=>False) (fun _ _=>False) (keepFirst 5) (Pshape 0) :=
  vacant B (by decide) inj _ rfl (fun _ hi _ hj=>pVoid hi hj)

def vacantJ (B : Fin 6→Fin n) (inj : Function.Injective B) :
    Real G B (fun _=>False) (fun _ _=>False) (keepFirst 6) (Jshape 0) :=
  vacant B (by decide) inj _ rfl (fun _ hi _ hj=>jVoid hi hj)

theorem alignment {j p} (left : Real G D Jin Je (keepFirst 6) (Jshape j))
    (right : Real G A Pin Pe (keepFirst 5) (Pshape p)) (subset : ∀i,A i∈List.ofFn D) :
    ∃r:Fin 720,∀i<5,right.name i=left.name ((lexPlacement r).f i) := by
  have index (i : Fin 5) : ∃k : Fin 6,left.name k.val=right.name i.val := by
    have mem := (right.boundary _).mp ⟨i.val,Nat.lt_of_lt_of_le i.isLt (capP p),decide_eq_true i.isLt,rfl⟩
    obtain ⟨u,eq⟩ := List.mem_ofFn.mp mem
    obtain ⟨k,_,sel,eq'⟩ := (left.boundary _).mpr (eq ▸ subset u)
    exact ⟨⟨k,of_decide_eq_true sel⟩,eq'⟩
  let f (i : Fin 5) := (index i).choose
  have matched (i : Fin 5) : left.name (f i).val=right.name i.val := (index i).choose_spec
  have inj : Function.Injective f := by
    intro i k eq
    apply Fin.ext
    exact right.inj _ (Nat.lt_of_lt_of_le i.isLt (capP p)) _ (Nat.lt_of_lt_of_le k.isLt (capP p))
      ((matched i).symm.trans ((congrArg (fun v : Fin 6=>left.name v.val) eq).trans (matched k)))
  obtain ⟨r,agree⟩ := Geometry.perm_complete f inj
  exact ⟨r,fun i hi=>(matched ⟨i,hi⟩).symm.trans (congrArg left.name (agree ⟨i,hi⟩).symm)⟩

def mergeVacantP {j} (left : Real G D Jin Je (keepFirst 6) (Jshape j))
    (right : Real G A Pin Pe (keepFirst 5) (Pshape 0)) :
    Real G D (fun z=>Jin z ∨ Pin z) (fun a b=>Je a b ∨ Pe a b) (keepFirst 6) (Jshape j) :=
  {left with
   inside := fun i h q=>.inl (left.inside i h q)
   cover := by
    intro a b ab h
    rcases h with x|x
    · exact left.cover _ _ ab x
    · obtain ⟨u,hu,v,hv,_,_,e⟩ := right.cover _ _ ab x
      rw [pVoid hu hv] at e
      contradiction }

def permuteVacantJ (left : Real G D Jin Je (keepFirst 6) (Jshape 0)) (e : Placement) :
    Real G D Jin Je (keepFirst 6) (Jshape 0) := by
  refine ⟨fun i=>left.name (e.f i),?_,?_,?_,?_,?_⟩
  · intro i hi k hk eq
    have a := left.inj _ (e.fb hi) _ (e.fb hk) eq
    exact (e.gf hi).symm.trans ((congrArg e.g a).trans (e.gf hk))
  · intro x
    rw [←left.boundary]
    constructor
    · rintro ⟨i,hi,_,eq⟩
      exact ⟨e.f i,e.fb hi,decide_eq_true (e.fb hi),eq⟩
    · rintro ⟨i,hi,_,eq⟩
      exact ⟨e.g i,e.gb hi,decide_eq_true (e.gb hi),by rwa [e.fg hi]⟩
  · intro i hi sel
    have h6 : i<6 := hi
    simp [keepFirst,h6] at sel
  · intro i hi k hk edge
    rw [jVoid hi hk] at edge
    contradiction
  · intro a b ab owned
    obtain ⟨i,hi,k,hk,_,_,edge⟩ := left.cover _ _ ab owned
    rw [jVoid hi hk] at edge
    contradiction

theorem alignedVacant {p} (left : Real G D Jin Je (keepFirst 6) (Jshape 0))
    (right : Real G A Pin Pe (keepFirst 5) (Pshape p)) (r : Fin 720)
    (equal : ∀i<5,right.name i=left.name ((lexPlacement r).f i)) :
    ∀i<5,right.name i=(left.permuteVacantJ (lexPlacement r)).name ((lexPlacement 0).f i) := by
  intro i hi
  have id := (by decide : ∀k : Fin 5,(lexPlacement 0).f k.val=k.val) ⟨i,hi⟩
  rw [id]
  exact equal i hi

end Real
end ErdosGyarfas.Round7Search.Transfer
