import ErdosGyarfas.Round7SearchWitnessCharts

set_option Elab.async false
namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models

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

private def encode {k} (f : Fin k → Bool) : Fin (2^k) :=
  ⟨bits (List.ofFn f),by simpa using bits_lt (List.ofFn f)⟩
private theorem encoded {k} (f : Fin k → Bool) (i : Fin k) :
    (encode f).val.testBit i.val = f i := by
  change (bits (List.ofFn f)).testBit i.val=_
  simpa using bits_at (List.ofFn f) i (by simp)

private def otherSlot (v i : Nat) := if i<v then i else i+1
private theorem other_slot {v i : Nat} (vb : v<6) (ib : i<6) (ne : i≠v) :
    starSlot v i<5 ∧ otherSlot v (starSlot v i)=i := by
  unfold starSlot otherSlot
  split <;> rename_i lt <;> constructor <;> first | omega | split <;> omega

namespace Real
variable {n} {G : SimpleGraphFin n}

theorem stageStar {J : Model} {D : Fin 6 → Fin n} {B : Fin 5 → Fin n} {I E} {x : Fin n}
    (c : Real G D I E (keepFirst 6) J) (cap : 6≤J.size)
    (first : ∀ k, D k.castSucc=B k) (last : D 5=x) (dinj : Function.Injective D)
    (total : ∀ y, G.adj x y=true → (∃ k, B k=y) ∨ E x y) :
    ∃ v : Fin 6, ∃ mask : Fin 32, G.degree x ≤ degree (starModel J v.val mask.val) v.val ∧
      Nonempty (Real G B (fun z => z=x ∨ I z)
        (fun u t => (∃ k, (u=x ∧ t=B k) ∨ (u=B k ∧ t=x)) ∨ E u t)
        (keepExcept v.val) (starModel J v.val mask.val)) := by
  obtain ⟨idx,ib,flag,eq⟩ := (c.boundary x).mpr (List.mem_ofFn.mpr ⟨5,last⟩)
  let v : Fin 6 := ⟨idx,of_decide_eq_true flag⟩
  let labels := fun i : Fin 5 => G.adj x (c.name (otherSlot v i.val))
  let mask : Fin 32 := encode labels
  have bit {i : Nat} (hi : i<6) (ne : i≠v.val) : mask.val.testBit (starSlot v i)=G.adj x (c.name i) := by
    obtain ⟨bound,back⟩ := other_slot v.isLt hi ne
    have h := encoded labels ⟨starSlot v i,bound⟩
    simpa only [labels,back] using h
  have off (k : Fin 5) : B k≠x := by
    rw [←first k,←last]; intro h; have q := congrArg Fin.val (dinj h); change k.val=5 at q; omega
  have inFace {i : Nat} (hi : i<6) (ne : i≠v.val) : c.name i∈List.ofFn B := by
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp ((c.boundary _).mp ⟨i,by omega,decide_eq_true hi,rfl⟩)
    by_cases h : k.val<5
    · let t : Fin 5 := ⟨k.val,h⟩
      have h' : t.castSucc=k := Fin.ext rfl
      exact List.mem_ofFn.mpr ⟨t,(first t).symm.trans ((congrArg D h').trans hk)⟩
    · have h' : k=5 := Fin.ext (by omega)
      exact (ne (c.inj _ (by omega) _ ib (hk.symm.trans ((congrArg D h').trans (last.trans eq.symm))))).elim
  have pre (k : Fin 5) : ∃ i<6, i≠v.val ∧ c.name i=B k := by
    obtain ⟨i,h,sel,ik⟩ := (c.boundary _).mpr (List.mem_ofFn.mpr ⟨k.castSucc,first k⟩)
    exact ⟨i,of_decide_eq_true sel,fun same => off k (ik.symm.trans ((congrArg c.name same).trans eq)),ik⟩
  let stage : Real G B (fun z => z=x ∨ I z)
      (fun u t => (∃ k, (u=x ∧ t=B k) ∨ (u=B k ∧ t=x)) ∨ E u t)
      (keepExcept v.val) (starModel J v.val mask.val) := {
    name := c.name
    inj := c.inj
    boundary := by
      intro z
      constructor
      · rintro ⟨i,_,sel,rfl⟩
        obtain ⟨small,ne⟩ := of_decide_eq_true (p:=(_ ∧ _)) sel
        exact inFace small ne
      · rintro hz
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
        obtain ⟨i,hi,ne,ik⟩ := pre k
        exact ⟨i,show i<J.size by omega,decide_eq_true ⟨hi,ne⟩,ik⟩
    inside := by
      intro i hi sel
      by_cases same : i=v.val
      · exact .inl ((congrArg c.name same).trans eq)
      · exact .inr (c.inside i hi (by simpa [keepExcept,keepFirst,same] using sel))
    sound := by
      intro i hi j hj edge
      rcases Bool.or_eq_true_iff.mp edge with old|added
      · exact c.sound _ hi _ hj old
      rcases Bool.or_eq_true_iff.mp added with h|h
      · obtain ⟨ij,b⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨same,jb,ne⟩ := of_decide_eq_true (p:=(_ ∧ _ ∧ _)) ij
        rw [same,eq,←bit jb ne]; exact b
      · obtain ⟨ij,b⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨same,sb,ne⟩ := of_decide_eq_true (p:=(_ ∧ _ ∧ _)) ij
        rw [same,eq,G.symm,←bit sb ne]; exact b
    cover := by
      intro u y edge own
      rcases own with ⟨k,h⟩|old
      · obtain ⟨i,hi,ne,ik⟩ := pre k
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨v.val,ib,i,by change i<J.size; omega,eq,ik,Bool.or_eq_true_iff.mpr (.inr
            (Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true ⟨rfl,hi,ne⟩,(bit hi ne).trans ((congrArg (G.adj _) ik).trans edge)⟩))))⟩
        · exact ⟨i,by change i<J.size; omega,v.val,ib,ik,eq,Bool.or_eq_true_iff.mpr (.inr
            (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true ⟨rfl,hi,ne⟩,(bit hi ne).trans ((congrArg (G.adj _) ik).trans ((G.symm ..).trans edge))⟩))))⟩
      · obtain ⟨i,hi,j,hj,iu,jy,a⟩ := c.cover _ _ edge old
        exact ⟨i,hi,j,hj,iu,jy,Bool.or_eq_true_iff.mpr (.inl a)⟩ }
  refine ⟨v,mask,?_,⟨stage⟩⟩
  have h := stage.enough (i:=v.val) ib (by
    change ∀ y, G.adj (c.name idx) y=true → _
    rw [eq]
    intro y xy
    rcases total y xy with ⟨k,ky⟩|e
    · exact .inl ⟨k,.inl ⟨rfl,ky.symm⟩⟩
    · exact .inr e)
  change G.degree (c.name idx) ≤ _ at h
  rwa [eq] at h

private def smallPair (k : Nat) := ([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] : List (Nat×Nat))[k]?.getD (0,0)
private theorem smallPair_get (i j : Fin 5) (ne : i≠j) :
    pairKey i.val j.val<10 ∧ smallPair (pairKey i.val j.val)=(min i.val j.val,max i.val j.val) := by
  exact (by decide : ∀ i j : Fin 5, i≠j → pairKey i.val j.val<10 ∧
    smallPair (pairKey i.val j.val)=(min i.val j.val,max i.val j.val)) i j ne

theorem stageRoot {P : Model} {B : Fin 5 → Fin n} {I E} (c : Real G B I E (keepFirst 5) P)
    (cap : 5≤P.size) (total : ∀ a b, G.adj a b=true → (∃ i j, B i=a ∧ B j=b) ∨ E a b) :
    ∃ mask : Fin 1024, (∀ v : Fin 5, G.degree (c.name v.val) ≤ degree (rootModel P mask.val) v.val) ∧
      Nonempty (Real G B I (fun _ _ => True) (keepFirst 5) (rootModel P mask.val)) := by
  let flags := fun t : Fin 10 => G.adj (c.name (smallPair t.val).1) (c.name (smallPair t.val).2)
  let mask : Fin 1024 := encode flags
  have bit {i j : Nat} (hi : i<5) (hj : j<5) (ne : i≠j) :
      mask.val.testBit (pairKey i j)=G.adj (c.name i) (c.name j) := by
    obtain ⟨bound,eq⟩ := smallPair_get (⟨i,hi⟩ : Fin 5) ⟨j,hj⟩ (fun h => ne (congrArg Fin.val h))
    have h := encoded flags ⟨pairKey i j,bound⟩
    change _=G.adj (c.name (smallPair (pairKey i j)).1) (c.name (smallPair (pairKey i j)).2) at h
    rw [eq] at h
    by_cases le : i≤j
    · simpa [Nat.min_eq_left le,Nat.max_eq_right le] using h
    · have rev : j≤i := by omega
      simpa [Nat.min_eq_right rev,Nat.max_eq_left rev,G.symm (c.name j) (c.name i)] using h
  let stage : Real G B I (fun _ _ => True) (keepFirst 5) (rootModel P mask.val) := {
    name := c.name, inj := c.inj, boundary := c.boundary, inside := c.inside
    sound := by
      intro i hi j hj e
      rcases Bool.or_eq_true_iff.mp e with old|new
      · exact c.sound _ hi _ hj old
      obtain ⟨b,t⟩ := Bool.and_eq_true_iff.mp new
      obtain ⟨il,jl,ne⟩ := of_decide_eq_true (p:=(_ ∧ _ ∧ _)) b
      exact (bit il jl ne).symm.trans t
    cover := by
      intro a b e _
      rcases total a b e with ⟨x,y,xa,yb⟩|old
      · obtain ⟨i,hi,si,ia⟩ := (c.boundary a).mpr (List.mem_ofFn.mpr ⟨x,xa⟩)
        obtain ⟨j,hj,sj,jb⟩ := (c.boundary b).mpr (List.mem_ofFn.mpr ⟨y,yb⟩)
        have ne : i≠j := by
          rintro rfl
          have same := ia.symm.trans jb
          simp [←same,G.loopless] at e
        have il := of_decide_eq_true (p:=i<5) si
        have jl := of_decide_eq_true (p:=j<5) sj
        refine ⟨i,hi,j,hj,ia,jb,Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨il,jl,ne⟩,?_⟩))⟩
        rw [bit il jl ne,ia,jb]; exact e
      · obtain ⟨i,hi,j,hj,ia,jb,arc⟩ := c.cover a b e old
        exact ⟨i,hi,j,hj,ia,jb,Bool.or_eq_true_iff.mpr (.inl arc)⟩ }
  exact ⟨mask,fun v => stage.enough (Nat.lt_of_lt_of_le v.isLt cap) (fun _ _ => trivial),⟨stage⟩⟩

end Real
end ErdosGyarfas.Round7Search.Transfer
