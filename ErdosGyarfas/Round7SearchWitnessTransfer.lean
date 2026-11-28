import ErdosGyarfas.Round5Proof
import ErdosGyarfas.Round5Search

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Transfer

open Round5Proof.Elimination
open Round5Proof.Elimination.CliqueTree

/-- A five-terminal piece excludes all edges between its terminals. A six-terminal
bag collects pieces on any of its five-terminal faces before forgetting a vertex. -/
structure Grammar {n} (G : SimpleGraphFin n) where
  P : (Fin 5 → Fin n) → (Fin n → Prop) → (Fin n → Fin n → Prop) → Prop
  J : (Fin 6 → Fin n) → (Fin n → Prop) → (Fin n → Fin n → Prop) → Prop
  weakenP {b i e i' e'} : P b i e → (∀ v, i v → i' v) → (∀ x y, e' x y → e x y) → P b i' e'
  weakenJ {b i e i' e'} : J b i e → (∀ v, i v → i' v) → (∀ x y, e' x y → e x y) → J b i' e'
  emptyP (b) : Function.Injective b → P b (fun _ => False) (fun _ _ => False)
  emptyJ (b) : Function.Injective b → J b (fun _ => False) (fun _ _ => False)
  merge {b d i e j f} : Function.Injective b → Function.Injective d →
    (∀ a, d a∈List.ofFn b) → (∀ z, j z → z∉List.ofFn b) → (∀ z, i z → j z → False) →
    J b i e → P d j f → J b (fun z => i z ∨ j z) (fun x y => e x y ∨ f x y)
  forget {b : Fin 5 → Fin n} {d : Fin 6 → Fin n} {x : Fin n} {i e} :
    (∀ k, d k.castSucc=b k) → d 5=x → Function.Injective d →
    J d i e →
    (∀ y, G.adj x y=true → (∃ k, b k=y) ∨ e x y) →
    P b (fun z => z=x ∨ i z)
      (fun u v => (∃ k, (u=x ∧ v=b k) ∨ (u=b k ∧ v=x)) ∨ e u v)
  finish {b i e} : Function.Injective b → P b i e →
    (∀ x y, G.adj x y=true → (∃ k l, b k=x ∧ b l=y) ∨ e x y) → False

private theorem tupleInj {n w} {b : Fin w → Fin n} (h : (List.ofFn b).Nodup) : Function.Injective b := by
  intro i j eq
  apply Fin.ext
  apply h.eq_of_getElem_eq (by simp) (by simp)
  simpa using eq

def extendBag {n} (b : Fin 5 → Fin n) (x : Fin n) (i : Fin 6) : Fin n :=
  if h : i.val<5 then b ⟨i.val,h⟩ else x

theorem extend_first {n} (b : Fin 5 → Fin n) (x) (k) : extendBag b x k.castSucc=b k := by
  simp [extendBag,k.isLt]
theorem extend_last {n} (b : Fin 5 → Fin n) (x) : extendBag b x 5=x := rfl

private theorem extendInj {n} {b : Fin 5 → Fin n} {x : Fin n} (inj : Function.Injective b)
    (fresh : x∉List.ofFn b) : Function.Injective (extendBag b x) := by
  intro a c eq
  by_cases ha : a.val<5 <;> by_cases hc : c.val<5
  · apply Fin.ext
    exact congrArg (fun k : Fin 5 => k.val) (inj (by simpa [extendBag,ha,hc] using eq))
  · exact (fresh (List.mem_ofFn.mpr ⟨⟨a,ha⟩,by simpa [extendBag,ha,hc] using eq⟩)).elim
  · exact (fresh (List.mem_ofFn.mpr ⟨⟨c,hc⟩,by simpa [extendBag,ha,hc] using eq.symm⟩)).elim
  · apply Fin.ext; omega

private theorem foldChildren {n} {G : SimpleGraphFin n} (R : Grammar G) {d : Fin 6 → Fin n}
    (di : Function.Injective d) (b : Fin 6 → Fin 5 → Fin n) (I : Fin 6 → Fin n → Prop)
    (E : Fin 6 → Fin n → Fin n → Prop) (bi : ∀ k, Function.Injective (b k))
    (subset : ∀ k a, b k a∈List.ofFn d) (off : ∀ k z, I k z → z∉List.ofFn d)
    (disjoint : ∀ k l, k≠l → ∀ z, I k z → I l z → False)
    (pieces : ∀ k, R.P (b k) (I k) (E k)) :
    ∀ ks : List (Fin 6), ks.Nodup →
      R.J d (fun z => ∃ k∈ks, I k z) (fun x y => ∃ k∈ks, E k x y) := by
  intro ks
  induction ks with
  | nil =>
    intro _
    exact R.weakenJ (R.emptyJ d di) (fun _ h => h.elim) (by simp)
  | cons k ks ih =>
    intro nd
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h := R.merge di (bi k) (subset k) (off k) (j:=I k) (i:=fun z => ∃ l∈ks,I l z)
      (fun z ⟨l,mem,li⟩ ki => disjoint l k (fun eq => fresh (eq ▸ mem)) z li ki) (ih tail) (pieces k)
    apply R.weakenJ h
    · rintro z (⟨l,mem,li⟩|ki)
      · exact ⟨l,List.mem_cons_of_mem _ mem,li⟩
      · exact ⟨k,List.mem_cons_self,ki⟩
    · rintro x y ⟨l,hl,el⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact .inr el
      · exact .inl ⟨l,hl,el⟩

private theorem mapsTree {n} {G : SimpleGraphFin n} (R : Grammar G) (T : CliqueTree n 5)
    (B : Fin 5 → Fin n) (nd : (List.ofFn B ++ T.interior).Nodup) (sat : T.Saturated G B) :
    R.P B (fun z => z∈T.interior) (T.Owned B) := by
  induction T generalizing B with
  | leaf =>
    exact R.weakenP (R.emptyP B (tupleInj (List.nodup_append.mp nd).1))
      (fun _ h => h.elim) (fun _ _ h => by cases h)
  | fork x S parts ihS ihP =>
    have f := fork_partition nd
    let D := extendBag B x
    have di : Function.Injective D := extendInj (tupleInj f.bag) f.x_out
    let face (k : Fin 6) := if h : k.val<5 then replace B ⟨k.val,h⟩ x else B
    let sub (k : Fin 6) := if h : k.val<5 then parts ⟨k.val,h⟩ else S
    let I (k : Fin 6) (z : Fin n) := z∈(sub k).interior
    let E (k : Fin 6) := (sub k).Owned (face k)
    have bnd (k : Fin 6) (a : Fin 5) : face k a∈List.ofFn D := by
      apply List.mem_ofFn.mpr
      by_cases h : k.val<5
      · by_cases eq : a=⟨k.val,h⟩
        · exact ⟨5,by simp [face,h,replace,eq,D,extend_last]⟩
        · exact ⟨a.castSucc,by simp [face,h,replace,eq,D,extend_first]⟩
      · exact ⟨a.castSucc,by simp [face,h,D,extend_first]⟩
    have valid (k : Fin 6) : (List.ofFn (face k)++(sub k).interior).Nodup := by
      by_cases h : k.val<5
      · simpa [face,sub,h] using f.part_valid (⟨k.val,h⟩ : Fin 5)
      · simpa [face,sub,h] using f.stay_valid
    have off (k : Fin 6) (z : Fin n) (h : I k z) : z∉List.ofFn D := by
      rintro mem
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp mem
      by_cases a : k.val<5 <;> by_cases b : l.val<5
      · exact f.part_bag ⟨k,a⟩ _ (by simpa [I,sub,a] using h)
          (List.mem_ofFn.mpr ⟨⟨l,b⟩,by simp [D,extendBag,b]⟩)
      · exact f.part_x ⟨k,a⟩ (by simpa [I,sub,a,D,extendBag,b] using h)
      · exact f.stay_bag _ (by simpa [I,sub,a] using h)
          (List.mem_ofFn.mpr ⟨⟨l,b⟩,by simp [D,extendBag,b]⟩)
      · exact f.stay_x (by simpa [I,sub,a,D,extendBag,b] using h)
    have disjoint (k l : Fin 6) (ne : k≠l) (z : Fin n) (hk : I k z) (hl : I l z) : False := by
      by_cases a : k.val<5 <;> by_cases b : l.val<5
      · exact f.part_part ⟨k,a⟩ ⟨l,b⟩ (fun e => ne (Fin.ext (congrArg (fun q : Fin 5 => q.val) e))) z
          (by simpa [I,sub,a] using hk) (by simpa [I,sub,b] using hl)
      · exact f.stay_part ⟨k,a⟩ z (by simpa [I,sub,b] using hl) (by simpa [I,sub,a] using hk)
      · exact f.stay_part ⟨l,b⟩ z (by simpa [I,sub,a] using hk) (by simpa [I,sub,b] using hl)
      · exact ne (Fin.ext (by omega))
    have p (k : Fin 6) : R.P (face k) (I k) (E k) := by
      by_cases a : k.val<5
      · simpa [face,I,E,sub,a] using ihP (⟨k,a⟩ : Fin 5) _ (f.part_valid _) (f.saturated_part sat _)
      · simpa [face,I,E,sub,a] using ihS _ f.stay_valid (f.saturated_stay sat)
    let ks := List.finRange 6
    have j := foldChildren R di face I E (fun k => tupleInj (List.nodup_append.mp (valid k)).1)
      bnd off disjoint p ks (List.nodup_finRange _)
    have inj (u v) : (S.Owned B u v ∨ ∃ k, (parts k).Owned (replace B k x) u v) →
        ∃ k∈ks, E k u v := by
      rintro (hs|⟨k,hk⟩)
      · exact ⟨5,List.mem_finRange _,by simpa [E,sub,face,show ¬((5 : Fin 6).val<5) by decide] using hs⟩
      · exact ⟨k.castSucc,List.mem_finRange _,by simpa [E,sub,face,k.isLt] using hk⟩
    have sealed := R.forget (b:=B) (x:=x) (fun k => extend_first B x k) (extend_last B x) di j (by
      intro y xy
      have own := sat x (by simp [interior]) y xy
      cases own with
      | left k => exact .inl ⟨k,rfl⟩
      | right k => exact (f.x_out (List.mem_ofFn.mpr ⟨k,rfl⟩)).elim
      | stay h => exact .inr (inj _ _ (.inl h))
      | part k h => exact .inr (inj _ _ (.inr ⟨k,h⟩)))
    apply R.weakenP sealed
    · rintro z (rfl|⟨k,_,hk⟩)
      · exact List.mem_cons_self
      by_cases a : k.val<5
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨⟨k,a⟩,List.mem_finRange _,by simpa [I,sub,a] using hk⟩))
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa [I,sub,a] using hk))
    · intro u v own
      cases own with
      | left k => exact .inl ⟨k,.inl ⟨rfl,rfl⟩⟩
      | right k => exact .inl ⟨k,.inr ⟨rfl,rfl⟩⟩
      | stay h => exact .inr (inj _ _ (.inl h))
      | part k h => exact .inr (inj _ _ (.inr ⟨k,h⟩))

/-- Every four-rule terminal grammar excludes all width-five graphs to which it applies. -/
theorem excludes_graph {n} {G : SimpleGraphFin n} (R : Grammar G) (large : 5≤n)
    (order : EliminationOrder G 5) : False := by
  obtain ⟨B,T,perm,cover⟩ := clique_tree_of_order (by decide) large order
  have nd := perm.nodup_iff.mpr (List.nodup_finRange n)
  exact R.finish (tupleInj (List.nodup_append.mp nd).1) (mapsTree R T B nd (saturated_of_cover nd cover)) cover

end ErdosGyarfas.Round7Search.Transfer
