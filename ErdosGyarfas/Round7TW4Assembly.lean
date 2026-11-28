import ErdosGyarfas.Round7TW4AssemblyBase
import ErdosGyarfas.Round7TW4Orientation
import ErdosGyarfas.Round7TW4Coordinates
import ErdosGyarfas.Round7TW4Delayed

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Assembly

open Decomposition Renaming Units RootCatalogue FullCatalogue Orientation Coordinates AssemblyBase

private theorem hit_mono {n} {G H : SimpleGraphFin n}
    (sub : ∀ i j, G.adj i j=true → H.adj i j=true) (found : Hit G) : Hit H := by
  obtain ⟨l,good,d,c,inj,e⟩ := found
  exact ⟨l,good,d,c,inj,fun i => sub _ _ (e i)⟩

private theorem swap_union {n} (H K : SimpleGraphFin n) : union H K=union K H := by
  apply graph_eq
  intro a b
  simp only [adj_union,or_comm]

private theorem swap_regions {n} (I J : Fin n → Prop) :
    (fun z => I z ∨ J z)=(fun z => J z ∨ I z) := funext fun _ => propext or_comm

private theorem label_agree {n} (C : Fin 5 → Fin n) (p q : Fin 120) :
    (C ∘ label p) ∘ label q = C ∘ label (mul5 p q) := by
  funext x
  simp only [Function.comp_apply,label_mul]

theorem clean4 {n B I H} (p : Fin 24) (cl : @Clean n 4 B I H) :
    Clean (B ∘ orient p) I H := by
  have same (z) : OnBag B z ↔ OnBag (B ∘ orient p) z := by
    constructor
    · rintro ⟨i,e⟩
      obtain ⟨j,h⟩ := orient_surjective p i
      exact ⟨j,(congrArg B h).trans e⟩
    · rintro ⟨i,e⟩; exact ⟨_,e⟩
  exact ⟨cl.injective.comp (orient_injective p),fun z h e => cl.separate z h ((same _).mpr e),
    fun a b e => (cl.supports a b e).imp (Or.imp_left (same _).mp) (Or.imp_left (same _).mp)⟩

private theorem turn {n B I H} (p : Fin 24) (o : Fin 30638)
    (r : @Realizes n 4 27 H B I shape4 (oriented o)) (bi : Function.Injective B)
    (sep : ∀ i, ¬I (B i)) :
    ∃ u, Realizes H (B ∘ orient p) I shape4 (oriented u) := by
  exact ⟨_,(select_after o p).symm ▸ pull4_sound p r bi sep⟩

private def Acc {n} (ids : List (Fin 4)) (C : Fin 5 → Fin n) (I : Fin n → Prop)
    (H : SimpleGraphFin n) : Prop :=
  ∃ (p : Fin 120) (t : Fin 8777), Realizes H (C ∘ label p) I shape5 (profile t) ∧
    ∀ j : Fin 5, j.val<layer t → ∃ i ∈ ids, label p j=i.castSucc

private def Face {n} (i : Fin 4) (C : Fin 5 → Fin n) (I : Fin n → Prop)
    (H : SimpleGraphFin n) : Prop :=
  ∀ p : Fin 120, ∃ o, Realizes H ((C ∘ label p) ∘ remain (label (inv p) i.castSucc)) I shape4 (oriented o) ∧
    Clean ((C ∘ label p) ∘ remain (label (inv p) i.castSucc)) I H ∧
    Realizes H (C ∘ label p) I shape5 (faceLift (label (inv p) i.castSucc) (oriented o))

private def Result {n} (k : Nat) (stage : Phase) :
    (Fin k → Fin n) → (Fin n → Prop) → SimpleGraphFin n → Prop :=
  match k,stage with
  | 4,.boundary => fun B I H => ∃ o, Realizes H B I shape4 (oriented o)
  | 5,.face i => Face i
  | 5,.accumulator ids => Acc ids
  | _,_ => fun _ _ _ => False

private theorem free_center {p : Fin 120} {t : Fin 8777} {ids : List (Fin 4)}
    (slots : ∀ j : Fin 5, j.val<layer t → ∃ i ∈ ids, label p j=i.castSucc) :
    layer t ≤ (label (inv p) (Fin.last 4)).val := by
  apply Nat.le_of_not_gt
  intro tooMany
  obtain ⟨i,_,eq⟩ := slots _ tooMany
  rw [label_inv] at eq
  have bad : 4=i.val := congrArg Fin.val eq
  omega

private theorem fresh_slot {p : Fin 120} {t : Fin 8777} {ids : List (Fin 4)} (i : Fin 4)
    (fresh : i ∉ ids) (slots : ∀ j : Fin 5, j.val<layer t → ∃ v ∈ ids, label p j=v.castSucc) :
    layer t<4 ∧ layer t≤(label (inv p) i.castSucc).val := by
  have free : layer t≤(label (inv p) i.castSucc).val := by
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨v,hv,eq⟩ := slots _ bad
    rw [label_inv] at eq
    have same : i=v := Fin.ext (congrArg (fun x : Fin 5 => x.val) eq)
    exact fresh (same ▸ hv)
  refine ⟨?_,free⟩
  have gap := free_center slots
  have distinct : (label (inv p) i.castSucc).val ≠ (label (inv p) (Fin.last 4)).val := by
    intro eq
    have e : i.val=4 := congrArg Fin.val (label_injective (inv p) (Fin.ext eq))
    omega
  have boundA := (label (inv p) i.castSucc).isLt
  have boundB := (label (inv p) (Fin.last 4)).isLt
  omega

private theorem allowed {t : Fin 8777} {f : Fin 5} (h : layer t≤f.val) : t.val<Forget.active f := by
  have splitF : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 := by omega
  have a0 : Forget.active 0=1 := by decide +kernel
  have a1 : Forget.active 1=1672 := by decide +kernel
  have a2 : Forget.active 2=8519 := by decide +kernel
  have a3 : Forget.active 3=8776 := by decide +kernel
  have a4 : Forget.active 4=8777 := by decide +kernel
  rcases splitF with rfl|rfl|rfl|rfl|rfl <;>
    simp only [a0,a1,a2,a3,a4] <;> unfold layer at h <;> (repeat' split at h) <;> omega

private theorem face_of_child {n B x I H} {i : Fin 4} {o : Fin 30638}
    (r : @Realizes n 4 27 H (Round5Proof.Elimination.replace B i x) I shape4 (oriented o))
    (cl : Clean (Round5Proof.Elimination.replace B i x) I H) (inj : Function.Injective (extended B x))
    (fresh : ∀ z, I z → ¬OnBag (extended B x) z) : Face i (extended B x) I H := by
  intro p
  let q := childPerm p i
  obtain ⟨u,real⟩ := turn q o r cl.injective (fun j h => cl.separate _ h ⟨j,rfl⟩)
  have r4 : Realizes H (((extended B x) ∘ label p) ∘ remain (label (inv p) i.castSucc)) I shape4 (oriented u) := by
    rw [ordered_child]; exact real
  have c4 : Clean (((extended B x) ∘ label p) ∘ remain (label (inv p) i.castSucc)) I H := by
    rw [ordered_child]; exact clean4 q cl
  exact ⟨u,r4,c4,faceLift_sound _ r4 c4 (inj.comp (label_injective p)) (fun z h ⟨j,e⟩ => fresh z h ⟨_,e⟩)⟩

private theorem attach_acc {n C I J H K ids i} (att : Attaches) (fr : i ∉ ids)
    (lhs : @Face n i C I H) (rhs : Acc ids C J K) (cl : Clean C I H) (cr : Clean C J K)
    (away : Disjoint I J) : Hit (union H K) ∨ Acc (i::ids) C (fun z => I z ∨ J z) (union H K) := by
  obtain ⟨p,t,r,slots⟩ := rhs
  obtain ⟨o,r4,c4,l⟩ := lhs p
  let f := label (inv p) i.castSucc
  obtain ⟨small,free⟩ := fresh_slot i fr slots
  rcases att t f o small free r r4 c4 l (clean_label p cr) (clean_label p cl)
    (fun z jv iv => away z iv jv) with hit|⟨u,q,map,ru⟩
  · exact .inl (swap_union K H ▸ hit)
  · refine .inr ⟨mul5 p q,u,?_,?_⟩
    · rw [← label_agree,swap_regions I J,swap_union H K]
      exact ru
    · intro j hj
      rcases map j hj with old|newFace
      · obtain ⟨v,hv,e⟩ := slots _ old
        exact ⟨v,List.mem_cons_of_mem _ hv,(label_mul ..).trans e⟩
      · exact ⟨i,List.mem_cons_self,(label_mul ..).trans ((congrArg (label p) newFace).trans (label_inv p i.castSucc))⟩

private theorem clean_star {n} (G : SimpleGraphFin n) (C : Fin 5 → Fin n) (f : Fin 5)
    (inj : Function.Injective C) : Clean C (fun _ => False) (star G (C ∘ remain f) (C f)) := by
  refine ⟨inj,fun _ h => h.elim,?_⟩
  intro a b e
  rcases (adj_star.mp e).2 with ⟨rfl,⟨j,ej⟩⟩|⟨rfl,⟨j,ej⟩⟩
  · exact ⟨.inl ⟨f,rfl⟩,.inl ⟨_,ej⟩⟩
  · exact ⟨.inl ⟨_,ej⟩,.inl ⟨f,rfl⟩⟩

private theorem forget_acc {n G B x I K} (ff : Forgets)
    (r : @Acc n (List.finRange 4) (extended B x) I K) (cl : Clean (extended B x) I K)
    (degree : 3≤(union K (star G B x)).degree x) :
    Hit (union K (star G B x)) ∨ ∃ o, Realizes (union K (star G B x)) B
      (fun z => z=x ∨ I z) shape4 (oriented o) := by
  obtain ⟨p,t,rr,slots⟩ := r
  let C := extended B x ∘ label p
  let f := label (inv p) (Fin.last 4)
  let q := keepPerm p
  have cEq : C f=x := ordered_center B x p
  have retained : C ∘ remain f=B ∘ orient q := ordered_retained B x p
  have sp : star G (C ∘ remain f) (C f)=star G B x := by rw [retained,cEq,star_orient]
  have cc : Clean C I K := clean_label p cl
  have cs := clean_star G C f cc.injective
  obtain ⟨m,starReal⟩ := starAt_sound G C f cc.injective
  rw [sp] at starReal cs
  have eg : 3≤(union K (star G B x)).degree (C f) := cEq.symm ▸ degree
  have elig : t.val<Forget.active f := allowed (free_center slots)
  have dis : Disjoint I (fun _ => False) := fun _ _ h => h
  rcases Forget.classify f m t elig rr starReal cc cs dis eg with good|c4|c8|c16|c32
  · obtain ⟨u,raw⟩ := ff f m t elig good rr starReal cc cs dis eg
    have ieq : (fun z => z=C f ∨ I z ∨ False)=(fun z => z=x ∨ I z) := by simp [cEq]
    rw [retained,ieq] at raw
    have bi : Function.Injective B := by
      intro i j e
      exact Fin.ext (congrArg (fun x : Fin 5 => x.val) (cl.injective ((extended_at B x i).trans (e.trans (extended_at B x j).symm))))
    have sep (j : Fin 4) : ¬(B j=x ∨ I (B j)) := by
      rintro (eq|inside)
      · have bad : j.val=4 := congrArg Fin.val (cl.injective ((extended_at B x j).trans (eq.trans (extended_last B x).symm)))
        omega
      · exact cl.separate _ inside ⟨j.castSucc,extended_at B x j⟩
    obtain ⟨v,rv⟩ := turn (inv4 q) u raw (bi.comp (orient_injective q)) (fun j => sep _)
    have restore : (B ∘ orient q) ∘ orient (inv4 q)=B := by
      funext j
      simp only [Function.comp_apply,orient_back]
    rw [restore] at rv
    exact .inr ⟨v,rv⟩
  · exact .inl ⟨4,.inl rfl,c4⟩
  · exact .inl ⟨8,.inr (.inl rfl),c8⟩
  · exact .inl ⟨16,.inr (.inr (.inl rfl)),c16⟩
  · exact .inl ⟨32,.inr (.inr (.inr rfl)),c32⟩

private theorem induction_on_build {n G k stage B I H} (par : Parallel) (att : Attaches) (ff : Forgets)
    (b : @Delayed.Build n G k stage B I H) : Hit H ∨ Result k stage B I H := by
  induction b with
  | empty B _ =>
    have zero : oriented 0=Clash.base 0 := by
      change pull4 (orientation 0) (Clash.base (baseOf 0))=_
      rw [show baseOf 0=0 by decide +kernel,pull_zero]
    exact .inr ⟨0,zero.symm ▸ empty4 B⟩
  | beginBag C _ =>
    exact .inr ⟨0,0,empty5 _,fun j h => by simp [layer] at h⟩
  | join kind _ _ cl cr away il ir =>
    rcases il with hit|l
    · exact .inl (hit_mono (fun _ _ h => adj_union.mpr (.inl h)) hit)
    rcases ir with hit|r
    · exact .inl (hit_mono (fun _ _ h => adj_union.mpr (.inr h)) hit)
    cases kind with
    | parallel =>
      obtain ⟨a,l⟩ := l
      obtain ⟨b,r⟩ := r
      exact par a b l r cl cr away
    | attach i ids fr => exact attach_acc att fr l r cl cr away
  | liftFace _ cl inj fresh ih =>
    exact ih.imp_right (fun ⟨_,r⟩ => face_of_child r cl inj fresh)
  | forgetLast _ cl _ degree ih =>
    exact ih.elim (fun h => .inl (hit_mono (fun _ _ e => adj_union.mpr (.inl e)) h))
      (fun r => forget_acc ff r cl degree)

/-- All graph operations in a width-four decomposition reduce to the finite
attachment and forget rules and the four-terminal parallel operation. -/
theorem of_build {n G B I H} (par : Parallel) (att : Attaches) (ff : Forgets)
    (b : @Decomposition.Build n G 4 .boundary B I H) :
    Hit H ∨ ∃ o, Realizes H B I shape4 (oriented o) :=
  induction_on_build par att ff (Delayed.of_build b)

end ErdosGyarfas.Round7Proof.WidthFour.Assembly
