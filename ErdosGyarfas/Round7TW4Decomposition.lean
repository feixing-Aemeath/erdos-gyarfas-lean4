import ErdosGyarfas.Round5Proof

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.Decomposition

open Round5Proof.Elimination
open Round5Proof.Elimination.CliqueTree

def OnBag {n k} (B : Fin k → Fin n) (v : Fin n) : Prop := ∃ i, B i = v

def extended {n k} (B : Fin k → Fin n) (x : Fin n) (i : Fin (k+1)) : Fin n :=
  if h : i.val < k then B ⟨i.val,h⟩ else x

@[simp] theorem extended_at {n k} (B : Fin k → Fin n) (x : Fin n) (i : Fin k) :
    extended B x i.castSucc = B i := by simp [extended,i.isLt]

@[simp] theorem extended_last {n k} (B : Fin k → Fin n) (x : Fin n) :
    extended B x (Fin.last k) = x := by simp [extended]

private theorem on_extend {n k} {B : Fin k → Fin n} {x z : Fin n} :
    OnBag (extended B x) z ↔ OnBag B z ∨ z=x := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i.val<k
    · exact .inl ⟨⟨i.val,h⟩,by simp [extended,h]⟩
    · exact .inr (by simp [extended,h])
  · rintro (⟨i,rfl⟩|rfl)
    · exact ⟨i.castSucc,extended_at ..⟩
    · exact ⟨Fin.last k,extended_last ..⟩

private theorem on_tuple {n k} (B : Fin k → Fin n) (z : Fin n) :
    OnBag B z ↔ z ∈ List.ofFn B := List.mem_ofFn.symm

def zero (n : Nat) : SimpleGraphFin n := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩

def union {n} (H K : SimpleGraphFin n) : SimpleGraphFin n where
  adj a b := H.adj a b || K.adj a b
  symm a b := by rw [H.symm a b,K.symm a b]
  loopless a := by simp [H.loopless,K.loopless]

@[simp] theorem adj_union {n} {H K : SimpleGraphFin n} {a b} :
    (union H K).adj a b=true ↔ H.adj a b=true ∨ K.adj a b=true := Bool.or_eq_true_iff

private theorem count_union_le {α} (xs : List α) (f g : α → Bool) :
    xs.countP (fun x => f x || g x) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases a : f x <;> cases b : g x <;> simp [a,b] <;> omega

theorem degree_union_le {n} (H K : SimpleGraphFin n) (v) :
    (union H K).degree v ≤ H.degree v + K.degree v := count_union_le _ _ _

def Spoke {n k} (B : Fin k → Fin n) (x a b : Fin n) : Prop :=
  (a=x ∧ OnBag B b) ∨ (b=x ∧ OnBag B a)

private noncomputable def restrict {n} (G : SimpleGraphFin n) (P : Fin n → Fin n → Prop)
    (s : ∀ a b, P a b ↔ P b a) : SimpleGraphFin n := by
  classical
  exact { adj := fun a b => G.adj a b && decide (P a b)
          symm := fun a b => by rw [G.symm a b,propext (s a b)]
          loopless := fun a => by simp [G.loopless] }

noncomputable def star {n k} (G : SimpleGraphFin n) (B : Fin k → Fin n) (x : Fin n) :=
  restrict G (Spoke B x) (fun _ _ => or_comm)

noncomputable def rootEdges {n k} (G : SimpleGraphFin n) (B : Fin k → Fin n) :=
  restrict G (fun a b => OnBag B a ∧ OnBag B b) (fun _ _ => and_comm)

@[simp] theorem adj_star {n k} {G : SimpleGraphFin n} {B : Fin k → Fin n} {x a b} :
    (star G B x).adj a b = true ↔ G.adj a b = true ∧ Spoke B x a b := by simp [star,restrict]

@[simp] theorem adj_root {n k} {G : SimpleGraphFin n} {B : Fin k → Fin n} {a b} :
    (rootEdges G B).adj a b = true ↔ G.adj a b = true ∧ OnBag B a ∧ OnBag B b := by
  simp [rootEdges,restrict]

structure Clean {n k} (B : Fin k → Fin n) (I : Fin n → Prop) (H : SimpleGraphFin n) : Prop where
  injective : Function.Injective B
  separate : ∀ z, I z → ¬OnBag B z
  supports : ∀ a b, H.adj a b=true → (OnBag B a ∨ I a) ∧ (OnBag B b ∨ I b)

def Disjoint {α} (I J : α → Prop) := ∀ z, I z → J z → False

def EdgeDisjoint {n} (H K : SimpleGraphFin n) :=
  ∀ a b, H.adj a b=true → K.adj a b=true → False

/-- A four-terminal summary, an isolated lifted face, or the accumulator for a
specified list of faces of the current five-vertex bag. -/
inductive Phase where
  | boundary
  | face (i : Fin 4)
  | accumulator (faces : List (Fin 4))

inductive JoinKind : Nat → Phase → Phase → Phase → Prop where
  | parallel : JoinKind 4 .boundary .boundary .boundary
  | attach (i : Fin 4) (ids : List (Fin 4)) (fresh : i ∉ ids) :
      JoinKind 5 (.face i) (.accumulator ids) (.accumulator (i::ids))

/-- Every union is either parallel on four terminals or attaches one fresh face
to a partially assembled five-vertex bag. Boundary edges are added only at the
root outside the derivation. -/
inductive Build {n} (G : SimpleGraphFin n) :
    (k : Nat) → Phase → (Fin k → Fin n) → (Fin n → Prop) → SimpleGraphFin n → Prop where
  | empty (B : Fin 4 → Fin n) (inj : Function.Injective B) :
      Build G 4 .boundary B (fun _ => False) (zero n)
  | spokes (B : Fin 4 → Fin n) (x : Fin n) (inj : Function.Injective (extended B x)) :
      Build G 5 (.accumulator []) (extended B x) (fun _ => False) (star G B x)
  | join {k p q r B I J H K} (kind : JoinKind k p q r)
      (left : Build G k p B I H) (right : Build G k q B J K)
      (cl : Clean B I H) (cr : Clean B J K) (away : Disjoint I J) (edges : EdgeDisjoint H K) :
      Build G k r B (fun z => I z ∨ J z) (union H K)
  | liftFace {B : Fin 4 → Fin n} {x i I H} (old : Build G 4 .boundary (replace B i x) I H)
      (cl : Clean (replace B i x) I H) (inj : Function.Injective (extended B x))
      (fresh : ∀ z, I z → ¬OnBag (extended B x) z) :
      Build G 5 (.face i) (extended B x) I H
  | forgetLast {B : Fin 4 → Fin n} {x I H} (old : Build G 5 (.accumulator (List.finRange 4)) (extended B x) I H)
      (cl : Clean (extended B x) I H) (degree : 3 ≤ H.degree x) :
      Build G 4 .boundary B (fun z => z=x ∨ I z) H

private theorem tuple_inj {n k} {B : Fin k → Fin n} (h : (List.ofFn B).Nodup) :
    Function.Injective B := by
  intro i j eq; apply Fin.ext
  apply h.eq_of_getElem_eq (by simp) (by simp); simpa using eq

private theorem extended_inj {n k} {B : Fin k → Fin n} {x} (inj : Function.Injective B)
    (fresh : ¬OnBag B x) : Function.Injective (extended B x) := by
  intro i j eq
  apply Fin.ext
  by_cases a : i.val<k <;> by_cases b : j.val<k
  · exact congrArg (fun t : Fin k => t.val) (inj (by simpa [extended,a,b] using eq))
  · exact False.elim (fresh ⟨⟨i.val,a⟩,by simpa [extended,a,b] using eq⟩)
  · exact False.elim (fresh ⟨⟨j.val,b⟩,by simpa [extended,a,b] using eq.symm⟩)
  · omega

private theorem on_face {n k} (B : Fin k → Fin n) (x : Fin n) (i : Fin k) {z}
    (h : OnBag (replace B i x) z) : OnBag (extended B x) z := by
  obtain ⟨j,rfl⟩ := h
  by_cases e : j=i
  · exact on_extend.mpr (.inr (by simp [replace,e]))
  · exact on_extend.mpr (.inl ⟨j,by simp [replace,e]⟩)

theorem Build.clean {n k} {G H : SimpleGraphFin n} {p B I} (built : Build G k p B I H) :
    Clean B I H := by
  induction built with
  | empty B inj =>
    exact ⟨inj,fun _ h => h.elim,fun _ _ h => Bool.noConfusion h⟩
  | spokes B x inj =>
    refine ⟨inj,fun _ h => h.elim,?_⟩
    intro a b h
    rcases (adj_star.mp h).2 with ⟨rfl,on⟩|⟨rfl,on⟩
    · exact ⟨.inl (on_extend.mpr (.inr rfl)),.inl (on_extend.mpr (.inl on))⟩
    · exact ⟨.inl (on_extend.mpr (.inl on)),.inl (on_extend.mpr (.inr rfl))⟩
  | join kind l r cl cr away edges il ir =>
    refine ⟨cl.injective,fun z h => h.elim (cl.separate z) (cr.separate z),?_⟩
    intro a b h
    rcases adj_union.mp h with h|h
    · obtain ⟨p,q⟩ := cl.supports _ _ h; exact ⟨p.imp_right Or.inl,q.imp_right Or.inl⟩
    · obtain ⟨p,q⟩ := cr.supports _ _ h; exact ⟨p.imp_right Or.inr,q.imp_right Or.inr⟩
  | liftFace old cl inj fresh ih =>
    exact ⟨inj,fresh,fun a b h =>
      ⟨((cl.supports a b h).1).imp_left (on_face _ _ _),((cl.supports a b h).2).imp_left (on_face _ _ _)⟩⟩
  | @forgetLast B x I H old cl deg ih =>
    have bx : ¬ OnBag B x := by
      rintro ⟨i,h⟩
      have eq := cl.injective ((extended_at B x i).trans (h.trans (extended_last B x).symm))
      have := congrArg Fin.val eq
      simp at this
      omega
    refine ⟨fun i j e => Fin.ext (congrArg (fun t : Fin 5 => t.val) (cl.injective ((extended_at B x i).trans
      (e.trans (extended_at B x j).symm)))),?_,?_⟩
    · rintro z (rfl|hz)
      · exact bx
      · exact fun b => cl.separate z hz (on_extend.mpr (.inl b))
    · have one {z} : (OnBag (extended B x) z ∨ I z) → OnBag B z ∨ (z=x ∨ I z) :=
        fun h => h.elim (fun o => (on_extend.mp o).imp_right Or.inl) (fun v => .inr (.inr v))
      exact fun a b h => ⟨one (cl.supports a b h).1,one (cl.supports a b h).2⟩

private theorem Build.castInterior {n k} {G H : SimpleGraphFin n} {p B I J}
    (h : Build G k p B I H) (eq : ∀ z, I z ↔ J z) : Build G k p B J H :=
  (show I=J from funext fun z => propext (eq z)) ▸ h

private theorem degree_le_of_cover {n} {G H : SimpleGraphFin n} {v}
    (cover : ∀ a, G.adj v a=true → H.adj v a=true) : G.degree v ≤ H.degree v := by
  simp only [SimpleGraphFin.degree,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro x hx
  obtain ⟨h,e⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨h,cover _ e⟩

private theorem family {n} {G : SimpleGraphFin n} {B : Fin 5 → Fin n} {base}
    (start : Build G 5 (.accumulator []) B (fun _ => False) base) (I : Fin 4 → Fin n → Prop)
    (F : Fin 4 → SimpleGraphFin n) (child : ∀ i, Build G 5 (.face i) B (I i) (F i))
    (sep : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (apart : ∀ i j, i ≠ j → EdgeDisjoint (F i) (F j)) (plain : ∀ i, EdgeDisjoint (F i) base)
    (ids : List (Fin 4)) (nd : ids.Nodup) :
    ∃ K, Build G 5 (.accumulator ids) B (fun z => ∃ i ∈ ids, I i z) K ∧
      ∀ a b, K.adj a b=true ↔ base.adj a b=true ∨ ∃ i ∈ ids, (F i).adj a b=true := by
  induction ids with
  | nil =>
    exact ⟨base,start.castInterior (by simp),by simp⟩
  | cons i ids ih =>
    obtain ⟨miss,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨K,built,test⟩ := ih hn
    have d : Disjoint (I i) (fun z => ∃ j ∈ ids, I j z) := by
      rintro z hz ⟨j,mem,other⟩
      exact sep i j (fun eq => miss (eq.symm ▸ mem)) _ hz other
    have e : EdgeDisjoint (F i) K := by
      intro a b h extra
      rcases (test _ _).mp extra with edge|⟨j,mem,edge⟩
      · exact plain _ a b h edge
      · exact apart i j (fun eq => miss (eq.symm ▸ mem)) a b h edge
    refine ⟨union (F i) K, (Build.join (.attach i ids miss) (child i) built (child i).clean built.clean d e).castInterior ?_,?_⟩
    · intro z; simp
    · intro a b; simp [adj_union,test,or_left_comm]

private def Finished {n} (G : SimpleGraphFin n) (T : CliqueTree n 4) (B : Fin 4 → Fin n) :=
  ∃ H, Build G 4 .boundary B (fun z => z ∈ T.interior) H ∧
    ∀ a b, H.adj a b=true ↔ G.adj a b=true ∧ T.Owned B a b

private theorem pieces {n} {G : SimpleGraphFin n} (minimum : ∀ v, 3 ≤ G.degree v)
    (T : CliqueTree n 4) (B : Fin 4 → Fin n) (nd : (List.ofFn B ++ T.interior).Nodup)
    (saturated : T.Saturated G B) : Finished G T B := by
  induction T generalizing B with
  | leaf =>
    refine ⟨zero n,(Build.empty B (tuple_inj (by simpa [interior] using nd))).castInterior
      (by simp [interior]),?_⟩
    intro a b
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨_,h⟩; cases h
  | fork x S P stayIH partIH =>
    let fp := fork_partition nd
    let D := extended B x
    have di : Function.Injective D := extended_inj (tuple_inj fp.bag) (fun h => fp.x_out ((on_tuple ..).mp h))
    obtain ⟨Hs,bs,es⟩ := stayIH B fp.stay_valid (fp.saturated_stay saturated)
    have recs (i : Fin 4) := partIH i (replace B i x) (fp.part_valid i) (fp.saturated_part saturated i)
    let F (i : Fin 4) := Classical.choose (recs i)
    have child (i : Fin 4) := (Classical.choose_spec (recs i)).1
    have adj (i : Fin 4) : ∀ a b, (F i).adj a b=true ↔ G.adj a b=true ∧
        (P i).Owned (replace B i x) a b := (Classical.choose_spec (recs i)).2
    have out (i : Fin 4) (z) (hz : z ∈ (P i).interior) : ¬ OnBag D z := by
      intro h
      rcases on_extend.mp h with h|rfl
      · exact fp.part_bag i z hz ((on_tuple ..).mp h)
      · exact fp.part_x i hz
    have lift (i : Fin 4) : Build G 5 (.face i) D (fun z => z ∈ (P i).interior) (F i) :=
      (child i).liftFace (child i).clean di (out i)
    have incident (i) {a b} (e : (F i).adj a b=true) :=
      (owned_endpoints ((adj i _ _).mp e).2).2.2
    have nowhere (i j) (ne : i≠j) {z} (hz : z∈(P i).interior)
        (on : (P j).Scope (replace B j x) z) : False := by
      rcases on with h|h
      · exact out i z hz (on_face _ _ _ ((on_tuple ..).mpr h))
      · exact fp.part_part i j ne z hz h
    have apart (i j) (ne : i≠j) : EdgeDisjoint (F i) (F j) := by
      intro a b e e'
      have own := owned_endpoints ((adj j _ _).mp e').2
      exact (incident i e).elim (fun h => nowhere i j ne h own.1) (fun h => nowhere i j ne h own.2.1)
    have baseApart (i) : EdgeDisjoint (F i) (star G B x) := by
      intro a b e e'
      have endpoints := (Build.spokes (G:=G) B x di).clean.supports a b e'
      exact (incident i e).elim (fun h => out i a h (endpoints.1.resolve_right id))
        (fun h => out i b h (endpoints.2.resolve_right id))
    obtain ⟨K,bk,ek⟩ := family (Build.spokes (G:=G) B x di) (fun i z => z∈(P i).interior)
      F lift fp.part_part apart baseApart (List.finRange 4) (List.nodup_finRange 4)
    let I := fun z => ∃ i, z∈(P i).interior
    have buildK : Build G 5 (.accumulator (List.finRange 4)) D I K := bk.castInterior (by simp [I])
    have eK (a b) : K.adj a b=true ↔ (G.adj a b=true ∧ Spoke B x a b) ∨
        ∃ i, (F i).adj a b=true := by simpa only [adj_star,List.mem_finRange,true_and] using ek a b
    have coversX (z) (e : G.adj x z=true) : K.adj x z=true := by
      have belongs := saturated x (by simp [interior]) z e
      apply (eK _ _).mpr
      cases belongs with
      | left i => exact .inl ⟨e,.inl ⟨rfl,i,rfl⟩⟩
      | right i => exact .inl ⟨e,.inr ⟨rfl,i,rfl⟩⟩
      | stay owned =>
        exact False.elim ((owned_endpoints owned).1.elim fp.x_out fp.stay_x)
      | part i owned => exact .inr ⟨i,(adj i _ _).mpr ⟨e,owned⟩⟩
    have forget := buildK.forgetLast buildK.clean (Nat.le_trans (minimum x) (degree_le_of_cover coversX))
    have avoid : Disjoint (fun z => z∈S.interior) (fun z => z=x ∨ I z) := by
      rintro z h (rfl|⟨i,hi⟩)
      · exact fp.stay_x h
      · exact fp.stay_part i _ h hi
    have kStaysOut {z} (h : z∈S.interior) : ¬OnBag D z := by
      intro h'
      rcases on_extend.mp h' with h'|rfl
      · exact fp.stay_bag z h ((on_tuple ..).mp h')
      · exact fp.stay_x h
    have esep : EdgeDisjoint Hs K := by
      intro a b eh ek'
      have s := (owned_endpoints ((es a b).mp eh).2).2.2
      have ks := buildK.clean.supports a b ek'
      have outside {z} (hz : z∈S.interior) (kz : OnBag D z ∨ I z) : False := by
        exact kz.elim (kStaysOut hz) (fun ⟨i,hi⟩ => fp.stay_part i z hz hi)
      exact s.elim (fun h => outside h ks.1) (fun h => outside h ks.2)
    refine ⟨union Hs K,(Build.join .parallel bs forget bs.clean forget.clean avoid esep).castInterior ?_,?_⟩
    · intro z
      simp only [interior,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,I]
      exact or_left_comm
    · intro a b
      rw [adj_union, es, eK]
      constructor
      · rintro (⟨edge,own⟩|⟨edge,sp⟩|⟨i,h⟩)
        · exact ⟨edge,.stay own⟩
        · rcases sp with ⟨rfl,i,rfl⟩|⟨rfl,i,rfl⟩
          · exact ⟨edge,.left i⟩
          · exact ⟨edge,.right i⟩
        · obtain ⟨e,o⟩ := (adj i _ _).mp h
          exact ⟨e,.part i o⟩
      · rintro ⟨e,h⟩
        cases h with
        | left i => exact .inr (.inl ⟨e,.inl ⟨rfl,i,rfl⟩⟩)
        | right i => exact .inr (.inl ⟨e,.inr ⟨rfl,i,rfl⟩⟩)
        | stay own => exact .inl ⟨e,own⟩
        | part i own => exact .inr (.inr ⟨i,(adj i _ _).mpr ⟨e,own⟩⟩)

theorem graph_eq {n} (H K : SimpleGraphFin n)
    (h : ∀ a b, H.adj a b=true ↔ K.adj a b=true) : H=K := by
  cases H with
  | mk h1 s1 l1 =>
    cases K with
    | mk h2 s2 l2 =>
      have eq : h1=h2 := by
        funext a b
        have sense := h a b
        change h1 a b=true ↔ h2 a b=true at sense
        cases x : h1 a b <;> cases y : h2 a b <;> simp_all
      cases eq; rfl

private theorem four_le_of_degree {n} {G : SimpleGraphFin n} (v : Fin n) (h : 3 ≤ G.degree v) : 4≤n := by
  have subset : (List.finRange n).filter (G.adj v) ⊆ (List.finRange n).erase v := by
    intro x member
    obtain ⟨p,e⟩ := List.mem_filter.mp member
    apply (List.nodup_finRange n).mem_erase_iff.mpr
    exact ⟨fun eq => by subst x; simp [G.loopless] at e,p⟩
  have bound := List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) subset
  rw [← List.countP_eq_length_filter,List.length_erase_of_mem (List.mem_finRange v),List.length_finRange] at bound
  change 3 ≤ (List.finRange n).countP (G.adj v) at h
  omega

/-- A width-four elimination order yields a complete binary decomposition, whose
interior edges and root-bag edges partition the entire ambient graph. Every
forget operation has already accounted for at least three incident edges. -/
theorem of_eliminationOrder {n} (G : SimpleGraphFin n) (hn : 0<n)
    (minimum : ∀ v, 3≤G.degree v) (order : EliminationOrder G 4) :
    ∃ (B : Fin 4 → Fin n) (I : Fin n → Prop) (H : SimpleGraphFin n),
      Build G 4 .boundary B I H ∧ (∀ z, OnBag B z ∨ I z) ∧
      EdgeDisjoint H (rootEdges G B) ∧ union H (rootEdges G B) = G := by
  let v : Fin n := ⟨0,hn⟩
  obtain ⟨B,T,all,cover⟩ := clique_tree_of_order (by decide : 2≤4) (four_le_of_degree v (minimum v)) order
  have nd := all.nodup_iff.mpr (List.nodup_finRange n)
  obtain ⟨H,built,pred⟩ := pieces minimum T B nd (saturated_of_cover nd cover)
  refine ⟨B,fun z => z ∈ T.interior,H,built,?_,?_,?_⟩
  · intro z
    exact (List.mem_append.mp (all.mem_iff.mpr (List.mem_finRange z))).imp_left (on_tuple B z).mpr
  · intro a b eh ek
    have own := owned_endpoints ((pred _ _).mp eh).2
    obtain ⟨_,oa,ob⟩ := adj_root.mp ek
    exact own.2.2.elim (fun ha => built.clean.separate a ha oa) (fun hb => built.clean.separate b hb ob)
  · apply graph_eq
    intro a b
    constructor
    · exact fun h => (adj_union.mp h).elim (fun p => ((pred _ _).mp p).1) (fun q => (adj_root.mp q).1)
    · intro h
      rcases cover _ _ h with ⟨i,j,hi,hj⟩|o
      · exact adj_union.mpr (.inr (adj_root.mpr ⟨h,⟨i,hi⟩,⟨j,hj⟩⟩))
      · exact adj_union.mpr (.inl ((pred _ _).mpr ⟨h,o⟩))

end ErdosGyarfas.Round7Proof.Decomposition
