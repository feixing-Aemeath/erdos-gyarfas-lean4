import ErdosGyarfas.Round7TW4Operations
import ErdosGyarfas.Round7TW4Degree

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Delayed

open Decomposition Round5Proof.Elimination

/-- A version of the width-four grammar whose accumulator contains precisely
its child pieces. The forgotten vertex contributes its spokes at the forget step. -/
inductive Build {n} (G : SimpleGraphFin n) :
    (k : Nat) → Phase → (Fin k → Fin n) → (Fin n → Prop) → SimpleGraphFin n → Prop where
  | empty (B : Fin 4 → Fin n) (inj : Function.Injective B) :
      Build G 4 .boundary B (fun _ => False) (zero n)
  | beginBag (C : Fin 5 → Fin n) (inj : Function.Injective C) :
      Build G 5 (.accumulator []) C (fun _ => False) (zero n)
  | join {k p q r B I J H K} (kind : JoinKind k p q r)
      (left : Build G k p B I H) (right : Build G k q B J K)
      (cl : Clean B I H) (cr : Clean B J K) (away : Disjoint I J) :
      Build G k r B (fun z => I z ∨ J z) (union H K)
  | liftFace {B : Fin 4 → Fin n} {x i I H} (old : Build G 4 .boundary (replace B i x) I H)
      (cl : Clean (replace B i x) I H) (inj : Function.Injective (extended B x))
      (fresh : ∀ z, I z → ¬OnBag (extended B x) z) : Build G 5 (.face i) (extended B x) I H
  | forgetLast {B : Fin 4 → Fin n} {x I K} (old : Build G 5 (.accumulator (List.finRange 4)) (extended B x) I K)
      (cl : Clean (extended B x) I K) (complete : Clean (extended B x) I (union K (star G B x)))
      (degree : 3 ≤ (union K (star G B x)).degree x) :
      Build G 4 .boundary B (fun z => z=x ∨ I z) (union K (star G B x))

private theorem graph_ext {n} {G H : SimpleGraphFin n} (adj : ∀ u v, G.adj u v=H.adj u v) : G=H := by
  cases G; cases H; congr; funext i j; exact adj i j

private theorem zero_union {n} (G : SimpleGraphFin n) : union (zero n) G = G := by
  apply graph_ext; intro a b; simp [union,zero]

private theorem assoc {n} (G H K : SimpleGraphFin n) : union G (union H K)=union (union G H) K := by
  apply graph_ext; intro a b; simp only [union,Bool.or_assoc]

private theorem clean_sub {n k C I} {H K : SimpleGraphFin n} (cl : @Clean n k C I (union H K)) : Clean C I H :=
  ⟨cl.injective,cl.separate,fun _ _ e => cl.supports _ _ (adj_union.mpr (.inl e))⟩

private noncomputable def spokes {n} (G : SimpleGraphFin n) (C : Fin 5 → Fin n) :=
  star G (fun j : Fin 4 => C j.castSucc) (C (Fin.last 4))

private theorem spokes_extended {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) (x : Fin n) :
    spokes G (extended B x)=star G B x := by simp only [spokes,extended_at,extended_last]

private def Transfer {n} (G : SimpleGraphFin n) (k : Nat) (p : Phase) :
    (Fin k → Fin n) → (Fin n → Prop) → SimpleGraphFin n → Prop :=
  match k,p with
  | 5,.accumulator ids => fun C I H => ∃ K, Build G 5 (.accumulator ids) C I K ∧ H=union K (spokes G C)
  | k,p => Build G k p

private theorem transfer {n} {G : SimpleGraphFin n} {k p C I H} (b : Decomposition.Build G k p C I H) :
    Transfer G k p C I H := by
  induction b with
  | empty B inj => exact Build.empty B inj
  | spokes B x inj =>
    exact ⟨_,.beginBag _ inj,by rw [zero_union,spokes_extended]⟩
  | join kind _ _ cl cr away _ left right =>
    cases kind with
    | parallel => exact Build.join .parallel left right cl cr away
    | attach i ids h =>
      obtain ⟨K,br,he⟩ := right
      subst_vars
      exact ⟨_,.join (.attach i ids h) left br cl (clean_sub cr) away,assoc ..⟩
  | liftFace _ cl inj fresh old => exact Build.liftFace old cl inj fresh
  | forgetLast _ cl degree old =>
    obtain ⟨K,br,he⟩ := old
    rw [spokes_extended] at he
    subst_vars
    exact Build.forgetLast br (clean_sub cl) cl degree

/-- The same four-boundary graph has a derivation with delayed spokes. -/
theorem of_build {n G B I H} (b : @Decomposition.Build n G 4 .boundary B I H) :
    Build G 4 .boundary B I H := transfer b

/-- Rooted stars sharing the same four ports, with arbitrarily many parallel
joins. Each leaf may have any subset of its four incident edges. -/
inductive ParallelStars {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) : SimpleGraphFin n → Prop where
  | empty : ParallelStars G B (zero n)
  | leaf (x : Fin n) : ParallelStars G B (star G B x)
  | join {H K} : ParallelStars G B H → ParallelStars G B K → ParallelStars G B (union H K)

private theorem stars_cover {n G B H} (stars : @ParallelStars n G B H) :
    ∀ a b, H.adj a b=true → OnBag B a ∨ OnBag B b := by
  induction stars with
  | empty => intro a b h; contradiction
  | leaf x =>
    intro a b h
    rcases (adj_star.mp h).2 with ⟨_,h⟩|⟨_,h⟩
    · exact .inr h
    · exact .inl h
  | join _ _ left right => intro a b h; exact (adj_union.mp h).elim (left a b) (right a b)

/-- Completing any parallel derivation of star leaves, including arbitrary
edges on the final four ports, already forces a square. -/
theorem four_of_root_parallel_stars {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) (H : SimpleGraphFin n)
    (hn : 0<n) (minimum : ∀ v, 3≤G.degree v) (stars : ParallelStars G B H)
    (complete : union H (rootEdges G B)=G) : G.HasCycleOfLen 4 := by
  apply four_of_vertex_cover_le_four G hn minimum (List.ofFn B) (by simp)
  intro a b e
  rw [← complete] at e
  have onBag : OnBag B a ∨ OnBag B b := (adj_union.mp e).elim (stars_cover stars a b)
    (fun er => .inl (adj_root.mp er).2.1)
  exact onBag.imp List.mem_ofFn.mpr List.mem_ofFn.mpr

end ErdosGyarfas.Round7Proof.WidthFour.Delayed
