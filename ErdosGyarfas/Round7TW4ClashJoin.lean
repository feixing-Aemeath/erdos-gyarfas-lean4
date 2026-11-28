import ErdosGyarfas.Round7TW4ClashTransport
import ErdosGyarfas.Round7TW4Orientation

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash

open RootCatalogue FullCatalogue Decomposition Units Orientation

private theorem sameBag {n} (B : Fin 4 → Fin n) (p : Fin 24) (z : Fin n) :
    OnBag (B ∘ orient p) z ↔ OnBag B z := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨k,e⟩ := orient_surjective p j
    exact ⟨k,congrArg B e⟩

private theorem cleanTurn {n B I H} (clean : @Clean n 4 B I H) (p : Fin 24) :
    Clean (B ∘ orient p) I H := by
  refine ⟨clean.injective.comp (orient_injective p),fun z h m => clean.separate z h ((sameBag ..).1 m),?_⟩
  intro a b e
  have f := clean.supports a b e
  exact ⟨f.1.imp_left (sameBag ..).2,f.2.imp_left (sameBag ..).2⟩

private theorem pull_mul (p q : Fin 24) (s : State 4 27) :
    pull4 q (pull4 p s)=pull4 (mul p q) s := by
  unfold pull4
  congr 1
  · funext i
    simp [orient_mul]
  · funext h
    simp [index_mul]

private theorem zero_degree : ∀ i, (base 0).deg i=0 := by decide +kernel
private def maskZero (i : Nat) : Bool := (base 0).mask ⟨i%27,Nat.mod_lt _ (by decide)⟩==0
private theorem smallZero : Span maskZero 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem bigZero : Span maskZero 16 27 := byPage _ 16 11 (by decide +kernel)
private theorem zero_mask (h : Fin 27) : (base 0).mask h=0 := by
  have ok := splitPage 16 smallZero bigZero h.val (Nat.zero_le _) h.isLt
  simpa [maskZero,Nat.mod_eq_of_lt h.isLt] using ok

private theorem fields {w k} (a b : State w k) (d : ∀ i, a.deg i=b.deg i) (m : ∀ h, a.mask h=b.mask h) : a=b := by
  cases a; cases b; congr 1 <;> apply funext <;> assumption

private theorem oriented_zero (o : Fin 30638) (eq : (baseOf o).val=0) : oriented o=base 0 := by
  have e : baseOf o=0 := Fin.ext eq
  change pull4 (orientation o) (base (baseOf o))=base 0
  rw [e]
  apply fields
  · intro j
    change (base 0).deg (orient (orientation o) j) = (base 0).deg j
    exact (zero_degree (orient (orientation o) j)).trans (zero_degree j).symm
  · intro h
    change (base 0).mask (index (orientation o) h) = (base 0).mask h
    exact (zero_mask (index (orientation o) h)).trans (zero_mask h).symm

/-- Parallel composition is closed for all oriented catalogue states, including the
empty-boundary-degree state and every accepted nonempty transition. -/
theorem parallel_join {n} {H K : SimpleGraphFin n} {B : Fin 4 → Fin n} {I J}
    (a b : Fin 30638) (left : Realizes H B I shape4 (oriented a))
    (right : Realizes K B J shape4 (oriented b)) (cl : Clean B I H) (cr : Clean B J K)
    (apart : Disjoint I J) :
    (∃ l, goodLength l ∧ (union H K).HasCycleOfLen l) ∨
    ∃ c : Fin 30638, Realizes (union H K) B (fun z => I z ∨ J z) shape4 (oriented c) := by
  let q := inv4 (orientation a)
  let p := mul (orientation b) q
  let C := B ∘ orient q
  have lreal := base_of_oriented a left cl.injective (fun i hi => cl.separate _ hi ⟨i,rfl⟩)
  have rreal := pull4_sound q right cr.injective (fun i hi => cr.separate _ hi ⟨i,rfl⟩)
  change Realizes H C I shape4 (base (baseOf a)) at lreal
  change Realizes K C J shape4 (pull4 q (pull4 (orientation b) (base (baseOf b)))) at rreal
  rw [pull_mul] at rreal
  change Realizes K C J shape4 (ParallelPositive.rotate p (baseOf b)) at rreal
  rcases parallel_cases (baseOf a) (baseOf b) p with za|zb|pos|clash
  · exact .inr ⟨b,zero_left (oriented_zero a za ▸ left) right⟩
  · exact .inr ⟨a,zero_right left (oriented_zero b zb ▸ right)⟩
  · obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp pos
    have acceptable := (Option.filter_eq_some_iff.mp found).2
    have rc := cleanTurn cr q
    have lc := cleanTurn cl q
    have joined := ParallelPositive.join_checked _ p _ c acceptable lreal rreal lc rc apart
    let t := ParallelPositive.targetID c
    let u := select (baseOf t) (mul (orientation t) (orientation a))
    have back := pull4_sound (orientation a) joined lc.injective (by
      intro i mem
      rcases mem with h|h
      · exact lc.separate _ h ⟨i,rfl⟩
      · exact rc.separate _ h ⟨i,rfl⟩)
    have bag : (C ∘ orient (orientation a))=B := by
      funext i
      apply congrArg B
      apply orient_injective (orientation a)
      exact orient_back _ _
    have stateEq : pull4 (orientation a) (oriented t)=oriented u := by
      rw [select_eq]
      exact pull_mul _ _ _
    exact .inr ⟨u,bag ▸ stateEq ▸ back⟩
  · obtain ⟨w,l,r⟩ := clash
    exact .inl (witness_forces lreal rreal (cleanTurn cl q) (cleanTurn cr q) apart w l r)

end ErdosGyarfas.Round7Proof.WidthFour.Clash
