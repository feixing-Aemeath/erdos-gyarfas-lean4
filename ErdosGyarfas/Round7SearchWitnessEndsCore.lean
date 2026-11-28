import ErdosGyarfas.Round7SearchWitnessModels

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Transfer.EndRules
open Round5Proof.Models

def RIndex (i : Nat) : Fin 33 := ⟨i%33, Nat.mod_lt _ (by decide)⟩
def JIndex (i : Nat) : Fin 98 := ⟨(i/6)%98, Nat.mod_lt _ (by decide)⟩

def RootGoal (i mask : Nat) : Prop :=
  let m := rootModel (Pshape (RIndex i)) mask
  (∃ v : Fin 5, degree m v.val < 3) ∨ ∃ xs, goodCycle m xs = true

def ForgetGoal (i mask : Nat) : Prop :=
  let v := i%6
  let m := starModel (Jshape (JIndex i)) v mask
  degree m v < 3 ∨ (∃ xs, goodCycle m xs = true) ∨
    ∃ p : Fin 33, ∃ ren, goodIso 5 (keepExcept v) m (Pshape p) ren = true

inductive RootWitness where
  | low (v : Fin 5)
  | cycle (vs : List Nat)

inductive ForgetWitness where
  | low
  | cycle (vs : List Nat)
  | iso (p : Fin 33) (ren : List Nat)

def rootOK (i mask : Nat) : RootWitness → Bool
  | .low v => decide (degree (rootModel (Pshape (RIndex i)) mask) v.val < 3)
  | .cycle xs => goodCycle (rootModel (Pshape (RIndex i)) mask) xs

def forgetOK (i mask : Nat) : ForgetWitness → Bool
  | .low => decide (degree (starModel (Jshape (JIndex i)) (i%6) mask) (i%6) < 3)
  | .cycle xs => goodCycle (starModel (Jshape (JIndex i)) (i%6) mask) xs
  | .iso p ren => goodIso 5 (keepExcept (i%6))
      (starModel (Jshape (JIndex i)) (i%6) mask) (Pshape p) ren

theorem rootSound {i mask w} (h : rootOK i mask w = true) : RootGoal i mask := by
  cases w with
  | low v => exact Or.inl ⟨v,of_decide_eq_true h⟩
  | cycle xs => exact Or.inr ⟨xs,h⟩

theorem forgetSound {i mask w} (h : forgetOK i mask w = true) : ForgetGoal i mask := by
  cases w with
  | low => exact Or.inl (of_decide_eq_true h)
  | cycle xs => exact Or.inr (Or.inl ⟨xs,h⟩)
  | iso p ren => exact Or.inr (Or.inr ⟨p,ren,h⟩)

def Span (P : Nat → Prop) (lo hi : Nat) := ∀ x, lo ≤ x → x < hi → P x

def checkList {α : Type} (ok : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | a, w::ws => ok a w && checkList ok (a+1) ws

theorem checked {α : Type} {P : Nat → Prop} {ok : Nat → α → Bool}
    (step : ∀ {i w}, ok i w = true → P i) {start : Nat} (ws : List α)
    (h : checkList ok start ws = true) : Span P start (start + ws.length) := by
  induction ws generalizing start with
  | nil => intro i lo hi; simp at hi; omega
  | cons w ws ih =>
    intro i lo hi
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i = start
    · subst i; exact step head
    · apply ih tail i (by omega)
      simp only [List.length_cons] at hi
      omega

theorem splice {P : Nat → Prop} {a c : Nat} (b : Nat) (l : Span P a b)
    (r : Span P b c) : Span P a c := by
  intro x lo hi
  exact (Nat.lt_or_ge x b).elim (fun h => l x lo h) (fun h => r x h hi)

abbrev RootRow (i : Nat) := Span (RootGoal i) 0 1024
abbrev ForgetRow (i : Nat) := Span (ForgetGoal i) 0 32

theorem rowUnit {P : Nat → Prop} (i : Nat) (p : P i) : Span P i (i+1) := by
  intro j lo hi
  have h : j=i := by omega
  exact h ▸ p

end ErdosGyarfas.Round7Search.Transfer.EndRules
