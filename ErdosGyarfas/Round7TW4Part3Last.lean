import ErdosGyarfas.Round7TW4Attachment
import ErdosGyarfas.Round7TW4Geometry

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open FullCatalogue Renaming Decomposition

private def testMask (s t target : State 5 111) (take : Fin 111 → List (Fin 111 × Fin 111))
    (i : Nat) : Bool :=
  let h : Fin 111 := ⟨i%111,Nat.mod_lt _ (by decide)⟩
  Operations.subsetBits (target.mask h) (Operations.supplied Operations.lookup5 s t h (take h))


private def lastTake0 (h : Fin 111) : List (Fin 111 × Fin 111) :=
  match h.val with
  | 2 => [(87,1)]
  | 3 => [(95,1)]
  | 4 => [(103,1)]
  | 6 => [(107,1)]
  | 8 => [(99,1)]
  | 10 => [(43,77)]
  | 11 => [(46,77)]
  | 24 => [(95,43)]
  | 26 => [(3,77)]
  | 27 => [(99,43)]
  | 28 => [(8,77)]
  | 38 => [(103,43)]
  | 40 => [(4,77)]
  | 41 => [(107,43)]
  | 42 => [(6,77)]
  | 46 => [(87,43)]
  | 47 => [(1,77)]
  | 48 => [(2,77)]
  | 63 => [(95,77)]
  | 64 => [(3,43)]
  | 65 => [(99,77)]
  | 66 => [(8,43)]
  | 73 => [(103,77)]
  | 74 => [(4,43)]
  | 75 => [(107,77)]
  | 76 => [(6,43)]
  | 78 => [(87,77)]
  | 79 => [(1,43)]
  | 80 => [(2,43)]
  | _ => []

private def testLast0 := testMask (profile 8519) (faceLift 3 (oriented 129)) (push (inv 0) (profile 8776)) lastTake0

private theorem last0p0 : Clash.Span testLast0 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem last0p16 : Clash.Span testLast0 16 32 := Clash.byPage _ 16 16 (by decide +kernel)

private theorem last0p32 : Clash.Span testLast0 32 48 := Clash.byPage _ 32 16 (by decide +kernel)

private theorem last0p48 : Clash.Span testLast0 48 64 := Clash.byPage _ 48 16 (by decide +kernel)

private theorem last0p64 : Clash.Span testLast0 64 80 := Clash.byPage _ 64 16 (by decide +kernel)

private theorem last0p80 : Clash.Span testLast0 80 96 := Clash.byPage _ 80 16 (by decide +kernel)

private theorem last0p96 : Clash.Span testLast0 96 111 := Clash.byPage _ 96 15 (by decide +kernel)

private theorem last0Masks : Clash.Span testLast0 0 111 :=
  (Clash.splitPage 48 (Clash.splitPage 16 last0p0 (Clash.splitPage 32 last0p16 last0p32)) (Clash.splitPage 80 (Clash.splitPage 64 last0p48 last0p64) (Clash.splitPage 96 last0p80 last0p96)))

/-- The compatible attachment at parent 8519, face 3, oriented child 129. -/
theorem lastAttachment0 {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (lhs : Realizes H C I shape5 (profile 8519))
    (rhs : Realizes K C J shape5 (faceLift 3 (oriented 129)))
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) :
    Realizes (union H K) C (fun z => I z ∨ J z) shape5 (push (inv 0) (profile 8776)) := by
  apply checkJoin_sound lhs rhs cl cr away lastTake0
  · decide +kernel
  · intro h
    have e := last0Masks h.val (Nat.zero_le _) h.isLt
    simpa only [testLast0,testMask,Nat.mod_eq_of_lt h.isLt] using e

private def lastTake1 (h : Fin 111) : List (Fin 111 × Fin 111) :=
  match h.val with
  | 2 => [(87,1)]
  | 3 => [(95,1)]
  | 4 => [(103,1)]
  | 6 => [(107,1)]
  | 8 => [(99,1)]
  | 10 => [(43,77)]
  | 11 => [(46,77)]
  | 24 => [(95,43)]
  | 26 => [(3,77)]
  | 27 => [(99,43)]
  | 28 => [(8,77)]
  | 38 => [(103,43)]
  | 40 => [(4,77)]
  | 41 => [(107,43)]
  | 42 => [(6,77)]
  | 46 => [(87,43)]
  | 47 => [(1,77)]
  | 48 => [(2,77)]
  | 63 => [(95,77)]
  | 64 => [(3,43)]
  | 65 => [(99,77)]
  | 66 => [(8,43)]
  | 73 => [(103,77)]
  | 74 => [(4,43)]
  | 75 => [(107,77)]
  | 76 => [(6,43)]
  | 78 => [(87,77)]
  | 79 => [(1,43)]
  | 80 => [(2,43)]
  | _ => []

private def testLast1 := testMask (profile 8520) (faceLift 3 (oriented 128)) (push (inv 2) (profile 8776)) lastTake1

private theorem last1p0 : Clash.Span testLast1 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem last1p16 : Clash.Span testLast1 16 32 := Clash.byPage _ 16 16 (by decide +kernel)

private theorem last1p32 : Clash.Span testLast1 32 48 := Clash.byPage _ 32 16 (by decide +kernel)

private theorem last1p48 : Clash.Span testLast1 48 64 := Clash.byPage _ 48 16 (by decide +kernel)

private theorem last1p64 : Clash.Span testLast1 64 80 := Clash.byPage _ 64 16 (by decide +kernel)

private theorem last1p80 : Clash.Span testLast1 80 96 := Clash.byPage _ 80 16 (by decide +kernel)

private theorem last1p96 : Clash.Span testLast1 96 111 := Clash.byPage _ 96 15 (by decide +kernel)

private theorem last1Masks : Clash.Span testLast1 0 111 :=
  (Clash.splitPage 48 (Clash.splitPage 16 last1p0 (Clash.splitPage 32 last1p16 last1p32)) (Clash.splitPage 80 (Clash.splitPage 64 last1p48 last1p64) (Clash.splitPage 96 last1p80 last1p96)))

/-- The compatible attachment at parent 8520, face 3, oriented child 128. -/
theorem lastAttachment1 {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (lhs : Realizes H C I shape5 (profile 8520))
    (rhs : Realizes K C J shape5 (faceLift 3 (oriented 128)))
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) :
    Realizes (union H K) C (fun z => I z ∨ J z) shape5 (push (inv 2) (profile 8776)) := by
  apply checkJoin_sound lhs rhs cl cr away lastTake1
  · decide +kernel
  · intro h
    have e := last1Masks h.val (Nat.zero_le _) h.isLt
    simpa only [testLast1,testMask,Nat.mod_eq_of_lt h.isLt] using e

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
