import ErdosGyarfas.Round7TW4Assembly
import ErdosGyarfas.Round7TW4EmptyAttach

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.FirstAttach
open FullCatalogue Renaming RootCatalogue Units Decomposition AssemblyBase

private def tuple (b : Fin 1672) : Fin 8777 := ⟨b.val,by have := b.isLt; omega⟩

/-- Permute this face into its canonical first slot, keeping the specified order of the four ports. -/
private def move (f : Fin 5) (p : Fin 24) : Fin 120 :=
  (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] : Array (Fin 120))[24*f.val+p.val]?.getD 0
private theorem hole0 : ∀ p, label (move 0 p) 0=0 := by decide +kernel
private theorem port0_0 : ∀ p, label (move 0 p) (remain 0 0)=remain 0 (orient p 0) := by decide +kernel
private theorem port0_1 : ∀ p, label (move 0 p) (remain 0 1)=remain 0 (orient p 1) := by decide +kernel
private theorem port0_2 : ∀ p, label (move 0 p) (remain 0 2)=remain 0 (orient p 2) := by decide +kernel
private theorem port0_3 : ∀ p, label (move 0 p) (remain 0 3)=remain 0 (orient p 3) := by decide +kernel
private theorem hole1 : ∀ p, label (move 1 p) 0=1 := by decide +kernel
private theorem port1_0 : ∀ p, label (move 1 p) (remain 0 0)=remain 1 (orient p 0) := by decide +kernel
private theorem port1_1 : ∀ p, label (move 1 p) (remain 0 1)=remain 1 (orient p 1) := by decide +kernel
private theorem port1_2 : ∀ p, label (move 1 p) (remain 0 2)=remain 1 (orient p 2) := by decide +kernel
private theorem port1_3 : ∀ p, label (move 1 p) (remain 0 3)=remain 1 (orient p 3) := by decide +kernel
private theorem hole2 : ∀ p, label (move 2 p) 0=2 := by decide +kernel
private theorem port2_0 : ∀ p, label (move 2 p) (remain 0 0)=remain 2 (orient p 0) := by decide +kernel
private theorem port2_1 : ∀ p, label (move 2 p) (remain 0 1)=remain 2 (orient p 1) := by decide +kernel
private theorem port2_2 : ∀ p, label (move 2 p) (remain 0 2)=remain 2 (orient p 2) := by decide +kernel
private theorem port2_3 : ∀ p, label (move 2 p) (remain 0 3)=remain 2 (orient p 3) := by decide +kernel
private theorem hole3 : ∀ p, label (move 3 p) 0=3 := by decide +kernel
private theorem port3_0 : ∀ p, label (move 3 p) (remain 0 0)=remain 3 (orient p 0) := by decide +kernel
private theorem port3_1 : ∀ p, label (move 3 p) (remain 0 1)=remain 3 (orient p 1) := by decide +kernel
private theorem port3_2 : ∀ p, label (move 3 p) (remain 0 2)=remain 3 (orient p 2) := by decide +kernel
private theorem port3_3 : ∀ p, label (move 3 p) (remain 0 3)=remain 3 (orient p 3) := by decide +kernel
private theorem hole4 : ∀ p, label (move 4 p) 0=4 := by decide +kernel
private theorem port4_0 : ∀ p, label (move 4 p) (remain 0 0)=remain 4 (orient p 0) := by decide +kernel
private theorem port4_1 : ∀ p, label (move 4 p) (remain 0 1)=remain 4 (orient p 1) := by decide +kernel
private theorem port4_2 : ∀ p, label (move 4 p) (remain 0 2)=remain 4 (orient p 2) := by decide +kernel
private theorem port4_3 : ∀ p, label (move 4 p) (remain 0 3)=remain 4 (orient p 3) := by decide +kernel
private theorem hole (f : Fin 5) (p : Fin 24) : label (move f p) 0=f := by
  match f with
  | 0 => exact hole0 p
  | 1 => exact hole1 p
  | 2 => exact hole2 p
  | 3 => exact hole3 p
  | 4 => exact hole4 p
private theorem port (f : Fin 5) (p : Fin 24) (i : Fin 4) : label (move f p) (remain 0 i)=remain f (orient p i) := by
  match f,i with
  | 0,0 => exact port0_0 p
  | 0,1 => exact port0_1 p
  | 0,2 => exact port0_2 p
  | 0,3 => exact port0_3 p
  | 1,0 => exact port1_0 p
  | 1,1 => exact port1_1 p
  | 1,2 => exact port1_2 p
  | 1,3 => exact port1_3 p
  | 2,0 => exact port2_0 p
  | 2,1 => exact port2_1 p
  | 2,2 => exact port2_2 p
  | 2,3 => exact port2_3 p
  | 3,0 => exact port3_0 p
  | 3,1 => exact port3_1 p
  | 3,2 => exact port3_2 p
  | 3,3 => exact port3_3 p
  | 4,0 => exact port4_0 p
  | 4,1 => exact port4_1 p
  | 4,2 => exact port4_2 p
  | 4,3 => exact port4_3 p

private theorem d0 : ∀ j, (profile 0).deg j=0 := by decide +kernel

theorem first {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J} (f : Fin 5)
    (o : Fin 30638) (lhs : Realizes H C I shape5 (profile 0))
    (rhs : Realizes K (C ∘ remain f) J shape4 (oriented o))
    (cr4 : Clean (C ∘ remain f) J K) (cr : Clean C J K)
    (model : profile (tuple (baseOf o))=faceLift 0 (Clash.base (baseOf o))) :
    Hit (union H K) ∨ ∃ u q, Keeps 0 f u q ∧
      Realizes (union H K) (C ∘ label q) (fun z => I z ∨ J z) shape5 (profile u) := by
  let p := inv4 (orientation o)
  let q := move f p
  let b := baseOf o
  let B := C ∘ label q
  have ports : B ∘ remain 0=(C ∘ remain f) ∘ orient p := by
    funext j; exact congrArg C (port f p j)
  have r := base_of_oriented o rhs cr4.injective (fun i hz => cr4.separate _ hz ⟨i,rfl⟩)
  have c4 := Assembly.clean4 p cr4
  have c5 := clean_label q cr
  have r' : Realizes K (B ∘ remain 0) J shape4 (Clash.base b) := ports.symm ▸ r
  have c4' : Clean (B ∘ remain 0) J K := ports.symm ▸ c4
  have lift := faceLift_sound 0 r' c4' c5.injective c5.separate
  refine .inr ⟨tuple b,q,?_,?_⟩
  · intro j hj
    have bound : layer (tuple b)≤1 := by
      have h := b.isLt
      unfold layer tuple
      split <;> simp_all
    have j0 : j=0 := Fin.ext (by omega)
    exact Or.inr (j0 ▸ hole f p)
  · apply EmptyAttach.zero_left
    · intro i
      have z := lhs.degree (label q i)
      rw [d0] at z
      change min 3 (H.degree (C (label q i)))≤0
      exact z
    · rw [model]
      exact lift

end ErdosGyarfas.Round7Proof.WidthFour.FirstAttach
