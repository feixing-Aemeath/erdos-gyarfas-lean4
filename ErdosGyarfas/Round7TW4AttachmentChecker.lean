import ErdosGyarfas.Round7TW4AttachmentRulesData
import ErdosGyarfas.Round7TW4AttachmentMapData
import ErdosGyarfas.Round7TW4AssemblyBase

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

open FullCatalogue Renaming Decomposition

def ten (w j : Nat) := (w >>> (10*j)) % 1024
def seven (w j : Nat) := (w >>> (7*j)) % 128

def pairMask (s j : Nat) : Nat :=
  let a := ten s (3+2*j)
  let b := ten s (4+2*j)
  if a=1 ∨ b=1 then 0 else convolution (pool a) (pool b)

def scalarOK (i : Nat) : Bool :=
  let s := rule i
  Operations.subsetBits (pool (ten s 0))
    (pool (ten s 1) ||| pool (ten s 2) ||| pairMask s 0 ||| pairMask s 1 ||| pairMask s 2)

structure Context where
  left : Nat
  right : Nat
  target : Nat
  source : Nat
  perm : Nat
  parts : Nat
  tags : Nat
deriving DecidableEq

def context (i tags : Nat) : Context :=
  ⟨codes (parent i), baseWord (baseOf (child i)).val, codes (dest i),
    srcMap (24*(face i).val+(orientation (child i)).val), dstMap (twist i).val,
    layout (layoutId i), tags⟩

def leftId (c : Context) (h : Nat) := ten c.left (h+1)
def rightId (c : Context) (h : Nat) := ten c.right (seven c.source h)
def targetId (c : Context) (h : Nat) := ten c.target (seven c.perm h+1)
def tag (c : Context) (h : Nat) := ((c.tags >>> (14*h)) % 16384) % 9890
def part (c : Context) (h : Nat) := c.parts >>> (44*h)
def leftIndex (p j : Nat) : Fin 111 := ⟨((p >>> (2+14*j))%128)%111,Nat.mod_lt _ (by decide)⟩
def rightIndex (p j : Nat) : Fin 111 := ⟨((p >>> (9+14*j))%128)%111,Nat.mod_lt _ (by decide)⟩

def pairOK (c : Context) (h p s j : Nat) : Bool :=
  if j<p%4 then
    let a := leftIndex p j
    let b := rightIndex p j
    ten s (3+2*j)==leftId c a.val && ten s (4+2*j)==rightId c b.val &&
      Incidence.code a.val b.val==h+2
  else ten s (3+2*j)==1

def cell (c : Context) (h : Nat) : Bool :=
  let t := targetId c h
  let a := leftId c h
  let b := rightId c h
  if t==1 || t==a || t==b then true else
    let s := rule (tag c h)
    let p := part c h
    ten s 0==t && ten s 1==a && ten s 2==b &&
      pairOK c h p s 0 && pairOK c h p s 1 && pairOK c h p s 2

def sourceIndex (f : Fin 5) (r : Fin 24) (h : Fin 111) : Nat :=
  let g := act (inv (liftPerm f)) h
  if g=0 then 27 else
    if e : Operations.sourceFace 0 g<27 then (RootCatalogue.index r ⟨_,e⟩).val else 28

def sourceCheck (k : Nat) : Bool :=
  let h : Fin 111 := ⟨k%111,Nat.mod_lt _ (by decide)⟩
  let f : Fin 5 := ⟨(k/111/24)%5,Nat.mod_lt _ (by decide)⟩
  let r : Fin 24 := ⟨(k/111)%24,Nat.mod_lt _ (by decide)⟩
  seven (srcMap (24*f.val+r.val)) h.val == sourceIndex f r h

def permCheck (k : Nat) : Bool :=
  let h : Fin 111 := ⟨k%111,Nat.mod_lt _ (by decide)⟩
  let p : Fin 120 := ⟨k/111%120,Nat.mod_lt _ (by decide)⟩
  seven (dstMap p.val) h.val == (act p h).val

def baseMask (b : Fin 1672) (h : Nat) :=
  if e : h<27 then (Clash.base b).mask ⟨h,e⟩ else if h=27 then 1 else 0

def baseCheck (k : Nat) : Bool :=
  let b : Fin 1672 := ⟨k/29%1672,Nat.mod_lt _ (by decide)⟩
  pool (ten (baseWord b.val) (k%29)) == baseMask b (k%29)

def degreeOK (i : Nat) : Bool :=
  (List.finRange 5).all fun j =>
    decide (min 3 (((plain (parent i)).deg j).val +
      ((faceLift (face i) (oriented (child i))).deg j).val) ≤
      ((push (inv (twist i)) (plain (dest i))).deg j).val) &&
    decide (j.val<AssemblyBase.layer (dest i) →
      (label (inv (twist i)) j).val < AssemblyBase.layer (parent i) ∨ label (inv (twist i)) j=face i)

def Checked (i : Nat) : Prop := ∃ tags, Clash.Span (cell (context i tags)) 0 111

def Range (a b : Nat) := ∀ i, a≤i → i<b → Checked i
theorem single (i : Nat) (r : Checked i) : Range i (i+1) := by
  intro j lo hi
  exact (show i=j by omega) ▸ r
theorem merge {a b} (m : Nat) (l : Range a m) (r : Range m b) : Range a b := by
  intro i lo hi
  by_cases h : i<m
  · exact l i lo h
  · exact r i (by omega) hi

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
