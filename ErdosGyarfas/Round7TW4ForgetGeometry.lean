import ErdosGyarfas.Round7TW4ForgetPositive

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Forget.Fast

open Decomposition Operations Renaming RootCatalogue FullCatalogue


private def stars : Array Nat := #[0x1,
0x11,
0x400000000001,
0x800000000000000000000000000000000400000000011,
0x10000000000000000000001,
0x20000000000000000000000000000010000000000000000000011,
0x4000000000000000000000000000000000000000000010000000000400000000001,
0x4000000000000020000000800000000000000000000010000000000400000000011,
0x400000000000000000000000000000001,
0x800000000000000000000000000400000000000000000000000000000011,
0x4000000000000000000000000000000000000000400000000000000000000400000000001,
0x4000000000000800000000000000800000000000400000000000000000000400000000011,
0x4000000000000000000000000000000000000000000000400000000010000000000000000000001,
0x4000000000000000000800000020000000000000000000400000000010000000000000000000011,
0x4000004000004000000000000000000000000000000000400000000010000000000400000000001,
0x4000004000004000000800000020000000800000000000400000000010000000000400000000011,
0x1,
0x11,
0x10000000000000000000000000000000000000000001,
0x10000000000000000000000000000800000000000011,
0x400000000000000000000000000000000000000000000000001,
0x400000000000000000000000020000000000000000000000011,
0x20000000000000000400000010000000000000000000000000000000000000000001,
0x20000000000000000400000010000000000000000020000000000800000000000011,
0x10000000000000000000000000000000000000000000000000000000001,
0x10000000000000000000000800000000000000000000000000000000011,
0x20000000000000010000000000000010000000000000000000000000000000000000000001,
0x20000000000000010000000000000010000000800000000000000000000800000000000011,
0x20000000000000000000010000000400000000000000000000000000000000000000000000000001,
0x20000000000000000000010000000400000000000000800000000020000000000000000000000011,
0x20000020000020000000010000000400000010000000000000000000000000000000000000000001,
0x20000020000020000000010000000400000010000000800000000020000000000800000000000011,
0x1,
0x400000000001,
0x10000000000000000000000000000000000000000001,
0x10000000000000000000000000000000400000020001,
0x400000000000000000000000000000000000000000000000000000000000000001,
0x400000000000000000000000000000000000000800000000000000400000000001,
0x400000000000800000000010000000000000000000000000000000000000000001,
0x400000000000800000000010000000000000000800000000000000400000020001,
0x400000000000000000000000000000000000000000000000000000000000000000000001,
0x400000000000000000000000000000000020000000000000000000000000400000000001,
0x400000000020000000000000000010000000000000000000000000000000000000000001,
0x400000000020000000000000000010000020000000000000000000000000400000020001,
0x800000000400000400000000000000000000000000000000000000000000000000000000000000001,
0x800000000400000400000000000000000000000000020000000000800000000000000400000000001,
0x800000000400000400020000000800000000010000000000000000000000000000000000000000001,
0x800000000400000400020000000800000000010000020000000000800000000000000400000020001,
0x1,
0x10000000000000000000001,
0x400000000000000000000000000000000000000000000000001,
0x400000000000000000000000000010000000000000000800001,
0x400000000000000000000000000000000000000000000000000000000000000001,
0x400000000000000000000000000000000000000000010000020000000000000001,
0x400000000000000400020000000000000000000000000000000000000000000001,
0x400000000000000400020000000000000000000000010000020000000000800001,
0x400000000000000000000000000000000000000000000000000000000000000000000000000001,
0x400000000000000000000000000000000000004000000000000000010000000000000000000001,
0x400000000000000800000000000400000000000000000000000000000000000000000000000001,
0x400000000000000800000000000400000000004000000000000000010000000000000000800001,
0x400800000000400000000000000000000000000000000000000000000000000000000000000001,
0x400800000000400000000000000000000000004000000000000000010000020000000000000001,
0x400800000000400800000000000400020000000000000000000000000000000000000000000001,
0x400800000000400800000000000400020000004000000000000000010000020000000000800001,
0x1,
0x400000000000000000000000000000001,
0x10000000000000000000000000000000000000000000000000000000001,
0x10000000000000000000000000400000000000000000000000100000001,
0x400000000000000000000000000000000000000000000000000000000000000000000001,
0x400000000000000000000000000000000000000400000000000004000000000000000001,
0x400000000000010000000000800000000000000000000000000000000000000000000001,
0x400000000000010000000000800000000000000400000000000004000000000100000001,
0x400000000000000000000000000000000000000000000000000000000000000000000000000001,
0x400000000000000000000000000000000000000000000400100000000000000000000000000001,
0x400000000000000000010020000000000000000000000000000000000000000000000000000001,
0x400000000000000000010020000000000000000000000400100000000000000000000100000001,
0x400000400800000000000000000000000000000000000000000000000000000000000000000001,
0x400000400800000000000000000000000000000000000400100000000004000000000000000001,
0x400000400800000000010020000000800000000000000000000000000000000000000000000001,
0x400000400800000000010020000000800000000000000400100000000004000000000100000001]

private def projections : Array Nat := #[0x284e8d11e3addb766bd5a7467cd97263c58705fbd76e5bb566c57ad56a53a5467cd992e549911e2c3850603f7cf5db9,
0x182e4480a12ddb36ebd5a34e7cd932e3c5830dfbd72edbb562cd770ddb3466c57ab54a54264a8d09d386cd182e5498f,
0x192d487c304ddab6e9d9a35e7ad52ad3a53e8cd992a5c991163c370d9bb466bd8ab54a14a64a8519d1c3460a121c281,
0x1aac2c44403cd8b2e1c9831dfad4aad1a93e9cd85020bf7cedeb970cdbb16cbda2b3868d982e4ca8f1c3068a1214381,
0x139e3240582bd6aed9b962dd799225c795164c384fa0bd80edfb954954a3508531d385cd95344cc0f1c246871814501]

private def perms : Array Nat := #[0x6b38bdab49ca307b9ac5a928398a418820,
0x6758bdab47b9ac9ca30398a45a92818440,
0x6b199ca30bdab47b9ac5a54818820398a4,
0x63599ca307b9acbdab4188205a548394c4,
0x671a7b9acbdab49ca30394c4184405a928,
0x633a7b9ac9ca30bdab418440394c45a548,
0x6758bd6d45a928398a49ca307b9ac18820,
0x6b38bd6d4398a45a9287b9ac9ca3018440,
0x671a5a928bd6d4398a49c650188207b9ac,
0x633a5a928398a4bd6d4188209c6507b5cc,
0x6b19398a4bd6d45a9287b5cc184409ca30,
0x6359398a45a928bd6d4184407b5cc9c650,
0x63599c6505a54818820bdab47b9ac398a4,
0x6b199c650188205a5487b9acbdab4394c4,
0x633a5a5489c65018820bd6d4398a47b9ac,
0x671a5a548188209c650398a4bd6d47b5cc,
0x6b38188209c6505a5487b5cc394c4bdab4,
0x6758188205a5489c650394c47b5ccbd6d4,
0x633a7b5cc394c418440bdab49ca305a928,
0x671a7b5cc18440394c49ca30bdab45a548,
0x6359394c47b5cc18440bd6d45a9289ca30,
0x6b19394c4184407b5cc5a928bd6d49c650,
0x6758184407b5cc394c49c6505a548bdab4,
0x6b3818440394c47b5cc5a5489c650bd6d4]


def starWord (x : Fin 5) (m : Fin 16) := (stars[16*x.val+m.val]?).getD 0
def starField (w h : Nat) := (w >>> (3*h))%8

def projectionWord (x : Fin 5) := (projections[x.val]?).getD 0
def slot (w : Nat) (h : Nat) (b : Bool) := ((w >>> (7*(2*h+b.toNat)))%128)%111
def permWord (p : Fin 24) := (perms[p.val]?).getD 0
def targetSlot (w h : Nat) := ((w >>> (5*h))%32)%27

private def starCell (z i : Nat) : Bool :=
  let x : Fin 5 := ⟨(z/16)%5,Nat.mod_lt _ (by decide)⟩
  let m : Fin 16 := ⟨z%16,Nat.mod_lt _ (by decide)⟩
  let h : Fin 111 := ⟨i%111,Nat.mod_lt _ (by decide)⟩
  starField (starWord x m) h.val == (starAt x m).mask h
private def projCell (z i : Nat) : Bool :=
  let x : Fin 5 := ⟨z%5,Nat.mod_lt _ (by decide)⟩
  let h : Fin 27 := ⟨(i/2)%27,Nat.mod_lt _ (by decide)⟩
  let b := decide (i%2=1)
  slot (projectionWord x) h.val b == (act (place x) (unproject h b)).val
private def permCell (z i : Nat) : Bool :=
  let p : Fin 24 := ⟨z%24,Nat.mod_lt _ (by decide)⟩
  let h : Fin 27 := ⟨i%27,Nat.mod_lt _ (by decide)⟩
  targetSlot (permWord p) h.val == (index p h).val

private theorem single {P : Nat → Prop} {i} (h : P i) : ∀ j, i≤j → j<i+1 → P j := by
  intro j l u; exact (show i=j by omega) ▸ h

private theorem combine {P : Nat → Prop} {a c} (b : Nat)
    (l : ∀ i, a≤i → i<b → P i) (r : ∀ i, b≤i → i<c → P i) : ∀ i, a≤i → i<c → P i :=
  fun i lo hi => (Nat.lt_or_ge i b).elim (fun x => l i lo x) (fun x => r i x hi)


private theorem star0p0 : Clash.Span (starCell 0) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star0p20 : Clash.Span (starCell 0) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star0p40 : Clash.Span (starCell 0) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star0p60 : Clash.Span (starCell 0) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star0p80 : Clash.Span (starCell 0) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star0p100 : Clash.Span (starCell 0) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star0row : Clash.Span (starCell 0) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star0p0 (Clash.splitPage 40 star0p20 star0p40)) (Clash.splitPage 80 star0p60 (Clash.splitPage 100 star0p80 star0p100)))

private theorem star1p0 : Clash.Span (starCell 1) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star1p20 : Clash.Span (starCell 1) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star1p40 : Clash.Span (starCell 1) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star1p60 : Clash.Span (starCell 1) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star1p80 : Clash.Span (starCell 1) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star1p100 : Clash.Span (starCell 1) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star1row : Clash.Span (starCell 1) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star1p0 (Clash.splitPage 40 star1p20 star1p40)) (Clash.splitPage 80 star1p60 (Clash.splitPage 100 star1p80 star1p100)))

private theorem star2p0 : Clash.Span (starCell 2) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star2p20 : Clash.Span (starCell 2) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star2p40 : Clash.Span (starCell 2) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star2p60 : Clash.Span (starCell 2) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star2p80 : Clash.Span (starCell 2) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star2p100 : Clash.Span (starCell 2) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star2row : Clash.Span (starCell 2) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star2p0 (Clash.splitPage 40 star2p20 star2p40)) (Clash.splitPage 80 star2p60 (Clash.splitPage 100 star2p80 star2p100)))

private theorem star3p0 : Clash.Span (starCell 3) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star3p20 : Clash.Span (starCell 3) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star3p40 : Clash.Span (starCell 3) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star3p60 : Clash.Span (starCell 3) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star3p80 : Clash.Span (starCell 3) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star3p100 : Clash.Span (starCell 3) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star3row : Clash.Span (starCell 3) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star3p0 (Clash.splitPage 40 star3p20 star3p40)) (Clash.splitPage 80 star3p60 (Clash.splitPage 100 star3p80 star3p100)))

private theorem star4p0 : Clash.Span (starCell 4) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star4p20 : Clash.Span (starCell 4) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star4p40 : Clash.Span (starCell 4) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star4p60 : Clash.Span (starCell 4) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star4p80 : Clash.Span (starCell 4) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star4p100 : Clash.Span (starCell 4) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star4row : Clash.Span (starCell 4) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star4p0 (Clash.splitPage 40 star4p20 star4p40)) (Clash.splitPage 80 star4p60 (Clash.splitPage 100 star4p80 star4p100)))

private theorem star5p0 : Clash.Span (starCell 5) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star5p20 : Clash.Span (starCell 5) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star5p40 : Clash.Span (starCell 5) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star5p60 : Clash.Span (starCell 5) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star5p80 : Clash.Span (starCell 5) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star5p100 : Clash.Span (starCell 5) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star5row : Clash.Span (starCell 5) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star5p0 (Clash.splitPage 40 star5p20 star5p40)) (Clash.splitPage 80 star5p60 (Clash.splitPage 100 star5p80 star5p100)))

private theorem star6p0 : Clash.Span (starCell 6) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star6p20 : Clash.Span (starCell 6) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star6p40 : Clash.Span (starCell 6) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star6p60 : Clash.Span (starCell 6) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star6p80 : Clash.Span (starCell 6) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star6p100 : Clash.Span (starCell 6) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star6row : Clash.Span (starCell 6) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star6p0 (Clash.splitPage 40 star6p20 star6p40)) (Clash.splitPage 80 star6p60 (Clash.splitPage 100 star6p80 star6p100)))

private theorem star7p0 : Clash.Span (starCell 7) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star7p20 : Clash.Span (starCell 7) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star7p40 : Clash.Span (starCell 7) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star7p60 : Clash.Span (starCell 7) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star7p80 : Clash.Span (starCell 7) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star7p100 : Clash.Span (starCell 7) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star7row : Clash.Span (starCell 7) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star7p0 (Clash.splitPage 40 star7p20 star7p40)) (Clash.splitPage 80 star7p60 (Clash.splitPage 100 star7p80 star7p100)))

private theorem star8p0 : Clash.Span (starCell 8) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star8p20 : Clash.Span (starCell 8) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star8p40 : Clash.Span (starCell 8) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star8p60 : Clash.Span (starCell 8) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star8p80 : Clash.Span (starCell 8) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star8p100 : Clash.Span (starCell 8) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star8row : Clash.Span (starCell 8) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star8p0 (Clash.splitPage 40 star8p20 star8p40)) (Clash.splitPage 80 star8p60 (Clash.splitPage 100 star8p80 star8p100)))

private theorem star9p0 : Clash.Span (starCell 9) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star9p20 : Clash.Span (starCell 9) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star9p40 : Clash.Span (starCell 9) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star9p60 : Clash.Span (starCell 9) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star9p80 : Clash.Span (starCell 9) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star9p100 : Clash.Span (starCell 9) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star9row : Clash.Span (starCell 9) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star9p0 (Clash.splitPage 40 star9p20 star9p40)) (Clash.splitPage 80 star9p60 (Clash.splitPage 100 star9p80 star9p100)))

private theorem star10p0 : Clash.Span (starCell 10) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star10p20 : Clash.Span (starCell 10) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star10p40 : Clash.Span (starCell 10) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star10p60 : Clash.Span (starCell 10) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star10p80 : Clash.Span (starCell 10) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star10p100 : Clash.Span (starCell 10) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star10row : Clash.Span (starCell 10) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star10p0 (Clash.splitPage 40 star10p20 star10p40)) (Clash.splitPage 80 star10p60 (Clash.splitPage 100 star10p80 star10p100)))

private theorem star11p0 : Clash.Span (starCell 11) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star11p20 : Clash.Span (starCell 11) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star11p40 : Clash.Span (starCell 11) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star11p60 : Clash.Span (starCell 11) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star11p80 : Clash.Span (starCell 11) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star11p100 : Clash.Span (starCell 11) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star11row : Clash.Span (starCell 11) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star11p0 (Clash.splitPage 40 star11p20 star11p40)) (Clash.splitPage 80 star11p60 (Clash.splitPage 100 star11p80 star11p100)))

private theorem star12p0 : Clash.Span (starCell 12) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star12p20 : Clash.Span (starCell 12) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star12p40 : Clash.Span (starCell 12) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star12p60 : Clash.Span (starCell 12) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star12p80 : Clash.Span (starCell 12) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star12p100 : Clash.Span (starCell 12) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star12row : Clash.Span (starCell 12) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star12p0 (Clash.splitPage 40 star12p20 star12p40)) (Clash.splitPage 80 star12p60 (Clash.splitPage 100 star12p80 star12p100)))

private theorem star13p0 : Clash.Span (starCell 13) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star13p20 : Clash.Span (starCell 13) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star13p40 : Clash.Span (starCell 13) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star13p60 : Clash.Span (starCell 13) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star13p80 : Clash.Span (starCell 13) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star13p100 : Clash.Span (starCell 13) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star13row : Clash.Span (starCell 13) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star13p0 (Clash.splitPage 40 star13p20 star13p40)) (Clash.splitPage 80 star13p60 (Clash.splitPage 100 star13p80 star13p100)))

private theorem star14p0 : Clash.Span (starCell 14) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star14p20 : Clash.Span (starCell 14) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star14p40 : Clash.Span (starCell 14) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star14p60 : Clash.Span (starCell 14) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star14p80 : Clash.Span (starCell 14) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star14p100 : Clash.Span (starCell 14) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star14row : Clash.Span (starCell 14) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star14p0 (Clash.splitPage 40 star14p20 star14p40)) (Clash.splitPage 80 star14p60 (Clash.splitPage 100 star14p80 star14p100)))

private theorem star15p0 : Clash.Span (starCell 15) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star15p20 : Clash.Span (starCell 15) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star15p40 : Clash.Span (starCell 15) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star15p60 : Clash.Span (starCell 15) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star15p80 : Clash.Span (starCell 15) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star15p100 : Clash.Span (starCell 15) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star15row : Clash.Span (starCell 15) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star15p0 (Clash.splitPage 40 star15p20 star15p40)) (Clash.splitPage 80 star15p60 (Clash.splitPage 100 star15p80 star15p100)))

private theorem star16p0 : Clash.Span (starCell 16) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star16p20 : Clash.Span (starCell 16) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star16p40 : Clash.Span (starCell 16) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star16p60 : Clash.Span (starCell 16) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star16p80 : Clash.Span (starCell 16) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star16p100 : Clash.Span (starCell 16) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star16row : Clash.Span (starCell 16) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star16p0 (Clash.splitPage 40 star16p20 star16p40)) (Clash.splitPage 80 star16p60 (Clash.splitPage 100 star16p80 star16p100)))

private theorem star17p0 : Clash.Span (starCell 17) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star17p20 : Clash.Span (starCell 17) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star17p40 : Clash.Span (starCell 17) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star17p60 : Clash.Span (starCell 17) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star17p80 : Clash.Span (starCell 17) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star17p100 : Clash.Span (starCell 17) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star17row : Clash.Span (starCell 17) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star17p0 (Clash.splitPage 40 star17p20 star17p40)) (Clash.splitPage 80 star17p60 (Clash.splitPage 100 star17p80 star17p100)))

private theorem star18p0 : Clash.Span (starCell 18) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star18p20 : Clash.Span (starCell 18) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star18p40 : Clash.Span (starCell 18) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star18p60 : Clash.Span (starCell 18) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star18p80 : Clash.Span (starCell 18) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star18p100 : Clash.Span (starCell 18) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star18row : Clash.Span (starCell 18) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star18p0 (Clash.splitPage 40 star18p20 star18p40)) (Clash.splitPage 80 star18p60 (Clash.splitPage 100 star18p80 star18p100)))

private theorem star19p0 : Clash.Span (starCell 19) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star19p20 : Clash.Span (starCell 19) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star19p40 : Clash.Span (starCell 19) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star19p60 : Clash.Span (starCell 19) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star19p80 : Clash.Span (starCell 19) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star19p100 : Clash.Span (starCell 19) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star19row : Clash.Span (starCell 19) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star19p0 (Clash.splitPage 40 star19p20 star19p40)) (Clash.splitPage 80 star19p60 (Clash.splitPage 100 star19p80 star19p100)))

private theorem star20p0 : Clash.Span (starCell 20) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star20p20 : Clash.Span (starCell 20) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star20p40 : Clash.Span (starCell 20) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star20p60 : Clash.Span (starCell 20) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star20p80 : Clash.Span (starCell 20) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star20p100 : Clash.Span (starCell 20) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star20row : Clash.Span (starCell 20) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star20p0 (Clash.splitPage 40 star20p20 star20p40)) (Clash.splitPage 80 star20p60 (Clash.splitPage 100 star20p80 star20p100)))

private theorem star21p0 : Clash.Span (starCell 21) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star21p20 : Clash.Span (starCell 21) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star21p40 : Clash.Span (starCell 21) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star21p60 : Clash.Span (starCell 21) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star21p80 : Clash.Span (starCell 21) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star21p100 : Clash.Span (starCell 21) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star21row : Clash.Span (starCell 21) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star21p0 (Clash.splitPage 40 star21p20 star21p40)) (Clash.splitPage 80 star21p60 (Clash.splitPage 100 star21p80 star21p100)))

private theorem star22p0 : Clash.Span (starCell 22) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star22p20 : Clash.Span (starCell 22) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star22p40 : Clash.Span (starCell 22) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star22p60 : Clash.Span (starCell 22) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star22p80 : Clash.Span (starCell 22) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star22p100 : Clash.Span (starCell 22) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star22row : Clash.Span (starCell 22) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star22p0 (Clash.splitPage 40 star22p20 star22p40)) (Clash.splitPage 80 star22p60 (Clash.splitPage 100 star22p80 star22p100)))

private theorem star23p0 : Clash.Span (starCell 23) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star23p20 : Clash.Span (starCell 23) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star23p40 : Clash.Span (starCell 23) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star23p60 : Clash.Span (starCell 23) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star23p80 : Clash.Span (starCell 23) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star23p100 : Clash.Span (starCell 23) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star23row : Clash.Span (starCell 23) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star23p0 (Clash.splitPage 40 star23p20 star23p40)) (Clash.splitPage 80 star23p60 (Clash.splitPage 100 star23p80 star23p100)))

private theorem star24p0 : Clash.Span (starCell 24) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star24p20 : Clash.Span (starCell 24) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star24p40 : Clash.Span (starCell 24) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star24p60 : Clash.Span (starCell 24) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star24p80 : Clash.Span (starCell 24) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star24p100 : Clash.Span (starCell 24) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star24row : Clash.Span (starCell 24) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star24p0 (Clash.splitPage 40 star24p20 star24p40)) (Clash.splitPage 80 star24p60 (Clash.splitPage 100 star24p80 star24p100)))

private theorem star25p0 : Clash.Span (starCell 25) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star25p20 : Clash.Span (starCell 25) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star25p40 : Clash.Span (starCell 25) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star25p60 : Clash.Span (starCell 25) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star25p80 : Clash.Span (starCell 25) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star25p100 : Clash.Span (starCell 25) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star25row : Clash.Span (starCell 25) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star25p0 (Clash.splitPage 40 star25p20 star25p40)) (Clash.splitPage 80 star25p60 (Clash.splitPage 100 star25p80 star25p100)))

private theorem star26p0 : Clash.Span (starCell 26) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star26p20 : Clash.Span (starCell 26) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star26p40 : Clash.Span (starCell 26) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star26p60 : Clash.Span (starCell 26) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star26p80 : Clash.Span (starCell 26) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star26p100 : Clash.Span (starCell 26) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star26row : Clash.Span (starCell 26) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star26p0 (Clash.splitPage 40 star26p20 star26p40)) (Clash.splitPage 80 star26p60 (Clash.splitPage 100 star26p80 star26p100)))

private theorem star27p0 : Clash.Span (starCell 27) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star27p20 : Clash.Span (starCell 27) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star27p40 : Clash.Span (starCell 27) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star27p60 : Clash.Span (starCell 27) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star27p80 : Clash.Span (starCell 27) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star27p100 : Clash.Span (starCell 27) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star27row : Clash.Span (starCell 27) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star27p0 (Clash.splitPage 40 star27p20 star27p40)) (Clash.splitPage 80 star27p60 (Clash.splitPage 100 star27p80 star27p100)))

private theorem star28p0 : Clash.Span (starCell 28) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star28p20 : Clash.Span (starCell 28) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star28p40 : Clash.Span (starCell 28) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star28p60 : Clash.Span (starCell 28) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star28p80 : Clash.Span (starCell 28) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star28p100 : Clash.Span (starCell 28) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star28row : Clash.Span (starCell 28) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star28p0 (Clash.splitPage 40 star28p20 star28p40)) (Clash.splitPage 80 star28p60 (Clash.splitPage 100 star28p80 star28p100)))

private theorem star29p0 : Clash.Span (starCell 29) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star29p20 : Clash.Span (starCell 29) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star29p40 : Clash.Span (starCell 29) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star29p60 : Clash.Span (starCell 29) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star29p80 : Clash.Span (starCell 29) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star29p100 : Clash.Span (starCell 29) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star29row : Clash.Span (starCell 29) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star29p0 (Clash.splitPage 40 star29p20 star29p40)) (Clash.splitPage 80 star29p60 (Clash.splitPage 100 star29p80 star29p100)))

private theorem star30p0 : Clash.Span (starCell 30) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star30p20 : Clash.Span (starCell 30) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star30p40 : Clash.Span (starCell 30) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star30p60 : Clash.Span (starCell 30) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star30p80 : Clash.Span (starCell 30) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star30p100 : Clash.Span (starCell 30) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star30row : Clash.Span (starCell 30) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star30p0 (Clash.splitPage 40 star30p20 star30p40)) (Clash.splitPage 80 star30p60 (Clash.splitPage 100 star30p80 star30p100)))

private theorem star31p0 : Clash.Span (starCell 31) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star31p20 : Clash.Span (starCell 31) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star31p40 : Clash.Span (starCell 31) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star31p60 : Clash.Span (starCell 31) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star31p80 : Clash.Span (starCell 31) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star31p100 : Clash.Span (starCell 31) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star31row : Clash.Span (starCell 31) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star31p0 (Clash.splitPage 40 star31p20 star31p40)) (Clash.splitPage 80 star31p60 (Clash.splitPage 100 star31p80 star31p100)))

private theorem star32p0 : Clash.Span (starCell 32) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star32p20 : Clash.Span (starCell 32) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star32p40 : Clash.Span (starCell 32) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star32p60 : Clash.Span (starCell 32) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star32p80 : Clash.Span (starCell 32) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star32p100 : Clash.Span (starCell 32) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star32row : Clash.Span (starCell 32) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star32p0 (Clash.splitPage 40 star32p20 star32p40)) (Clash.splitPage 80 star32p60 (Clash.splitPage 100 star32p80 star32p100)))

private theorem star33p0 : Clash.Span (starCell 33) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star33p20 : Clash.Span (starCell 33) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star33p40 : Clash.Span (starCell 33) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star33p60 : Clash.Span (starCell 33) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star33p80 : Clash.Span (starCell 33) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star33p100 : Clash.Span (starCell 33) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star33row : Clash.Span (starCell 33) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star33p0 (Clash.splitPage 40 star33p20 star33p40)) (Clash.splitPage 80 star33p60 (Clash.splitPage 100 star33p80 star33p100)))

private theorem star34p0 : Clash.Span (starCell 34) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star34p20 : Clash.Span (starCell 34) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star34p40 : Clash.Span (starCell 34) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star34p60 : Clash.Span (starCell 34) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star34p80 : Clash.Span (starCell 34) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star34p100 : Clash.Span (starCell 34) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star34row : Clash.Span (starCell 34) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star34p0 (Clash.splitPage 40 star34p20 star34p40)) (Clash.splitPage 80 star34p60 (Clash.splitPage 100 star34p80 star34p100)))

private theorem star35p0 : Clash.Span (starCell 35) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star35p20 : Clash.Span (starCell 35) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star35p40 : Clash.Span (starCell 35) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star35p60 : Clash.Span (starCell 35) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star35p80 : Clash.Span (starCell 35) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star35p100 : Clash.Span (starCell 35) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star35row : Clash.Span (starCell 35) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star35p0 (Clash.splitPage 40 star35p20 star35p40)) (Clash.splitPage 80 star35p60 (Clash.splitPage 100 star35p80 star35p100)))

private theorem star36p0 : Clash.Span (starCell 36) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star36p20 : Clash.Span (starCell 36) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star36p40 : Clash.Span (starCell 36) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star36p60 : Clash.Span (starCell 36) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star36p80 : Clash.Span (starCell 36) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star36p100 : Clash.Span (starCell 36) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star36row : Clash.Span (starCell 36) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star36p0 (Clash.splitPage 40 star36p20 star36p40)) (Clash.splitPage 80 star36p60 (Clash.splitPage 100 star36p80 star36p100)))

private theorem star37p0 : Clash.Span (starCell 37) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star37p20 : Clash.Span (starCell 37) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star37p40 : Clash.Span (starCell 37) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star37p60 : Clash.Span (starCell 37) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star37p80 : Clash.Span (starCell 37) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star37p100 : Clash.Span (starCell 37) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star37row : Clash.Span (starCell 37) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star37p0 (Clash.splitPage 40 star37p20 star37p40)) (Clash.splitPage 80 star37p60 (Clash.splitPage 100 star37p80 star37p100)))

private theorem star38p0 : Clash.Span (starCell 38) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star38p20 : Clash.Span (starCell 38) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star38p40 : Clash.Span (starCell 38) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star38p60 : Clash.Span (starCell 38) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star38p80 : Clash.Span (starCell 38) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star38p100 : Clash.Span (starCell 38) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star38row : Clash.Span (starCell 38) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star38p0 (Clash.splitPage 40 star38p20 star38p40)) (Clash.splitPage 80 star38p60 (Clash.splitPage 100 star38p80 star38p100)))

private theorem star39p0 : Clash.Span (starCell 39) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star39p20 : Clash.Span (starCell 39) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star39p40 : Clash.Span (starCell 39) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star39p60 : Clash.Span (starCell 39) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star39p80 : Clash.Span (starCell 39) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star39p100 : Clash.Span (starCell 39) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star39row : Clash.Span (starCell 39) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star39p0 (Clash.splitPage 40 star39p20 star39p40)) (Clash.splitPage 80 star39p60 (Clash.splitPage 100 star39p80 star39p100)))

private theorem star40p0 : Clash.Span (starCell 40) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star40p20 : Clash.Span (starCell 40) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star40p40 : Clash.Span (starCell 40) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star40p60 : Clash.Span (starCell 40) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star40p80 : Clash.Span (starCell 40) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star40p100 : Clash.Span (starCell 40) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star40row : Clash.Span (starCell 40) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star40p0 (Clash.splitPage 40 star40p20 star40p40)) (Clash.splitPage 80 star40p60 (Clash.splitPage 100 star40p80 star40p100)))

private theorem star41p0 : Clash.Span (starCell 41) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star41p20 : Clash.Span (starCell 41) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star41p40 : Clash.Span (starCell 41) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star41p60 : Clash.Span (starCell 41) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star41p80 : Clash.Span (starCell 41) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star41p100 : Clash.Span (starCell 41) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star41row : Clash.Span (starCell 41) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star41p0 (Clash.splitPage 40 star41p20 star41p40)) (Clash.splitPage 80 star41p60 (Clash.splitPage 100 star41p80 star41p100)))

private theorem star42p0 : Clash.Span (starCell 42) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star42p20 : Clash.Span (starCell 42) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star42p40 : Clash.Span (starCell 42) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star42p60 : Clash.Span (starCell 42) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star42p80 : Clash.Span (starCell 42) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star42p100 : Clash.Span (starCell 42) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star42row : Clash.Span (starCell 42) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star42p0 (Clash.splitPage 40 star42p20 star42p40)) (Clash.splitPage 80 star42p60 (Clash.splitPage 100 star42p80 star42p100)))

private theorem star43p0 : Clash.Span (starCell 43) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star43p20 : Clash.Span (starCell 43) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star43p40 : Clash.Span (starCell 43) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star43p60 : Clash.Span (starCell 43) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star43p80 : Clash.Span (starCell 43) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star43p100 : Clash.Span (starCell 43) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star43row : Clash.Span (starCell 43) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star43p0 (Clash.splitPage 40 star43p20 star43p40)) (Clash.splitPage 80 star43p60 (Clash.splitPage 100 star43p80 star43p100)))

private theorem star44p0 : Clash.Span (starCell 44) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star44p20 : Clash.Span (starCell 44) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star44p40 : Clash.Span (starCell 44) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star44p60 : Clash.Span (starCell 44) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star44p80 : Clash.Span (starCell 44) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star44p100 : Clash.Span (starCell 44) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star44row : Clash.Span (starCell 44) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star44p0 (Clash.splitPage 40 star44p20 star44p40)) (Clash.splitPage 80 star44p60 (Clash.splitPage 100 star44p80 star44p100)))

private theorem star45p0 : Clash.Span (starCell 45) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star45p20 : Clash.Span (starCell 45) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star45p40 : Clash.Span (starCell 45) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star45p60 : Clash.Span (starCell 45) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star45p80 : Clash.Span (starCell 45) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star45p100 : Clash.Span (starCell 45) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star45row : Clash.Span (starCell 45) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star45p0 (Clash.splitPage 40 star45p20 star45p40)) (Clash.splitPage 80 star45p60 (Clash.splitPage 100 star45p80 star45p100)))

private theorem star46p0 : Clash.Span (starCell 46) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star46p20 : Clash.Span (starCell 46) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star46p40 : Clash.Span (starCell 46) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star46p60 : Clash.Span (starCell 46) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star46p80 : Clash.Span (starCell 46) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star46p100 : Clash.Span (starCell 46) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star46row : Clash.Span (starCell 46) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star46p0 (Clash.splitPage 40 star46p20 star46p40)) (Clash.splitPage 80 star46p60 (Clash.splitPage 100 star46p80 star46p100)))

private theorem star47p0 : Clash.Span (starCell 47) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star47p20 : Clash.Span (starCell 47) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star47p40 : Clash.Span (starCell 47) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star47p60 : Clash.Span (starCell 47) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star47p80 : Clash.Span (starCell 47) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star47p100 : Clash.Span (starCell 47) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star47row : Clash.Span (starCell 47) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star47p0 (Clash.splitPage 40 star47p20 star47p40)) (Clash.splitPage 80 star47p60 (Clash.splitPage 100 star47p80 star47p100)))

private theorem star48p0 : Clash.Span (starCell 48) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star48p20 : Clash.Span (starCell 48) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star48p40 : Clash.Span (starCell 48) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star48p60 : Clash.Span (starCell 48) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star48p80 : Clash.Span (starCell 48) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star48p100 : Clash.Span (starCell 48) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star48row : Clash.Span (starCell 48) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star48p0 (Clash.splitPage 40 star48p20 star48p40)) (Clash.splitPage 80 star48p60 (Clash.splitPage 100 star48p80 star48p100)))

private theorem star49p0 : Clash.Span (starCell 49) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star49p20 : Clash.Span (starCell 49) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star49p40 : Clash.Span (starCell 49) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star49p60 : Clash.Span (starCell 49) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star49p80 : Clash.Span (starCell 49) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star49p100 : Clash.Span (starCell 49) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star49row : Clash.Span (starCell 49) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star49p0 (Clash.splitPage 40 star49p20 star49p40)) (Clash.splitPage 80 star49p60 (Clash.splitPage 100 star49p80 star49p100)))

private theorem star50p0 : Clash.Span (starCell 50) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star50p20 : Clash.Span (starCell 50) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star50p40 : Clash.Span (starCell 50) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star50p60 : Clash.Span (starCell 50) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star50p80 : Clash.Span (starCell 50) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star50p100 : Clash.Span (starCell 50) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star50row : Clash.Span (starCell 50) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star50p0 (Clash.splitPage 40 star50p20 star50p40)) (Clash.splitPage 80 star50p60 (Clash.splitPage 100 star50p80 star50p100)))

private theorem star51p0 : Clash.Span (starCell 51) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star51p20 : Clash.Span (starCell 51) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star51p40 : Clash.Span (starCell 51) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star51p60 : Clash.Span (starCell 51) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star51p80 : Clash.Span (starCell 51) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star51p100 : Clash.Span (starCell 51) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star51row : Clash.Span (starCell 51) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star51p0 (Clash.splitPage 40 star51p20 star51p40)) (Clash.splitPage 80 star51p60 (Clash.splitPage 100 star51p80 star51p100)))

private theorem star52p0 : Clash.Span (starCell 52) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star52p20 : Clash.Span (starCell 52) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star52p40 : Clash.Span (starCell 52) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star52p60 : Clash.Span (starCell 52) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star52p80 : Clash.Span (starCell 52) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star52p100 : Clash.Span (starCell 52) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star52row : Clash.Span (starCell 52) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star52p0 (Clash.splitPage 40 star52p20 star52p40)) (Clash.splitPage 80 star52p60 (Clash.splitPage 100 star52p80 star52p100)))

private theorem star53p0 : Clash.Span (starCell 53) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star53p20 : Clash.Span (starCell 53) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star53p40 : Clash.Span (starCell 53) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star53p60 : Clash.Span (starCell 53) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star53p80 : Clash.Span (starCell 53) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star53p100 : Clash.Span (starCell 53) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star53row : Clash.Span (starCell 53) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star53p0 (Clash.splitPage 40 star53p20 star53p40)) (Clash.splitPage 80 star53p60 (Clash.splitPage 100 star53p80 star53p100)))

private theorem star54p0 : Clash.Span (starCell 54) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star54p20 : Clash.Span (starCell 54) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star54p40 : Clash.Span (starCell 54) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star54p60 : Clash.Span (starCell 54) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star54p80 : Clash.Span (starCell 54) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star54p100 : Clash.Span (starCell 54) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star54row : Clash.Span (starCell 54) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star54p0 (Clash.splitPage 40 star54p20 star54p40)) (Clash.splitPage 80 star54p60 (Clash.splitPage 100 star54p80 star54p100)))

private theorem star55p0 : Clash.Span (starCell 55) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star55p20 : Clash.Span (starCell 55) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star55p40 : Clash.Span (starCell 55) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star55p60 : Clash.Span (starCell 55) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star55p80 : Clash.Span (starCell 55) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star55p100 : Clash.Span (starCell 55) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star55row : Clash.Span (starCell 55) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star55p0 (Clash.splitPage 40 star55p20 star55p40)) (Clash.splitPage 80 star55p60 (Clash.splitPage 100 star55p80 star55p100)))

private theorem star56p0 : Clash.Span (starCell 56) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star56p20 : Clash.Span (starCell 56) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star56p40 : Clash.Span (starCell 56) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star56p60 : Clash.Span (starCell 56) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star56p80 : Clash.Span (starCell 56) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star56p100 : Clash.Span (starCell 56) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star56row : Clash.Span (starCell 56) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star56p0 (Clash.splitPage 40 star56p20 star56p40)) (Clash.splitPage 80 star56p60 (Clash.splitPage 100 star56p80 star56p100)))

private theorem star57p0 : Clash.Span (starCell 57) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star57p20 : Clash.Span (starCell 57) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star57p40 : Clash.Span (starCell 57) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star57p60 : Clash.Span (starCell 57) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star57p80 : Clash.Span (starCell 57) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star57p100 : Clash.Span (starCell 57) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star57row : Clash.Span (starCell 57) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star57p0 (Clash.splitPage 40 star57p20 star57p40)) (Clash.splitPage 80 star57p60 (Clash.splitPage 100 star57p80 star57p100)))

private theorem star58p0 : Clash.Span (starCell 58) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star58p20 : Clash.Span (starCell 58) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star58p40 : Clash.Span (starCell 58) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star58p60 : Clash.Span (starCell 58) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star58p80 : Clash.Span (starCell 58) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star58p100 : Clash.Span (starCell 58) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star58row : Clash.Span (starCell 58) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star58p0 (Clash.splitPage 40 star58p20 star58p40)) (Clash.splitPage 80 star58p60 (Clash.splitPage 100 star58p80 star58p100)))

private theorem star59p0 : Clash.Span (starCell 59) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star59p20 : Clash.Span (starCell 59) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star59p40 : Clash.Span (starCell 59) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star59p60 : Clash.Span (starCell 59) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star59p80 : Clash.Span (starCell 59) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star59p100 : Clash.Span (starCell 59) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star59row : Clash.Span (starCell 59) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star59p0 (Clash.splitPage 40 star59p20 star59p40)) (Clash.splitPage 80 star59p60 (Clash.splitPage 100 star59p80 star59p100)))

private theorem star60p0 : Clash.Span (starCell 60) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star60p20 : Clash.Span (starCell 60) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star60p40 : Clash.Span (starCell 60) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star60p60 : Clash.Span (starCell 60) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star60p80 : Clash.Span (starCell 60) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star60p100 : Clash.Span (starCell 60) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star60row : Clash.Span (starCell 60) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star60p0 (Clash.splitPage 40 star60p20 star60p40)) (Clash.splitPage 80 star60p60 (Clash.splitPage 100 star60p80 star60p100)))

private theorem star61p0 : Clash.Span (starCell 61) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star61p20 : Clash.Span (starCell 61) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star61p40 : Clash.Span (starCell 61) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star61p60 : Clash.Span (starCell 61) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star61p80 : Clash.Span (starCell 61) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star61p100 : Clash.Span (starCell 61) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star61row : Clash.Span (starCell 61) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star61p0 (Clash.splitPage 40 star61p20 star61p40)) (Clash.splitPage 80 star61p60 (Clash.splitPage 100 star61p80 star61p100)))

private theorem star62p0 : Clash.Span (starCell 62) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star62p20 : Clash.Span (starCell 62) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star62p40 : Clash.Span (starCell 62) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star62p60 : Clash.Span (starCell 62) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star62p80 : Clash.Span (starCell 62) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star62p100 : Clash.Span (starCell 62) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star62row : Clash.Span (starCell 62) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star62p0 (Clash.splitPage 40 star62p20 star62p40)) (Clash.splitPage 80 star62p60 (Clash.splitPage 100 star62p80 star62p100)))

private theorem star63p0 : Clash.Span (starCell 63) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star63p20 : Clash.Span (starCell 63) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star63p40 : Clash.Span (starCell 63) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star63p60 : Clash.Span (starCell 63) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star63p80 : Clash.Span (starCell 63) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star63p100 : Clash.Span (starCell 63) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star63row : Clash.Span (starCell 63) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star63p0 (Clash.splitPage 40 star63p20 star63p40)) (Clash.splitPage 80 star63p60 (Clash.splitPage 100 star63p80 star63p100)))

private theorem star64p0 : Clash.Span (starCell 64) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star64p20 : Clash.Span (starCell 64) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star64p40 : Clash.Span (starCell 64) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star64p60 : Clash.Span (starCell 64) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star64p80 : Clash.Span (starCell 64) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star64p100 : Clash.Span (starCell 64) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star64row : Clash.Span (starCell 64) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star64p0 (Clash.splitPage 40 star64p20 star64p40)) (Clash.splitPage 80 star64p60 (Clash.splitPage 100 star64p80 star64p100)))

private theorem star65p0 : Clash.Span (starCell 65) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star65p20 : Clash.Span (starCell 65) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star65p40 : Clash.Span (starCell 65) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star65p60 : Clash.Span (starCell 65) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star65p80 : Clash.Span (starCell 65) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star65p100 : Clash.Span (starCell 65) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star65row : Clash.Span (starCell 65) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star65p0 (Clash.splitPage 40 star65p20 star65p40)) (Clash.splitPage 80 star65p60 (Clash.splitPage 100 star65p80 star65p100)))

private theorem star66p0 : Clash.Span (starCell 66) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star66p20 : Clash.Span (starCell 66) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star66p40 : Clash.Span (starCell 66) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star66p60 : Clash.Span (starCell 66) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star66p80 : Clash.Span (starCell 66) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star66p100 : Clash.Span (starCell 66) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star66row : Clash.Span (starCell 66) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star66p0 (Clash.splitPage 40 star66p20 star66p40)) (Clash.splitPage 80 star66p60 (Clash.splitPage 100 star66p80 star66p100)))

private theorem star67p0 : Clash.Span (starCell 67) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star67p20 : Clash.Span (starCell 67) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star67p40 : Clash.Span (starCell 67) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star67p60 : Clash.Span (starCell 67) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star67p80 : Clash.Span (starCell 67) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star67p100 : Clash.Span (starCell 67) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star67row : Clash.Span (starCell 67) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star67p0 (Clash.splitPage 40 star67p20 star67p40)) (Clash.splitPage 80 star67p60 (Clash.splitPage 100 star67p80 star67p100)))

private theorem star68p0 : Clash.Span (starCell 68) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star68p20 : Clash.Span (starCell 68) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star68p40 : Clash.Span (starCell 68) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star68p60 : Clash.Span (starCell 68) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star68p80 : Clash.Span (starCell 68) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star68p100 : Clash.Span (starCell 68) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star68row : Clash.Span (starCell 68) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star68p0 (Clash.splitPage 40 star68p20 star68p40)) (Clash.splitPage 80 star68p60 (Clash.splitPage 100 star68p80 star68p100)))

private theorem star69p0 : Clash.Span (starCell 69) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star69p20 : Clash.Span (starCell 69) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star69p40 : Clash.Span (starCell 69) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star69p60 : Clash.Span (starCell 69) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star69p80 : Clash.Span (starCell 69) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star69p100 : Clash.Span (starCell 69) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star69row : Clash.Span (starCell 69) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star69p0 (Clash.splitPage 40 star69p20 star69p40)) (Clash.splitPage 80 star69p60 (Clash.splitPage 100 star69p80 star69p100)))

private theorem star70p0 : Clash.Span (starCell 70) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star70p20 : Clash.Span (starCell 70) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star70p40 : Clash.Span (starCell 70) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star70p60 : Clash.Span (starCell 70) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star70p80 : Clash.Span (starCell 70) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star70p100 : Clash.Span (starCell 70) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star70row : Clash.Span (starCell 70) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star70p0 (Clash.splitPage 40 star70p20 star70p40)) (Clash.splitPage 80 star70p60 (Clash.splitPage 100 star70p80 star70p100)))

private theorem star71p0 : Clash.Span (starCell 71) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star71p20 : Clash.Span (starCell 71) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star71p40 : Clash.Span (starCell 71) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star71p60 : Clash.Span (starCell 71) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star71p80 : Clash.Span (starCell 71) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star71p100 : Clash.Span (starCell 71) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star71row : Clash.Span (starCell 71) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star71p0 (Clash.splitPage 40 star71p20 star71p40)) (Clash.splitPage 80 star71p60 (Clash.splitPage 100 star71p80 star71p100)))

private theorem star72p0 : Clash.Span (starCell 72) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star72p20 : Clash.Span (starCell 72) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star72p40 : Clash.Span (starCell 72) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star72p60 : Clash.Span (starCell 72) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star72p80 : Clash.Span (starCell 72) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star72p100 : Clash.Span (starCell 72) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star72row : Clash.Span (starCell 72) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star72p0 (Clash.splitPage 40 star72p20 star72p40)) (Clash.splitPage 80 star72p60 (Clash.splitPage 100 star72p80 star72p100)))

private theorem star73p0 : Clash.Span (starCell 73) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star73p20 : Clash.Span (starCell 73) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star73p40 : Clash.Span (starCell 73) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star73p60 : Clash.Span (starCell 73) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star73p80 : Clash.Span (starCell 73) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star73p100 : Clash.Span (starCell 73) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star73row : Clash.Span (starCell 73) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star73p0 (Clash.splitPage 40 star73p20 star73p40)) (Clash.splitPage 80 star73p60 (Clash.splitPage 100 star73p80 star73p100)))

private theorem star74p0 : Clash.Span (starCell 74) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star74p20 : Clash.Span (starCell 74) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star74p40 : Clash.Span (starCell 74) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star74p60 : Clash.Span (starCell 74) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star74p80 : Clash.Span (starCell 74) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star74p100 : Clash.Span (starCell 74) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star74row : Clash.Span (starCell 74) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star74p0 (Clash.splitPage 40 star74p20 star74p40)) (Clash.splitPage 80 star74p60 (Clash.splitPage 100 star74p80 star74p100)))

private theorem star75p0 : Clash.Span (starCell 75) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star75p20 : Clash.Span (starCell 75) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star75p40 : Clash.Span (starCell 75) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star75p60 : Clash.Span (starCell 75) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star75p80 : Clash.Span (starCell 75) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star75p100 : Clash.Span (starCell 75) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star75row : Clash.Span (starCell 75) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star75p0 (Clash.splitPage 40 star75p20 star75p40)) (Clash.splitPage 80 star75p60 (Clash.splitPage 100 star75p80 star75p100)))

private theorem star76p0 : Clash.Span (starCell 76) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star76p20 : Clash.Span (starCell 76) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star76p40 : Clash.Span (starCell 76) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star76p60 : Clash.Span (starCell 76) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star76p80 : Clash.Span (starCell 76) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star76p100 : Clash.Span (starCell 76) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star76row : Clash.Span (starCell 76) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star76p0 (Clash.splitPage 40 star76p20 star76p40)) (Clash.splitPage 80 star76p60 (Clash.splitPage 100 star76p80 star76p100)))

private theorem star77p0 : Clash.Span (starCell 77) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star77p20 : Clash.Span (starCell 77) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star77p40 : Clash.Span (starCell 77) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star77p60 : Clash.Span (starCell 77) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star77p80 : Clash.Span (starCell 77) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star77p100 : Clash.Span (starCell 77) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star77row : Clash.Span (starCell 77) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star77p0 (Clash.splitPage 40 star77p20 star77p40)) (Clash.splitPage 80 star77p60 (Clash.splitPage 100 star77p80 star77p100)))

private theorem star78p0 : Clash.Span (starCell 78) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star78p20 : Clash.Span (starCell 78) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star78p40 : Clash.Span (starCell 78) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star78p60 : Clash.Span (starCell 78) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star78p80 : Clash.Span (starCell 78) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star78p100 : Clash.Span (starCell 78) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star78row : Clash.Span (starCell 78) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star78p0 (Clash.splitPage 40 star78p20 star78p40)) (Clash.splitPage 80 star78p60 (Clash.splitPage 100 star78p80 star78p100)))

private theorem star79p0 : Clash.Span (starCell 79) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem star79p20 : Clash.Span (starCell 79) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem star79p40 : Clash.Span (starCell 79) 40 60 := Clash.byPage _ 40 20 (by decide +kernel)

private theorem star79p60 : Clash.Span (starCell 79) 60 80 := Clash.byPage _ 60 20 (by decide +kernel)

private theorem star79p80 : Clash.Span (starCell 79) 80 100 := Clash.byPage _ 80 20 (by decide +kernel)

private theorem star79p100 : Clash.Span (starCell 79) 100 111 := Clash.byPage _ 100 11 (by decide +kernel)

private theorem star79row : Clash.Span (starCell 79) 0 111 := (Clash.splitPage 60 (Clash.splitPage 20 star79p0 (Clash.splitPage 40 star79p20 star79p40)) (Clash.splitPage 80 star79p60 (Clash.splitPage 100 star79p80 star79p100)))

private theorem starAll : ∀ z, 0≤z → z<80 → Clash.Span (starCell z) 0 111 :=
  (combine 40 (combine 20 (combine 10 (combine 5 (combine 2 (combine 1 (single star0row) (single star1row)) (combine 3 (single star2row) (combine 4 (single star3row) (single star4row)))) (combine 7 (combine 6 (single star5row) (single star6row)) (combine 8 (single star7row) (combine 9 (single star8row) (single star9row))))) (combine 15 (combine 12 (combine 11 (single star10row) (single star11row)) (combine 13 (single star12row) (combine 14 (single star13row) (single star14row)))) (combine 17 (combine 16 (single star15row) (single star16row)) (combine 18 (single star17row) (combine 19 (single star18row) (single star19row)))))) (combine 30 (combine 25 (combine 22 (combine 21 (single star20row) (single star21row)) (combine 23 (single star22row) (combine 24 (single star23row) (single star24row)))) (combine 27 (combine 26 (single star25row) (single star26row)) (combine 28 (single star27row) (combine 29 (single star28row) (single star29row))))) (combine 35 (combine 32 (combine 31 (single star30row) (single star31row)) (combine 33 (single star32row) (combine 34 (single star33row) (single star34row)))) (combine 37 (combine 36 (single star35row) (single star36row)) (combine 38 (single star37row) (combine 39 (single star38row) (single star39row))))))) (combine 60 (combine 50 (combine 45 (combine 42 (combine 41 (single star40row) (single star41row)) (combine 43 (single star42row) (combine 44 (single star43row) (single star44row)))) (combine 47 (combine 46 (single star45row) (single star46row)) (combine 48 (single star47row) (combine 49 (single star48row) (single star49row))))) (combine 55 (combine 52 (combine 51 (single star50row) (single star51row)) (combine 53 (single star52row) (combine 54 (single star53row) (single star54row)))) (combine 57 (combine 56 (single star55row) (single star56row)) (combine 58 (single star57row) (combine 59 (single star58row) (single star59row)))))) (combine 70 (combine 65 (combine 62 (combine 61 (single star60row) (single star61row)) (combine 63 (single star62row) (combine 64 (single star63row) (single star64row)))) (combine 67 (combine 66 (single star65row) (single star66row)) (combine 68 (single star67row) (combine 69 (single star68row) (single star69row))))) (combine 75 (combine 72 (combine 71 (single star70row) (single star71row)) (combine 73 (single star72row) (combine 74 (single star73row) (single star74row)))) (combine 77 (combine 76 (single star75row) (single star76row)) (combine 78 (single star77row) (combine 79 (single star78row) (single star79row))))))))

private theorem proj0p0 : Clash.Span (projCell 0) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem proj0p20 : Clash.Span (projCell 0) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem proj0p40 : Clash.Span (projCell 0) 40 54 := Clash.byPage _ 40 14 (by decide +kernel)

private theorem proj0row : Clash.Span (projCell 0) 0 54 := (Clash.splitPage 20 proj0p0 (Clash.splitPage 40 proj0p20 proj0p40))

private theorem proj1p0 : Clash.Span (projCell 1) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem proj1p20 : Clash.Span (projCell 1) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem proj1p40 : Clash.Span (projCell 1) 40 54 := Clash.byPage _ 40 14 (by decide +kernel)

private theorem proj1row : Clash.Span (projCell 1) 0 54 := (Clash.splitPage 20 proj1p0 (Clash.splitPage 40 proj1p20 proj1p40))

private theorem proj2p0 : Clash.Span (projCell 2) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem proj2p20 : Clash.Span (projCell 2) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem proj2p40 : Clash.Span (projCell 2) 40 54 := Clash.byPage _ 40 14 (by decide +kernel)

private theorem proj2row : Clash.Span (projCell 2) 0 54 := (Clash.splitPage 20 proj2p0 (Clash.splitPage 40 proj2p20 proj2p40))

private theorem proj3p0 : Clash.Span (projCell 3) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem proj3p20 : Clash.Span (projCell 3) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem proj3p40 : Clash.Span (projCell 3) 40 54 := Clash.byPage _ 40 14 (by decide +kernel)

private theorem proj3row : Clash.Span (projCell 3) 0 54 := (Clash.splitPage 20 proj3p0 (Clash.splitPage 40 proj3p20 proj3p40))

private theorem proj4p0 : Clash.Span (projCell 4) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem proj4p20 : Clash.Span (projCell 4) 20 40 := Clash.byPage _ 20 20 (by decide +kernel)

private theorem proj4p40 : Clash.Span (projCell 4) 40 54 := Clash.byPage _ 40 14 (by decide +kernel)

private theorem proj4row : Clash.Span (projCell 4) 0 54 := (Clash.splitPage 20 proj4p0 (Clash.splitPage 40 proj4p20 proj4p40))

private theorem projAll : ∀ z, 0≤z → z<5 → Clash.Span (projCell z) 0 54 :=
  (combine 2 (combine 1 (single proj0row) (single proj1row)) (combine 3 (single proj2row) (combine 4 (single proj3row) (single proj4row))))

private theorem perm0p0 : Clash.Span (permCell 0) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm0p20 : Clash.Span (permCell 0) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm0row : Clash.Span (permCell 0) 0 27 := (Clash.splitPage 20 perm0p0 perm0p20)

private theorem perm1p0 : Clash.Span (permCell 1) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm1p20 : Clash.Span (permCell 1) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm1row : Clash.Span (permCell 1) 0 27 := (Clash.splitPage 20 perm1p0 perm1p20)

private theorem perm2p0 : Clash.Span (permCell 2) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm2p20 : Clash.Span (permCell 2) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm2row : Clash.Span (permCell 2) 0 27 := (Clash.splitPage 20 perm2p0 perm2p20)

private theorem perm3p0 : Clash.Span (permCell 3) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm3p20 : Clash.Span (permCell 3) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm3row : Clash.Span (permCell 3) 0 27 := (Clash.splitPage 20 perm3p0 perm3p20)

private theorem perm4p0 : Clash.Span (permCell 4) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm4p20 : Clash.Span (permCell 4) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm4row : Clash.Span (permCell 4) 0 27 := (Clash.splitPage 20 perm4p0 perm4p20)

private theorem perm5p0 : Clash.Span (permCell 5) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm5p20 : Clash.Span (permCell 5) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm5row : Clash.Span (permCell 5) 0 27 := (Clash.splitPage 20 perm5p0 perm5p20)

private theorem perm6p0 : Clash.Span (permCell 6) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm6p20 : Clash.Span (permCell 6) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm6row : Clash.Span (permCell 6) 0 27 := (Clash.splitPage 20 perm6p0 perm6p20)

private theorem perm7p0 : Clash.Span (permCell 7) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm7p20 : Clash.Span (permCell 7) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm7row : Clash.Span (permCell 7) 0 27 := (Clash.splitPage 20 perm7p0 perm7p20)

private theorem perm8p0 : Clash.Span (permCell 8) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm8p20 : Clash.Span (permCell 8) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm8row : Clash.Span (permCell 8) 0 27 := (Clash.splitPage 20 perm8p0 perm8p20)

private theorem perm9p0 : Clash.Span (permCell 9) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm9p20 : Clash.Span (permCell 9) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm9row : Clash.Span (permCell 9) 0 27 := (Clash.splitPage 20 perm9p0 perm9p20)

private theorem perm10p0 : Clash.Span (permCell 10) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm10p20 : Clash.Span (permCell 10) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm10row : Clash.Span (permCell 10) 0 27 := (Clash.splitPage 20 perm10p0 perm10p20)

private theorem perm11p0 : Clash.Span (permCell 11) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm11p20 : Clash.Span (permCell 11) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm11row : Clash.Span (permCell 11) 0 27 := (Clash.splitPage 20 perm11p0 perm11p20)

private theorem perm12p0 : Clash.Span (permCell 12) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm12p20 : Clash.Span (permCell 12) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm12row : Clash.Span (permCell 12) 0 27 := (Clash.splitPage 20 perm12p0 perm12p20)

private theorem perm13p0 : Clash.Span (permCell 13) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm13p20 : Clash.Span (permCell 13) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm13row : Clash.Span (permCell 13) 0 27 := (Clash.splitPage 20 perm13p0 perm13p20)

private theorem perm14p0 : Clash.Span (permCell 14) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm14p20 : Clash.Span (permCell 14) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm14row : Clash.Span (permCell 14) 0 27 := (Clash.splitPage 20 perm14p0 perm14p20)

private theorem perm15p0 : Clash.Span (permCell 15) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm15p20 : Clash.Span (permCell 15) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm15row : Clash.Span (permCell 15) 0 27 := (Clash.splitPage 20 perm15p0 perm15p20)

private theorem perm16p0 : Clash.Span (permCell 16) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm16p20 : Clash.Span (permCell 16) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm16row : Clash.Span (permCell 16) 0 27 := (Clash.splitPage 20 perm16p0 perm16p20)

private theorem perm17p0 : Clash.Span (permCell 17) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm17p20 : Clash.Span (permCell 17) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm17row : Clash.Span (permCell 17) 0 27 := (Clash.splitPage 20 perm17p0 perm17p20)

private theorem perm18p0 : Clash.Span (permCell 18) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm18p20 : Clash.Span (permCell 18) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm18row : Clash.Span (permCell 18) 0 27 := (Clash.splitPage 20 perm18p0 perm18p20)

private theorem perm19p0 : Clash.Span (permCell 19) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm19p20 : Clash.Span (permCell 19) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm19row : Clash.Span (permCell 19) 0 27 := (Clash.splitPage 20 perm19p0 perm19p20)

private theorem perm20p0 : Clash.Span (permCell 20) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm20p20 : Clash.Span (permCell 20) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm20row : Clash.Span (permCell 20) 0 27 := (Clash.splitPage 20 perm20p0 perm20p20)

private theorem perm21p0 : Clash.Span (permCell 21) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm21p20 : Clash.Span (permCell 21) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm21row : Clash.Span (permCell 21) 0 27 := (Clash.splitPage 20 perm21p0 perm21p20)

private theorem perm22p0 : Clash.Span (permCell 22) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm22p20 : Clash.Span (permCell 22) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm22row : Clash.Span (permCell 22) 0 27 := (Clash.splitPage 20 perm22p0 perm22p20)

private theorem perm23p0 : Clash.Span (permCell 23) 0 20 := Clash.byPage _ 0 20 (by decide +kernel)

private theorem perm23p20 : Clash.Span (permCell 23) 20 27 := Clash.byPage _ 20 7 (by decide +kernel)

private theorem perm23row : Clash.Span (permCell 23) 0 27 := (Clash.splitPage 20 perm23p0 perm23p20)

private theorem permAll : ∀ z, 0≤z → z<24 → Clash.Span (permCell z) 0 27 :=
  (combine 12 (combine 6 (combine 3 (combine 1 (single perm0row) (combine 2 (single perm1row) (single perm2row))) (combine 4 (single perm3row) (combine 5 (single perm4row) (single perm5row)))) (combine 9 (combine 7 (single perm6row) (combine 8 (single perm7row) (single perm8row))) (combine 10 (single perm9row) (combine 11 (single perm10row) (single perm11row))))) (combine 18 (combine 15 (combine 13 (single perm12row) (combine 14 (single perm13row) (single perm14row))) (combine 16 (single perm15row) (combine 17 (single perm16row) (single perm17row)))) (combine 21 (combine 19 (single perm18row) (combine 20 (single perm19row) (single perm20row))) (combine 22 (single perm21row) (combine 23 (single perm22row) (single perm23row))))))


theorem star_eq (x : Fin 5) (m : Fin 16) (h : Fin 111) :
    starField (starWord x m) h.val=(starAt x m).mask h := by
  have yes := starAll (16*x.val+m.val) (by omega) (by omega) h.val (by omega) h.isLt
  have d : (16*x.val+m.val)/16=x.val := by omega
  have t : (16*x.val+m.val)%16=m.val := by omega
  simpa only [starCell,d,t,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt h.isLt,Fin.eta,beq_iff_eq] using yes

theorem slot_eq (x : Fin 5) (h : Fin 27) (b : Bool) :
    slot (projectionWord x) h.val b=(act (place x) (unproject h b)).val := by
  cases b with
  | false =>
    have y := projAll x.val (by omega) x.isLt (2*h.val) (by omega) (by omega)
    have q : 2*h.val/2=h.val := by omega
    have r : 2*h.val%2=0 := by omega
    simpa [projCell,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt h.isLt,q,r] using y
  | true =>
    have y := projAll x.val (by omega) x.isLt (2*h.val+1) (by omega) (by omega)
    have q : (2*h.val+1)/2=h.val := by omega
    have r : (2*h.val+1)%2=1 := by omega
    simpa [projCell,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt h.isLt,q,r] using y

theorem targetSlot_eq (p : Fin 24) (h : Fin 27) : targetSlot (permWord p) h.val=(index p h).val := by
  have y := permAll p.val (by omega) p.isLt h.val (by omega) h.isLt
  simpa only [permCell,Nat.mod_eq_of_lt p.isLt,Nat.mod_eq_of_lt h.isLt,Fin.eta,beq_iff_eq] using y

end ErdosGyarfas.Round7Proof.WidthFour.Forget.Fast
