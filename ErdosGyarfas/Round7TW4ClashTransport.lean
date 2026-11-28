import ErdosGyarfas.Round7TW4ClashParallel

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash

open RootCatalogue

private def mulPage0 : Array Nat := #[0xbdab49ca307b9ac5a928398a418820,0x8c1ee6b2f6ad2724a16a31c6229001,0xad2f694d6a4a0e68c1ee6b08508062,0x5a92839ab4bda537ba306342021443,0x7ba30635285a8c7bdab49c843004a4,0x4a16a31dee8c18dad2f694c0110c85,0xb5e72ad2116b1ee290620816a4a0e6,0x845ac7bad79cab4188a4005285a8c7,0x9cad7a54a418820845ac7b94b39928,0x2906208272b5e956b21173ce652d09,0x6b21173c6229001b5e72ad10931d6a,0x188a4005ac845cf9cad7a54c74254b,0xa5653bd94b399282142018a307b9ac,0x52ce64a29594ef60808510dee8c18d,0x94e95b5c850806252ce64a2116b1ee,0x2142018a53a56d73994b425ac845cf,0x3994b4242021443a5653bd9cf63630,0x808510ce652d0994e95b5d8d73e11,0x73d8d8c10931d6a10c01292f6ad272,0x424c75a9cf6363000443216b4bda53,0x635cf84443004a4424c75aad79cab4,0x10c012918d73e1131d0952e72b5e95,0x31d0952c0110c8573d8d8c29594ef6,0x443214c74254b635cf84653a56d7]
private def mulPages : Array (Array Nat) := #[mulPage0]
private def mulGet (i : Nat) : Nat := ((mulPages[i/32]?.getD #[])[i%32]?).getD 0
def inverse (p : Fin 24) : Fin 24 := (#[0,1,2,4,3,5,6,7,12,18,13,19,8,10,14,20,16,22,9,11,15,21,17,23] : Array (Fin 24))[p.val]?.getD 0
def composePerm (p q : Fin 24) : Fin 24 :=
  ⟨((mulGet p.val >>> (5*q.val))%32)%24,Nat.mod_lt _ (by decide)⟩
def relative (l p r : Fin 24) := composePerm r (composePerm p (inverse l))

private def fourPerm (i : Nat) : Fin 24 := ⟨i%24,Nat.mod_lt _ (by decide)⟩
private def shapeIndex (i : Nat) : Fin 27 := ⟨i%27,Nat.mod_lt _ (by decide)⟩

private def actionRow (i : Nat) : Bool :=
  let p:=fourPerm (i/24)
  let q:=fourPerm i
  (List.finRange 27).all (fun h => index (composePerm p q) h==index p (index q h))

private def inverseRow (i : Nat) : Bool :=
  let p:=fourPerm i
  (List.finRange 27).all (fun h => index p (index (inverse p) h)==h) &&
  (relative 0 p 0==p)

private def shapeRow (i : Nat) : Bool :=
  let p:=fourPerm (i/27)
  let a:=shapeIndex i
  (List.finRange 27).all (fun b =>
    Operations.fourCode a.val b.val != 1 || Operations.fourCode (index p a).val (index p b).val==1)
private theorem actionChecked_0 : Span actionRow 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem actionChecked_16 : Span actionRow 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem actionChecked_32 : Span actionRow 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem actionChecked_48 : Span actionRow 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem actionChecked_64 : Span actionRow 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem actionChecked_80 : Span actionRow 80 96 := byPage _ 80 16 (by decide +kernel)
private theorem actionChecked_96 : Span actionRow 96 112 := byPage _ 96 16 (by decide +kernel)
private theorem actionChecked_112 : Span actionRow 112 128 := byPage _ 112 16 (by decide +kernel)
private theorem actionChecked_128 : Span actionRow 128 144 := byPage _ 128 16 (by decide +kernel)
private theorem actionChecked_144 : Span actionRow 144 160 := byPage _ 144 16 (by decide +kernel)
private theorem actionChecked_160 : Span actionRow 160 176 := byPage _ 160 16 (by decide +kernel)
private theorem actionChecked_176 : Span actionRow 176 192 := byPage _ 176 16 (by decide +kernel)
private theorem actionChecked_192 : Span actionRow 192 208 := byPage _ 192 16 (by decide +kernel)
private theorem actionChecked_208 : Span actionRow 208 224 := byPage _ 208 16 (by decide +kernel)
private theorem actionChecked_224 : Span actionRow 224 240 := byPage _ 224 16 (by decide +kernel)
private theorem actionChecked_240 : Span actionRow 240 256 := byPage _ 240 16 (by decide +kernel)
private theorem actionChecked_256 : Span actionRow 256 272 := byPage _ 256 16 (by decide +kernel)
private theorem actionChecked_272 : Span actionRow 272 288 := byPage _ 272 16 (by decide +kernel)
private theorem actionChecked_288 : Span actionRow 288 304 := byPage _ 288 16 (by decide +kernel)
private theorem actionChecked_304 : Span actionRow 304 320 := byPage _ 304 16 (by decide +kernel)
private theorem actionChecked_320 : Span actionRow 320 336 := byPage _ 320 16 (by decide +kernel)
private theorem actionChecked_336 : Span actionRow 336 352 := byPage _ 336 16 (by decide +kernel)
private theorem actionChecked_352 : Span actionRow 352 368 := byPage _ 352 16 (by decide +kernel)
private theorem actionChecked_368 : Span actionRow 368 384 := byPage _ 368 16 (by decide +kernel)
private theorem actionChecked_384 : Span actionRow 384 400 := byPage _ 384 16 (by decide +kernel)
private theorem actionChecked_400 : Span actionRow 400 416 := byPage _ 400 16 (by decide +kernel)
private theorem actionChecked_416 : Span actionRow 416 432 := byPage _ 416 16 (by decide +kernel)
private theorem actionChecked_432 : Span actionRow 432 448 := byPage _ 432 16 (by decide +kernel)
private theorem actionChecked_448 : Span actionRow 448 464 := byPage _ 448 16 (by decide +kernel)
private theorem actionChecked_464 : Span actionRow 464 480 := byPage _ 464 16 (by decide +kernel)
private theorem actionChecked_480 : Span actionRow 480 496 := byPage _ 480 16 (by decide +kernel)
private theorem actionChecked_496 : Span actionRow 496 512 := byPage _ 496 16 (by decide +kernel)
private theorem actionChecked_512 : Span actionRow 512 528 := byPage _ 512 16 (by decide +kernel)
private theorem actionChecked_528 : Span actionRow 528 544 := byPage _ 528 16 (by decide +kernel)
private theorem actionChecked_544 : Span actionRow 544 560 := byPage _ 544 16 (by decide +kernel)
private theorem actionChecked_560 : Span actionRow 560 576 := byPage _ 560 16 (by decide +kernel)
theorem actionChecked : Span actionRow 0 576 := (splitPage 288 (splitPage 144 (splitPage 64 (splitPage 32 (splitPage 16 actionChecked_0 actionChecked_16) (splitPage 48 actionChecked_32 actionChecked_48)) (splitPage 96 (splitPage 80 actionChecked_64 actionChecked_80) (splitPage 112 actionChecked_96 (splitPage 128 actionChecked_112 actionChecked_128)))) (splitPage 208 (splitPage 176 (splitPage 160 actionChecked_144 actionChecked_160) (splitPage 192 actionChecked_176 actionChecked_192)) (splitPage 240 (splitPage 224 actionChecked_208 actionChecked_224) (splitPage 256 actionChecked_240 (splitPage 272 actionChecked_256 actionChecked_272))))) (splitPage 432 (splitPage 352 (splitPage 320 (splitPage 304 actionChecked_288 actionChecked_304) (splitPage 336 actionChecked_320 actionChecked_336)) (splitPage 384 (splitPage 368 actionChecked_352 actionChecked_368) (splitPage 400 actionChecked_384 (splitPage 416 actionChecked_400 actionChecked_416)))) (splitPage 496 (splitPage 464 (splitPage 448 actionChecked_432 actionChecked_448) (splitPage 480 actionChecked_464 actionChecked_480)) (splitPage 528 (splitPage 512 actionChecked_496 actionChecked_512) (splitPage 544 actionChecked_528 (splitPage 560 actionChecked_544 actionChecked_560))))))
private theorem inverseChecked_0 : Span inverseRow 0 12 := byPage _ 0 12 (by decide +kernel)
private theorem inverseChecked_12 : Span inverseRow 12 24 := byPage _ 12 12 (by decide +kernel)
theorem inverseChecked : Span inverseRow 0 24 := (splitPage 12 inverseChecked_0 inverseChecked_12)
private theorem shapesChecked_0 : Span shapeRow 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem shapesChecked_16 : Span shapeRow 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem shapesChecked_32 : Span shapeRow 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem shapesChecked_48 : Span shapeRow 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem shapesChecked_64 : Span shapeRow 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem shapesChecked_80 : Span shapeRow 80 96 := byPage _ 80 16 (by decide +kernel)
private theorem shapesChecked_96 : Span shapeRow 96 112 := byPage _ 96 16 (by decide +kernel)
private theorem shapesChecked_112 : Span shapeRow 112 128 := byPage _ 112 16 (by decide +kernel)
private theorem shapesChecked_128 : Span shapeRow 128 144 := byPage _ 128 16 (by decide +kernel)
private theorem shapesChecked_144 : Span shapeRow 144 160 := byPage _ 144 16 (by decide +kernel)
private theorem shapesChecked_160 : Span shapeRow 160 176 := byPage _ 160 16 (by decide +kernel)
private theorem shapesChecked_176 : Span shapeRow 176 192 := byPage _ 176 16 (by decide +kernel)
private theorem shapesChecked_192 : Span shapeRow 192 208 := byPage _ 192 16 (by decide +kernel)
private theorem shapesChecked_208 : Span shapeRow 208 224 := byPage _ 208 16 (by decide +kernel)
private theorem shapesChecked_224 : Span shapeRow 224 240 := byPage _ 224 16 (by decide +kernel)
private theorem shapesChecked_240 : Span shapeRow 240 256 := byPage _ 240 16 (by decide +kernel)
private theorem shapesChecked_256 : Span shapeRow 256 272 := byPage _ 256 16 (by decide +kernel)
private theorem shapesChecked_272 : Span shapeRow 272 288 := byPage _ 272 16 (by decide +kernel)
private theorem shapesChecked_288 : Span shapeRow 288 304 := byPage _ 288 16 (by decide +kernel)
private theorem shapesChecked_304 : Span shapeRow 304 320 := byPage _ 304 16 (by decide +kernel)
private theorem shapesChecked_320 : Span shapeRow 320 336 := byPage _ 320 16 (by decide +kernel)
private theorem shapesChecked_336 : Span shapeRow 336 352 := byPage _ 336 16 (by decide +kernel)
private theorem shapesChecked_352 : Span shapeRow 352 368 := byPage _ 352 16 (by decide +kernel)
private theorem shapesChecked_368 : Span shapeRow 368 384 := byPage _ 368 16 (by decide +kernel)
private theorem shapesChecked_384 : Span shapeRow 384 400 := byPage _ 384 16 (by decide +kernel)
private theorem shapesChecked_400 : Span shapeRow 400 416 := byPage _ 400 16 (by decide +kernel)
private theorem shapesChecked_416 : Span shapeRow 416 432 := byPage _ 416 16 (by decide +kernel)
private theorem shapesChecked_432 : Span shapeRow 432 448 := byPage _ 432 16 (by decide +kernel)
private theorem shapesChecked_448 : Span shapeRow 448 464 := byPage _ 448 16 (by decide +kernel)
private theorem shapesChecked_464 : Span shapeRow 464 480 := byPage _ 464 16 (by decide +kernel)
private theorem shapesChecked_480 : Span shapeRow 480 496 := byPage _ 480 16 (by decide +kernel)
private theorem shapesChecked_496 : Span shapeRow 496 512 := byPage _ 496 16 (by decide +kernel)
private theorem shapesChecked_512 : Span shapeRow 512 528 := byPage _ 512 16 (by decide +kernel)
private theorem shapesChecked_528 : Span shapeRow 528 544 := byPage _ 528 16 (by decide +kernel)
private theorem shapesChecked_544 : Span shapeRow 544 560 := byPage _ 544 16 (by decide +kernel)
private theorem shapesChecked_560 : Span shapeRow 560 576 := byPage _ 560 16 (by decide +kernel)
private theorem shapesChecked_576 : Span shapeRow 576 592 := byPage _ 576 16 (by decide +kernel)
private theorem shapesChecked_592 : Span shapeRow 592 608 := byPage _ 592 16 (by decide +kernel)
private theorem shapesChecked_608 : Span shapeRow 608 624 := byPage _ 608 16 (by decide +kernel)
private theorem shapesChecked_624 : Span shapeRow 624 640 := byPage _ 624 16 (by decide +kernel)
private theorem shapesChecked_640 : Span shapeRow 640 648 := byPage _ 640 8 (by decide +kernel)
theorem shapesChecked : Span shapeRow 0 648 := (splitPage 320 (splitPage 160 (splitPage 80 (splitPage 32 (splitPage 16 shapesChecked_0 shapesChecked_16) (splitPage 48 shapesChecked_32 (splitPage 64 shapesChecked_48 shapesChecked_64))) (splitPage 112 (splitPage 96 shapesChecked_80 shapesChecked_96) (splitPage 128 shapesChecked_112 (splitPage 144 shapesChecked_128 shapesChecked_144)))) (splitPage 240 (splitPage 192 (splitPage 176 shapesChecked_160 shapesChecked_176) (splitPage 208 shapesChecked_192 (splitPage 224 shapesChecked_208 shapesChecked_224))) (splitPage 272 (splitPage 256 shapesChecked_240 shapesChecked_256) (splitPage 288 shapesChecked_272 (splitPage 304 shapesChecked_288 shapesChecked_304))))) (splitPage 480 (splitPage 400 (splitPage 352 (splitPage 336 shapesChecked_320 shapesChecked_336) (splitPage 368 shapesChecked_352 (splitPage 384 shapesChecked_368 shapesChecked_384))) (splitPage 432 (splitPage 416 shapesChecked_400 shapesChecked_416) (splitPage 448 shapesChecked_432 (splitPage 464 shapesChecked_448 shapesChecked_464)))) (splitPage 560 (splitPage 512 (splitPage 496 shapesChecked_480 shapesChecked_496) (splitPage 528 shapesChecked_512 (splitPage 544 shapesChecked_528 shapesChecked_544))) (splitPage 608 (splitPage 576 shapesChecked_560 (splitPage 592 shapesChecked_576 shapesChecked_592)) (splitPage 624 shapesChecked_608 (splitPage 640 shapesChecked_624 shapesChecked_640))))))

private theorem mul_action (p q : Fin 24) (h : Fin 27) :
    index (composePerm p q) h=index p (index q h) := by
  have ok := actionChecked (p.val*24+q.val) (Nat.zero_le _) (by omega)
  have a : fourPerm ((p.val*24+q.val)/24)=p := Fin.ext (by dsimp [fourPerm]; omega)
  have b : fourPerm (p.val*24+q.val)=q := Fin.ext (by dsimp [fourPerm]; omega)
  simp only [actionRow,a,b] at ok
  exact eq_of_beq (List.all_eq_true.mp ok h (List.mem_finRange _))

private theorem inverse_spec (p : Fin 24) :
    (∀ h, index p (index (inverse p) h)=h) ∧ relative 0 p 0=p := by
  have ok := inverseChecked p.val (Nat.zero_le _) p.isLt
  have e : fourPerm p.val=p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  simp only [inverseRow,e,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨fun h => eq_of_beq (List.all_eq_true.mp ok.1 h (List.mem_finRange _)),ok.2⟩

private theorem rotated_cycle (p : Fin 24) {a b : Fin 27}
    (ok : compose (shape4 a) (shape4 b)=some .cycle) :
    compose (shape4 (index p a)) (shape4 (index p b))=some .cycle := by
  have r := shapesChecked (p.val*27+a.val) (Nat.zero_le _) (by omega)
  have e : fourPerm ((p.val*27+a.val)/27)=p := Fin.ext (by dsimp [fourPerm]; omega)
  have f : shapeIndex (p.val*27+a.val)=a := Fin.ext (by dsimp [shapeIndex]; omega)
  simp only [shapeRow,e,f] at r
  have code : Operations.fourCode a.val b.val=1 := by
    rw [Operations.fourCode_correct] at ok
    generalize q : Operations.fourCode a.val b.val=z at ok ⊢
    match z with
    | 0 => contradiction
    | 1 => rfl
    | j+2 =>
      change (if h : j<27 then some (Product.forest (shape4 ⟨j,h⟩)) else none)=some Product.cycle at ok
      split at ok <;> cases ok
  have rotated := List.all_eq_true.mp r b (List.mem_finRange b)
  simp only [code,bne_self_eq_false,Bool.false_or,beq_iff_eq] at rotated
  rw [Operations.fourCode_correct,rotated]
  rfl

/-- The canonical left side and an arbitrarily oriented right side are either empty,
have a known positive transition, or contain two forests closing a real cycle. -/
theorem parallel_cases (l r : Fin 1672) (p : Fin 24) :
    l.val=0 ∨ r.val=0 ∨ (parallelRow l p r).isSome=true ∨
    ∃ w : Witness 27, witnessOK shape4 (base l).mask w=true ∧
      ((base r).mask (index p w.2.1)).testBit w.2.2.val=true := by
  by_cases zl : l.val=0
  · exact .inl zl
  by_cases zr : r.val=0
  · exact .inr (.inl zr)
  refine .inr (.inr ?_)
  have lc : (groupOf l).val≠80 := fun h => zl ((group_empty_iff l).1 h)
  have rc : (groupOf r).val≠80 := fun h => zr ((group_empty_iff r).1 h)
  let t := relative (groupTurn l) p (groupTurn r)
  rcases common_pair (groupOf l) (groupOf r) t (by omega) (by omega) with ex|hit
  · obtain ⟨lo,ro,yes⟩ := ex
    obtain ⟨ol,tl⟩ := original_group l lo
    obtain ⟨orr,tr⟩ := original_group r ro
    have tl' : groupTurn l=0 := Fin.ext tl
    have tr' : groupTurn r=0 := Fin.ext tr
    apply Or.inl
    simpa [t,ol,orr,tl',tr',(inverse_spec p).2] using yes
  · obtain ⟨⟨⟨a,x⟩,⟨b,y⟩⟩,left,right⟩ := hit
    simp only [witnessOK,Bool.and_eq_true,decide_eq_true_eq] at left
    let q := inverse (groupTurn l)
    have L : ((base l).mask (index q a)).testBit x.val=true := by
      apply group_lower
      simpa [q,(inverse_spec _).1] using left.1.1
    have R : ((base r).mask (index p (index q b))).testBit y.val=true := by
      apply group_lower
      simpa only [t,relative,mul_action,q] using right
    refine .inr ⟨((index q a,x),(index q b,y)),?_,R⟩
    simp [witnessOK,L,left.2,rotated_cycle q left.1.2]

end ErdosGyarfas.Round7Proof.WidthFour.Clash
