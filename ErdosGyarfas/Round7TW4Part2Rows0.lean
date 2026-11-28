import ErdosGyarfas.Round7TW4ForgetRows

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Forget.Positive


private theorem piece0_0 : Clash.Span (cell (entry 0)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece0_16 : Clash.Span (cell (entry 0)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v0 : Valid 0 := Clash.splitPage 16 piece0_0 piece0_16

private theorem piece1_0 : Clash.Span (cell (entry 1)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece1_16 : Clash.Span (cell (entry 1)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v1 : Valid 1 := Clash.splitPage 16 piece1_0 piece1_16

private theorem piece2_0 : Clash.Span (cell (entry 2)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece2_16 : Clash.Span (cell (entry 2)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v2 : Valid 2 := Clash.splitPage 16 piece2_0 piece2_16

private theorem piece3_0 : Clash.Span (cell (entry 3)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece3_16 : Clash.Span (cell (entry 3)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v3 : Valid 3 := Clash.splitPage 16 piece3_0 piece3_16

private theorem piece4_0 : Clash.Span (cell (entry 4)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece4_16 : Clash.Span (cell (entry 4)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v4 : Valid 4 := Clash.splitPage 16 piece4_0 piece4_16

private theorem piece5_0 : Clash.Span (cell (entry 5)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece5_16 : Clash.Span (cell (entry 5)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v5 : Valid 5 := Clash.splitPage 16 piece5_0 piece5_16

private theorem piece6_0 : Clash.Span (cell (entry 6)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece6_16 : Clash.Span (cell (entry 6)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v6 : Valid 6 := Clash.splitPage 16 piece6_0 piece6_16

private theorem piece7_0 : Clash.Span (cell (entry 7)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece7_16 : Clash.Span (cell (entry 7)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v7 : Valid 7 := Clash.splitPage 16 piece7_0 piece7_16

private theorem piece8_0 : Clash.Span (cell (entry 8)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece8_16 : Clash.Span (cell (entry 8)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v8 : Valid 8 := Clash.splitPage 16 piece8_0 piece8_16

private theorem piece9_0 : Clash.Span (cell (entry 9)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece9_16 : Clash.Span (cell (entry 9)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v9 : Valid 9 := Clash.splitPage 16 piece9_0 piece9_16

private theorem piece10_0 : Clash.Span (cell (entry 10)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece10_16 : Clash.Span (cell (entry 10)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v10 : Valid 10 := Clash.splitPage 16 piece10_0 piece10_16

private theorem piece11_0 : Clash.Span (cell (entry 11)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece11_16 : Clash.Span (cell (entry 11)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v11 : Valid 11 := Clash.splitPage 16 piece11_0 piece11_16

private theorem piece12_0 : Clash.Span (cell (entry 12)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece12_16 : Clash.Span (cell (entry 12)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v12 : Valid 12 := Clash.splitPage 16 piece12_0 piece12_16

private theorem piece13_0 : Clash.Span (cell (entry 13)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece13_16 : Clash.Span (cell (entry 13)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v13 : Valid 13 := Clash.splitPage 16 piece13_0 piece13_16

private theorem piece14_0 : Clash.Span (cell (entry 14)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece14_16 : Clash.Span (cell (entry 14)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v14 : Valid 14 := Clash.splitPage 16 piece14_0 piece14_16

private theorem piece15_0 : Clash.Span (cell (entry 15)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece15_16 : Clash.Span (cell (entry 15)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v15 : Valid 15 := Clash.splitPage 16 piece15_0 piece15_16

private theorem piece16_0 : Clash.Span (cell (entry 16)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece16_16 : Clash.Span (cell (entry 16)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v16 : Valid 16 := Clash.splitPage 16 piece16_0 piece16_16

private theorem piece17_0 : Clash.Span (cell (entry 17)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece17_16 : Clash.Span (cell (entry 17)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v17 : Valid 17 := Clash.splitPage 16 piece17_0 piece17_16

private theorem piece18_0 : Clash.Span (cell (entry 18)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece18_16 : Clash.Span (cell (entry 18)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v18 : Valid 18 := Clash.splitPage 16 piece18_0 piece18_16

private theorem piece19_0 : Clash.Span (cell (entry 19)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece19_16 : Clash.Span (cell (entry 19)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v19 : Valid 19 := Clash.splitPage 16 piece19_0 piece19_16

private theorem piece20_0 : Clash.Span (cell (entry 20)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece20_16 : Clash.Span (cell (entry 20)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v20 : Valid 20 := Clash.splitPage 16 piece20_0 piece20_16

private theorem piece21_0 : Clash.Span (cell (entry 21)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece21_16 : Clash.Span (cell (entry 21)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v21 : Valid 21 := Clash.splitPage 16 piece21_0 piece21_16

private theorem piece22_0 : Clash.Span (cell (entry 22)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece22_16 : Clash.Span (cell (entry 22)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v22 : Valid 22 := Clash.splitPage 16 piece22_0 piece22_16

private theorem piece23_0 : Clash.Span (cell (entry 23)) 0 16 := Clash.byPage _ 0 16 (by decide +kernel)

private theorem piece23_16 : Clash.Span (cell (entry 23)) 16 31 := Clash.byPage _ 16 15 (by decide +kernel)

private theorem v23 : Valid 23 := Clash.splitPage 16 piece23_0 piece23_16

theorem valid0to24 : ∀ i, 0≤i → i<24 → Valid i :=
  (splitValid 12 (splitValid 6 (splitValid 3 (splitValid 1 (single v0) (splitValid 2 (single v1) (single v2))) (splitValid 4 (single v3) (splitValid 5 (single v4) (single v5)))) (splitValid 9 (splitValid 7 (single v6) (splitValid 8 (single v7) (single v8))) (splitValid 10 (single v9) (splitValid 11 (single v10) (single v11))))) (splitValid 18 (splitValid 15 (splitValid 13 (single v12) (splitValid 14 (single v13) (single v14))) (splitValid 16 (single v15) (splitValid 17 (single v16) (single v17)))) (splitValid 21 (splitValid 19 (single v18) (splitValid 20 (single v19) (single v20))) (splitValid 22 (single v21) (splitValid 23 (single v22) (single v23))))))

end ErdosGyarfas.Round7Proof.WidthFour.Forget.Positive
