import ErdosGyarfas.Round7TW4AttachmentChecker

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

private theorem page0 : Clash.Span degreeOK 0 24 := Clash.byPage _ 0 24 (by decide +kernel)

private theorem page24 : Clash.Span degreeOK 24 48 := Clash.byPage _ 24 24 (by decide +kernel)

private theorem page48 : Clash.Span degreeOK 48 72 := Clash.byPage _ 48 24 (by decide +kernel)

private theorem page72 : Clash.Span degreeOK 72 96 := Clash.byPage _ 72 24 (by decide +kernel)

private theorem page96 : Clash.Span degreeOK 96 120 := Clash.byPage _ 96 24 (by decide +kernel)

private theorem page120 : Clash.Span degreeOK 120 144 := Clash.byPage _ 120 24 (by decide +kernel)

private theorem page144 : Clash.Span degreeOK 144 168 := Clash.byPage _ 144 24 (by decide +kernel)

private theorem page168 : Clash.Span degreeOK 168 192 := Clash.byPage _ 168 24 (by decide +kernel)

private theorem page192 : Clash.Span degreeOK 192 216 := Clash.byPage _ 192 24 (by decide +kernel)

private theorem page216 : Clash.Span degreeOK 216 240 := Clash.byPage _ 216 24 (by decide +kernel)

private theorem page240 : Clash.Span degreeOK 240 264 := Clash.byPage _ 240 24 (by decide +kernel)

private theorem page264 : Clash.Span degreeOK 264 288 := Clash.byPage _ 264 24 (by decide +kernel)

private theorem page288 : Clash.Span degreeOK 288 312 := Clash.byPage _ 288 24 (by decide +kernel)

private theorem page312 : Clash.Span degreeOK 312 336 := Clash.byPage _ 312 24 (by decide +kernel)

private theorem page336 : Clash.Span degreeOK 336 360 := Clash.byPage _ 336 24 (by decide +kernel)

private theorem page360 : Clash.Span degreeOK 360 384 := Clash.byPage _ 360 24 (by decide +kernel)

theorem degreeOKRange0 : Clash.Span degreeOK 0 384 :=
  (Clash.splitPage 192 (Clash.splitPage 96 (Clash.splitPage 48 (Clash.splitPage 24 page0 page24) (Clash.splitPage 72 page48 page72)) (Clash.splitPage 144 (Clash.splitPage 120 page96 page120) (Clash.splitPage 168 page144 page168))) (Clash.splitPage 288 (Clash.splitPage 240 (Clash.splitPage 216 page192 page216) (Clash.splitPage 264 page240 page264)) (Clash.splitPage 336 (Clash.splitPage 312 page288 page312) (Clash.splitPage 360 page336 page360))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
