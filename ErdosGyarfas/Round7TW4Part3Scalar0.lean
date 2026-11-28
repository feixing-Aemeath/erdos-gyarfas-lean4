import ErdosGyarfas.Round7TW4AttachmentChecker

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

private theorem page0 : Clash.Span scalarOK 0 24 := Clash.byPage _ 0 24 (by decide +kernel)

private theorem page24 : Clash.Span scalarOK 24 48 := Clash.byPage _ 24 24 (by decide +kernel)

private theorem page48 : Clash.Span scalarOK 48 72 := Clash.byPage _ 48 24 (by decide +kernel)

private theorem page72 : Clash.Span scalarOK 72 96 := Clash.byPage _ 72 24 (by decide +kernel)

private theorem page96 : Clash.Span scalarOK 96 120 := Clash.byPage _ 96 24 (by decide +kernel)

private theorem page120 : Clash.Span scalarOK 120 144 := Clash.byPage _ 120 24 (by decide +kernel)

private theorem page144 : Clash.Span scalarOK 144 168 := Clash.byPage _ 144 24 (by decide +kernel)

private theorem page168 : Clash.Span scalarOK 168 192 := Clash.byPage _ 168 24 (by decide +kernel)

private theorem page192 : Clash.Span scalarOK 192 216 := Clash.byPage _ 192 24 (by decide +kernel)

private theorem page216 : Clash.Span scalarOK 216 240 := Clash.byPage _ 216 24 (by decide +kernel)

private theorem page240 : Clash.Span scalarOK 240 264 := Clash.byPage _ 240 24 (by decide +kernel)

private theorem page264 : Clash.Span scalarOK 264 288 := Clash.byPage _ 264 24 (by decide +kernel)

private theorem page288 : Clash.Span scalarOK 288 312 := Clash.byPage _ 288 24 (by decide +kernel)

private theorem page312 : Clash.Span scalarOK 312 336 := Clash.byPage _ 312 24 (by decide +kernel)

private theorem page336 : Clash.Span scalarOK 336 360 := Clash.byPage _ 336 24 (by decide +kernel)

private theorem page360 : Clash.Span scalarOK 360 384 := Clash.byPage _ 360 24 (by decide +kernel)

private theorem page384 : Clash.Span scalarOK 384 408 := Clash.byPage _ 384 24 (by decide +kernel)

private theorem page408 : Clash.Span scalarOK 408 432 := Clash.byPage _ 408 24 (by decide +kernel)

private theorem page432 : Clash.Span scalarOK 432 456 := Clash.byPage _ 432 24 (by decide +kernel)

private theorem page456 : Clash.Span scalarOK 456 480 := Clash.byPage _ 456 24 (by decide +kernel)

private theorem page480 : Clash.Span scalarOK 480 504 := Clash.byPage _ 480 24 (by decide +kernel)

private theorem page504 : Clash.Span scalarOK 504 528 := Clash.byPage _ 504 24 (by decide +kernel)

private theorem page528 : Clash.Span scalarOK 528 552 := Clash.byPage _ 528 24 (by decide +kernel)

private theorem page552 : Clash.Span scalarOK 552 576 := Clash.byPage _ 552 24 (by decide +kernel)

private theorem page576 : Clash.Span scalarOK 576 600 := Clash.byPage _ 576 24 (by decide +kernel)

private theorem page600 : Clash.Span scalarOK 600 624 := Clash.byPage _ 600 24 (by decide +kernel)

private theorem page624 : Clash.Span scalarOK 624 648 := Clash.byPage _ 624 24 (by decide +kernel)

private theorem page648 : Clash.Span scalarOK 648 672 := Clash.byPage _ 648 24 (by decide +kernel)

private theorem page672 : Clash.Span scalarOK 672 696 := Clash.byPage _ 672 24 (by decide +kernel)

private theorem page696 : Clash.Span scalarOK 696 720 := Clash.byPage _ 696 24 (by decide +kernel)

private theorem page720 : Clash.Span scalarOK 720 744 := Clash.byPage _ 720 24 (by decide +kernel)

private theorem page744 : Clash.Span scalarOK 744 768 := Clash.byPage _ 744 24 (by decide +kernel)

private theorem page768 : Clash.Span scalarOK 768 792 := Clash.byPage _ 768 24 (by decide +kernel)

private theorem page792 : Clash.Span scalarOK 792 816 := Clash.byPage _ 792 24 (by decide +kernel)

private theorem page816 : Clash.Span scalarOK 816 840 := Clash.byPage _ 816 24 (by decide +kernel)

private theorem page840 : Clash.Span scalarOK 840 864 := Clash.byPage _ 840 24 (by decide +kernel)

private theorem page864 : Clash.Span scalarOK 864 888 := Clash.byPage _ 864 24 (by decide +kernel)

private theorem page888 : Clash.Span scalarOK 888 912 := Clash.byPage _ 888 24 (by decide +kernel)

private theorem page912 : Clash.Span scalarOK 912 936 := Clash.byPage _ 912 24 (by decide +kernel)

private theorem page936 : Clash.Span scalarOK 936 960 := Clash.byPage _ 936 24 (by decide +kernel)

theorem scalarOKRange0 : Clash.Span scalarOK 0 960 :=
  (Clash.splitPage 480 (Clash.splitPage 240 (Clash.splitPage 120 (Clash.splitPage 48 (Clash.splitPage 24 page0 page24) (Clash.splitPage 72 page48 (Clash.splitPage 96 page72 page96))) (Clash.splitPage 168 (Clash.splitPage 144 page120 page144) (Clash.splitPage 192 page168 (Clash.splitPage 216 page192 page216)))) (Clash.splitPage 360 (Clash.splitPage 288 (Clash.splitPage 264 page240 page264) (Clash.splitPage 312 page288 (Clash.splitPage 336 page312 page336))) (Clash.splitPage 408 (Clash.splitPage 384 page360 page384) (Clash.splitPage 432 page408 (Clash.splitPage 456 page432 page456))))) (Clash.splitPage 720 (Clash.splitPage 600 (Clash.splitPage 528 (Clash.splitPage 504 page480 page504) (Clash.splitPage 552 page528 (Clash.splitPage 576 page552 page576))) (Clash.splitPage 648 (Clash.splitPage 624 page600 page624) (Clash.splitPage 672 page648 (Clash.splitPage 696 page672 page696)))) (Clash.splitPage 840 (Clash.splitPage 768 (Clash.splitPage 744 page720 page744) (Clash.splitPage 792 page768 (Clash.splitPage 816 page792 page816))) (Clash.splitPage 888 (Clash.splitPage 864 page840 page864) (Clash.splitPage 912 page888 (Clash.splitPage 936 page912 page936))))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
