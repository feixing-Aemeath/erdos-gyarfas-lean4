import ErdosGyarfas.Round7TW4AttachmentChecker

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

private theorem page12288 : Clash.Span sourceCheck 12288 12312 := Clash.byPage _ 12288 24 (by decide +kernel)

private theorem page12312 : Clash.Span sourceCheck 12312 12336 := Clash.byPage _ 12312 24 (by decide +kernel)

private theorem page12336 : Clash.Span sourceCheck 12336 12360 := Clash.byPage _ 12336 24 (by decide +kernel)

private theorem page12360 : Clash.Span sourceCheck 12360 12384 := Clash.byPage _ 12360 24 (by decide +kernel)

private theorem page12384 : Clash.Span sourceCheck 12384 12408 := Clash.byPage _ 12384 24 (by decide +kernel)

private theorem page12408 : Clash.Span sourceCheck 12408 12432 := Clash.byPage _ 12408 24 (by decide +kernel)

private theorem page12432 : Clash.Span sourceCheck 12432 12456 := Clash.byPage _ 12432 24 (by decide +kernel)

private theorem page12456 : Clash.Span sourceCheck 12456 12480 := Clash.byPage _ 12456 24 (by decide +kernel)

private theorem page12480 : Clash.Span sourceCheck 12480 12504 := Clash.byPage _ 12480 24 (by decide +kernel)

private theorem page12504 : Clash.Span sourceCheck 12504 12528 := Clash.byPage _ 12504 24 (by decide +kernel)

private theorem page12528 : Clash.Span sourceCheck 12528 12552 := Clash.byPage _ 12528 24 (by decide +kernel)

private theorem page12552 : Clash.Span sourceCheck 12552 12576 := Clash.byPage _ 12552 24 (by decide +kernel)

private theorem page12576 : Clash.Span sourceCheck 12576 12600 := Clash.byPage _ 12576 24 (by decide +kernel)

private theorem page12600 : Clash.Span sourceCheck 12600 12624 := Clash.byPage _ 12600 24 (by decide +kernel)

private theorem page12624 : Clash.Span sourceCheck 12624 12648 := Clash.byPage _ 12624 24 (by decide +kernel)

private theorem page12648 : Clash.Span sourceCheck 12648 12672 := Clash.byPage _ 12648 24 (by decide +kernel)

private theorem page12672 : Clash.Span sourceCheck 12672 12696 := Clash.byPage _ 12672 24 (by decide +kernel)

private theorem page12696 : Clash.Span sourceCheck 12696 12720 := Clash.byPage _ 12696 24 (by decide +kernel)

private theorem page12720 : Clash.Span sourceCheck 12720 12744 := Clash.byPage _ 12720 24 (by decide +kernel)

private theorem page12744 : Clash.Span sourceCheck 12744 12768 := Clash.byPage _ 12744 24 (by decide +kernel)

private theorem page12768 : Clash.Span sourceCheck 12768 12792 := Clash.byPage _ 12768 24 (by decide +kernel)

private theorem page12792 : Clash.Span sourceCheck 12792 12816 := Clash.byPage _ 12792 24 (by decide +kernel)

private theorem page12816 : Clash.Span sourceCheck 12816 12840 := Clash.byPage _ 12816 24 (by decide +kernel)

private theorem page12840 : Clash.Span sourceCheck 12840 12864 := Clash.byPage _ 12840 24 (by decide +kernel)

private theorem page12864 : Clash.Span sourceCheck 12864 12888 := Clash.byPage _ 12864 24 (by decide +kernel)

private theorem page12888 : Clash.Span sourceCheck 12888 12912 := Clash.byPage _ 12888 24 (by decide +kernel)

private theorem page12912 : Clash.Span sourceCheck 12912 12936 := Clash.byPage _ 12912 24 (by decide +kernel)

private theorem page12936 : Clash.Span sourceCheck 12936 12960 := Clash.byPage _ 12936 24 (by decide +kernel)

private theorem page12960 : Clash.Span sourceCheck 12960 12984 := Clash.byPage _ 12960 24 (by decide +kernel)

private theorem page12984 : Clash.Span sourceCheck 12984 13008 := Clash.byPage _ 12984 24 (by decide +kernel)

private theorem page13008 : Clash.Span sourceCheck 13008 13032 := Clash.byPage _ 13008 24 (by decide +kernel)

private theorem page13032 : Clash.Span sourceCheck 13032 13056 := Clash.byPage _ 13032 24 (by decide +kernel)

private theorem page13056 : Clash.Span sourceCheck 13056 13080 := Clash.byPage _ 13056 24 (by decide +kernel)

private theorem page13080 : Clash.Span sourceCheck 13080 13104 := Clash.byPage _ 13080 24 (by decide +kernel)

private theorem page13104 : Clash.Span sourceCheck 13104 13128 := Clash.byPage _ 13104 24 (by decide +kernel)

private theorem page13128 : Clash.Span sourceCheck 13128 13152 := Clash.byPage _ 13128 24 (by decide +kernel)

private theorem page13152 : Clash.Span sourceCheck 13152 13176 := Clash.byPage _ 13152 24 (by decide +kernel)

private theorem page13176 : Clash.Span sourceCheck 13176 13200 := Clash.byPage _ 13176 24 (by decide +kernel)

private theorem page13200 : Clash.Span sourceCheck 13200 13224 := Clash.byPage _ 13200 24 (by decide +kernel)

private theorem page13224 : Clash.Span sourceCheck 13224 13248 := Clash.byPage _ 13224 24 (by decide +kernel)

private theorem page13248 : Clash.Span sourceCheck 13248 13272 := Clash.byPage _ 13248 24 (by decide +kernel)

private theorem page13272 : Clash.Span sourceCheck 13272 13296 := Clash.byPage _ 13272 24 (by decide +kernel)

private theorem page13296 : Clash.Span sourceCheck 13296 13320 := Clash.byPage _ 13296 24 (by decide +kernel)

theorem sourceCheckRange12288 : Clash.Span sourceCheck 12288 13320 :=
  (Clash.splitPage 12792 (Clash.splitPage 12528 (Clash.splitPage 12408 (Clash.splitPage 12336 (Clash.splitPage 12312 page12288 page12312) (Clash.splitPage 12360 page12336 (Clash.splitPage 12384 page12360 page12384))) (Clash.splitPage 12456 (Clash.splitPage 12432 page12408 page12432) (Clash.splitPage 12480 page12456 (Clash.splitPage 12504 page12480 page12504)))) (Clash.splitPage 12648 (Clash.splitPage 12576 (Clash.splitPage 12552 page12528 page12552) (Clash.splitPage 12600 page12576 (Clash.splitPage 12624 page12600 page12624))) (Clash.splitPage 12720 (Clash.splitPage 12672 page12648 (Clash.splitPage 12696 page12672 page12696)) (Clash.splitPage 12744 page12720 (Clash.splitPage 12768 page12744 page12768))))) (Clash.splitPage 13056 (Clash.splitPage 12912 (Clash.splitPage 12840 (Clash.splitPage 12816 page12792 page12816) (Clash.splitPage 12864 page12840 (Clash.splitPage 12888 page12864 page12888))) (Clash.splitPage 12984 (Clash.splitPage 12936 page12912 (Clash.splitPage 12960 page12936 page12960)) (Clash.splitPage 13008 page12984 (Clash.splitPage 13032 page13008 page13032)))) (Clash.splitPage 13176 (Clash.splitPage 13104 (Clash.splitPage 13080 page13056 page13080) (Clash.splitPage 13128 page13104 (Clash.splitPage 13152 page13128 page13152))) (Clash.splitPage 13248 (Clash.splitPage 13200 page13176 (Clash.splitPage 13224 page13200 page13224)) (Clash.splitPage 13272 page13248 (Clash.splitPage 13296 page13272 page13296))))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
