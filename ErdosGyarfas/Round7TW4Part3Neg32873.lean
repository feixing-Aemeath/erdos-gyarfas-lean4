import ErdosGyarfas.Round7TW4AttachmentData

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open FullCatalogue Renaming Decomposition

private theorem page32873 : Clash.Span negativeCheck 32873 32897 := Clash.byPage _ 32873 24 (by decide +kernel)

private theorem page32897 : Clash.Span negativeCheck 32897 32921 := Clash.byPage _ 32897 24 (by decide +kernel)

private theorem page32921 : Clash.Span negativeCheck 32921 32945 := Clash.byPage _ 32921 24 (by decide +kernel)

private theorem page32945 : Clash.Span negativeCheck 32945 32969 := Clash.byPage _ 32945 24 (by decide +kernel)

private theorem page32969 : Clash.Span negativeCheck 32969 32993 := Clash.byPage _ 32969 24 (by decide +kernel)

private theorem page32993 : Clash.Span negativeCheck 32993 33017 := Clash.byPage _ 32993 24 (by decide +kernel)

private theorem page33017 : Clash.Span negativeCheck 33017 33041 := Clash.byPage _ 33017 24 (by decide +kernel)

private theorem page33041 : Clash.Span negativeCheck 33041 33065 := Clash.byPage _ 33041 24 (by decide +kernel)

private theorem page33065 : Clash.Span negativeCheck 33065 33089 := Clash.byPage _ 33065 24 (by decide +kernel)

private theorem page33089 : Clash.Span negativeCheck 33089 33113 := Clash.byPage _ 33089 24 (by decide +kernel)

private theorem page33113 : Clash.Span negativeCheck 33113 33137 := Clash.byPage _ 33113 24 (by decide +kernel)

private theorem page33137 : Clash.Span negativeCheck 33137 33161 := Clash.byPage _ 33137 24 (by decide +kernel)

private theorem page33161 : Clash.Span negativeCheck 33161 33185 := Clash.byPage _ 33161 24 (by decide +kernel)

private theorem page33185 : Clash.Span negativeCheck 33185 33209 := Clash.byPage _ 33185 24 (by decide +kernel)

private theorem page33209 : Clash.Span negativeCheck 33209 33233 := Clash.byPage _ 33209 24 (by decide +kernel)

private theorem page33233 : Clash.Span negativeCheck 33233 33257 := Clash.byPage _ 33233 24 (by decide +kernel)

private theorem page33257 : Clash.Span negativeCheck 33257 33281 := Clash.byPage _ 33257 24 (by decide +kernel)

private theorem page33281 : Clash.Span negativeCheck 33281 33305 := Clash.byPage _ 33281 24 (by decide +kernel)

private theorem page33305 : Clash.Span negativeCheck 33305 33308 := Clash.byPage _ 33305 3 (by decide +kernel)

theorem negativeChecked32873 : Clash.Span negativeCheck 32873 33308 :=
  (Clash.splitPage 33089 (Clash.splitPage 32969 (Clash.splitPage 32921 (Clash.splitPage 32897 page32873 page32897) (Clash.splitPage 32945 page32921 page32945)) (Clash.splitPage 33017 (Clash.splitPage 32993 page32969 page32993) (Clash.splitPage 33041 page33017 (Clash.splitPage 33065 page33041 page33065)))) (Clash.splitPage 33209 (Clash.splitPage 33137 (Clash.splitPage 33113 page33089 page33113) (Clash.splitPage 33161 page33137 (Clash.splitPage 33185 page33161 page33185))) (Clash.splitPage 33257 (Clash.splitPage 33233 page33209 page33233) (Clash.splitPage 33281 page33257 (Clash.splitPage 33305 page33281 page33305)))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
