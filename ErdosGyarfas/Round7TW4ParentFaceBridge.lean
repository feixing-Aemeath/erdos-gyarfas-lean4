import ErdosGyarfas.Round7TW4ClashFaces
import ErdosGyarfas.Round7TW4AttachmentTransfer
import ErdosGyarfas.Round7TW4PartParent0
import ErdosGyarfas.Round7TW4PartParent10400
import ErdosGyarfas.Round7TW4PartParent18400

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash.ParentFaces

open FullCatalogue RootCatalogue Decomposition Renaming Trace Attachment

private def layoutCheck (i : Nat) : Bool :=
  let f : Fin 5 := ⟨(i/648)%5,Nat.mod_lt _ (by decide)⟩
  let p : Fin 24 := ⟨(i/27)%24,Nat.mod_lt _ (by decide)⟩
  let h : Fin 27 := ⟨i%27,Nat.mod_lt _ (by decide)⟩
  ((slots f p >>> (7*(index p h).val))%128)==(onFace f h).val
private theorem layoutAll_0 : Span layoutCheck 0 24 := byPage _ 0 24 (by decide +kernel)
private theorem layoutAll_24 : Span layoutCheck 24 48 := byPage _ 24 24 (by decide +kernel)
private theorem layoutAll_48 : Span layoutCheck 48 72 := byPage _ 48 24 (by decide +kernel)
private theorem layoutAll_72 : Span layoutCheck 72 96 := byPage _ 72 24 (by decide +kernel)
private theorem layoutAll_96 : Span layoutCheck 96 120 := byPage _ 96 24 (by decide +kernel)
private theorem layoutAll_120 : Span layoutCheck 120 144 := byPage _ 120 24 (by decide +kernel)
private theorem layoutAll_144 : Span layoutCheck 144 168 := byPage _ 144 24 (by decide +kernel)
private theorem layoutAll_168 : Span layoutCheck 168 192 := byPage _ 168 24 (by decide +kernel)
private theorem layoutAll_192 : Span layoutCheck 192 216 := byPage _ 192 24 (by decide +kernel)
private theorem layoutAll_216 : Span layoutCheck 216 240 := byPage _ 216 24 (by decide +kernel)
private theorem layoutAll_240 : Span layoutCheck 240 264 := byPage _ 240 24 (by decide +kernel)
private theorem layoutAll_264 : Span layoutCheck 264 288 := byPage _ 264 24 (by decide +kernel)
private theorem layoutAll_288 : Span layoutCheck 288 312 := byPage _ 288 24 (by decide +kernel)
private theorem layoutAll_312 : Span layoutCheck 312 336 := byPage _ 312 24 (by decide +kernel)
private theorem layoutAll_336 : Span layoutCheck 336 360 := byPage _ 336 24 (by decide +kernel)
private theorem layoutAll_360 : Span layoutCheck 360 384 := byPage _ 360 24 (by decide +kernel)
private theorem layoutAll_384 : Span layoutCheck 384 408 := byPage _ 384 24 (by decide +kernel)
private theorem layoutAll_408 : Span layoutCheck 408 432 := byPage _ 408 24 (by decide +kernel)
private theorem layoutAll_432 : Span layoutCheck 432 456 := byPage _ 432 24 (by decide +kernel)
private theorem layoutAll_456 : Span layoutCheck 456 480 := byPage _ 456 24 (by decide +kernel)
private theorem layoutAll_480 : Span layoutCheck 480 504 := byPage _ 480 24 (by decide +kernel)
private theorem layoutAll_504 : Span layoutCheck 504 528 := byPage _ 504 24 (by decide +kernel)
private theorem layoutAll_528 : Span layoutCheck 528 552 := byPage _ 528 24 (by decide +kernel)
private theorem layoutAll_552 : Span layoutCheck 552 576 := byPage _ 552 24 (by decide +kernel)
private theorem layoutAll_576 : Span layoutCheck 576 600 := byPage _ 576 24 (by decide +kernel)
private theorem layoutAll_600 : Span layoutCheck 600 624 := byPage _ 600 24 (by decide +kernel)
private theorem layoutAll_624 : Span layoutCheck 624 648 := byPage _ 624 24 (by decide +kernel)
private theorem layoutAll_648 : Span layoutCheck 648 672 := byPage _ 648 24 (by decide +kernel)
private theorem layoutAll_672 : Span layoutCheck 672 696 := byPage _ 672 24 (by decide +kernel)
private theorem layoutAll_696 : Span layoutCheck 696 720 := byPage _ 696 24 (by decide +kernel)
private theorem layoutAll_720 : Span layoutCheck 720 744 := byPage _ 720 24 (by decide +kernel)
private theorem layoutAll_744 : Span layoutCheck 744 768 := byPage _ 744 24 (by decide +kernel)
private theorem layoutAll_768 : Span layoutCheck 768 792 := byPage _ 768 24 (by decide +kernel)
private theorem layoutAll_792 : Span layoutCheck 792 816 := byPage _ 792 24 (by decide +kernel)
private theorem layoutAll_816 : Span layoutCheck 816 840 := byPage _ 816 24 (by decide +kernel)
private theorem layoutAll_840 : Span layoutCheck 840 864 := byPage _ 840 24 (by decide +kernel)
private theorem layoutAll_864 : Span layoutCheck 864 888 := byPage _ 864 24 (by decide +kernel)
private theorem layoutAll_888 : Span layoutCheck 888 912 := byPage _ 888 24 (by decide +kernel)
private theorem layoutAll_912 : Span layoutCheck 912 936 := byPage _ 912 24 (by decide +kernel)
private theorem layoutAll_936 : Span layoutCheck 936 960 := byPage _ 936 24 (by decide +kernel)
private theorem layoutAll_960 : Span layoutCheck 960 984 := byPage _ 960 24 (by decide +kernel)
private theorem layoutAll_984 : Span layoutCheck 984 1008 := byPage _ 984 24 (by decide +kernel)
private theorem layoutAll_1008 : Span layoutCheck 1008 1032 := byPage _ 1008 24 (by decide +kernel)
private theorem layoutAll_1032 : Span layoutCheck 1032 1056 := byPage _ 1032 24 (by decide +kernel)
private theorem layoutAll_1056 : Span layoutCheck 1056 1080 := byPage _ 1056 24 (by decide +kernel)
private theorem layoutAll_1080 : Span layoutCheck 1080 1104 := byPage _ 1080 24 (by decide +kernel)
private theorem layoutAll_1104 : Span layoutCheck 1104 1128 := byPage _ 1104 24 (by decide +kernel)
private theorem layoutAll_1128 : Span layoutCheck 1128 1152 := byPage _ 1128 24 (by decide +kernel)
private theorem layoutAll_1152 : Span layoutCheck 1152 1176 := byPage _ 1152 24 (by decide +kernel)
private theorem layoutAll_1176 : Span layoutCheck 1176 1200 := byPage _ 1176 24 (by decide +kernel)
private theorem layoutAll_1200 : Span layoutCheck 1200 1224 := byPage _ 1200 24 (by decide +kernel)
private theorem layoutAll_1224 : Span layoutCheck 1224 1248 := byPage _ 1224 24 (by decide +kernel)
private theorem layoutAll_1248 : Span layoutCheck 1248 1272 := byPage _ 1248 24 (by decide +kernel)
private theorem layoutAll_1272 : Span layoutCheck 1272 1296 := byPage _ 1272 24 (by decide +kernel)
private theorem layoutAll_1296 : Span layoutCheck 1296 1320 := byPage _ 1296 24 (by decide +kernel)
private theorem layoutAll_1320 : Span layoutCheck 1320 1344 := byPage _ 1320 24 (by decide +kernel)
private theorem layoutAll_1344 : Span layoutCheck 1344 1368 := byPage _ 1344 24 (by decide +kernel)
private theorem layoutAll_1368 : Span layoutCheck 1368 1392 := byPage _ 1368 24 (by decide +kernel)
private theorem layoutAll_1392 : Span layoutCheck 1392 1416 := byPage _ 1392 24 (by decide +kernel)
private theorem layoutAll_1416 : Span layoutCheck 1416 1440 := byPage _ 1416 24 (by decide +kernel)
private theorem layoutAll_1440 : Span layoutCheck 1440 1464 := byPage _ 1440 24 (by decide +kernel)
private theorem layoutAll_1464 : Span layoutCheck 1464 1488 := byPage _ 1464 24 (by decide +kernel)
private theorem layoutAll_1488 : Span layoutCheck 1488 1512 := byPage _ 1488 24 (by decide +kernel)
private theorem layoutAll_1512 : Span layoutCheck 1512 1536 := byPage _ 1512 24 (by decide +kernel)
private theorem layoutAll_1536 : Span layoutCheck 1536 1560 := byPage _ 1536 24 (by decide +kernel)
private theorem layoutAll_1560 : Span layoutCheck 1560 1584 := byPage _ 1560 24 (by decide +kernel)
private theorem layoutAll_1584 : Span layoutCheck 1584 1608 := byPage _ 1584 24 (by decide +kernel)
private theorem layoutAll_1608 : Span layoutCheck 1608 1632 := byPage _ 1608 24 (by decide +kernel)
private theorem layoutAll_1632 : Span layoutCheck 1632 1656 := byPage _ 1632 24 (by decide +kernel)
private theorem layoutAll_1656 : Span layoutCheck 1656 1680 := byPage _ 1656 24 (by decide +kernel)
private theorem layoutAll_1680 : Span layoutCheck 1680 1704 := byPage _ 1680 24 (by decide +kernel)
private theorem layoutAll_1704 : Span layoutCheck 1704 1728 := byPage _ 1704 24 (by decide +kernel)
private theorem layoutAll_1728 : Span layoutCheck 1728 1752 := byPage _ 1728 24 (by decide +kernel)
private theorem layoutAll_1752 : Span layoutCheck 1752 1776 := byPage _ 1752 24 (by decide +kernel)
private theorem layoutAll_1776 : Span layoutCheck 1776 1800 := byPage _ 1776 24 (by decide +kernel)
private theorem layoutAll_1800 : Span layoutCheck 1800 1824 := byPage _ 1800 24 (by decide +kernel)
private theorem layoutAll_1824 : Span layoutCheck 1824 1848 := byPage _ 1824 24 (by decide +kernel)
private theorem layoutAll_1848 : Span layoutCheck 1848 1872 := byPage _ 1848 24 (by decide +kernel)
private theorem layoutAll_1872 : Span layoutCheck 1872 1896 := byPage _ 1872 24 (by decide +kernel)
private theorem layoutAll_1896 : Span layoutCheck 1896 1920 := byPage _ 1896 24 (by decide +kernel)
private theorem layoutAll_1920 : Span layoutCheck 1920 1944 := byPage _ 1920 24 (by decide +kernel)
private theorem layoutAll_1944 : Span layoutCheck 1944 1968 := byPage _ 1944 24 (by decide +kernel)
private theorem layoutAll_1968 : Span layoutCheck 1968 1992 := byPage _ 1968 24 (by decide +kernel)
private theorem layoutAll_1992 : Span layoutCheck 1992 2016 := byPage _ 1992 24 (by decide +kernel)
private theorem layoutAll_2016 : Span layoutCheck 2016 2040 := byPage _ 2016 24 (by decide +kernel)
private theorem layoutAll_2040 : Span layoutCheck 2040 2064 := byPage _ 2040 24 (by decide +kernel)
private theorem layoutAll_2064 : Span layoutCheck 2064 2088 := byPage _ 2064 24 (by decide +kernel)
private theorem layoutAll_2088 : Span layoutCheck 2088 2112 := byPage _ 2088 24 (by decide +kernel)
private theorem layoutAll_2112 : Span layoutCheck 2112 2136 := byPage _ 2112 24 (by decide +kernel)
private theorem layoutAll_2136 : Span layoutCheck 2136 2160 := byPage _ 2136 24 (by decide +kernel)
private theorem layoutAll_2160 : Span layoutCheck 2160 2184 := byPage _ 2160 24 (by decide +kernel)
private theorem layoutAll_2184 : Span layoutCheck 2184 2208 := byPage _ 2184 24 (by decide +kernel)
private theorem layoutAll_2208 : Span layoutCheck 2208 2232 := byPage _ 2208 24 (by decide +kernel)
private theorem layoutAll_2232 : Span layoutCheck 2232 2256 := byPage _ 2232 24 (by decide +kernel)
private theorem layoutAll_2256 : Span layoutCheck 2256 2280 := byPage _ 2256 24 (by decide +kernel)
private theorem layoutAll_2280 : Span layoutCheck 2280 2304 := byPage _ 2280 24 (by decide +kernel)
private theorem layoutAll_2304 : Span layoutCheck 2304 2328 := byPage _ 2304 24 (by decide +kernel)
private theorem layoutAll_2328 : Span layoutCheck 2328 2352 := byPage _ 2328 24 (by decide +kernel)
private theorem layoutAll_2352 : Span layoutCheck 2352 2376 := byPage _ 2352 24 (by decide +kernel)
private theorem layoutAll_2376 : Span layoutCheck 2376 2400 := byPage _ 2376 24 (by decide +kernel)
private theorem layoutAll_2400 : Span layoutCheck 2400 2424 := byPage _ 2400 24 (by decide +kernel)
private theorem layoutAll_2424 : Span layoutCheck 2424 2448 := byPage _ 2424 24 (by decide +kernel)
private theorem layoutAll_2448 : Span layoutCheck 2448 2472 := byPage _ 2448 24 (by decide +kernel)
private theorem layoutAll_2472 : Span layoutCheck 2472 2496 := byPage _ 2472 24 (by decide +kernel)
private theorem layoutAll_2496 : Span layoutCheck 2496 2520 := byPage _ 2496 24 (by decide +kernel)
private theorem layoutAll_2520 : Span layoutCheck 2520 2544 := byPage _ 2520 24 (by decide +kernel)
private theorem layoutAll_2544 : Span layoutCheck 2544 2568 := byPage _ 2544 24 (by decide +kernel)
private theorem layoutAll_2568 : Span layoutCheck 2568 2592 := byPage _ 2568 24 (by decide +kernel)
private theorem layoutAll_2592 : Span layoutCheck 2592 2616 := byPage _ 2592 24 (by decide +kernel)
private theorem layoutAll_2616 : Span layoutCheck 2616 2640 := byPage _ 2616 24 (by decide +kernel)
private theorem layoutAll_2640 : Span layoutCheck 2640 2664 := byPage _ 2640 24 (by decide +kernel)
private theorem layoutAll_2664 : Span layoutCheck 2664 2688 := byPage _ 2664 24 (by decide +kernel)
private theorem layoutAll_2688 : Span layoutCheck 2688 2712 := byPage _ 2688 24 (by decide +kernel)
private theorem layoutAll_2712 : Span layoutCheck 2712 2736 := byPage _ 2712 24 (by decide +kernel)
private theorem layoutAll_2736 : Span layoutCheck 2736 2760 := byPage _ 2736 24 (by decide +kernel)
private theorem layoutAll_2760 : Span layoutCheck 2760 2784 := byPage _ 2760 24 (by decide +kernel)
private theorem layoutAll_2784 : Span layoutCheck 2784 2808 := byPage _ 2784 24 (by decide +kernel)
private theorem layoutAll_2808 : Span layoutCheck 2808 2832 := byPage _ 2808 24 (by decide +kernel)
private theorem layoutAll_2832 : Span layoutCheck 2832 2856 := byPage _ 2832 24 (by decide +kernel)
private theorem layoutAll_2856 : Span layoutCheck 2856 2880 := byPage _ 2856 24 (by decide +kernel)
private theorem layoutAll_2880 : Span layoutCheck 2880 2904 := byPage _ 2880 24 (by decide +kernel)
private theorem layoutAll_2904 : Span layoutCheck 2904 2928 := byPage _ 2904 24 (by decide +kernel)
private theorem layoutAll_2928 : Span layoutCheck 2928 2952 := byPage _ 2928 24 (by decide +kernel)
private theorem layoutAll_2952 : Span layoutCheck 2952 2976 := byPage _ 2952 24 (by decide +kernel)
private theorem layoutAll_2976 : Span layoutCheck 2976 3000 := byPage _ 2976 24 (by decide +kernel)
private theorem layoutAll_3000 : Span layoutCheck 3000 3024 := byPage _ 3000 24 (by decide +kernel)
private theorem layoutAll_3024 : Span layoutCheck 3024 3048 := byPage _ 3024 24 (by decide +kernel)
private theorem layoutAll_3048 : Span layoutCheck 3048 3072 := byPage _ 3048 24 (by decide +kernel)
private theorem layoutAll_3072 : Span layoutCheck 3072 3096 := byPage _ 3072 24 (by decide +kernel)
private theorem layoutAll_3096 : Span layoutCheck 3096 3120 := byPage _ 3096 24 (by decide +kernel)
private theorem layoutAll_3120 : Span layoutCheck 3120 3144 := byPage _ 3120 24 (by decide +kernel)
private theorem layoutAll_3144 : Span layoutCheck 3144 3168 := byPage _ 3144 24 (by decide +kernel)
private theorem layoutAll_3168 : Span layoutCheck 3168 3192 := byPage _ 3168 24 (by decide +kernel)
private theorem layoutAll_3192 : Span layoutCheck 3192 3216 := byPage _ 3192 24 (by decide +kernel)
private theorem layoutAll_3216 : Span layoutCheck 3216 3240 := byPage _ 3216 24 (by decide +kernel)
theorem layoutAll : Span layoutCheck 0 3240 := (splitPage 1608 (splitPage 792 (splitPage 384 (splitPage 192 (splitPage 96 (splitPage 48 (splitPage 24 layoutAll_0 layoutAll_24) (splitPage 72 layoutAll_48 layoutAll_72)) (splitPage 144 (splitPage 120 layoutAll_96 layoutAll_120) (splitPage 168 layoutAll_144 layoutAll_168))) (splitPage 288 (splitPage 240 (splitPage 216 layoutAll_192 layoutAll_216) (splitPage 264 layoutAll_240 layoutAll_264)) (splitPage 336 (splitPage 312 layoutAll_288 layoutAll_312) (splitPage 360 layoutAll_336 layoutAll_360)))) (splitPage 576 (splitPage 480 (splitPage 432 (splitPage 408 layoutAll_384 layoutAll_408) (splitPage 456 layoutAll_432 layoutAll_456)) (splitPage 528 (splitPage 504 layoutAll_480 layoutAll_504) (splitPage 552 layoutAll_528 layoutAll_552))) (splitPage 672 (splitPage 624 (splitPage 600 layoutAll_576 layoutAll_600) (splitPage 648 layoutAll_624 layoutAll_648)) (splitPage 720 (splitPage 696 layoutAll_672 layoutAll_696) (splitPage 744 layoutAll_720 (splitPage 768 layoutAll_744 layoutAll_768)))))) (splitPage 1200 (splitPage 984 (splitPage 888 (splitPage 840 (splitPage 816 layoutAll_792 layoutAll_816) (splitPage 864 layoutAll_840 layoutAll_864)) (splitPage 936 (splitPage 912 layoutAll_888 layoutAll_912) (splitPage 960 layoutAll_936 layoutAll_960))) (splitPage 1080 (splitPage 1032 (splitPage 1008 layoutAll_984 layoutAll_1008) (splitPage 1056 layoutAll_1032 layoutAll_1056)) (splitPage 1128 (splitPage 1104 layoutAll_1080 layoutAll_1104) (splitPage 1152 layoutAll_1128 (splitPage 1176 layoutAll_1152 layoutAll_1176))))) (splitPage 1392 (splitPage 1296 (splitPage 1248 (splitPage 1224 layoutAll_1200 layoutAll_1224) (splitPage 1272 layoutAll_1248 layoutAll_1272)) (splitPage 1344 (splitPage 1320 layoutAll_1296 layoutAll_1320) (splitPage 1368 layoutAll_1344 layoutAll_1368))) (splitPage 1488 (splitPage 1440 (splitPage 1416 layoutAll_1392 layoutAll_1416) (splitPage 1464 layoutAll_1440 layoutAll_1464)) (splitPage 1536 (splitPage 1512 layoutAll_1488 layoutAll_1512) (splitPage 1560 layoutAll_1536 (splitPage 1584 layoutAll_1560 layoutAll_1584))))))) (splitPage 2424 (splitPage 2016 (splitPage 1800 (splitPage 1704 (splitPage 1656 (splitPage 1632 layoutAll_1608 layoutAll_1632) (splitPage 1680 layoutAll_1656 layoutAll_1680)) (splitPage 1752 (splitPage 1728 layoutAll_1704 layoutAll_1728) (splitPage 1776 layoutAll_1752 layoutAll_1776))) (splitPage 1896 (splitPage 1848 (splitPage 1824 layoutAll_1800 layoutAll_1824) (splitPage 1872 layoutAll_1848 layoutAll_1872)) (splitPage 1944 (splitPage 1920 layoutAll_1896 layoutAll_1920) (splitPage 1968 layoutAll_1944 (splitPage 1992 layoutAll_1968 layoutAll_1992))))) (splitPage 2208 (splitPage 2112 (splitPage 2064 (splitPage 2040 layoutAll_2016 layoutAll_2040) (splitPage 2088 layoutAll_2064 layoutAll_2088)) (splitPage 2160 (splitPage 2136 layoutAll_2112 layoutAll_2136) (splitPage 2184 layoutAll_2160 layoutAll_2184))) (splitPage 2304 (splitPage 2256 (splitPage 2232 layoutAll_2208 layoutAll_2232) (splitPage 2280 layoutAll_2256 layoutAll_2280)) (splitPage 2352 (splitPage 2328 layoutAll_2304 layoutAll_2328) (splitPage 2376 layoutAll_2352 (splitPage 2400 layoutAll_2376 layoutAll_2400)))))) (splitPage 2832 (splitPage 2616 (splitPage 2520 (splitPage 2472 (splitPage 2448 layoutAll_2424 layoutAll_2448) (splitPage 2496 layoutAll_2472 layoutAll_2496)) (splitPage 2568 (splitPage 2544 layoutAll_2520 layoutAll_2544) (splitPage 2592 layoutAll_2568 layoutAll_2592))) (splitPage 2712 (splitPage 2664 (splitPage 2640 layoutAll_2616 layoutAll_2640) (splitPage 2688 layoutAll_2664 layoutAll_2688)) (splitPage 2760 (splitPage 2736 layoutAll_2712 layoutAll_2736) (splitPage 2784 layoutAll_2760 (splitPage 2808 layoutAll_2784 layoutAll_2808))))) (splitPage 3024 (splitPage 2928 (splitPage 2880 (splitPage 2856 layoutAll_2832 layoutAll_2856) (splitPage 2904 layoutAll_2880 layoutAll_2904)) (splitPage 2976 (splitPage 2952 layoutAll_2928 layoutAll_2952) (splitPage 3000 layoutAll_2976 layoutAll_3000))) (splitPage 3120 (splitPage 3072 (splitPage 3048 layoutAll_3024 layoutAll_3048) (splitPage 3096 layoutAll_3072 layoutAll_3096)) (splitPage 3168 (splitPage 3144 layoutAll_3120 layoutAll_3144) (splitPage 3192 layoutAll_3168 (splitPage 3216 layoutAll_3192 layoutAll_3216))))))))

private theorem layout (f : Fin 5) (p : Fin 24) (h : Fin 27) :
    (slots f p >>> (7*(index p h).val))%128=(onFace f h).val := by
  have ok := layoutAll (648*f.val+27*p.val+h.val) (Nat.zero_le _) (by omega)
  have a : ((648*f.val+27*p.val+h.val)/648)%5=f.val := by omega
  have b : ((648*f.val+27*p.val+h.val)/27)%24=p.val := by omega
  have c : (648*f.val+27*p.val+h.val)%27=h.val := by omega
  simpa only [layoutCheck,a,b,c,Fin.eta,beq_iff_eq] using ok

private theorem allInputs (i : Nat) (hi : i<26328) : activeCell i=true := by
  by_cases cut0 : i<10400
  · have ok := portion0 (i-0) (Nat.zero_le _) (by omega)
    change activeCell (0+(i-0))=true at ok
    exact (show 0+(i-0)=i by omega) ▸ ok
  by_cases cut10400 : i<18400
  · have ok := portion10400 (i-10400) (Nat.zero_le _) (by omega)
    change activeCell (10400+(i-10400))=true at ok
    exact (show 10400+(i-10400)=i by omega) ▸ ok
  have ok := portion18400 (i-18400) (Nat.zero_le _) (by omega)
  change activeCell (18400+(i-18400))=true at ok
  exact (show 18400+(i-18400)=i by omega) ▸ ok

/-- All the paths of an occupied child persist in the bag realized by the parent. -/
theorem child_path_bit (t : Fin 8777) (f : Fin 5) (nz : t.val≠0) (free : t.val<8776)
    (bound : f.val<occupied t.val) (h : Fin 27) (l : Nat) (small : l<32)
    (bit : ((oriented (tupleChild t.val f.val)).mask h).testBit l=true) :
    ((profile t).mask (onFace f h)).testBit l=true := by
  have j3 : f.val<3 := by unfold occupied at bound; split at bound <;> (try split at bound) <;> omega
  have got := supplies nz j3 bound (allInputs _ (by omega)) h l small bit
  rw [layout] at got
  exact (Nat.testBit_or ..).trans (Bool.or_eq_true_iff.mpr (.inl got))

/-- Incompatible faces force an actual cycle between the parent and the new child. -/
theorem compatible_or_cycle {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (t : Fin 8777) (f : Fin 5) (b : Fin 30638) (nz : t.val≠0)
    (free : t.val<8776) (unoccupied : occupied t.val≤f.val)
    (parent : Realizes H C I shape5 (profile t))
    (incoming : Realizes K C J shape5 (faceLift f (oriented b)))
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) :
    compatibleFaces t.val f.val b ∨ ∃ l, goodLength l ∧ (union H K).HasCycleOfLen l := by
  by_cases hit : ∃ l, goodLength l ∧ (union H K).HasCycleOfLen l
  · exact .inr hit
  left
  intro j occupiedj
  have jlow : j<f.val := by omega
  let k : Fin 5 := ⟨j,by omega⟩
  have nk : k≠f := fun e => (Nat.ne_of_lt jlow) (congrArg Fin.val e)
  have ix : k.val<occupied t.val := occupiedj
  have lhs (h : Fin 27) (l : Nat) (small : l<32)
      (path : ((oriented (tupleChild t.val j)).mask h).testBit l=true) :
      Forest (union H K) C I (shape5 (onFace k h)) l :=
    (parent.paths (onFace k h) l small (child_path_bit t k nz free ix h l small path)).mapGraph
      (fun _ _ edge => adj_union.mpr (.inl edge))
  have rhs (h : Fin 27) (l : Nat) (small : l<32) (path : ((oriented b).mask h).testBit l=true) :
      Forest (union H K) C J (shape5 (onFace f h)) l := by
    have bit : ((faceLift f (oriented b)).mask (onFace f h)).testBit l=true := by rwa [lifted_mask]
    exact (incoming.paths _ _ small bit).mapGraph (fun _ _ e => adj_union.mpr (.inr e))
  rcases face_pair_sources C k f nk (tupleChild t.val j) b I J lhs rhs cl.injective away
    (fun i h => cl.separate _ h ⟨i,rfl⟩) (fun i h => cr.separate _ h ⟨i,rfl⟩) with yes|bad
  · simpa only [orientedTrace,privateSlot,k,jlow,show ¬f.val<j by omega,ite_false,ite_true] using yes
  · exact (hit bad).elim

end ErdosGyarfas.Round7Proof.WidthFour.Clash.ParentFaces
