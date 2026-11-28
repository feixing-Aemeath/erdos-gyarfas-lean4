import ErdosGyarfas.Round7SearchWitnessRouteChecksW5P00
import ErdosGyarfas.Round7SearchWitnessRouteChecksW5P12
import ErdosGyarfas.Round7SearchWitnessRouteChecksW5P24
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P00
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P12
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P24
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P36
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P48
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P60
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P72
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P84
import ErdosGyarfas.Round7SearchWitnessRouteChecksW6P96

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Transfer
open RouteChecks EndRules

private theorem pRouteRows : Span (Row 5) 0 33 :=
  (splice 12 w5Group0 (splice 24 w5Group12 w5Group24))

private theorem jRouteRows : Span (Row 6) 0 98 :=
  (splice 48 (splice 24 (splice 12 w6Group0 w6Group12) (splice 36 w6Group24 w6Group36)) (splice 72 (splice 60 w6Group48 w6Group60) (splice 84 w6Group72 (splice 96 w6Group84 w6Group96))))

theorem p_routes (p : Fin 33) (i : Nat) (hi : i < Geometry.routeCount 5 p.val) :
    let r := Geometry.route 5 p.val i
    ∃ xs, routeOK 5 r.a r.b r.len r.mask (Pshape p) xs = true := by
  have h := pRouteRows p.val (Nat.zero_le _) p.isLt i hi
  have ix : pIndex p.val=p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  change ∃ xs, routeOK 5 _ _ _ _ (Pshape (pIndex p.val)) xs = true at h
  rw [ix] at h
  exact h

theorem j_routes (j : Fin 98) (i : Nat) (hi : i < Geometry.routeCount 6 j.val) :
    let r := Geometry.route 6 j.val i
    ∃ xs, routeOK 6 r.a r.b r.len r.mask (Jshape j) xs = true := by
  have h := jRouteRows j.val (Nat.zero_le _) j.isLt i hi
  have ix : jIndex j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  change ∃ xs, routeOK 6 _ _ _ _ (Jshape (jIndex j.val)) xs = true at h
  rw [ix] at h
  exact h

end ErdosGyarfas.Round7Search.Transfer
