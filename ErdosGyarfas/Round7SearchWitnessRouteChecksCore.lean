import ErdosGyarfas.Round7SearchWitnessEndsCore
import ErdosGyarfas.Round7SearchWitnessGeometryData
import ErdosGyarfas.Round7SearchWitnessRoutes

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Transfer.RouteChecks
open Round5Proof.Models EndRules

def pIndex (s : Nat) : Fin 33 := ⟨s%33,Nat.mod_lt _ (by decide)⟩
def jIndex (s : Nat) : Fin 98 := ⟨s%98,Nat.mod_lt _ (by decide)⟩
def piece (k s : Nat) : Model := if k=5 then Pshape (pIndex s) else Jshape (jIndex s)
def ok (k s i : Nat) (xs : List Nat) : Bool :=
  let r := Geometry.route k s i
  routeOK k r.a r.b r.len r.mask (piece k s) xs

def Good (k s i : Nat) := ∃ xs, ok k s i xs = true
def Row (k s : Nat) := ∀ i, i < Geometry.routeCount k s → Good k s i

theorem sound {k s i xs} (h : ok k s i xs = true) : Good k s i := ⟨xs,h⟩
theorem finish {k s n} (count : Geometry.routeCount k s=n) (cover : Span (Good k s) 0 n) : Row k s :=
  fun i hi => cover i (Nat.zero_le _) (count ▸ hi)
theorem empty {k s} (none : Geometry.routeCount k s=0) : Row k s := by
  intro i small
  rw [none] at small
  omega
end ErdosGyarfas.Round7Search.Transfer.RouteChecks
