import ErdosGyarfas.Round7TW4ForgetTransfer
import ErdosGyarfas.Round7TW4Part2Rows0
import ErdosGyarfas.Round7TW4Part2Rows24
import ErdosGyarfas.Round7TW4Part2Rows110
import ErdosGyarfas.Round7TW4Part2Fast206
import ErdosGyarfas.Round7TW4Part2Fast246
import ErdosGyarfas.Round7TW4Part2Fast462
import ErdosGyarfas.Round7TW4Part2Fast862
import ErdosGyarfas.Round7TW4Part2Fast1262
import ErdosGyarfas.Round7TW4Part2Fast1662
import ErdosGyarfas.Round7TW4Part2Fast2062
import ErdosGyarfas.Round7TW4Part2Fast2462
import ErdosGyarfas.Round7TW4Part2Fast2862
import ErdosGyarfas.Round7TW4Part2Fast3262
import ErdosGyarfas.Round7TW4Part2Fast3662
import ErdosGyarfas.Round7TW4Part2Fast4062
import ErdosGyarfas.Round7TW4Part2Fast4462
import ErdosGyarfas.Round7TW4Part2Fast4862
import ErdosGyarfas.Round7TW4Part2Fast5262
import ErdosGyarfas.Round7TW4Part2Fast5662
import ErdosGyarfas.Round7TW4Part2Fast6062
import ErdosGyarfas.Round7TW4Part2Fast6462
import ErdosGyarfas.Round7TW4Part2Fast6862
import ErdosGyarfas.Round7TW4Part2Fast7262
import ErdosGyarfas.Round7TW4Part2Fast7662
import ErdosGyarfas.Round7TW4Part2Fast8062
import ErdosGyarfas.Round7TW4Part2Fast8462
import ErdosGyarfas.Round7TW4Part2Fast8862
import ErdosGyarfas.Round7TW4Part2Fast9262
import ErdosGyarfas.Round7TW4Part2Fast9662

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Forget

open Positive Fast

private theorem fromValid {i : Nat} (h : Valid i) : PositiveSound (entry i) := by
  intro n H K C I J lhs rhs cl cr apart
  exact Positive.realize _ lhs rhs cl cr apart h

private theorem replay : ∀ j, 0≤j → j<9879 → PositiveSound (entry j) :=
  (cut 4062 (cut 1262 (cut 206 (cut 24 (fun j l u => fromValid (valid0to24 j l u)) (cut 110 (fun j l u => fromValid (valid24to110 j l u)) (fun j l u => fromValid (valid110to206 j l u)))) (cut 462 (cut 246 checked206to246 checked246to462) (cut 862 checked462to862 checked862to1262))) (cut 2462 (cut 1662 checked1262to1662 (cut 2062 checked1662to2062 checked2062to2462)) (cut 3262 (cut 2862 checked2462to2862 checked2862to3262) (cut 3662 checked3262to3662 checked3662to4062)))) (cut 6862 (cut 5262 (cut 4462 checked4062to4462 (cut 4862 checked4462to4862 checked4862to5262)) (cut 6062 (cut 5662 checked5262to5662 checked5662to6062) (cut 6462 checked6062to6462 checked6462to6862))) (cut 8462 (cut 7662 (cut 7262 checked6862to7262 checked7262to7662) (cut 8062 checked7662to8062 checked8062to8462)) (cut 9262 (cut 8862 checked8462to8862 checked8862to9262) (cut 9662 checked9262to9662 checked9662to9879)))))

/-- Every surviving forget step realizes its assigned four-terminal output state. -/
theorem positive_all : AssemblyBase.Forgets :=
  positive_from_rows (fun i => replay i.val (Nat.zero_le _) i.isLt)

end ErdosGyarfas.Round7Proof.WidthFour.Forget
