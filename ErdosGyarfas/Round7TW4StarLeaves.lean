import ErdosGyarfas.Round7TW4Units

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.StarLeaves

open Operations FullCatalogue Decomposition

/-- The five possible star leaves whose forgotten center meets degree three. -/
def output (m : Fin 16) : Fin 30638 :=
  (#[0,0,0,0,0,0,0,150,0,0,0,128,0,85,1,161] : Array (Fin 30638))[m.val]?.getD 0

private def cell (m : Fin 16) :=
  let five := starState m
  let proj := projectState five
  let out := oriented (output m)
  decide ((five.deg (Fin.last 4)).val≠3) ||
    ((List.finRange 4).all (fun j => decide ((proj.deg j).val≤(out.deg j).val)) &&
     (List.finRange 27).all (fun h => subsetBits (out.mask h) (proj.mask h)))

private theorem entries : ∀ m, cell m=true := by decide +kernel

/-- A single forgotten center of genuine degree at least three has a realized
catalogue profile on the four surviving ports. -/
theorem realized {n} (G : SimpleGraphFin n) (B : Fin 4 → Fin n) (x : Fin n)
    (inj : Function.Injective (extended B x)) (degree : 3≤(star G B x).degree x) :
    ∃ o : Fin 30638, Realizes (star G B x) B (fun z => z=x) shape4 (oriented o) := by
  obtain ⟨m,r⟩ := star_sound G B x inj
  have clean := (Decomposition.Build.spokes (G:=G) B x inj).clean
  have proj := project_sound r clean
  have cap := forget_degree r (Fin.last 4) (by simpa only [extended_last] using degree)
  have checked := entries m
  simp only [cell,cap,ne_self_iff_false,decide_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at checked
  refine ⟨output m,?_⟩
  have realized := weaken_sound (t:=oriented (output m)) proj
    (fun i => of_decide_eq_true (checked.1 i (List.mem_finRange i)))
    (fun h l _ bit => subsetBits_bit (checked.2 h (List.mem_finRange h)) l bit)
  simpa only [or_false] using realized

end ErdosGyarfas.Round7Proof.WidthFour.StarLeaves
