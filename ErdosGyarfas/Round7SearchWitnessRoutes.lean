import ErdosGyarfas.Round7SearchWitnessModels

namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models

def node (vs : List Nat) (i : Nat) := vs[i]?.getD 0

def routeOK (w a b len mask : Nat) (m : Model) (vs : List Nat) : Bool :=
  decide (a<w ∧ b<w ∧ 0<len ∧ vs.length=len+1 ∧ vs.Nodup ∧ node vs 0=a ∧ node vs len=b) &&
    (vs.all (fun i => decide (i<m.size)) &&
     ((List.range len).all (fun i => m.adj (node vs i) (node vs (i+1))) &&
      (List.range (len-1)).all (fun i => decide (node vs (i+1)<w → mask.testBit (node vs (i+1))=true))))

end ErdosGyarfas.Round7Search.Transfer
