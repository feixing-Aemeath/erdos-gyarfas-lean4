import ErdosGyarfas.Round7SearchWitnessCharts
import ErdosGyarfas.Round7SearchWitnessRoutes
import ErdosGyarfas.Round7SearchWitnessGeometryData
import ErdosGyarfas.Round7SearchWitnessLex

set_option Elab.async false
namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models Structural

private structure Route {w} (m : Model) (s : Geometry.RouteInfo) where
  v : Nat → Nat
  ab : s.a<w ∧ s.b<w
  nonempty : 0<s.len
  first : v 0=s.a
  last : v s.len=s.b
  bound : ∀ i≤s.len, v i<m.size
  distinct : ∀ i≤s.len,∀ j≤s.len, v i=v j → i=j
  edge : ∀ i<s.len,m.adj (v i) (v (i+1))=true
  marked : ∀ i, 0<i → i<s.len → v i<w → s.mask.testBit (v i)=true

private def readRoute {w} {m : Model} {s : Geometry.RouteInfo} {vs}
    (h : routeOK w s.a s.b s.len s.mask m vs=true) : @Route w m s := by
  obtain ⟨flags,tests⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb,positive,length,nd,source,target⟩ := of_decide_eq_true flags
  obtain ⟨bounds,rest⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨edges,masks⟩ := Bool.and_eq_true_iff.mp rest
  have atPos (i) (hi : i≤s.len) : node vs i=vs[i]'(by omega) := by
    simp [node,List.getElem?_eq_getElem (show i<vs.length by omega)]
  refine ⟨node vs,⟨ha,hb⟩,positive,source,target,?_,?_,?_,?_⟩
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp bounds _ (atPos i hi ▸ List.getElem_mem (show i<vs.length by omega)))
  · intro i hi j hj eq
    rw [atPos i hi,atPos j hj] at eq
    exact nd.getElem_inj.mp eq
  · intro i hi
    exact List.all_eq_true.mp edges i (List.mem_range.mpr hi)
  · intro i positive small
    have off : i-1+1=i := by omega
    have row := of_decide_eq_true (List.all_eq_true.mp masks (i-1) (List.mem_range.mpr (by omega)))
    simpa only [off] using row

private def ambientPath {n w} {G : SimpleGraphFin n} {B : Fin w→Fin n} {I E k m s}
    (c : Real G B I E k m) (r : @Route w m s) :
    BoundedPath G (c.name s.a) (c.name s.b) s.len where
  vertex i := c.name (r.v i)
  source := congrArg c.name r.first
  target := congrArg c.name r.last
  injectiveOn := fun {i j} hi hj eq => r.distinct i hi j hj (c.inj _ (r.bound _ hi) _ (r.bound _ hj) eq)
  step := fun i hi => c.sound _ (r.bound _ (by omega)) _ (r.bound _ (by omega)) (r.edge _ hi)

private theorem gluePaths {n u v a b j p} {G : SimpleGraphFin n}
    (J : BoundedPath G u v j) (P : BoundedPath G a b p) (posj : 0<j) (posp : 0<p) (long : 3≤j+p)
    (ends : (a=u ∧ b=v) ∨ (a=v ∧ b=u))
    (sep : ∀ i k, 0<i → i<j → 0<k → k<p → J.vertex i ≠ P.vertex k) : G.HasCycleOfLen (j+p) := by
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cycle_of_disjoint_paths J P sep posj posp long
  · exact cycle_of_disjoint_paths J P.reverse (fun i k hi lt pos small =>
      sep i (p-k) hi lt (by omega) (by omega)) posj posp long

theorem wins_of_routes {n} {G : SimpleGraphFin n} {D : Fin 6 → Fin n} {A : Fin 5 → Fin n} {J P : Model}
    {Jin Pin : Fin n→Prop} {Je Pe : Fin n→Fin n→Prop} {js ps : Geometry.RouteInfo} {r : Fin 720}
    (left : Real G D Jin Je (keepFirst 6) J) (right : Real G A Pin Pe (keepFirst 5) P)
    (capJ : 6≤J.size) (equal : ∀ i<5,right.name i=left.name (Geometry.perm r i))
    (fresh : ∀ z,Pin z→z∉List.ofFn D) (disjoint : ∀ z,Jin z→Pin z→False)
    (jRoute : ∃ vs,routeOK 6 js.a js.b js.len js.mask J vs=true)
    (pRoute : ∃ vs,routeOK 5 ps.a ps.b ps.len ps.mask P vs=true)
    (length : Geometry.goodLen (js.len+ps.len)) (arrange : Geometry.Compatible r js ps) : Wins G := by
  obtain ⟨_,okj⟩ := jRoute
  obtain ⟨_,okp⟩ := pRoute
  let jpath := readRoute (s:=js) okj
  let ppath := readRoute (s:=ps) okp
  obtain ⟨ends,avoid⟩ := arrange
  have cyc : G.HasCycleOfLen (js.len+ps.len) := by
    apply gluePaths (ambientPath left jpath) (ambientPath right ppath) jpath.nonempty ppath.nonempty
    · unfold Geometry.goodLen at length; omega
    · rw [equal _ ppath.ab.1,equal _ ppath.ab.2]
      exact ends.imp (fun ⟨a,b⟩ => ⟨congrArg left.name a,congrArg left.name b⟩)
        (fun ⟨a,b⟩ => ⟨congrArg left.name a,congrArg left.name b⟩)
    · intro i k ip il kp kl eq
      change left.name (jpath.v i)=right.name (ppath.v k) at eq
      have ji := jpath.bound i (by omega)
      have pi := ppath.bound k (by omega)
      by_cases ph : ppath.v k<5
      · have mapped := Geometry.perm_properties r (ppath.v k) (by omega)
        have same := left.inj _ ji _ (Nat.lt_of_lt_of_le mapped.1 capJ) (eq.trans (equal _ ph))
        have jm := jpath.marked i ip il (by omega)
        have pm := ppath.marked k kp kl ph
        have impossible := avoid (⟨_,ph⟩ : Fin 5) pm
        rw [←same,jm] at impossible
        contradiction
      · have inner := right.inside _ pi (by simp [keepFirst,ph])
        by_cases jh : jpath.v i<6
        · exact fresh _ inner ((left.boundary _).mp ⟨_,ji,decide_eq_true jh,eq⟩)
        · exact disjoint _ (left.inside _ ji (by simp [keepFirst,jh])) (eq ▸ inner)
  rcases length with h|h|h|h
  · exact .inl (h ▸ cyc)
  · exact .inr (.inl (h ▸ cyc))
  · exact .inr (.inr (.inl (h ▸ cyc)))
  · exact .inr (.inr (.inr (h ▸ cyc)))

end ErdosGyarfas.Round7Search.Transfer
