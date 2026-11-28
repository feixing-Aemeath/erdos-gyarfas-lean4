import ErdosGyarfas.Problem
import ErdosGyarfas.Counterexample
import ErdosGyarfas.Round4Search
import ErdosGyarfas.Round5Search
import ErdosGyarfas.Round6Search
import ErdosGyarfas.Round5Proof

set_option Elab.async false

namespace ErdosGyarfas.Round7Search

open Round5Search
open Structural.EdgeContraction (next next_val)

private def ends (a b : Fin n) : Nat × Nat := (min a.val b.val,max a.val b.val)

private theorem ends_cases {a b x y : Fin n} (eq : ends a b = ends x y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have lo := congrArg Prod.fst eq
  have hi := congrArg Prod.snd eq
  change min a.val b.val = min x.val y.val at lo
  change max a.val b.val = max x.val y.val at hi
  by_cases ab : a.val ≤ b.val <;> by_cases xy : x.val ≤ y.val
  · left; constructor <;> apply Fin.ext <;> omega
  · right; constructor <;> apply Fin.ext <;> omega
  · right; constructor <;> apply Fin.ext <;> omega
  · left; constructor <;> apply Fin.ext <;> omega

private def Close (a b : Nat) := a ≤ b+1 ∧ b ≤ a+1

private theorem interval_close (z : Nat → Nat) {a b : Nat} (le : a ≤ b)
    (steps : ∀ j, a ≤ j → j < b → Close (z j) (z (j+1))) :
    z a ≤ z b + (b-a) ∧ z b ≤ z a + (b-a) := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    subst a; simp
  | succ b ih =>
    by_cases lt : a ≤ b
    · obtain ⟨x,y⟩ := ih lt (fun j hj hk => steps j hj (by omega))
      obtain ⟨p,q⟩ := steps b lt (by omega)
      constructor <;> omega
    · have e : a = b+1 := by omega
      subst a; simp

private theorem cycle_edge_bound {n L} {G : SimpleGraphFin n} (hl : 3 ≤ L)
    (c : Fin L → Fin n) (inj : Function.Injective c)
    (adj : ∀ i, G.adj (c i) (c (next i)) = true)
    (i : Fin L) (f : Fin n → Nat)
    (near : ∀ a b, G.adj a b = true →
      ends a b ≠ ends (c i) (c (next i)) → Close (f a) (f b)) :
    f (c i) ≤ f (c (next i)) + (L-1) ∧ f (c (next i)) ≤ f (c i) + (L-1) := by
  let v (j : Nat) : Fin L := ⟨j%L,Nat.mod_lt _ (by omega)⟩
  have cur (j) (h : j<L) : v j = ⟨j,h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
  have suc (j) (h : j<L) : v (j+1) = next ⟨j,h⟩ := rfl
  have near' (j) (hj : j<L) (hne : j ≠ i.val) : Close (f (c (v j))) (f (c (v (j+1)))) := by
    rw [cur j hj,suc j hj]
    apply near _ _ (adj _)
    intro bad
    rcases ends_cases bad with ⟨x,_⟩ | ⟨x,y⟩
    · exact hne (congrArg Fin.val (inj x))
    · have ex := congrArg Fin.val (inj x)
      have ey := congrArg Fin.val (inj y)
      simp only [next_val] at ex ey
      split at ex <;> split at ey <;> omega
  let z := fun j => f (c (v j))
  obtain ⟨l₁,l₂⟩ := interval_close z (a:=0) (b:=i.val) (by omega)
    (fun j _ h => near' j (by omega) (by omega))
  obtain ⟨r₁,r₂⟩ := interval_close z (a:=i.val+1) (b:=L) (by omega)
    (fun j h k => near' j k (by omega))
  have wrap : z L = z 0 := by simp [z,v]
  have first : z i.val = f (c i) := congrArg (fun p => f (c p)) (cur i.val i.isLt)
  have second : z (i.val+1) = f (c (next i)) := rfl
  omega

/-- A short cycle lies in one class, even when different classes meet at a single hub. -/
private def Local {n} (hub : Fin n) (tag : Fin n → Nat) (members : Nat → List (Fin n))
    (a b : Fin n) := (a=hub ∨ b=hub ∨ tag a=tag b) ∧ (a=hub → a∈members (tag b))
private instance {n} (hub : Fin n) (tag members a b) : Decidable (Local hub tag members a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem trapped {n L} {G : SimpleGraphFin n} (hub : Fin n) (tag : Fin n → Nat)
    (members : Nat → List (Fin n))
    (cover : ∀ a, a ∈ members (tag a) ∧ (members (tag a)).length < L)
    (barrier : ∀ a b, G.adj a b = true → ¬Local hub tag members a b →
      ∃ f : Fin n → Nat, (L+f a ≤ f b ∨ L+f b ≤ f a) ∧
        ∀ x y, G.adj x y = true → ends x y ≠ ends a b → Close (f x) (f y)) :
    ¬G.HasCycleOfLen L := by
  rintro ⟨hl,c,inj,adj⟩
  let z : Fin L := ⟨0, by omega⟩
  let o : Fin L := ⟨1, by omega⟩
  obtain ⟨c,inj,adj,away⟩ : ∃ c : Fin L → Fin n, Function.Injective c ∧
      (∀ i, G.adj (c i) (c (next i))=true) ∧ ∀ i, i ≠ z → c i ≠ hub := by
    by_cases seen : ∃ a, c a=hub
    · obtain ⟨a,eq⟩ := seen
      obtain ⟨g,gi,ge,gz⟩ := Structural.EdgeContraction.rotate_to_first G a c inj adj
      exact ⟨g,gi,ge,fun i h e => h (gi (e.trans (gz.trans eq).symm))⟩
    · exact ⟨c,inj,adj,fun i _ e => seen ⟨i,e⟩⟩
  have localEdge (i : Fin L) : Local hub tag members (c i) (c (next i)) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨f,far,near⟩ := barrier _ _ (adj i) bad
    obtain ⟨lo,hi⟩ := cycle_edge_bound hl c inj adj i f near
    omega
  have same (j : Nat) (small : j+1 < L) : tag (c ⟨j+1,small⟩)=tag (c o) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let i : Fin L := ⟨j+1,by omega⟩
      have suc : next i=⟨j+2,small⟩ := Fin.ext (Nat.mod_eq_of_lt small)
      have f := (localEdge i).1
      rw [suc] at f
      have left := away i (by intro h; have e := congrArg Fin.val h; change j+1=0 at e; omega)
      have right := away (⟨j+2,small⟩ : Fin L) (by intro h; have e := congrArg Fin.val h; change j+2=0 at e; omega)
      exact ((f.resolve_left left).resolve_left right).symm.trans (ih (by omega))
  have inside (i : Fin L) : c i ∈ members (tag (c o)) := by
    cases i with | mk j hj =>
      cases j with
      | zero =>
        have f := localEdge z
        have suc : next z=o := Fin.ext (Nat.mod_eq_of_lt (by change 1<L; omega))
        rw [suc] at f
        by_cases atHub : c z=hub
        · exact f.2 atHub
        · have off := away o (by intro h; have e:=congrArg Fin.val h; contradiction)
          rw [← (f.1.resolve_left atHub).resolve_left off]
          exact (cover _).1
      | succ j => rw [← same j hj]; exact (cover _).1
  have nd : ((List.finRange L).map c).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange L).imp (fun h e => h (inj e)))
  have bound := nd.length_le_of_subset (l₂:=members (tag (c o))) (by
    intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact inside i)
  simp only [List.length_map,List.length_finRange] at bound
  have := (cover (c o)).2
  omega

/- Each of the edge distances occupies one 17-bit field. Bit j is set up
to the distance in the graph with the distinguished edge removed, truncated
at 16. A single inclusion checks every other distance along an edge. -/
private def field (m k : Nat) := (m >>> (17*k)) % 2^17
private def dist (m k : Nat) := (field m k).log2
private def except (k : Nat) := (2^17-1) <<< (17*k)
private def allowed (m k : Nat) := m ||| (m <<< 1) ||| except k

private theorem field_bit {m k j : Nat} (h : j<17) :
    (field m k).testBit j = m.testBit (17*k+j) := by
  rw [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp only [h,decide_true,Bool.true_and]

private theorem except_off {k t j : Nat} (ne : t ≠ k) (lt : j<17) :
    (except t).testBit (17*k+j) = false := by
  rw [except,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases h : 17*t ≤ 17*k+j <;> simp [h] <;> omega

private theorem bit_le_dist {m k j : Nat} (lt : j<17) (hb : m.testBit (17*k+j) = true) :
    j ≤ dist m k := by
  rw [← field_bit lt] at hb
  have nz : field m k ≠ 0 := by intro e; simp [e] at hb
  apply (Nat.le_log2 nz).2
  apply Nat.le_of_not_gt
  intro low
  rw [Nat.testBit_lt_two_pow low] at hb
  contradiction

private theorem projected_le {a b t k : Nat} (incl : a &&& allowed b t = a) (ne : t ≠ k) :
    dist a k ≤ dist b k + 1 := by
  by_cases trivial : dist a k ≤ 1
  · omega
  let j := dist a k
  have nz : field a k ≠ 0 := by intro e; simp [dist,e] at trivial
  have jlt : j < 17 := (Nat.log2_lt nz).2 (Nat.mod_lt _ (by decide : 0<2^17))
  have jp : 0<j := by dsimp [j]; omega
  have high : a.testBit (17*k+j) = true := (field_bit jlt).symm.trans (Nat.testBit_log2 nz)
  have h := congrArg (fun m : Nat => m.testBit (17*k+j)) incl
  simp only [Nat.testBit_and,allowed,Nat.testBit_or,except_off ne jlt,high,Bool.true_and,
    Bool.or_false,Bool.or_eq_true,Bool.and_eq_true_iff,Nat.testBit_shiftLeft] at h
  rcases h with left | ⟨_,right⟩
  · have := bit_le_dist jlt left
    change j ≤ _; omega
  · have e : 17*k+j-1 = 17*k+(j-1) := by omega
    rw [e] at right
    have hsmall : j-1 < 17 := by omega
    have := bit_le_dist hsmall right
    change j ≤ _; omega


private def Span {n} (P : Fin n → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i.val → i.val < hi → P i
private theorem single {n} {P : Fin n → Prop} (i : Fin n) (h : P i) : Span P i.val (i.val+1) := by
  intro j hl hh
  have he : j=i := Fin.ext (by omega)
  exact he ▸ h
private theorem join {n} {P : Fin n → Prop} {a c} (b : Nat) (l : Span P a b) (r : Span P b c) :
    Span P a c := fun i h k => (Nat.lt_or_ge i.val b).elim (fun p => l i h p) (fun p => r i p k)


/-- A rank into the natural numbers can be replaced by its position in the finite
vertex order, producing the standard chordal-completion elimination ordering. -/
theorem eliminationOrder_of_certificate {n k} {G : SimpleGraphFin n} (E : EliminationCertificate G k) :
    Round5Proof.Elimination.EliminationOrder G k := by
  let before (x : Fin n) := (List.finRange n).filter (fun y => decide (E.rank y < E.rank x))
  have mem {x y : Fin n} : y∈before x ↔ E.rank y < E.rank x := by simp [before,List.mem_finRange]
  have nd (x : Fin n) : (x::before x).Nodup :=
    List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (mem.mp h), (List.nodup_finRange n).filter _⟩
  let r (x : Fin n) : Fin n := ⟨(before x).length,by
    have h := (nd x).length_le_of_subset (l₂:=List.finRange n) (fun {a} _ => List.mem_finRange a)
    simp only [List.length_cons,List.length_finRange] at h
    omega⟩
  have ordered {x y : Fin n} (lt : E.rank x<E.rank y) : (r x).val < (r y).val := by
    have h := (nd x).length_le_of_subset (l₂:=before y) (by
      intro a ha
      exact (List.mem_cons.mp ha).elim (fun eq => eq ▸ mem.mpr lt) (fun h => mem.mpr (Nat.lt_trans (mem.mp h) lt)))
    exact h
  have reflects {x y : Fin n} (lt : (r x).val<(r y).val) : E.rank x<E.rank y := by
    rcases Nat.lt_trichotomy (E.rank x) (E.rank y) with h|h|h
    · exact h
    · have e := E.distinguish h; subst y; omega
    · have := ordered h; omega
  have ri : Function.Injective r := by
    intro x y eq
    rcases Nat.lt_trichotomy (E.rank x) (E.rank y) with h|h|h
    · have f := ordered h; rw [eq] at f; exact (Nat.lt_irrefl _ f).elim
    · exact E.distinguish h
    · have f := ordered h; rw [eq] at f; exact (Nat.lt_irrefl _ f).elim
  let K : SimpleGraphFin n := {
    adj := fun x y => (decide (E.rank x<E.rank y) && (E.later x).contains y) ||
                      (decide (E.rank y<E.rank x) && (E.later y).contains x)
    symm := fun _ _ => Bool.or_comm ..
    loopless := fun x => by simp }
  have edge {x y} : K.adj x y=true ↔
      (E.rank x<E.rank y ∧ y∈E.later x) ∨ (E.rank y<E.rank x ∧ x∈E.later y) := by simp [K]
  have sub (x : Fin n) : Round5Proof.Elimination.later K r x ⊆ E.later x := by
    intro y hy
    obtain ⟨xy,lt⟩ := Round5Proof.Elimination.mem_later.mp hy
    exact ((edge.mp xy).resolve_right (fun h => Nat.lt_asymm (reflects lt) h.1)).2
  refine ⟨K,r,ri,?_,fun x => Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _) (sub x)) (E.width x),?_⟩
  · intro x y xy
    rcases Nat.lt_trichotomy (E.rank x) (E.rank y) with h|h|h
    · exact edge.mpr (.inl ⟨h,E.covers x y xy h⟩)
    · have e := E.distinguish h; subst y; simp [G.loopless] at xy
    · exact edge.mpr (.inr ⟨h,E.covers y x ((G.symm ..).trans xy) h⟩)
  · intro x y z hy hz ne
    rcases Nat.lt_trichotomy (E.rank y) (E.rank z) with h|h|h
    · exact edge.mpr (.inl ⟨h,E.clique x y z (sub x hy) (sub x hz) h⟩)
    · exact (ne (E.distinguish h)).elim
    · exact edge.mpr (.inr ⟨h,E.clique x z y (sub x hz) (sub x hy) h⟩)

/-- The natural-rank certificate and the chordal-completion definitions give the same width bound. -/
theorem certificate_iff_eliminationOrder {n k} {G : SimpleGraphFin n} :
    Nonempty (EliminationCertificate G k) ↔ Round5Proof.Elimination.EliminationOrder G k := by
  constructor
  · exact fun ⟨E⟩ => eliminationOrder_of_certificate E
  · rintro ⟨K,r,inj,cover,bound,clique⟩
    refine ⟨⟨fun x => (r x).val,fun {x y} eq => inj (Fin.ext eq),
      Round5Proof.Elimination.later K r,fun _ _ mem => (Round5Proof.Elimination.mem_later.mp mem).2,
      fun x y h lt => Round5Proof.Elimination.mem_later.mpr ⟨cover x y h,lt⟩,?_,bound⟩⟩
    intro x y z hy hz lt
    refine Round5Proof.Elimination.mem_later.mpr ⟨clique x y z hy hz ?_,lt⟩
    rintro rfl
    exact Nat.lt_irrefl _ lt

private def OrderRow {n} (w : Nat) (rows : Fin n → List (Fin n)) (rank : Fin n → Nat)
    (vertex : Nat → Fin n) (later : Fin n → List (Fin n)) (x : Fin n) : Prop :=
  vertex (rank x)=x ∧ (later x).length≤w ∧
  (later x).all (fun y => decide (rank x<rank y))=true ∧
  (rows x).all (fun y => decide (rank x<rank y → y∈later x))=true ∧
  (later x).all (fun y => (later x).all (fun z => decide (rank y<rank z → z∈later y)))=true
private instance {n} (w) (rows : Fin n → List (Fin n)) (rank vertex later x) :
    Decidable (OrderRow w rows rank vertex later x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private def certificateOfRows {n w} {G : SimpleGraphFin n} (rows : Fin n → List (Fin n))
    (cover : ∀ x y, G.adj x y=true → y∈rows x) (rank : Fin n → Nat) (vertex : Nat → Fin n)
    (later : Fin n → List (Fin n)) (h : ∀ x, OrderRow w rows rank vertex later x) :
    EliminationCertificate G w :=
  ⟨rank, fun {x y} eq => (h x).1.symm.trans ((congrArg vertex eq).trans (h y).1), later,
    fun x y hy => of_decide_eq_true (List.all_eq_true.mp (h x).2.2.1 y hy),
    fun x y hxy => of_decide_eq_true (List.all_eq_true.mp (h x).2.2.2.1 y (cover x y hxy)),
    fun x y z hy hz => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (h x).2.2.2.2 y hy) z hz),
    fun x => (h x).2.1⟩

-- R7 INSTANCE BEGIN
namespace Minimum105

private def neighbors (a : Fin 105) : List (Fin 105) :=
  (#[[20,25,44],[8,11,46],[35,38,45],[5,6,17],[14,15,18],[3,9,10],[3,7,8],[6,8,9],[1,6,7],[5,7,10],[5,9,12],[1,13,14],[10,15,16],[11,14,16],[4,11,13],[4,12,16],[12,13,15],[3,32,33],[4,22,23],[21,22,26],[0,23,24],[19,22,24],[18,19,21],[18,20,24],[20,21,23],[0,28,29],[19,30,31],[29,30,41,42],[25,29,31],[25,27,28],[26,27,31],[26,28,30],[17,36,37],[17,34,35],[33,35,36],[2,33,34],[32,34,37],[32,36,39],[2,40,41],[37,42,43],[38,41,43],[27,38,40],[27,39,43],[39,40,42],[0,80,85],[2,52,55],[1,66,77],[49,50,61],[58,59,62],[47,53,54],[47,51,52],[50,52,53],[45,50,51],[49,51,54],[49,53,56],[45,57,58],[54,59,60],[55,58,60],[48,55,57],[48,56,60],[56,57,59],[47,64,65],[48,96,99],[68,71,78],[61,69,70],[61,67,68],[46,74,75],[65,68,69],[63,65,67],[64,67,70],[64,69,72],[63,73,74],[70,75,76],[71,74,76],[66,71,73],[66,72,76],[72,73,75],[46,92,93],[63,82,83],[81,82,86],[44,83,84],[79,82,84],[78,79,81],[78,80,84],[80,81,83],[44,88,89],[79,90,91],[89,90,94],[85,89,91],[85,87,88],[86,87,91],[86,88,90],[77,97,98],[77,95,96],[87,102,103],[93,96,97],[62,93,95],[92,95,98],[92,97,100],[62,101,102],[98,103,104],[99,102,104],[94,99,101],[94,100,104],[100,101,103]] : Array (List (Fin 105)))[a.val]?.getD []

private def edgeNumbers (a : Fin 105) : List Nat :=
  (#[[0,1,2],[3,4,5],[6,7,8],[9,10,11],[12,13,14],[9,15,16],[10,17,18],[17,19,20],[3,18,19],[15,20,21],[16,21,22],[4,23,24],[22,25,26],[23,27,28],[12,24,27],[13,25,29],[26,28,29],[11,30,31],[14,32,33],[34,35,36],[0,37,38],[34,39,40],[32,35,39],[33,37,41],[38,40,41],[1,42,43],[36,44,45],[46,47,48,49],[42,50,51],[43,46,50],[44,47,52],[45,51,52],[30,53,54],[31,55,56],[55,57,58],[6,56,57],[53,58,59],[54,59,60],[7,61,62],[60,63,64],[61,65,66],[48,62,65],[49,63,67],[64,66,67],[2,68,69],[8,70,71],[5,72,73],[74,75,76],[77,78,79],[74,80,81],[75,82,83],[82,84,85],[70,83,84],[80,85,86],[81,86,87],[71,88,89],[87,90,91],[88,92,93],[77,89,92],[78,90,94],[91,93,94],[76,95,96],[79,97,98],[99,100,101],[95,102,103],[96,104,105],[72,106,107],[104,108,109],[99,105,108],[102,109,110],[103,110,111],[100,112,113],[111,114,115],[112,116,117],[106,113,116],[107,114,118],[115,117,118],[73,119,120],[101,121,122],[123,124,125],[68,126,127],[123,128,129],[121,124,128],[122,126,130],[127,129,130],[69,131,132],[125,133,134],[135,136,137],[131,138,139],[132,135,138],[133,136,140],[134,139,140],[119,141,142],[120,143,144],[137,145,146],[143,147,148],[97,144,147],[141,148,149],[142,149,150],[98,151,152],[150,153,154],[151,155,156],[145,152,155],[146,153,157],[154,156,157]] : Array (List Nat))[a.val]?.getD []

private def edgeEnds (a : Nat) : Nat × Nat :=
  (#[(0,20),(0,25),(0,44),(1,8),(1,11),(1,46),(2,35),(2,38),(2,45),(3,5),(3,6),(3,17),(4,14),(4,15),(4,18),(5,9),(5,10),(6,7),(6,8),(7,8),(7,9),(9,10),(10,12),(11,13),(11,14),(12,15),(12,16),(13,14),(13,16),(15,16),(17,32),(17,33),(18,22),(18,23),(19,21),(19,22),(19,26),(20,23),(20,24),(21,22),(21,24),(23,24),(25,28),(25,29),(26,30),(26,31),(27,29),(27,30),(27,41),(27,42),(28,29),(28,31),(30,31),(32,36),(32,37),(33,34),(33,35),(34,35),(34,36),(36,37),(37,39),(38,40),(38,41),(39,42),(39,43),(40,41),(40,43),(42,43),(44,80),(44,85),(45,52),(45,55),(46,66),(46,77),(47,49),(47,50),(47,61),(48,58),(48,59),(48,62),(49,53),(49,54),(50,51),(50,52),(51,52),(51,53),(53,54),(54,56),(55,57),(55,58),(56,59),(56,60),(57,58),(57,60),(59,60),(61,64),(61,65),(62,96),(62,99),(63,68),(63,71),(63,78),(64,69),(64,70),(65,67),(65,68),(66,74),(66,75),(67,68),(67,69),(69,70),(70,72),(71,73),(71,74),(72,75),(72,76),(73,74),(73,76),(75,76),(77,92),(77,93),(78,82),(78,83),(79,81),(79,82),(79,86),(80,83),(80,84),(81,82),(81,84),(83,84),(85,88),(85,89),(86,90),(86,91),(87,89),(87,90),(87,94),(88,89),(88,91),(90,91),(92,97),(92,98),(93,95),(93,96),(94,102),(94,103),(95,96),(95,97),(97,98),(98,100),(99,101),(99,102),(100,103),(100,104),(101,102),(101,104),(103,104)] : Array (Nat × Nat))[a]?.getD (0,0)

private def bits (a : Fin 105) : Nat :=
  (#[0xfe00ff00ff803fc03fe01ff007f83ffc0ffe07ff03ff800fc007e07ff03ff81ffc07fe003f00078003c003e001f003f801fc007e000700038003c00fe001f00038001c007e003f003f801fc003e03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff80ffc03fe00ff01ff80ffc3ffe003f001f83ffc03fe07ff00ff81ffc07fe03ff07ff83ffc03fe01ff07ff81ffc07fe07ff03ff80ffc0ffe07ff03ff80ffc07fe07ff01ff80ffc03fe01ff007f803fc00060003000f800fc00fe003f003f801fc007e07ff00ff807fc03fe03ff00ff807fc01fe001f00038001c001e000f0007800fc007e001f00018000c000e003f00078000c0006001f000f800fc007e000f00ff80ffc007e007f007f801fc01fe00ff003f83ffc07fe03ff01ff81ffc07fe03ff00ff8fffc003e001f01ff80ffc07fe007f03ff801fc01fe07ff007f8000400020001,0xfe00ff007f800fc007e007f003f8007c003e001f000f807fc01fe000f00078003c001e03ff03ff81ffc1ffe01ff00ff80ffc07fe03ff01ff803fc03fe03ff00ff80ffc03fe03ff00ff801fc00fe000700038003c003e003f000f800fc007e001f01ff803fc01fe00ff00038001c03fe00ff007f801fc007e03ff001f800fc07fe00ff00ff803fc03fe03ff00ff80ffc07fe01ff03ff81ffc0ffe07ff01ff80ffc07fe03ff07ff801fc00fe0fff00ff807fc0006000300ff807fc03fe01ff00ff80ffc07fe00ff007f807fc03fe007f003f801fc00fe003f001f800fc007e01ff01ff80ffc07fe03ff01ff80ffc01fe00ff00ff807fc007e007f007f801fc01fe007f007f801fc003e001f000f8007c003e00070003800fc003e000300018007c001e000700078003c000e001f000f8003c001e003f0007800fc001e00ff007f81ffc000200010000803fc01fe07ff,0x7fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc0ffe01ff007f80ffc07fe07ff01ff80ffc0ffe03ff01ff83ffc1ffe01ff00ff80ffc1ffe07ff00ff807fc1ffe0fff07ff80ffc07fe03ff00ff80ffc0ffe07ff00ff807fc07fe03ff007f803fc01fe00ff01ff80ffc00fe007f003f801fc03fe01ff07ff800fc007e003f001f800fc001e000f003f800fc000e0007001f8007c001e001f000f8003c007e003f000f8007c00fe001f003f8007c03fe01ff00018000c01fe00ff000f8001c000e003f000f8000c0006001f00078001c001e000f00038007c003e001f001f801fc001e003f00078003c007e007f003f800fc03fe00ff007f803fc01fe07ff003f801fc03fe03ff001f8003c03fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f800fc007e003f001f80ffc07fe03ff1fff8007c003e000100008000401fe00ff03ff801fc0ffe007f,0x7fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f83ffc0ffe007f003f801fc00fe1fff0fff87ffc7ffe0fff07ff87ffc3ffe0fff07ff81ffc1ffe1fff07ff83ffc1ffe1fff07ff80ffc07fe003f001f801fc01fe01ff007f807fc03fe00ff07ff81ffc0ffe07ff001f800fc0ffe07ff03ff80ffc03fe1fff00ff807fc07fe03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff803fc07fe03ff00ff807fc07fe01ff03ff807fc003e001f001f800fc0ffe07ff001f801fc00fe001f000f800fc007e000f00078003c001e000700038001c000e00ff00ff80ffc01fe007f003f801fc03fe03ff01ff807fc01fe01ff01ff807fc07fe01ff01ff807fc00fe007f00018000c003e003f001f8003c001e001f000f8001c000e000700038000c000600030001800fc00fe003f0000800040002001f000f807fc001e000f007f80ffc07fe03ff,0x7fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f80ffc07fe007f003f801fc00fe03ff007f803fc03fe01ff03ff81ffc07fe007f003f803fc0ffe01ff003f801fc07fe03ff03ff80ffc03fe003f001f801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff001f800fc1ffe07ff03ff80ffc03fe03ff00ff807fc3ffe07ff07ff81ffc1ffe1fff07ff87ffc1ffe0fff1fff8fffc3ffe3fff0fff87ffc3ffe1fff1fff80ffc07fe3fff07ff83ffc003e001f03ff81ffc007e003f007f807fc07fe01ff01ff80ffc03fe01ff00ff807fc03fe00ff007f803fc01fe003f003f801fc00fe007f007f801fc003e001f001f800fc000e000f000f8003c003e000f000f8003c00060003003f801fc0006000700078001c001e000f0003803fc007e003f001f801fc007e003f000f8000400020001001f800fc00fe03ff01ff80ffc001e00ff00078007c003e01ff,0xffe0fff07ff80ffc07fe07ff03ff807fc03fe01ff00ff87ffc1ffe00ff007f803fc01fe3fff07ff83ffc3ffe1fff0fff8fffc7ffe07ff03ff83ffc3ffe1fff03ff81ffc3ffe3fff0fff81ffc0ffe007f003f803fc03fe03ff00ff80ffc07fe01ff0fff83ffc1ffe0fff003f801fc1ffe0fff07ff81ffc07fe3fff01ff80ffc0ffe07ff03ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff807fc0ffe07ff01ff80ffc0ffe03ff07ff80ffc007e003f003f801fc07fe03ff003f803fc01fe003f001f801fc00fe001f000f8007c003e000f00078003c001e01ff01ff81ffc03fe00ff007f803fc03fe01ff01ff80ffc00fe00ff00ff803fc03fe00ff00ff803fc007e003f00038001c001e007f000f8001c000e003f001f8000c0006000f00038001c000e000100008007c00fe001f00018000c003e003f001f80ffc003e001f003f807fc03fe07ff,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f81ffc07fe003f001f800fc007e0fff0fff87ffc7ffe07ff03ff83ffc1ffe0fff07ff80ffc0ffe0fff03ff83ffc0ffe0fff03ff807fc03fe001f000f800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff000f8007c0ffe03ff01ff807fc01fe0fff007f803fc0ffe03ff03ff80ffc03fe01ff03ff81ffc01fe00ff03ff80ffc03fe03ff01ff807fc0ffe07ff01ff807fc03fe03ff03ff80ffc001e000f003f801fc0ffe07ff003f803fc01fe003f001f801fc00fe001f000f8007c003e000f00078003c001e01ff01ff81ffc03fe00ff007f803fc07fe03ff03ff80ffc01fe01ff01ff807fc07fe01ff01ff807fc00fe007f00038001c007e001f000f8007c003e000f00078003c000e0003000180004000200070003800fc007e007f00018007c0006003f001f80ffc000e000700ff80ffc07fe07ff,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f81ffc07fe003f001f800fc007e0fff0fff87ffc7ffe07ff03ff83ffc1ffe0fff07ff80ffc0ffe0fff03ff83ffc0ffe0fff03ff807fc03fe001f000f800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff000f8007c0ffe03ff01ff807fc01fe0fff007f803fc1ffe03ff03ff80ffc07fe03ff03ff83ffc03fe01ff07ff81ffc07fe07ff03ff80ffc1ffe0fff03ff807fc03fe07ff03ff81ffc001e000f007f803fc0ffe07ff007f807fc03fe007f003f803fc01fe003f001f800fc007e001f000f8007c003e03ff03ff83ffc07fe01ff00ff807fc07fe03ff03ff81ffc01fe01ff01ff807fc07fe01ff01ff807fc00fe007f00078003c003e001f000f8003c001e000f00078001c0006000100008000c000e00070007800fc007e003f00038003c000e007f003f81ffc000e0007007f80ffc07fe0fff,0x1fe01ff00ff801fc00fe00ff007f800fc007e003f001f80ffc03fe001f000f8007c003e07ff07ff83ffc3ffe03ff01ff81ffc0ffe07ff03ff807fc07fe07ff01ff81ffc07fe07ff01ff803fc01fe000f00078007c007e007f001f801fc00fe003f03ff807fc03fe01ff00078003c07fe01ff00ff803fc00fe07ff003f801fc0ffe01ff01ff807fc07fe03ff01ff81ffc03fe01ff07ff81ffc07fe07ff03ff80ffc0ffe07ff03ff803fc01fe07ff01ff80ffc000e0007007f803fc07fe03ff007f807fc03fe007f003f803fc01fe003f001f800fc007e001f000f8007c003e03ff03ff81ffc07fe01ff00ff807fc03fe01ff01ff80ffc00fe00ff00ff803fc03fe00ff00ff803fc007e003f00078003c007e000f00078007c003e000700038003c000e000300038001c0006000f00078007c003e007f00038007c000e007f003f81ffc0006000300ff807fc03fe0fff,0x7fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f83ffc0ffe007f003f801fc00fe1fff07ff83ffc3ffe0fff07ff87ffc3ffe07ff03ff81ffc1ffe1fff03ff81ffc1ffe1fff07ff80ffc07fe003f001f801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff001f800fc1ffe07ff03ff80ffc03fe1fff00ff807fc1ffe07ff07ff81ffc07fe03ff07ff83ffc03fe01ff07ff81ffc07fe07ff03ff80ffc1ffe0fff03ff80ffc07fe07ff07ff81ffc003e001f007f803fc07fe03ff007f807fc03fe007f003f803fc01fe003f001f800fc007e001f000f8007c003e03ff03ff81ffc07fe01ff00ff807fc03fe01ff01ff80ffc00fe00ff00ff803fc03fe00ff00ff803fc007e003f00078003c001e003f000f8001c000e001f000f8000c0002001f00018001c001e000300038007c00fe001f00038001c001e007f003f81ffc001e000f003f807fc03fe0fff,0xffe0fff07ff80ffc07fe07ff03ff807fc03fe01ff00ff87ffc1ffe00ff007f803fc01fe1fff03ff81ffc1ffe0fff0fff8fffc3ffe03ff01ff81ffc3ffe0fff01ff80ffc3ffe1fff0fff81ffc0ffe007f003f803fc03fe03ff00ff80ffc07fe01ff1fff83ffc1ffe0fff003f801fc3ffe0fff07ff81ffc07fe1fff01ff80ffc1ffe0fff07ff83ffc07fe03ff0fff83ffc03fe01ff07ff81ffc07fe07ff03ff80ffc1ffe0fff03ff81ffc0ffe07ff0fff81ffc007e003f007f803fc03fe01ff007f807fc03fe007f003f803fc01fe003f001f800fc007e001f000f8007c003e01ff01ff80ffc07fe01ff00ff807fc01fe00ff00ff807fc007e007f007f801fc01fe007f007f801fc003e001f00078003c000e003f00078000c0006001f001f80004000e001f00038003c001e000700018003c007e000f00038001c003e007f003f81ffc003e001f001f803fc01fe0fff,0x1fe01ff00ff801fc00fe00ff007f800fc007e003f001f80ffc03fe001f000f8007c003e07ff01ff80ffc0ffe03ff01ff81ffc0ffe01ff00ff807fc07fe07ff00ff807fc07fe07ff01ff803fc01fe000f00078007c007e007f001f801fc00fe003f03ff807fc03fe01ff00078003c07fe01ff00ff803fc00fe07ff003f801fc0ffe01ff01ff807fc07fe07ff01ff81ffc0ffe03ff07ff83ffc1ffe0fff03ff81ffc0ffe07ff0fff803fc01fe1fff01ff80ffc000e000701ff80ffc01fe00ff01ff81ffc0ffe01ff00ff80ffc07fe00ff007f803fc01fe007f003f801fc00fe00ff00ff807fc03fe01ff01ff807fc00fe007f007f803fc003e003f003f800fc00fe003f003f800fc001e000f001f800fc001e000300018007c001e00010000800fc003e000f000f8007c001e003f001f8001c000e001f000f801fc003e01ff00ff83ffc000601ff0001801fc00fe07ff,0xffe0fff07ff80ffc07fe07ff03ff807fc03fe01ff00ff83ffc1ffe00ff007f803fc01fe0fff01ff80ffc0ffe07ff0fff87ffc1ffe01ff00ff80ffc3ffe07ff00ff807fc1ffe0fff0fff81ffc0ffe007f003f803fc03fe03ff00ff80ffc07fe01ff1fff83ffc1ffe0fff003f801fc3ffe0fff07ff81ffc07fe0fff01ff80ffc3ffe0fff0fff83ffc0ffe07ff0fff87ffc07fe03ff0fff83ffc0ffe0fff07ff81ffc3ffe1fff07ff81ffc0ffe0fff0fff83ffc007e003f00ff807fc01fe00ff00ff80ffc07fe00ff007f807fc03fe007f003f801fc00fe003f001f800fc007e00ff00ff807fc03fe01ff01ff807fc00fe007f007f803fc003e003f003f800fc00fe003f003f800fc001e000f000f8007c0006001f0003800040002000f000f807fc001e003f00078007c003e000f00038001c003e000700078003c007e00ff007f83ffc003e003f000f801fc00fe07ff,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f81ffc07fe003f001f800fc007e0fff01ff80ffc0ffe07ff03ff83ffc1ffe01ff00ff80ffc0ffe07ff00ff807fc0ffe0fff03ff807fc03fe001f000f800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff000f8007c0ffe03ff01ff807fc01fe0fff007f803fc1ffe03ff03ff80ffc0ffe0fff03ff83ffc1ffe07ff0fff87ffc3ffe1fff07ff83ffc1ffe0fff1fff807fc03fe3fff03ff81ffc001e000f03ff81ffc01fe00ff01ff81ffc1ffe03ff01ff81ffc0ffe01ff00ff807fc03fe00ff007f803fc01fe00ff00ff807fc03fe01ff01ff807fc00fe007f007f803fc003e003f003f800fc00fe003f003f800fc001e000f003f801fc001e000100008003c000e00030003801fc007e001f001f800fc003e003f000f8001c000e000f001f800fc007e03ff01ff83ffc000e00ff0003801fc00fe07ff,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f81ffc07fe003f001f800fc007e07ff00ff807fc07fe03ff03ff83ffc0ffe00ff007f807fc0ffe03ff007f803fc0ffe07ff03ff807fc03fe001f000f800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff000f8007c0ffe03ff01ff807fc01fe07ff007f803fc1ffe03ff03ff80ffc0ffe0fff03ff83ffc1ffe07ff0fff87ffc3ffe1fff07ff83ffc1ffe0fff1fff807fc03fe3fff03ff81ffc001e000f03ff81ffc00fe007f00ff80ffc0ffe03ff01ff81ffc07fe01ff00ff807fc03fe00ff007f803fc01fe007f007f803fc01fe00ff00ff803fc007e003f003f801fc001e001f001f8007c007e001f001f8007c000e0007003f801fc000e000300038003c001e00070001801fc007e001f001f800fc003e007f001f8000c0006001f001f801fc007e03ff01ff81ffc000e01ff0003800fc007e03ff,0xffe0fff07ff80ffc07fe07ff03ff807fc03fe01ff00ff81ffc0ffe00ff007f803fc01fe07ff00ff807fc07fe03ff07ff83ffc0ffe00ff007f807fc1ffe03ff007f803fc0ffe07ff07ff81ffc07fe007f003f803fc03fe03ff00ff80ffc07fe01ff1fff83ffc1ffe0fff003f801fc3ffe0fff07ff81ffc07fe07ff01ff80ffc7ffe0fff0fff83ffc1ffe0fff0fff8fffc0ffe07ff1fff87ffc1ffe1fff0fff83ffc7ffe3fff0fff81ffc0ffe1fff0fff87ffc007e003f01ff80ffc00fe007f00ff80ffc0ffe01ff00ff80ffc07fe00ff007f803fc01fe007f003f801fc00fe007f007f803fc01fe00ff00ff803fc007e003f003f801fc001e001f001f8007c007e001f001f8007c000e0007001f800fc0002000f00038000c000e000f0007807fc003e007f000f800fc007e001f00078000c003e0003000f8007c00fe01ff00ff81ffc003e007f000f800fc007e03ff,0x7fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f83ffc0ffe007f003f801fc00fe0fff01ff80ffc0ffe07ff07ff87ffc1ffe01ff00ff80ffc1ffe07ff00ff807fc1ffe0fff07ff80ffc07fe003f001f801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff001f800fc1ffe07ff03ff80ffc03fe0fff00ff807fc3ffe07ff07ff81ffc1ffe0fff07ff87ffc0ffe07ff1fff87ffc1ffe1fff0fff83ffc3ffe1fff0fff80ffc07fe1fff07ff83ffc003e001f01ff80ffc01fe00ff01ff81ffc0ffe01ff00ff80ffc07fe00ff007f803fc01fe007f003f801fc00fe00ff00ff807fc03fe01ff01ff807fc00fe007f007f803fc003e003f003f800fc00fe003f003f800fc001e000f001f800fc000e001f00018001c000600070007803fc003e003f000f800fc007e001f00078001c001e0007000f8007c00fe01ff00ff83ffc001e007f0007801fc00fe07ff,0xffe07ff03ff80ffc07fe03ff01ff807fc03fe01ff00ff83ffc1ffe00ff007f803fc01fe3fff07ff83ffc3ffe1fff0fff8fffc7ffe07ff03ff83ffc3ffe1fff03ff81ffc3ffe3fff0fff81ffc0ffe007f003f803fc03fe03ff00ff80ffc07fe01ff03ff81ffc0ffe07ff003f801fc07fe03ff01ff80ffc07fe0fff01ff807fc03fe01ff00ff807fc00fe007f01ff807fc007e003f00ff803fc00fe00ff007f801fc03fe01ff007f803fc07fe00ff01ff803fc007e003f000f8007c07fe03ff000f800fc007e000f00078007c003e000700038001c000e000300018000c0006007f007f807fc00fe003f001f800fc01fe01ff00ff803fc03fe03ff01ff80ffc07fe03ff00ff807fc01fe00ff000080004007e007f003f8007c003e003f001f8003c001e000f00078001c000e00070003801fc01fe007fffff8000c0006000f0007803fc003e001f00ff807fc0ffe01ff,0x7fe07ff07ff80ffc07fe07ff03ff807fc03fe01ff00ff807fc03fe00ff007f803fc01fe01ff003f801fc01fe00ff01ff80ffc03fe003f001f801fc07fe00ff001f800fc03fe01ff01ff80ffc01fe007f003f803fc03fe03ff00ff80ffc07fe01ff0fff83ffc0ffe0fff003f801fc1ffe07ff07ff81ffc07fe01ff00ff80ffc1ffe0fff07ff83ffc1ffe0fff0fff8fffc0ffe07ff1fff87ffc1ffe1fff0fff83ffc7ffe3fff0fff81ffc0ffe1fff0fff87ffc007e003f01ff80ffc003e001f003f803fc03fe00ff00ff807fc01fe03ff01ff80ffc07fe01ff00ff807fc03fe001f001f800fc007e003f003f800fc001e000f000f8007c0006000700078001c001e000700078001c00020001007f803fc000e000f000f8003c003e001f0007807fc00fe007f003f803fc00fe007f001fffffc00060003003f801fc01fe01ff03ff807fc003e01ff000f8003c001e00ff,0xffe0fff0fff83ffc1ffe1fff07ff81ffc0ffe07ff03ff80ffc07fe03ff01ff80ffc07fe03ff007f803fc03fe01ff03ff81ffc07fe007f003f803fc0ffe01ff003f801fc07fe03ff03ff81ffc03fe01ff00ff80ffc0ffe0fff03ff83ffc0ffe07ff1fff87ffc1ffe1fff00ff807fc3ffe0fff0fff87ffc1ffe03ff01ff83ffc1ffe0fff07ff83ffc07fe03ff0fff83ffc03fe01ff07ff81ffc07fe07ff03ff80ffc1ffe0fff03ff81ffc3ffe07ff0fff81ffc01fe00ff007f803fc007e003f000f800fc00fe003f003f801fc007e07ff00ff807fc03fe03ff00ff807fc01fe0007001f8003c001e000f001f8003c00060003000f800fc001e000300018007c001e0001000080004000e001f00ff80ffc003e003f003f800fc00fe007f001f81ffc03fe01ff00ff80ffc03fe01ff007f9fffc001e000f00ff807fc07fe007f03ff801fc00fe07ff003f8007c003e003f,0x1fe01ff01ff807fc07fe03ff00ff81ffc0ffe07ff03ff801fc00fe03ff01ff80ffc07fe007f000f8007c007e003f007f803fc00fe000f00078007c01fe003f00078003c00fe007f007f803fc007e01ff00ff80ffc03fe01ff03ff81ffc01fe00ff03ff80ffc03fe03ff00ff807fc07fe01ff03ff81ffc1ffe007f003f83ffc07fe0fff01ff83ffc0ffe07ff0fff87ffc07fe03ff0fff83ffc0ffe0fff07ff81ffc1ffe0fff07ff81ffc0ffe0fff03ff81ffc01fe00ff00ff807fc000e0007001f801fc01fe007f007f803fc00fe0fff01ff80ffc07fe07ff01ff80ffc03fe003f00078003c003e001f000f801fc003e001f00038001c0006001f0003800040002000f00078007c003e000701ff80ffc003e003f003f800fc00fe007f001f81ffc03fe01ff00ff80ffc03fe01ff007f9fffc001e000f00ff807fc07fe00ff07ff803fc00fe07ff003f8000c000601ff,0x7fe07ff07ff81ffc1ffe0fff03ff81ffc0ffe07ff03ff807fc03fe03ff01ff80ffc07fe01ff003f801fc01fe00ff01ff80ffc03fe003f001f801fc07fe00ff001f800fc03fe01ff01ff80ffc01fe01ff00ff80ffc0ffe07ff03ff83ffc07fe03ff0fff83ffc0ffe0fff00ff807fc1ffe07ff0fff87ffc1ffe01ff00ff83ffc1ffe1fff07ff87ffc0ffe07ff1fff87ffc07fe03ff0fff83ffc0ffe0fff07ff81ffc3ffe1fff07ff83ffc3ffe0fff0fff83ffc01fe00ff00ff807fc003e001f001f801fc01fe007f007f803fc00fe0fff01ff80ffc07fe07ff01ff80ffc03fe000f001f8007c003e001f003f8007c000e0007000f8007c001e000100008003c000e000300018001c000e000f01ff80ffc003e003f003f800fc00fe007f001f81ffc03fe01ff00ff80ffc03fe01ff007fbfffc001e000f00ff807fc07fe00ff07ff803fc00fe07ff003f8003c001e007f,0xffe0fff0fff81ffc0ffe0fff07ff80ffc07fe03ff01ff80ffc07fe01ff00ff807fc03fe03ff007f803fc03fe01ff03ff81ffc07fe007f003f803fc0ffe01ff003f801fc07fe03ff03ff81ffc03fe00ff007f807fc07fe07ff01ff81ffc0ffe03ff1fff87ffc1ffe1fff007f803fc3ffe0fff0fff83ffc0ffe03ff01ff81ffc3ffe1fff0fff87ffc0ffe07ff1fff87ffc07fe03ff0fff83ffc0ffe0fff07ff81ffc3ffe1fff07ff83ffc1ffe0fff1fff83ffc00fe007f00ff807fc007e003f001f801fc01fe007f007f803fc00fe07ff01ff80ffc07fe03ff01ff80ffc03fe000f003f8007c003e001f003f8007c000e0007001f800fc000e000300038003c001e000300038000c0006001f00ff807fc001e001f001f8007c007e003f000f80ffc01fe00ff007f807fc01fe00ff003fbfffc000e0007007f803fc03fe00ff07ff803fc007e03ff001f8007c003e007f,0x3fe03ff03ff80ffc0ffe07ff01ff80ffc07fe03ff01ff803fc01fe01ff00ff807fc03fe00ff001f800fc00fe007f00ff807fc01fe001f000f800fc03fe007f000f8007c01fe00ff00ff807fc00fe00ff007f807fc07fe03ff01ff81ffc03fe01ff07ff81ffc07fe07ff007f803fc0ffe03ff07ff83ffc0ffe00ff007f81ffc0ffe1fff03ff87ffc1ffe0fff1fff8fffc0ffe07ff1fff87ffc1ffe1fff0fff83ffc3ffe1fff0fff83ffc1ffe1fff07ff83ffc00fe007f01ff80ffc001e000f003f803fc03fe00ff00ff807fc01fe07ff03ff81ffc0ffe03ff01ff80ffc07fe003f000f8007c007e003f001f801fc003e001f00078003c0002000f00038000c000e000f00078003c003e000300ff807fc001e001f001f8007c007e003f000f80ffc01fe00ff007f807fc01fe00ff003fbfffc000e0007007f803fc03fe01ff07ff807fc007e03ff001f8001c000e01ff,0x3fe03ff03ff80ffc0ffe07ff01ff81ffc0ffe07ff03ff803fc01fe03ff01ff80ffc07fe00ff001f800fc00fe007f00ff807fc01fe001f000f800fc03fe007f000f8007c01fe00ff00ff807fc00fe01ff00ff80ffc07fe03ff03ff83ffc03fe01ff07ff81ffc07fe07ff00ff807fc0ffe03ff07ff83ffc1ffe00ff007f83ffc0ffe1fff03ff87ffc1ffe0fff1fff8fffc0ffe07ff1fff87ffc1ffe1fff0fff83ffc3ffe1fff0fff83ffc1ffe1fff07ff83ffc01fe00ff01ff80ffc001e000f003f803fc03fe00ff00ff807fc01fe0fff03ff81ffc0ffe07ff03ff81ffc07fe001f000f8007c007e003f001f800fc001e000f00078003c000e001f00018001c0006000700038003c001e000701ff80ffc003e003f003f800fc00fe007f001f81ffc03fe01ff00ff80ffc03fe01ff007fbfffc001e000f00ff807fc07fe01ff0fff807fc00fe07ff003f8001c000e00ff,0x1fe01ff01ff807fc07fe03ff00ff87ffc1ffe0fff07ff801fc00fe0fff07ff83ffc0ffe007f000f8007c007e003f007f803fc00fe000f00078007c01fe003f00078003c00fe007f007f803fc007e07ff03ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff81ffc07fe01ff03ff81ffc7ffe007f003f81ffc07fe07ff01ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff807fc0ffe07ff01ff80ffc0ffe03ff03ff80ffc07fe03ff003f801fc000e000700078007c007e001f001f800fc003e03ff007f803fc01fe01ff007f803fc00fe000f00018000c000e000700038007c003e000f000080004001e003f000f8001c000e003f000f8007c00fe001f007f807fc00fe00ff00ff803fc03fe01ff007f81ffc0ffe07ff03ff80ffc07fe03ff01ff8fffc007e003f03ff807fc03fe003f01ff800fc03fe0fff00ff8000c03fe0003,0xffe0fff0fff83ffc3ffe0fff07ff83ffc1ffe0fff07ff80ffc07fe07ff03ff81ffc0ffe03ff007f803fc03fe01ff03ff81ffc07fe007f003f803fc0ffe01ff003f801fc07fe03ff03ff81ffc03fe03ff01ff81ffc1ffe0fff07ff87ffc0ffe07ff0fff87ffc1ffe1fff01ff80ffc1ffe0fff07ff83ffc3ffe03ff01ff81ffc0ffe07ff03ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff807fc0ffe07ff01ff80ffc1ffe03ff07ff80ffc03fe01ff003f801fc007e003f00078007c007e001f001f800fc003e03ff007f803fc01fe01ff007f803fc00fe0003000f8001c000e0007000f8001c0002000100078007c003e00070003800fc003e01ff00018000c001e003f007f807fc007e007f007f801fc01fe00ff003f81ffc07fe03ff01ff80ffc07fe03ff00ff8fffc003e001f01ff807fc03fe003f01ff800fc01fe0fff007f8007c007e001f,0x7fe07ff03ff81ffc1ffe03ff01ff87ffc1ffe07ff07ff807fc03fe0fff03ff87ffc3ffe01ff003f801fc01fe00ff01ff80ffc03fe003f001f801fc07fe00ff001f800fc03fe01ff01ff80ffc01fe0fff07ff87ffc0ffe07ff07ff83ffc07fe03ff03ff81ffc0ffe07ff07ff83ffc07fe03ff01ff80ffc1ffe01ff00ff807fc03fe01ff00ff807fc00fe007f01ff807fc007e003f00ff803fc00fe00ff007f801fc03fe01ff007f803fc07fe00ff01ff803fc0ffe07ff000f8007c003e001f00018001c001e000700078003c000e00ff001f800fc007e007f001f800fc003e000300038003c00020001000080004000e000f00078001c007e001f000f8007c003e00ff00078003c007e007f001f801fc01fe01ff01ff807fc07fe03ff00ff807fc03fe01ff00ff803fc01fe00ff007f83ffc00fe007f07ff801fc00fe000f007f8003c07fe03ff01ff8003c01fe000f,0x3fe03ff03ff80ffc0ffe07ff01ff8fffc3ffe1fff0fff803fc01fe1fff0fff87ffc1ffe00ff001f800fc00fe007f00ff807fc01fe001f000f800fc03fe007f000f8007c01fe00ff00ff807fc00fe0fff07ff83ffc07fe03ff0fff83ffc03fe01ff07ff81ffc07fe07ff03ff83ffc0ffe03ff07ff83ffc7ffe00ff007f81ffc0ffe07ff03ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff807fc0ffe07ff01ff80ffc1ffe03ff07ff80ffc0ffe07ff003f801fc001e000f00078007c007e001f001f800fc003e03ff007f803fc01fe01ff007f803fc00fe000f000080004000e000700038003c001e000700018001c003e001f000f8003c001e007f00078003c007e003f007f807fc01fe01ff01ff807fc07fe03ff00ff81ffc0ffe07ff03ff80ffc07fe03ff01ff8fffc00fe007f07ff807fc03fe003f01ff800fc07fe0fff01ff8001c01fe0007,0x3fe03ff03ff80ffc0ffe07ff01ff8fffc3ffe0fff0fff803fc01fe1fff07ff87ffc1ffe00ff001f800fc00fe007f00ff807fc01fe001f000f800fc03fe007f000f8007c01fe00ff00ff807fc00fe0fff07ff83ffc07fe03ff0fff83ffc03fe01ff07ff81ffc07fe07ff03ff83ffc0ffe03ff03ff81ffc3ffe00ff007f80ffc07fe03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff803fc07fe03ff00ff807fc0ffe01ff03ff807fc0ffe07ff001f800fc001e000f00038003c003e000f000f8007c001e01ff003f801fc00fe00ff003f801fc007e000700018001c0006000300018007c001e000f00038000c003e003f001f8003c001e007f000f8007c00fe003f003f803fc01fe01ff01ff807fc07fe03ff00ff80ffc07fe03ff01ff807fc03fe01ff00ff87ffc00fe007f07ff803fc01fe001f00ff8007c07fe07ff01ff8001c03fe0007,0xffe0fff07ff83ffc3ffe07ff03ff87ffc3ffe0fff0fff80ffc07fe0fff07ff83ffc1ffe03ff007f803fc03fe01ff03ff81ffc07fe007f003f803fc0ffe01ff003f801fc07fe03ff03ff81ffc03fe07ff03ff83ffc1ffe0fff0fff87ffc0ffe07ff07ff83ffc1ffe0fff03ff81ffc0ffe07ff03ff81ffc3ffe03ff01ff80ffc07fe03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff803fc07fe03ff00ff807fc0ffe01ff03ff807fc07fe03ff001f800fc007e003f00038003c003e000f000f8007c001e01ff003f801fc00fe00ff003f801fc007e000100078001c00060003000f8000c0006000700078003c007e000f0007800fc007e01ff00038001c003e007f003f803fc00fe00ff00ff803fc03fe01ff007f80ffc07fe03ff01ff807fc03fe01ff00ff87ffc007e003f03ff803fc01fe001f00ff8007c03fe07ff00ff8007c00fe001f,0x7fe07ff07ff81ffc1ffe0fff03ff87ffc3ffe1fff0fff807fc03fe0fff07ff83ffc1ffe01ff003f801fc01fe00ff01ff80ffc03fe003f001f801fc07fe00ff001f800fc03fe01ff01ff80ffc01fe07ff03ff83ffc0ffe07ff0fff87ffc07fe03ff0fff83ffc0ffe0fff03ff81ffc1ffe07ff07ff83ffc7ffe01ff00ff81ffc0ffe07ff03ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff807fc0ffe07ff01ff80ffc1ffe03ff07ff80ffc07fe03ff003f801fc003e001f00078007c007e001f001f800fc003e03ff007f803fc01fe01ff007f803fc00fe0007000f8000c000e000700078001c000e000300038003c007e000f00078007c003e00ff00038001c003e007f007f807fc00fe00ff00ff803fc03fe01ff007f81ffc0ffe07ff03ff80ffc07fe03ff01ff8fffc007e003f03ff807fc03fe003f01ff800fc03fe0fff00ff8003c00fe000f,0x1ffe0fff07ff81ffc0ffe07ff03ff80ffc07fe03ff01ff87ffc3ffe01ff00ff807fc03fe1fff03ff81ffc1ffe0fff1fff8fffc3ffe03ff01ff81ffc7ffe0fff01ff80ffc3ffe1fff1fff83ffc1ffe00ff007f807fc07fe07ff01ff81ffc0ffe03ff07ff83ffc1ffe0fff007f803fc0ffe07ff03ff81ffc0ffe1fff03ff80ffc07fe03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff803fc07fe03ff00ff807fc0ffe01ff03ff807fc00fe007f001f800fc03fe01ff0007801fc003e00070003800fc007e000300018003c000e00070003800040002003f003f803fc00fe001f000f8007c00fe00ff007f801fc07fe01ff00ff807fc03fe07ff007f803fc03fe01ff00018007c00fe00ff007f800fc007e007f003f8007c003e001f000f8003c001e000f0007803fc03fe00ff7fff8001c000e001f000f801fc007e003f01ff803fc1ffe00ff,0x1ffe03ff01ff81ffc0ffe01ff00ff80ffc07fe03ff01ff81ffc3ffe01ff00ff807fc03fe1fff07ff83ffc3ffe0fff07ff8fffc7ffe07ff03ff83ffc7ffe1fff03ff81ffc7ffe3fff1fff83ffc1ffe00ff007f807fc07fe07ff01ff81ffc0ffe03ff01ff80ffc07fe03ff007f803fc03fe01ff00ff807fc0ffe07ff03ff803fc01fe00ff007f803fc007e003f00ff803fc003e001f007f801fc007e007f003f800fc01fe00ff003f801fc03fe007f00ff801fc00fe007f00078003c07fe03ff001f8007c003e001f000f8003c001e000f00038000c0006000100008001c000e007f007f807fc007e007f001f800fc01fe01ff00ff803fc07fe03ff01ff80ffc07fe07ff00ff807fc03fe01ff000f8000c00fe00ff007f800fc007e007f003f8007c003e001f000f8003c001e000f0007803fc03fe00ff7fff8001c000e00070003807fc007e003f01ff807fc1ffe01ff,0x1ffe03ff01ff83ffc1ffe01ff00ff81ffc0ffe03ff03ff81ffc3ffe03ff01ff80ffc07fe1fff07ff83ffc3ffe0fff07ff8fffc7ffe07ff03ff83ffc7ffe1fff03ff81ffc7ffe3fff1fff83ffc1ffe01ff00ff80ffc0ffe0fff03ff81ffc1ffe07ff01ff80ffc07fe03ff00ff807fc03fe01ff00ff807fc0ffe07ff07ff803fc01fe00ff007f803fc007e003f00ff803fc003e001f007f801fc007e007f003f800fc01fe00ff003f801fc03fe007f00ff801fc01fe00ff00078003c07fe03ff000f8007c003e000f00078003c001e00070001800040002000300038001c001e007f007f807fc007e003f001f800fc01fe01ff00ff803fc0ffe03ff01ff80ffc07fe0fff00ff807fc07fe03ff00078001c01fe01ff00ff801fc00fe00ff007f800fc007e003f001f8007c003e001f000f807fc07fe01ff7fff8003c001e00070003803fc00fe007f03ff807fc3ffe01ff,0xffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc1ffe03ff00ff80ffc07fe0fff03ff81ffc1ffe07ff03ff87ffc3ffe03ff01ff81ffc3ffe0fff01ff80ffc3ffe1fff0fff81ffc0ffe01ff00ff80ffc0ffe0fff01ff80ffc0ffe07ff00ff807fc03fe01ff00ff807fc01fe00ff007f803fc07fe03ff07ff801fc00fe007f003f801fc003e001f007f801fc001e000f003f800fc003e003f001f8007c00fe007f001f800fc01fe003f007f800fc01fe00ff00038001c03fe01ff001f8003c001e001f000f8001c000e000f00038000c000e000700018003c001e003f003f803fc003e007f000f8007c00fe00ff007f801fc07fe01ff00ff807fc03fe0fff007f803fc07fe03ff000f8001c01fe01ff00ff801fc00fe00ff007f800fc007e003f001f8007c003e001f000f807fc07fe01ff3fff8003c001e00030001807fc00fe007f03ff803fc1ffe00ff,0x3ffe07ff03ff83ffc1ffe03ff01ff81ffc0ffe07ff03ff83ffc3ffe03ff01ff80ffc07fe1fff03ff81ffc1ffe0fff0fff8fffc3ffe03ff01ff81ffc7ffe0fff01ff80ffc3ffe1fff1fff87ffc1ffe01ff00ff80ffc0ffe0fff03ff83ffc1ffe07ff03ff81ffc0ffe07ff00ff807fc07fe03ff01ff80ffc1ffe0fff07ff807fc03fe01ff00ff807fc00fe007f01ff807fc007e003f00ff803fc00fe00ff007f801fc03fe01ff007f803fc07fe00ff01ff803fc01fe00ff000f8007c03fe01ff0007800fc003e000700038007c003e000300008007c0006000700078000c000e003f003f803fc00fe001f000f8007c00fe00ff007f801fc07fe01ff00ff807fc03fe0fff007f803fc07fe03ff00038003c01fe01ff00ff801fc00fe00ff007f800fc007e003f001f8007c003e001f000f807fc07fe01ff7fff8003c001e000f0007801fc00fe007f03ff803fc1ffe00ff,0x3ffe0fff07ff83ffc1ffe07ff03ff81ffc0ffe07ff03ff83ffc1ffe03ff01ff80ffc07fe0fff01ff80ffc0ffe07ff0fff87ffc1ffe01ff00ff80ffc3ffe07ff00ff807fc1ffe0fff0fff87ffc0ffe01ff00ff80ffc0ffe0fff03ff83ffc1ffe07ff07ff83ffc1ffe0fff00ff807fc0ffe07ff03ff81ffc1ffe0fff07ff80ffc07fe03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff803fc07fe03ff00ff807fc0ffe01ff03ff807fc01fe00ff001f800fc01fe00ff0003800fc001e000300018007c007e000100038007c000e000f00078001c0006001f001f801fc007e000f00078003c007e007f003f800fc03fe00ff007f803fc01fe07ff003f801fc03fe03ff00038007c01fe01ff00ff801fc00fe00ff007f800fc007e003f001f8007c003e001f000f807fc07fe01ff3fff8003c001e001f000f800fc00fe007f03ff801fc0ffe007f,0xffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc0ffe03ff00ff81ffc0ffe07ff00ff807fc07fe03ff03ff83ffc0ffe00ff007f807fc1ffe03ff007f803fc0ffe07ff07ff81ffc07fe07ff01ff81ffc1ffe0fff01ff80ffc0ffe07ff00ff807fc03fe01ff03ff81ffc01fe00ff007f803fc07fe03ff03ff801fc00fe007f003f801fc003e001f007f801fc001e000f003f800fc003e003f001f8007c00fe007f001f800fc01fe003f007f800fc07fe03ff00038001c00fe007f00078000c0006001f0007800040002003f000f8003c003e001f0007800fc007e000f000f800fc000e001f00038001c003e003f001f8007c01fe007f003f801fc00fe03ff001f800fc01fe01ff003f8007c07fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f801fc00fe007f003f81ffc03fe01ff1fff800fc007e000300ff8000c03fe01ff07ff800fc07fe003f,0x1ffe0fff07ff87ffc3ffe07ff03ff83ffc1ffe0fff07ff81ffc0ffe07ff03ff81ffc0ffe07ff00ff807fc07fe03ff07ff83ffc0ffe00ff007f807fc1ffe03ff007f803fc0ffe07ff07ff83ffc07fe03ff01ff81ffc1ffe1fff07ff87ffc1ffe0fff07ff83ffc1ffe0fff01ff80ffc0ffe07ff03ff81ffc3ffe07ff03ff80ffc07fe03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff803fc07fe03ff00ff807fc0ffe01ff03ff807fc03fe01ff001f800fc00fe007f00018007c000e000100008003c003e01ff0007800fc001e001f000f8003c000e000f000f800fc003e000700038001c003e003f001f8007c01fe007f003f801fc00fe03ff001f800fc01fe01ff0007800fc03fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f800fc007e003f001f80ffc03fe01ff1fff8007c003e001f001f8007c01fe00ff07ff800fc07fe003f,0x1ffe03ff01ff87ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc0ffe07ff01ff83ffc1ffe07ff00ff807fc07fe03ff07ff83ffc0ffe00ff007f807fc1ffe03ff007f803fc0ffe07ff07ff83ffc07fe0fff03ff83ffc3ffe1fff03ff81ffc1ffe0fff01ff80ffc07fe03ff07ff83ffc03fe01ff00ff807fc0ffe07ff03ff803fc01fe00ff007f803fc007e003f00ff803fc003e001f007f801fc007e007f003f800fc01fe00ff003f801fc03fe007f00ff801fc0ffe07ff00078003c00fe007f0007800040002000f00038000c000e007f001f8007c007e003f000f800fc003e000f000f800fc000e000f00038001c003e003f001f8007c01fe007f003f801fc00fe03ff001f800fc01fe01ff001f800fc07fe07ff07ff80ffc07fe07ff03ff807fc03fe01ff00ff803fc01fe00ff007f83ffc03fe01ff1fff801fc00fe0007007f8001c07fe03ff07ff800fc07fe003f,0xffe03ff01ff83ffc1ffe01ff00ff83ffc0ffe03ff03ff80ffc07fe07ff01ff83ffc1ffe03ff007f803fc03fe01ff03ff81ffc07fe007f003f803fc0ffe01ff003f801fc07fe03ff03ff81ffc03fe0fff03ff83ffc1ffe0fff03ff81ffc0ffe07ff01ff80ffc07fe03ff07ff83ffc03fe01ff00ff807fc0ffe03ff01ff803fc01fe00ff007f803fc007e003f00ff803fc003e001f007f801fc007e007f003f800fc01fe00ff003f801fc03fe007f00ff801fc0ffe07ff00078003c007e003f00038000c000e000f00078001c0006007f001f8007c007e003f000f801fc007e000700078007c0006001f00018000c001e001f000f8003c00fe003f001f800fc007e01ff000f8007c00fe00ff003f800fc03fe03ff03ff80ffc07fe07ff01ff807fc03fe01ff00ff803fc01fe00ff007f83ffc01fe00ff0fff801fc00fe000700ff8001c07fe03ff03ff8007c03fe001f,0xffe0fff07ff83ffc3ffe07ff03ff87ffc3ffe0fff0fff80ffc07fe0fff07ff83ffc1ffe03ff007f803fc03fe01ff03ff81ffc07fe007f003f803fc0ffe01ff003f801fc07fe03ff03ff81ffc03fe07ff03ff83ffc1ffe0fff0fff87ffc0ffe07ff07ff83ffc1ffe0fff03ff81ffc0ffe07ff03ff81ffc3ffe03ff01ff80ffc07fe03ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff803fc07fe03ff00ff807fc0ffe01ff03ff807fc07fe03ff001f800fc007e003f00008003c000e000300038003c001e01ff000f801fc003e003f001f8007c001e000700078007c003e000300018000c001e001f000f8003c00fe003f001f800fc007e01ff000f8007c00fe00ff000f801fc03fe03ff03ff807fc03fe03ff01ff803fc01fe00ff007f801fc00fe007f003f81ffc01fe00ff0fff800fc007e001f003f8007c03fe01ff03ff8007c03fe001f,0x1ffe07ff03ff87ffc3ffe03ff01ff87ffc1ffe07ff07ff81ffc0ffe0fff03ff83ffc1ffe07ff00ff807fc07fe03ff07ff83ffc0ffe00ff007f807fc1ffe03ff007f803fc0ffe07ff07ff83ffc07fe07ff03ff83ffc3ffe1fff07ff83ffc1ffe0fff03ff81ffc0ffe07ff03ff81ffc07fe03ff01ff80ffc1ffe07ff03ff807fc03fe01ff00ff807fc00fe007f01ff807fc007e003f00ff803fc00fe00ff007f801fc03fe01ff007f803fc07fe00ff01ff803fc07fe03ff000f8007c00fe007f00038007c0006000700018001c001e00ff000f800fc003e003f001f8007c001e000f000f800fc001e000700038001c003e003f001f8007c01fe007f003f801fc00fe03ff001f800fc01fe01ff000f801fc07fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f801fc00fe007f003f81ffc03fe01ff1fff800fc007e000f003f8003c03fe01ff07ff800fc07fe003f,0x7e007f007f801fc01fe00ff003f83ffc07fe03ff01ff8007c003e07ff01ff80ffc03fe001f00038001c001e000f001f800fc003e000300018001c007e000f00018000c003e001f001f800fc001e03ff01ff807fc00fe007f01ff807fc007e003f00ff803fc00fe00ff007f80ffc01fe007f00ff807fc7ffe001f000f83ffc01fe03ff007f80ffc0ffe07ff03ff83ffc07fe03ff03ff81ffc0ffe07ff01ff80ffc07fe03ff07ff807fc03fe0fff00ff807fc03fe03ff00ff807fc00020001001f801fc01fe007f007f803fc00fe0fff01ff80ffc07fe07ff01ff80ffc03fe003f00078003c003e001f000f801fc00fe003f00038001c001e007f000f8001c000e003f001f801fc00fe001f01ff81ffc00fe00ff00ff803fc03fe01ff007f87ffc0ffe07ff03ff83ffc0ffe07ff01ff87ffc007e003f03ff81ffc0ffe00ff07ff803fc03fe03ff00ffffffc00060003,0x3fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc07fe00ff003f807fc03fe03ff03ff81ffc1ffe01ff00ff81ffc1ffe03ff01ff80ffc0ffe0fff01ff80ffc0ffe0fff03ff807fc03fe03ff007f807fc07fe03ff007f803fc03fe01ff003f801fc00fe007f01ff80ffc007e003f001f800fc01fe00ff07ff8007c003e001f000f8007c000e0007001f8007c00060003000f8003c000e000f00078001c003e001f00078003c007e000f001f8003c07fe01ff00008000403fe01ff001f8003c001e007f001f8001c000e003f000f8003c003e001f0007800fc007e003f003f803fc003e007f000f8007c00fe00ff007f801fc07fe01ff00ff807fc03fe0fff007f803fc07fe07ff003f8007c07fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f801fc00fe007f003f81ffc0ffe07ff0fff800fc007fffff00018000c03fe01ff01ff803fc1ffe00ff,0x7e007f003f8007c003e003f001f8003c001e000f0007803fc00fe000700038001c000e01ff01ff81ffc0ffe00ff007f807fc03fe03ff01ff801fc01fe01ff007f807fc01fe01ff007f800fc007e000300018001c001e001f00078007c003e000f00ff801fc00fe007f00018000c01fe007f003f800fc003e01ff000f8007c03fe007f007f801fc01fe01ff007f807fc03fe00ff01ff80ffc07fe03ff00ff807fc03fe01ff0fff800fc007e07ff007f803fc0002000101ff807fc03fe03ff01ff81ffc0ffe01ff00ff80ffc07fe00ff007f803fc01fe007f003f801fc00fe03ff03ff81ffc0ffe07ff03ff81ffc03fe01ff01ff80ffc00fe00ff00ff803fc03fe00ff00ff803fc007e003f001f800fc007e000f0007801fc007e00070003800fc003e000f000f8007c001e003f001f8007c003e007f000f801fc003e01ff00ff80ffffffe00030001807fc03fe03ff,0xffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc1ffe03ff00ff80ffc07fe03ff03ff81ffc0ffe07ff03ff807fc03fe03ff01ff801fc01fe01ff007f807fc01fe01ff007f800fc007e01ff00ff800fc00fe007f000f8007c007e003f00078003c001e000f007f801fc000e000700038001c003e001f00ff801fc00fe000300018007c007e003f00078003c003e001f00038001c000e000700018000c00060003001f801fc007e000100008000401fe07ff0007803fc03fe0fff00ff801fc00fe03ff00ff800fc007e01ff007f801fc01fe00ff003f807fc03fe01ff01ff81ffc01fe03ff007f803fc07fe07ff03ff80ffc1ffe0fff07ff81ffc0ffe3fff03ff81ffc3ffe1fff01ff803fc3ffe07ff03ff83ffc1ffe03ff01ff81ffc0ffe07ff03ff80ffc07fe03ff01ff83ffc1ffe3fff07ff807fc03feffff000f8007c1ffe01ff00ff81ffc07fe03ff,0x7e000f0007801fc007e00070003800fc003e000f000f8007c00fe001f0007800fc007e007f007f807fcfffe003f001f803fc03fe01ff007f81ffc07fe03ff01ff80ffc3ffe01ff00ff81ffc0ffe007f000f803fc03fe03ff00ff80ffc07fe01ff00ff807fc03fe01ff003f801fc01fe00ff007f803fc07fe03ff01ff8000c0006007f003f8000c000e000f00038003c001e0007007f800fc007e003f003f800fc007e001f0000800040002003f001f801fc3ffe003f007f8003c1ffe01ff00ff801fc00fe03ff00ff800fc007e01ff007f801fc01fe00ff003f807fc03fe01ff01ff81ffc01fe03ff007f803fc07fe07ff03ff80ffc1ffe0fff07ff81ffc0ffe1fff03ff81ffc0ffe07ff01ff803fc0ffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe03ff01ff80ffc07fe0fff01ff807fc03fe3fff000f8007c1ffe007f003f81ffc07fe03ff,0x7fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc0ffe01ff007f80ffc07fe07ff07ff83ffc1ffe03ff01ff80ffc07fe07ff03ff803fc03fe03ff00ff80ffc03fe03ff00ff801fc00fe03ff00ff801fc01fe00ff001f800fc00fe007f000f8007c003e001f00ff803fc001e000f00078003c007e003f01ff800fc007e000700038003c00fe001f00038001c007e003f00018000c001e000700038001c00020001000f801fc003e000300018007c03fe03ff000f801fc07fe1fff01ff803fc01fe07ff01ff801fc00fe03ff00ff803fc03fe01ff007f80ffc07fe03ff03ff83ffc03fe07ff00ff807fc0ffe0fff07ff81ffc3ffe1fff0fff83ffc1ffe7fff07ff83ffc7ffe3fff03ff807fc7ffe0fff07ff87ffc3ffe07ff03ff83ffc1ffe0fff07ff81ffc0ffe07ff03ff87ffc3ffe7fff0fff80ffc07ffffff001f800fc3ffe03ff01ff83ffc0ffe07ff,0xffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc1ffe03ff00ff81ffc0ffe07ff07ff83ffc1ffe07ff03ff80ffc07fe07ff03ff803fc03fe03ff00ff80ffc03fe03ff00ff801fc00fe03ff01ff801fc01fe00ff001f800fc00fe007f000f8007c003e001f00ff803fc001e000f00078003c007e003f01ff801fc00fe00070003800fc003e001f000f8007c001e000f00078001c00060003000080004000e0007001f800fc00fe0003000f8000c03fe07ff0003807fc07fe07ff007f800fc007e01ff007f8007c003e00ff003f800fc00fe007f001f803fc01fe00ff00ff80ffc00fe01ff003f801fc03fe03ff01ff807fc1ffe07ff03ff81ffc0ffe3fff01ff80ffc1ffe1fff00ff801fc1ffe0fff07ff81ffc0ffe07ff03ff80ffc07fe03ff01ff807fc03fe01ff00ff87ffc3ffe1fff0fff803fc01ffffff00078003c0ffe03ff01ff80ffc0ffe03ff,0xffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc1ffe03ff00ff81ffc0ffe0fff0fff87ffc3ffe07ff03ff81ffc0ffe0fff07ff807fc07fe07ff01ff81ffc07fe07ff01ff803fc01fe07ff01ff803fc03fe01ff003f801fc01fe00ff001f800fc007e003f01ff807fc003e001f000f8007c00fe007f03ff801fc00fe000f00078007c003e001f00078003c001e000f00038000c0002000100018001c000e000f001f800fc007e000700078001c07fe07ff0003803fc0ffe07ff007f800fc007e01ff007f8007c003e00ff003f800fc00fe007f001f803fc01fe00ff00ff80ffc00fe01ff003f801fc03fe03ff01ff807fc1ffe07ff03ff81ffc0ffe3fff01ff80ffc1ffe1fff00ff801fc1ffe1fff0fff81ffc0ffe0fff07ff80ffc07fe03ff01ff807fc03fe01ff00ff87ffc3ffe1fff1fff803fc01ffffff00078003c0ffe07ff03ff80ffc1ffe03ff,0x7fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc0ffe01ff007f80ffc07fe07ff07ff83ffc3ffe03ff01ff81ffc0ffe07ff03ff807fc07fe07ff01ff81ffc07fe07ff01ff803fc01fe07ff00ff803fc03fe01ff003f801fc01fe00ff001f800fc007e003f01ff807fc003e001f000f8007c00fe007f03ff800fc007e000f0007800fc001e000f000f8007c000e000700078001c0006000700038000c001e000f000f8007c00fe0007000f8001c07fe03ff0001807fc07fe03ff003f8007c003e00ff003f8003c001e007f001f8007c007e003f000f801fc00fe007f007f807fc007e00ff001f800fc01fe01ff00ff803fc0ffe03ff01ff80ffc07fe1fff00ff807fc0ffe0fff007f800fc0ffe0fff07ff80ffc07fe07ff03ff807fc03fe01ff00ff803fc01fe00ff007f83ffc1ffe0fff1fff801fc00ffffff00038001c07fe03ff03ff807fc1ffe01ff,0x7fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc0ffe01ff007f80ffc07fe07ff07ff87ffc3ffe03ff01ff81ffc0ffe0fff07ff807fc07fe07ff01ff81ffc07fe07ff01ff803fc01fe07ff00ff803fc03fe01ff003f801fc01fe00ff001f800fc007e003f01ff807fc003e001f000f8007c00fe007f03ff800fc007e000f00078003c007e001f00038001c003e001f000180004003e000300038003c00060007000f801fc003e000700038003c07fe03ff0007801fc0ffe0fff00ff801fc00fe03ff00ff800fc007e01ff007f801fc01fe00ff003f807fc03fe01ff01ff81ffc01fe03ff007f803fc07fe07ff03ff80ffc3ffe0fff07ff83ffc1ffe7fff03ff81ffc3ffe3fff01ff803fc3ffe1fff0fff83ffc1ffe0fff07ff81ffc0ffe07ff03ff80ffc07fe03ff01ff8fffc7ffe3fff1fff807fc03ffffff000f8007c1ffe07ff03ff81ffc1ffe07ff,0x3fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc07fe00ff003f807fc03fe03ff03ff83ffc3ffe01ff00ff81ffc0ffe0fff03ff807fc07fe07ff01ff81ffc07fe07ff01ff803fc01fe03ff007f803fc03fe01ff003f801fc01fe00ff001f800fc007e003f01ff807fc003e001f000f8007c00fe007f03ff8007c003e000f00078001c007e000f00018000c003e003f00008001c003e000700078003c000e00030007800fc001e000700038007c07fe01ff000f800fc0ffe0fff01ff803fc01fe07ff01ff801fc00fe03ff00ff803fc03fe01ff007f80ffc07fe03ff03ff83ffc03fe07ff00ff807fc0ffe0fff07ff81ffc7ffe1fff0fff87ffc3ffeffff07ff83ffc7ffe3fff03ff807fc7ffe0fff07ff87ffc3ffe07ff03ff83ffc1ffe0fff07ff81ffc0ffe07ff03ff87ffc3ffe7fff0fff80ffc07ffffff001f800fc3ffe03ff01ff83ffc1ffe0fff,0x1fe003f001f807fc01fe001f000f803fc00fe003f003f801fc03fe007f001f803fc01fe01ff01ff81ffc3ffe00ff007f80ffc0ffe07ff01ff81ffc1ffe0fff03ff81ffc1ffe07ff03ff80ffc07fe01ff003f80ffc0ffe07ff00ff807fc07fe03ff007f803fc01fe00ff00ff807fc00fe007f003f801fc03fe01ff07ff8003c001e003f001f8003c00060003000f8003c00020001001f8007c001e001f000f8003c007e003f00038001c003e001f003f8007c0ffe00ff00ff8000c07fe03ff003f8007c003e00ff003f8003c001e007f001f8007c007e003f000f801fc00fe007f007f807fc007e00ff001f800fc01fe01ff00ff803fc0ffe03ff01ff80ffc07fe1fff00ff807fc0ffe0fff007f800fc0ffe07ff03ff80ffc07fe03ff01ff807fc03fe01ff00ff803fc01fe00ff007f83ffc1ffe0fff07ff801fc00feffff00038001c07fe01ff00ff807fc1ffe01ff,0x1fe003f001f807fc01fe001f000f803fc00fe003f003f801fc03fe007f001f803fc01fe01ff01ff81ffc7ffe00ff007f80ffc0ffe07ff01ff80ffc0ffe0fff03ff83ffc0ffe07ff03ff807fc03fe01ff003f807fc07fe03ff007f803fc03fe01ff003f801fc00fe007f00ff807fc007e003f001f800fc01fe00ff07ff8003c001e001f000f8000c003e0007000080004001e001f00ff8003c007e000f000f8007c001e000700038007c000e000f0007800fc0ffe00ff001f8007c1ffe07ff01ff803fc01fe07ff01ff801fc00fe03ff00ff803fc03fe01ff007f80ffc07fe03ff03ff83ffc03fe07ff00ff807fc0ffe0fff07ff81ffc7ffe1fff0fff87ffc3ffe7fff07ff83ffc3ffe1fff03ff807fc3ffe07ff03ff87ffc3ffe03ff01ff83ffc1ffe07ff07ff81ffc0ffe07ff03ff83ffc1ffe3fff07ff80ffc07feffff001f800fc3ffe01ff00ff83ffc1ffe0fff,0x1fe003f001f807fc01fe001f000f803fc00fe003f003f801fc03fe007f001f803fc01fe01ff01ff81ffc7ffe00ff007f80ffc0ffe07ff01ff83ffc1ffe0fff07ff83ffc3ffe07ff03ff81ffc0ffe01ff003f80ffc0ffe0fff01ff80ffc0ffe07ff00ff807fc03fe01ff00ff807fc01fe00ff007f803fc07fe03ff07ff8003c001e007f003f8003c0002000100078001c00060007003f800fc003e003f001f8007c007e001f00038001c001e003f001f800fc1ffe00ff007f8001c0ffe07ff007f800fc007e01ff007f8007c003e00ff003f800fc00fe007f001f803fc01fe00ff00ff80ffc00fe01ff003f801fc03fe03ff01ff807fc1ffe07ff03ff81ffc0ffe3fff01ff80ffc1ffe1fff00ff801fc1ffe07ff03ff81ffc0ffe03ff01ff80ffc07fe03ff01ff807fc03fe01ff00ff83ffc1ffe1fff07ff803fc01feffff00078003c0ffe01ff00ff80ffc1ffe03ff,0xfe001f000f803fc00fe000f0007801fc007e001f001f800fc01fe003f000f801fc00fe00ff00ff80ffc7ffe007f003f807fc07fe03ff00ff83ffc0ffe07ff03ff81ffc3ffe03ff01ff81ffc0ffe00ff001f807fc07fe07ff01ff80ffc0ffe03ff00ff807fc03fe01ff007f803fc01fe00ff007f803fc07fe03ff03ff8001c000e007f003f8001c0006000700078003c000e0003003f800fc003e003f001f8007c00fe003f00018000c003e003f003f800fc1ffe007f00ff8001c0ffe03ff007f800fc007e01ff007f8007c003e00ff003f800fc00fe007f001f803fc01fe00ff00ff80ffc00fe01ff003f801fc03fe03ff01ff807fc1ffe07ff03ff81ffc0ffe3fff01ff80ffc1ffe0fff00ff801fc1ffe03ff01ff81ffc0ffe01ff00ff80ffc07fe03ff01ff807fc03fe01ff00ff81ffc0ffe1fff03ff803fc01fe7fff00078003c0ffe00ff007f80ffc0ffe03ff,0xfe001f000f803fc00fe000f0007801fc007e001f001f800fc01fe003f000f801fc00fe00ff00ff80ffcfffe007f003f807fc07fe03ff00ff81ffc0ffe07ff03ff81ffc1ffe03ff01ff80ffc07fe00ff001f807fc07fe07ff00ff807fc07fe03ff007f803fc01fe00ff007f803fc00fe007f003f801fc03fe01ff03ff8001c000e003f001f80004001e000700018001c001e000f00ff8007c00fe001f001f800fc003e000f00018007c0006001f000f801fc1ffe007f003f8007c3ffe03ff01ff803fc01fe07ff01ff801fc00fe03ff00ff803fc03fe01ff007f80ffc07fe03ff03ff83ffc03fe07ff00ff807fc0ffe0fff07ff81ffc3ffe1fff0fff83ffc1ffe3fff07ff83ffc1ffe0fff03ff807fc1ffe03ff01ff87ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe07ff03ff81ffc0ffe1fff03ff80ffc07fe7fff001f800fc3ffe00ff007f83ffc0ffe07ff,0x1fe003f001f807fc01fe001f000f803fc00fe003f003f801fc03fe007f001f803fc01fe01ff01ff81ffcfffe00ff007f80ffc0ffe07ff01ff81ffc1ffe0fff07ff83ffc1ffe07ff03ff80ffc07fe01ff003f80ffc0ffe07ff00ff807fc07fe03ff007f803fc01fe00ff00ff807fc00fe007f003f801fc03fe01ff07ff8003c001e003f001f8001c003e000300038000c000e000f007f8007c007e001f001f800fc003e000f00038003c000e001f000f801fc1ffe00ff003f8003c1ffe07ff00ff801fc00fe03ff00ff800fc007e01ff007f801fc01fe00ff003f807fc03fe01ff01ff81ffc01fe03ff007f803fc07fe07ff03ff80ffc3ffe0fff07ff83ffc1ffe7fff03ff81ffc3ffe1fff01ff803fc3ffe07ff03ff83ffc1ffe03ff01ff81ffc0ffe07ff03ff80ffc07fe03ff01ff83ffc1ffe3fff07ff807fc03feffff000f8007c1ffe01ff00ff81ffc1ffe07ff,0x1ffe03ff01ff81ffc0ffe01ff00ff80ffc07fe03ff01ff81ffc0ffe01ff00ff807fc03fe01ff01ff80ffc07fe07ff01ff803fc01fe01ff00ff800fc00fe00ff003f803fc00fe00ff003f8007c003e00ff007f8007c007e003f00078003c003e001f00038001c000e0007003f800fc0006000300018000c001e000f007f803fc01fe00010000800fc00fe007f000f8007c007e003f00078003c001e000f00038001c000e0007003f803fc00ffffff00018000c00fe0fff000f807fc01fe0fff01ff803fc01fe07ff01ff801fc00fe03ff00ff803fc03fe01ff007f80ffc07fe03ff03ff81ffc03fe07ff00ff807fc0ffe0fff01ff80ffc0ffe1fff07ff80ffc07fe1fff07ff83ffc1ffe0fff03ff807fc1ffe03ff01ff87ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe07ff03ff81ffc0ffe1fff03ff80ffc07fe7fff001f800fc3ffe00ff007f83ffc03fe01ff,0x3e00070003800fc003e000300018007c001e000700078003c007e000f00038007c003e003f003f803fcfffe001f000f801fc01fe00ff003f80ffc03fe01ff00ff807fc1ffe00ff007f80ffc07fe003f0007801fc01fe01ff007f807fc03fe00ff01ff80ffc07fe03ff001f800fc03fe01ff00ff807fc03fe07ff00ff80004000200ff007f8001c001e001f00078007c003e000f00ff801fc00fe007f007f801fc00fe003fffff8000c0006007f003f803fc7ffe001f00ff8007c1ffe00ff01ff803fc01fe07ff01ff801fc00fe03ff00ff803fc03fe01ff007f80ffc07fe03ff03ff81ffc03fe07ff00ff807fc0ffe0fff01ff80ffc0ffe0fff07ff80ffc07fe0fff07ff83ffc07fe03ff01ff807fc07fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc01fe03ff01ff807fc03fe07ff00ff80ffc03fe1fff001f800fc3ffe003f001f83ffc03fe01ff,0x3fe03ff03ff807fc03fe03ff01ff803fc01fe00ff007f803fc01fe007f003f801fc00fe003f003f801fc00fe00ff003f8007c003e003f001f8001c001e001f00078007c001e001f00078000c0006003f001f8007c000e0007001f8007c00060003000f8003c000e000f0007800fc001e0007000f8007c000200010000807fc0ffe003f0007807fc07fe03ff007f803fc03fe01ff003f801fc00fe007f001f800fc007e003f01ff80ffc07fe7fff000f8007c003e3fff007f83ffc003e01ff01ff81ffc0ffe07ff07ff80ffc07fe0fff07ff81ffc1ffe07ff03ff81ffc0ffe03ff007f803fc03fe01ff00ff81ffc0ffe03ff003f801fc01fe07ff00ff801fc00fe03ff01ff81ffc07fe01ff01ff80ffc07fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc01fe03ff01ff807fc03fe03ff00ff81ffc03fe0fff00ff807fc3ffe003f001f87ffc007e003f,0xffe07ff03ff80ffc07fe03ff01ff807fc03fe01ff00ff83ffc1ffe00ff007f803fc01fe03ff03ff81ffc0ffe0fff03ff807fc03fe03ff01ff801fc01fe01ff007f807fc01fe01ff007f800fc007e007f003f8003c00fe001f00038001c007e003f00018000c001e0007003f8007c000e0007000080004003e001f003f807fc03fe0003000f801fc01fe00ff001f800fc00fe007f000f8007c003e001f00078003c001e000f007f807fc01feffff00038001c007e1fff001f80ffc03fe1fff03ff807fc03fe0fff03ff803fc01fe07ff01ff807fc07fe03ff00ff81ffc0ffe07ff07ff83ffc07fe0fff01ff80ffc1ffe1fff03ff81ffc1ffe1fff0fff81ffc0ffe1fff0fff87ffc0ffe07ff03ff80ffc0ffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe07ff03ff80ffc07fe0fff01ff81ffc07fe3fff003f801fc7ffe007f003f87ffc07fe03ff,0xffe07ff03ff81ffc0ffe03ff01ff80ffc07fe03ff01ff80ffc07fe01ff00ff807fc03fe00ff00ff807fc03fe03ff00ff801fc00fe00ff007f8007c007e007f001f801fc007e007f001f8003c001e00ff007f800fc003e001f000f8007c001e000f00078001c00060003001f801fc0002000100038001c000e000700ff807fc03fe001f0001801fc01fe00ff001f800fc00fe007f000f8007c003e001f00078003c001e000f007f807fc01ffffff00038001c00fe1fff001f80ffc00fe07ff03ff807fc03fe0fff03ff803fc01fe07ff01ff807fc07fe03ff00ff81ffc0ffe07ff01ff80ffc07fe07ff01ff80ffc1ffe0fff00ff807fc07fe1fff03ff807fc03fe0fff07ff87ffc1ffe07ff07ff80ffc1ffe03ff01ff87ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe0fff07ff81ffc0ffe0fff03ff81ffc0ffe3fff003f801fc7ffe00ff007f87ffc01fe00ff,0xfe00ff007f800fc007e007f003f8007c003e001f000f807fc01fe000f00078003c001e01ff01ff80ffc07fe01ff00ff803fc01fe01ff00ff800fc00fe00ff003f803fc00fe00ff003f8007c003e000700038000c000e000f00038003c001e0007007f800fc007e003f00008000400fe003f001f8007c001e00ff0007800fc07fe003f003f803fc03fe03ff00ff80ffc07fe01ff00ff807fc03fe01ff007f803fc01fe00ff07ff801fc00fe0fff003f801fc0007ffff01ff80ffc01fe07ff03ff83ffc1ffe03ff01ff81ffc0ffe01ff00ff807fc03fe00ff007f803fc01fe07ff03ff81ffc1ffe0fff07ff83ffc07fe03ff01ff80ffc01fe01ff01ff807fc07fe01ff01ff807fc00fe007f003f801fc00fe001f000f803fc00fe000f0007801fc007e001f001f800fc003e007f003f800fc007e00ff001f803fc007e03ff01ff81ffdfffe0007000380ffc03fe01ff,0xffe0fff07ff81ffc0ffe07ff03ff80ffc07fe03ff01ff80ffc07fe01ff00ff807fc03fe00ff00ff807fc03fe03ff00ff801fc00fe00ff007f8007c007e007f001f801fc007e007f001f8003c001e00ff007f8007c003e001f00078003c001e000f00038000c00020001001f800fc0006000700038003c000e0007007f80ffc07fe000f0003803fc03fe01ff003f801fc01fe00ff001f800fc007e003f000f8007c003e001f00ff80ffc03ffffff00078003c00fe3fff003f81ffc00fe07ff07ff80ffc07fe1fff07ff807fc03fe0fff03ff80ffc0ffe07ff01ff83ffc1ffe0fff01ff80ffc0ffe07ff03ff81ffc3ffe0fff00ff807fc07fe1fff03ff807fc03fe0fff07ff87ffc1ffe07ff07ff81ffc1ffe03ff01ff87ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe0fff07ff81ffc0ffe0fff03ff83ffc0ffe3fff007f803fcfffe00ff007f8fffc01fe00ff,0x7fe07ff07ff80ffc07fe07ff03ff807fc03fe01ff00ff807fc03fe00ff007f803fc01fe007f007f803fc01fe01ff007f800fc007e007f003f8003c003e003f000f800fc003e003f000f8001c000e007f003f800fc001e000f000f8007c000e000700078001c00060007000f801fc000e000300078003c0006000300ff80ffc07fe001f0003803fc03fe01ff003f801fc01fe00ff001f800fc007e003f000f8007c003e001f00ff80ffc03feffff00078003c007e3fff003f81ffc007e03ff03ff80ffc07fe0fff07ff807fc03fe0fff03ff80ffc0ffe07ff01ff83ffc1ffe07ff00ff807fc07fe03ff01ff81ffc1ffe07ff007f803fc03fe0fff01ff803fc01fe07ff03ff83ffc0ffe03ff03ff81ffc0ffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe07ff03ff80ffc07fe07ff01ff83ffc07fe1fff007f803fc7ffe007f003f8fffc00fe007f,0xffe0fff07ff80ffc07fe07ff03ff807fc03fe01ff00ff81ffc0ffe00ff007f803fc01fe01ff01ff80ffc07fe07ff01ff803fc01fe01ff00ff800fc00fe00ff003f803fc00fe00ff003f8007c003e007f003f8003c007e001f00038001c003e001f000180004003e0003003f8007c000e000f00018001c001e000f003f80ffc07fe00070007803fc03fe01ff003f801fc01fe00ff001f800fc007e003f000f8007c003e001f00ff80ffc03feffff00078003c007e3fff003f81ffc01fe0fff07ff80ffc07fe1fff07ff807fc03fe0fff03ff80ffc0ffe07ff01ff83ffc1ffe0fff03ff81ffc0ffe0fff03ff81ffc3ffe1fff01ff80ffc0ffe1fff07ff80ffc07fe1fff0fff87ffc0ffe07ff03ff81ffc0ffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe07ff03ff80ffc07fe0fff01ff83ffc07fe3fff007f803fcfffe007f003f8fffc03fe01ff,0x7fe07ff03ff807fc03fe03ff01ff803fc01fe00ff007f83ffc0ffe007f003f801fc00fe03ff03ff81ffc0ffe0fff03ff807fc03fe03ff01ff801fc01fe01ff007f807fc01fe01ff007f800fc007e003f001f8001c007e000f00018000c003e003f00008001c003e0007001f8003c001e000f00038000c003e001f001f807fc07fe0007000f803fc03fe01ff003f801fc01fe00ff001f800fc007e003f000f8007c003e001f00ff80ffc03fe7fff00078003c003e3fff003f81ffc03fe1fff07ff80ffc07fe1fff07ff807fc03fe0fff03ff80ffc0ffe07ff01ff81ffc0ffe0fff07ff83ffc0ffe1fff03ff81ffc3ffe1fff03ff81ffc0ffe0fff0fff81ffc0ffe0fff0fff83ffc07fe03ff01ff80ffc07fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc01fe03ff01ff807fc03fe07ff00ff81ffc03fe1fff007f803fcfffe003f001f87ffc07fe03ff,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f807fc03fe003f001f800fc007e007f007f803fc01fe01ff007f800fc007e007f003f8003c003e003f000f800fc003e003f000f8001c000e001f000f8003c00060003000f8003c00020001001f8007c001e001f00038007c003e000f001f800fc000601ff0001803fc1ffe007f000f80ffc0ffe07ff00ff807fc07fe03ff007f803fc01fe00ff003f801fc00fe007f03ff807fc03fe3fff001f800fc001e7fff00ff83ffc007e03ff03ff83ffc1ffe0fff07ff81ffc0ffe07ff03ff81ffc0ffe03ff01ff80ffc07fe07ff00ff807fc07fe03ff01ff83ffc1ffe07ff007f803fc03fe07ff01ff803fc01fe07ff03ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff01ff80ffc7ffe001f000f83ffc00fe007f,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f81ffc07fe003f001f800fc007e03ff03ff81ffc0ffe07ff03ff807fc03fe03ff01ff801fc01fe01ff007f807fc01fe01ff007f800fc007e001f000f8000c003e0007000080004001e001f00ff8003c007e000f000f8001c003e001f00078001c003e003f000f803fc0ffe000f001f807fc07fe03ff007f803fc03fe01ff003f801fc00fe007f001f800fc007e003f01ff807fc03fe3fff000f8007c001e7fff007f83ffc03fe1fff0fff81ffc0ffe0fff07ff80ffc07fe07ff03ff81ffc0ffe03ff01ff80ffc07fe1fff07ff83ffc1ffe1fff07ff83ffc1ffe0fff03ff81ffc07fe07ff07ff81ffc0ffe07ff07ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff00ff807fdfffe001f000f83ffc07fe03ff,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f80ffc07fe003f001f800fc007e00ff00ff807fc03fe03ff00ff801fc00fe00ff007f8007c007e007f001f801fc007e007f001f8003c001e001f000f8003c0002000100078001c00060007003f800fc003e003f00038003c007e001f001f8007c000e00ff0003803fc1ffe003f001f80ffc0ffe0fff01ff80ffc0ffe07ff00ff807fc03fe01ff007f803fc01fe00ff07ff807fc03fe3fff003f801fc001effff01ff83ffc00fe07ff07ff87ffc3ffe0fff07ff83ffc1ffe07ff03ff81ffc0ffe03ff01ff80ffc07fe0fff01ff80ffc0ffe07ff03ff87ffc1ffe0fff00ff807fc07fe07ff03ff807fc03fe07ff07ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff03ff81ffcfffe001f000f83ffc01fe00ff,0x1fe01ff00ff801fc00fe00ff007f800fc007e003f001f80ffc03fe001f000f8007c003e00ff00ff807fc03fe03ff00ff801fc00fe00ff007f8007c007e007f001f801fc007e007f001f8003c001e000f00078001c0006000700078003c000e0003003f800fc003e003f00018007c007e001f003f800fc000e01ff0003801fc0ffe007f001f807fc07fe07ff01ff80ffc0ffe03ff00ff807fc03fe01ff007f803fc01fe00ff07ff803fc01fe1fff003f801fc000effff01ff81ffc00fe07ff07ff87ffc3ffe07ff03ff83ffc1ffe03ff01ff80ffc07fe01ff00ff807fc03fe0fff01ff80ffc0ffe07ff03ff87ffc0ffe07ff00ff807fc03fe03ff03ff807fc03fe03ff03ff80ffc01fe00ff007f803fc01fe003f001f807fc01fe001f000f803fc00fe003f003f801fc007e00ff007f801fc00fe01ff003f807fc00fe07ff03ff81ffcfffe000f000781ffc01fe00ff,0x1fe01ff00ff801fc00fe00ff007f800fc007e003f001f80ffc03fe001f000f8007c003e03ff03ff81ffc0ffe03ff01ff807fc03fe03ff01ff801fc01fe01ff007f807fc01fe01ff007f800fc007e000f000780004001e000700018001c001e000f00ff8007c00fe001f000f8000c007e003f000f8003c003e007f000f801fc0ffe001f003f807fc07fe07ff00ff807fc07fe03ff007f803fc01fe00ff003f801fc00fe007f03ff803fc01fe1fff001f800fc000effff00ff81ffc03fe0fff07ff83ffc1ffe07ff03ff81ffc0ffe03ff01ff80ffc07fe01ff00ff807fc03fe0fff07ff83ffc3ffe1fff0fff87ffc0ffe07ff03ff81ffc03fe03ff03ff80ffc0ffe03ff03ff80ffc01fe00ff007f803fc01fe003f001f807fc01fe001f000f803fc00fe003f003f801fc007e00ff007f801fc00fe01ff003f807fc00fe07ff01ff80ffffffe000f000781ffc07fe03ff,0x3fe03ff01ff803fc01fe01ff00ff801fc00fe007f003f81ffc07fe003f001f800fc007e01ff01ff80ffc07fe07ff01ff803fc01fe01ff00ff800fc00fe00ff003f803fc00fe00ff003f8007c003e001f000f8001c003e000300038000c000e000f007f8007c007e001f00078001c007e003f000f8003c001e007f0007803fc1ffe001f003f80ffc0ffe07ff00ff807fc07fe03ff007f803fc01fe00ff003f801fc00fe007f03ff807fc03fe3fff001f800fc001effff00ff83ffc01fe0fff0fff83ffc1ffe0fff07ff81ffc0ffe07ff03ff81ffc0ffe03ff01ff80ffc07fe1fff03ff81ffc1ffe0fff07ff87ffc1ffe0fff01ff80ffc07fe07ff07ff80ffc07fe07ff07ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff01ff80ffdfffe001f000f83ffc03fe01ff,0x3e003f001f8003c001e001f000f8001c000e00070003801fc007e000300018000c000600ff00ff80ffc1ffe007f003f807fc07fe03ff00ff803fc03fe03ff00ff80ffc03fe03ff00ff801fc00fe000100008003c003e003f000f800fc007e001f01ff803fc01fe00ff00038001c03fe00ff007f801fc007e03ff001f8003c01fe00ff00ff800fc00fe00ff003f803fc01fe007f03ff80ffc07fe03ff01ff80ffc07fe01ff1fff8007c003e03ff00ff807fffffe000303ff803fc07fe03ff03ff81ffc0ffe03ff01ff80ffc07fe01ff00ff807fc03fe00ff007f803fc01fe07ff07ff83ffc1ffe0fff07ff83ffc07fe03ff03ff81ffc01fe01ff01ff807fc07fe01ff01ff807fc00fe007f003f801fc00fe001f000f803fc00fe000f0007801fc007e001f001f800fc003e007f003f800fc007e00ff001f803fc007e03ff00ff807fdfffe0007000380ffc07fe07ff,0x1fe01ff01ff807fc07fe03ff00ff807fc03fe01ff00ff801fc00fe00ff007f803fc01fe001f001f800fc007e007f001f8003c001e001f000f8000c000e000f00038003c000e000f0003800040002007f003f800fc001e000f003f800fc000e0007001f8007c001e001f000f801fc003e000f001f800fffffe0003000180ffc07fe007f000f80ffc0ffe07ff00ff807fc07fe03ff007f803fc01fe00ff003f801fc00fe007f03ff81ffc0ffe7fff001f800fc007e1fff00ff83ffc001e00ff00ff80ffc0ffe03ff03ff81ffc07fe1fff0fff83ffc3ffe0fff07ff83ffc1ffe01ff003f801fc01fe00ff007f80ffc07fe01ff001f800fc00fe03ff007f800fc007e01ff00ff80ffc07fe00ff03ff81ffc07fe01ff00ff81ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe07ff03ff80ffc03fe01ff01ff83ffc07fe07ff01ff80ffc1ffe007f003f8fffc003e001f,0x7e007f007f801fc01fe00ff003f81ffc07fe03ff01ff8007c003e03ff01ff80ffc03fe0007001f8003c001e003f00078000c0006001f001f8003c00060003000f8003c0002000100008001c003e01ff00ff803fc007e003f00ff803fc003e001f007f801fc007e007f003f807fc00fe003f007f803fcfffe000f000783ffc01fe01ff003f80ffc0ffe0fff03ff81ffc1ffe07ff01ff80ffc07fe03ff00ff807fc03fe01ff0fff807fc03fe3fff007f803fc01fe07ff03ff83ffc003e003f01ff81ffc1ffe07ff07ff83ffc0ffe7fff1fff8fffc7ffe3fff1fff8fffc3ffe03ff007f803fc03fe01ff00ff81ffc0ffe03ff003f801fc01fe07ff00ff801fc00fe03ff01ff81ffc0ffe01ff0fff87ffc0ffe07ff03ff83ffc3ffe03ff01ff87ffc1ffe07ff07ff83ffc0ffe1fff0fff83ffc07fe03ff07ff8fffc1ffe0fff07ff83ffc3ffe01ff00ffbfffc007e003f,0xfe00ff00ff803fc03fe01ff007f81ffc0ffe07ff03ff800fc007e03ff01ff80ffc07fe003f00078003c003e001f003f8007c003e000700038000c003e0007000080004001e000f000f8007c000e01ff00ff803fc007e003f00ff803fc003e001f007f801fc007e007f003f807fc00fe003f007f803fcfffe000f000783ffc03fe01ff003f81ffc1ffe0fff03ff81ffc0ffe07ff01ff80ffc07fe03ff00ff807fc03fe01ff0fff80ffc07fe1fff007f803fc01fe07ff01ff80ffc000601ff003f803fc03fe00ff00ff807fc01fe1fff03ff81ffc0ffe0fff03ff81ffc07fe007f000f8007c007e003f001f803fc01fe007f00078003c003e00ff001f8003c001e007f003f803fc01fe003f03ff83ffc01fe01ff01ff807fc07fe03ff00ff87ffc1ffe07ff07ff83ffc0ffe0fff03ff83ffc00fe007f07ff83ffc1ffe01ff07ff807fc07fe01ff00ffbfffc000e0007,0xfe00ff00ff803fc03fe01ff007f81ffc0ffe07ff03ff800fc007e03ff01ff80ffc07fe000f001f8007c003e007f000f8001c000e001f000f8003c0002000100078001c0006000300038001c001e01ff00ff803fc007e003f00ff803fc003e001f007f801fc007e007f003f807fc00fe003f007f803fdfffe000f000783ffc03fe01ff003f81ffc1ffe1fff03ff81ffc1ffe0fff01ff80ffc07fe03ff00ff807fc03fe01ff0fff80ffc07fe7fff007f803fc01fe0fff03ff83ffc001e007f00ff80ffc0ffe03ff03ff81ffc07fe7fff0fff87ffc3ffe3fff0fff87ffc1ffe01ff003f801fc01fe00ff007f80ffc07fe01ff001f800fc00fe03ff007f800fc007e01ff00ff80ffc07fe00ff0fff87ffc07fe07ff03ff81ffc1ffe03ff01ff87ffc1ffe07ff07ff83ffc0ffe1fff0fff83ffc03fe01ff07ff8fffc1ffe07ff07ff81ffc1ffe01ff00ffbfffc003e001f,0xfe00ff00ff803fc03fe01ff007f80ffc07fe03ff01ff800fc007e01ff00ff807fc03fe000f003f8007c003e007f000f8001c000e003f001f8001c0006000700078003c0006000700018000c003e00ff007f801fc003e001f007f801fc001e000f003f800fc003e003f001f803fc007e001f003f801fdfffe0007000381ffc03fe00ff001f81ffc1ffe0fff01ff80ffc0ffe07ff00ff807fc03fe01ff007f803fc01fe00ff07ff80ffc07fe7fff003f801fc00fe0fff01ff87ffc003e007f01ff81ffc1ffe07ff07ff83ffc0ffe3fff1fff87ffc7ffe1fff0fff87ffc3ffe03ff007f803fc03fe01ff00ff81ffc0ffe03ff003f801fc01fe07ff00ff801fc00fe03ff01ff81ffc0ffe01ff07ff83ffc0ffe03ff01ff83ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe0fff07ff81ffc07fe03ff03ff87ffc0ffe0fff03ff81ffc3ffe00ff007f9fffc007e003f,0x1fe01ff01ff807fc07fe03ff00ff80ffc07fe03ff01ff801fc00fe01ff00ff807fc03fe003f000f8007c007e003f003f8007c003e000f000780004001e000700018001c001e000f00078007c000600ff007f801fc003e001f007f801fc001e000f003f800fc003e003f001f803fc007e001f003f801fdfffe0007000381ffc07fe00ff001f81ffc1ffe0fff01ff80ffc0ffe07ff00ff807fc03fe01ff007f803fc01fe00ff07ff81ffc0ffe3fff003f801fc00fe0fff01ff81ffc000e01ff007f807fc07fe01ff01ff80ffc03fe3fff07ff83ffc1ffe1fff07ff83ffc0ffe00ff001f800fc00fe007f003f807fc03fe00ff000f8007c007e01ff003f8007c003e00ff007f807fc03fe007f07ff83ffc03fe03ff01ff80ffc0ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe0fff07ff81ffc01fe00ff03ff87ffc0ffe03ff03ff80ffc0ffe00ff007f9fffc001e000f,0x1fe01ff01ff807fc07fe03ff00ff81ffc0ffe07ff03ff801fc00fe03ff01ff80ffc07fe001f000f8007c007e003f001f8003c001e000f00078001c003e000300038000c000e000700078003c000e01ff00ff803fc007e003f00ff803fc003e001f007f801fc007e007f003f807fc00fe003f007f803fdfffe000f000783ffc07fe01ff003f83ffc3ffe1fff03ff81ffc1ffe0fff01ff80ffc07fe03ff00ff807fc03fe01ff0fff81ffc0ffe3fff007f803fc01fe0fff03ff81ffc000e00ff007f807fc07fe01ff01ff80ffc03fe3fff07ff83ffc1ffe1fff07ff83ffc0ffe00ff001f800fc00fe007f003f807fc03fe00ff000f8007c007e01ff003f8007c003e00ff007f807fc03fe007f07ff87ffc03fe03ff03ff80ffc0ffe03ff01ff87ffc1ffe07ff07ff83ffc0ffe1fff07ff83ffc01fe00ff07ff87ffc1ffe03ff07ff80ffc0ffe01ff00ffbfffc001e000f,0x3e003f003f800fc00fe007f001f81ffc03fe01ff00ff8003c001e03ff00ff807fc01fe000f00018000c000e0007000f8007c001e000100008003c007e001f00038001c007e001f000f801fc003e01ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff81ffc03fe00ff01ff80ffc7ffe003f001f81ffc00fe07ff00ff807fc07fe07ff01ff81ffc0ffe03ff07ff83ffc1ffe0fff03ff81ffc0ffe07ff0fff803fc01fe1fff01ff80ffc07fe03ff01ff80ffc03fe0003003f803fc03fe00ff00ff807fc01fe1fff03ff81ffc0ffe0fff03ff81ffc07fe007f000f8007c007e003f001f803fc01fe007f00078003c003e00ff001f8003c001e007f003f803fc01fe003f03ff83ffc01fe01ff01ff807fc07fe03ff00ff8fffc1ffe0fff07ff87ffc1ffe0fff03ff8fffc00fe007f07ff83ffc1ffe01ff07ff807fc07fe07ff01ffffffc000e0007,0x3e003f003f800fc00fe007f001f81ffc03fe01ff00ff8003c001e03ff00ff807fc01fe0003000f8001c000e001f0003800040002000f000f8007c000e0007001f8007c03fe000300018003c007e01ff01ff807fc00fe007f01ff807fc007e003f00ff803fc00fe00ff007f80ffc01fe007f00ff807fc7ffe001f000f81ffc00fe03ff007f807fc07fe07ff01ff81ffc0ffe03ff03ff81ffc0ffe07ff01ff80ffc07fe03ff1fff803fc01fe1fff00ff807fc03fe03ff07ff81ffc007e001f01ff81ffc1ffe07ff07ff83ffc0ffeffff1fff8fffc7ffe7fff1fff8fffc3ffe03ff007f803fc03fe01ff00ff81ffc0ffe03ff003f801fc01fe07ff00ff801fc00fe03ff01ff81ffc0ffe01ff1fff8fffc0ffe0fff07ff83ffc3ffe07ff03ff8fffc3ffe0fff0fff87ffc1ffe3fff1fff87ffc07fe03ff0fff9fffc3ffe0fff07ff83ffc3ffe03ff01ffffffc007e003f,0xe000f000f8003c003e001f0007807fc00fe007f003f8000c000600ff003f801fc007e000300038003c0002000100008001c001e000f0003800fc003e001f000f8007c01fe000f0007800fc00fe007f007f80ffc03fe01ff03ff81ffc01fe00ff03ff80ffc03fe03ff00ff807fc07fe01ff03ff81ffc1ffe007f003f807fc003e0fff01ff801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff07ff81ffc0ffe03ff3fff800fc007e07ff03ff81ffc0ffe00ff07ff807fc01fe000f00ff80ffc0ffe03ff03ff81ffc07fe3fff0fff83ffc3ffe1fff07ff87ffc1ffe01ff003f801fc01fe00ff007f80ffc07fe01ff001f800fc00fe03ff007f800fc007e01ff00ff80ffc07fe00ff0fff87ffc07fe07ff03ff81ffc1ffe03ff01ff87ffc1ffe07ff07ff83ffc0ffe1fff0fff83ffc03fe01ff07ff8fffc1ffe07ff01ff80ffc1ffe01ff00ffbfffc003e001f,0x3e003f003f800fc00fe007f001f81ffc03fe01ff00ff8003c001e03ff00ff807fc01fe000f000080004000e000700078003c000e000300038007c003e001f00078003c00fe000f0007800fc007e01ff01ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff81ffc07fe01ff03ff81ffc7ffe007f003f81ffc00fe0fff01ff807fc07fe07ff01ff81ffc0ffe03ff0fff87ffc3ffe1fff07ff83ffc1ffe0fff1fff803fc01fe1fff03ff81ffc0ffe03ff03ff81ffc01fe0007007f807fc07fe01ff01ff80ffc03fe3fff07ff83ffc1ffe1fff07ff83ffc0ffe00ff001f800fc00fe007f003f807fc03fe00ff000f8007c007e01ff003f8007c003e00ff007f807fc03fe007f07ff87ffc03fe03ff03ff80ffc0ffe07ff01ff9fffc3ffe1fff0fff8fffc3ffe1fff07ff8fffc01fe00ff0fff87ffc3ffe03ff07ff80ffc0ffe07ff03ffffffc001e000f,0x1e001f001f8007c007e003f000f80ffc01fe00ff007f8001c000e01ff007f803fc00fe000700018001c00060003000f8003c001e000700018007c007e003f00078003c00fe001f000f801fc007e00ff00ff81ffc03fe01ff07ff81ffc01fe00ff03ff80ffc03fe03ff01ff80ffc07fe01ff03ff81ffc3ffe007f003f80ffc007e0fff01ff803fc03fe03ff00ff80ffc07fe01ff0fff83ffc1ffe0fff07ff83ffc1ffe07ff1fff801fc00fe0fff03ff81ffc0ffe01ff03ff80ffc03fe0007007f807fc07fe01ff01ff80ffc03fe3fff07ff83ffc1ffe1fff07ff83ffc0ffe00ff001f800fc00fe007f003f807fc03fe00ff000f8007c007e01ff003f8007c003e00ff007f807fc03fe007f07ff87ffc03fe03ff03ff80ffc0ffe07ff01ff8fffc3ffe0fff0fff87ffc1ffe1fff07ff87ffc01fe00ff0fff87ffc3ffe03ff03ff80ffc0ffe03ff01ffffffc001e000f,0x1e001f001f8007c007e003f000f80ffc01fe00ff007f8001c000e01ff007f803fc00fe000100078001c0006001f00018000c000e000f0007800fc001e000f001f800fc03fe000700038007c00fe00ff00ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff80ffc03fe00ff01ff80ffc3ffe003f001f80ffc007e07ff00ff803fc03fe03ff00ff80ffc07fe01ff07ff83ffc1ffe0fff03ff81ffc0ffe07ff3fff801fc00fe0fff01ff80ffc07fe01ff0fff80ffc00fe001f01ff81ffc1ffe07ff07ff83ffc0ffe7fff1fff87ffc7ffe3fff0fff8fffc3ffe03ff007f803fc03fe01ff00ff81ffc0ffe03ff003f801fc01fe07ff00ff801fc00fe03ff01ff81ffc0ffe01ff1fff8fffc0ffe0fff07ff83ffc3ffe07ff03ff8fffc3ffe0fff0fff87ffc1ffe3fff1fff87ffc07fe03ff0fff9fffc3ffe0fff03ff81ffc3ffe03ff01ffffffc007e003f,0x3e003f003f800fc00fe007f001f81ffc03fe01ff00ff8003c001e03ff00ff807fc01fe0007000f8000c000e000f00038001c000600070007800fc001e000f000f8007c01fe000700038007c00fe01ff01ff80ffc01fe00ff03ff80ffc00fe007f01ff807fc01fe01ff00ff81ffc03fe00ff01ff80ffc7ffe003f001f81ffc00fe07ff00ff807fc07fe07ff01ff81ffc0ffe03ff07ff83ffc1ffe0fff03ff81ffc0ffe07ff3fff803fc01fe1fff01ff80ffc07fe03ff07ff81ffc00fe000f00ff80ffc0ffe03ff03ff81ffc07fe7fff0fff87ffc3ffe3fff0fff87ffc1ffe01ff003f801fc01fe00ff007f80ffc07fe01ff001f800fc00fe03ff007f800fc007e01ff00ff80ffc07fe00ff0fff8fffc07fe07ff07ff81ffc1ffe0fff03ff9fffc7ffe1fff1fff8fffc3ffe3fff0fff8fffc03fe01ff1fff8fffc7ffe07ff07ff81ffc1ffe07ff03ffffffc003e001f,0x1e007f000f8001c000e003f001f8000c0006000f0003801fc003e00070003800040002007f007f807fc3ffe003f001f803fc03fe01ff007f807fc07fe03ff01ff80ffc07fe01ff00ff803fc01fe0003000f8007c007e007f001f801fc00fe003f03ff807fc03fe01ff00078003c07fe01ff00ff803fc00fe07ff003f8007c00fe01ff01ff801fc01fe01ff007f807fc03fe00ff07ff81ffc0ffe07ff03ff81ffc0ffe03ff3fff800fc007e07ff01ff80ffdfffe000707ff807fc0ffe01ff07ff83ffc1ffe07ff03ff81ffc0ffe03ff01ff80ffc07fe01ff00ff807fc03fe0fff07ff83ffc3ffe1fff0fff87ffc0ffe07ff03ff81ffc03fe03ff03ff80ffc0ffe03ff03ff80ffc01fe00ff007f803fc01fe003f001f807fc01fe001f000f803fc00fe003f003f801fc007e00ff007f801fc00fe01ff003f807fc00fe07ff01ff80ffffffe000f000781ffc07fe03ff,0x7e001f000f8007c003e000f00078003c000e00030001800fc00fe000100008001c000e00ff00ff80ffc3ffe007f003f807fc07fe03ff00ff807fc07fe07ff01ff81ffc07fe03ff01ff803fc01fe001f00018007c007e007f001f801fc00fe003f03ff807fc03fe01ff00078003c07fe01ff00ff803fc00fe07ff003f8001c03fe01ff01ff8007c007e007f001f801fc00fe003f03ff807fc03fe01ff01ff807fc03fe00ff3fff8003c001e01ff00ff80ffdfffe000703ff801fc0ffe03ff07ff80ffc07fe07ff03ff807fc03fe03ff01ff80ffc07fe01ff00ff807fc03fe0fff0fff87ffc0ffe1fff03ff81ffc0ffe07ff07ff83ffc03fe03ff03ff80ffc0ffe03ff03ff80ffc01fe00ff007f803fc01fe003f001f807fc01fe001f000f803fc00fe003f003f801fc007e00ff007f801fc00fe01ff003f807fc00fe07ff007f803fcfffe000f000781ffc0ffe07ff,0x6000700078001c001e000f0003803fc007e003f001f800040002007f001f800fc003e000700078007ffffe000300018003c003e001f0007801fc007e003f001f800fc03fe001f000f801fc01fe003f003f807fc07fe03ff01ff81ffc03fe01ff07ff81ffc07fe07ff007f803fc0ffe03ff07ff83ffc0ffe00ff007f803fc001e07ff03ff800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff03ff80ffc07fe01ff7fff8007c003e03ff01ff81ffc1ffe007f07ff803fc03fe001f01ff81ffc0ffe07ff07ff80ffc07fe1fff07ff81ffc1ffe0fff03ff87ffc3ffe03ff007f803fc03fe01ff00ff81ffc0ffe03ff003f801fc01fe07ff00ff801fc00fe03ff01ff81ffc0ffe01ff07ff83ffc0ffe03ff01ff83ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe0fff07ff81ffc07fe03ff03ff87ffc0ffe0fff00ff807fc3ffe00ff007f9fffc007e003f,0x3e001f000f8003c001e000f00078001c000600010000800fc007e000300038001c001e00ff00ff80ffc7ffe007f003f807fc07fe03ff00ff80ffc0ffe07ff03ff81ffc0ffe03ff01ff807fc03fe000f0003800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff000f8007c0ffe03ff01ff807fc01fe0fff007f8001c01fe03ff01ff8007c007e007f001f801fc00fe003f03ff807fc03fe01ff01ff807fc03fe00ff7fff8003c001e01ff00ff80ffdfffe000f03ff801fc1ffe03ff07ff80ffc07fe0fff07ff807fc03fe07ff03ff80ffc0ffe03ff01ff80ffc07fe0fff0fff87ffc0ffe1fff03ff81ffc1ffe0fff07ff83ffc07fe07ff07ff81ffc1ffe07ff07ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff007f803fcfffe001f000f83ffc0ffe07ff,0x7e000f00078007c003e000700038003c000e000300038007c00fe000700018003c001e007f007f807fc7ffe003f001f803fc03fe01ff007f80ffc07fe03ff01ff80ffc0ffe01ff00ff807fc03fe001f0003800fc00fe00ff003f803fc01fe007f03ff80ffc07fe03ff000f8007c07fe03ff01ff807fc01fe0fff007f8000c03fe01ff00ff8003c003e003f000f800fc007e001f01ff803fc01fe00ff00ff803fc01fe007f7fff8001c000e00ff007f807fcfffe000f01ff800fc1ffe01ff03ff807fc03fe0fff03ff803fc01fe07ff01ff807fc07fe03ff00ff80ffc07fe07ff07ff83ffc07fe0fff01ff80ffc1ffe0fff03ff81ffc07fe07ff07ff81ffc0ffe07ff07ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff003f801fc7ffe001f000f83ffc07fe03ff,0x1e003f000f8001c000e001f000f8000c0002001f0001801fc003e000700078000c000e007f007f807fc7ffe003f001f803fc03fe01ff007f80ffc07fe03ff01ff80ffc0ffe01ff00ff807fc03fe00070007800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff000f8007c0ffe03ff01ff807fc01fe0fff007f8003c00fe03ff03ff800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff03ff80ffc07fe01ff7fff8007c003e03ff01ff81ffdfffe000f07ff803fc1ffe01ff0fff81ffc0ffe0fff07ff80ffc07fe07ff03ff81ffc0ffe03ff01ff80ffc07fe1fff07ff83ffc1ffe1fff07ff83ffc1ffe0fff03ff81ffc07fe07ff07ff81ffc0ffe07ff07ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff00ff807fdfffe001f000f83ffc07fe03ff,0xe003f00078000c0006001f001f80004000e001f0003800fc001e000f00078001c0006003f003f803fc7ffe001f000f801fc01fe00ff003f80ffc03fe01ff00ff807fc0ffe00ff007f807fc03fe0007000f800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff000f8007c0ffe03ff01ff807fc01fe07ff007f8007c007e03ff03ff801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff07ff81ffc0ffe03ff7fff800fc007e07ff03ff81ffcfffe000f0fff807fc1ffe00ff0fff83ffc1ffe0fff07ff81ffc0ffe07ff03ff81ffc0ffe03ff01ff80ffc07fe1fff03ff81ffc1ffe0fff07ff87ffc1ffe0fff01ff80ffc07fe07ff07ff80ffc07fe07ff07ff81ffc03fe01ff00ff807fc03fe007f003f80ffc03fe003f001f807fc01fe007f007f803fc00fe01ff00ff803fc01fe03ff007f80ffc01fe0fff01ff80ffdfffe001f000f83ffc03fe01ff,0x1e000300018007c001e00010000800fc003e000f000f8001c003e001f0007800fc007e001f001f801fdfffe000f0007800fc00fe007f001f807fc01fe00ff007f803fc0ffe007f003f807fc07fe007f000f803fc03fe03ff00ff80ffc07fe01ff03ff81ffc0ffe07ff003f801fc07fe03ff01ff80ffc07fe03ff01ff807fc000601ff00ff8003c003e003f000f800fc007e001f01ff803fc01fe00ff00ff803fc01fe007fffff8001c000e00ff007f807fc7ffe003f01ff800fc0ffe007f03ff807fc03fe0fff03ff803fc01fe07ff01ff807fc07fe03ff00ff81ffc0ffe07ff01ff80ffc07fe07ff01ff80ffc1ffe0fff00ff807fc07fe1fff03ff807fc03fe0fff07ff87ffc0ffe07ff03ff80ffc0ffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe07ff03ff80ffc07fe0fff01ff81ffc07fe3fff003f801fc7ffe007f003f87ffc01fe00ff,0x6001f0003800040002000f000f807fc001e003f00078007c000e001f000f8003c000e001f001f801fcfffe000f0007800fc00fe007f001f807fc01fe00ff007f803fc0ffe007f003f807fc07fe000f001f801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff001f800fc1ffe07ff03ff80ffc03fe03ff00ff800fc003e07ff07ff801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff07ff81ffc0ffe03ffffff800fc007e07ff03ff83ffc7ffe001f0fff807fc0ffe007f07ff83ffc1ffe1fff0fff81ffc0ffe0fff07ff83ffc1ffe07ff03ff81ffc0ffe0fff01ff80ffc0ffe07ff03ff87ffc3ffe0fff00ff807fc07fe0fff03ff807fc03fe0fff07ff83ffc07fe03ff01ff80ffc07fe00ff007f81ffc07fe007f003f80ffc03fe00ff00ff807fc01fe03ff01ff807fc03fe07ff00ff81ffc03fe1fff01ff80ffcfffe003f001f87ffc01fe00ff,0x1e000100008003c000e00030003801fc007e001f001f8001c001e003f000f800fc003e001f001f801fffffe000f0007800fc00fe007f001f807fc01fe00ff007f803fc0ffe007f003f807fc07fe003f001f807fc07fe07ff01ff81ffc0ffe03ff07ff83ffc1ffe0fff007f803fc0ffe07ff03ff81ffc0ffe03ff01ff803fc000e03ff01ff8007c007e007f001f801fc00fe003f03ff807fc03fe01ff01ff807fc03fe00ffffff8003c001e01ff00ff80ffc7ffe007f03ff801fc0ffe007f07ff80ffc07fe1fff07ff807fc03fe0fff03ff80ffc0ffe07ff01ff83ffc1ffe0fff01ff80ffc0ffe07ff03ff81ffc3ffe0fff00ff807fc07fe1fff03ff807fc03fe0fff07ff87ffc1ffe07ff07ff81ffc1ffe03ff01ff87ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe0fff07ff81ffc0ffe0fff03ff83ffc0ffe3fff007f803fcfffe00ff007f8fffc01fe00ff,0xe000300038003c001e00070001801fc007e001f001f8000c003e003f000f801fc007e000f000f800fffffe000700038007c007e003f000f803fc00fe007f003f801fc07fe003f001f803fc03fe007f001f807fc07fe07ff01ff81ffc07fe03ff07ff83ffc0ffe0fff007f803fc0ffe07ff03ff81ffc0ffe01ff00ff807fc000e03ff01ff8007c007e007f001f801fc00fe003f03ff807fc03fe01ff01ff807fc03fe00ffffff8003c001e01ff00ff80ffc3ffe007f03ff801fc07fe003f03ff80ffc07fe0fff07ff807fc03fe0fff03ff80ffc0ffe07ff01ff83ffc1ffe07ff00ff807fc07fe03ff01ff81ffc1ffe07ff007f803fc03fe0fff01ff803fc01fe07ff03ff83ffc1ffe03ff07ff81ffc1ffe03ff01ff87ffc1ffe01ff00ff83ffc0ffe03ff03ff81ffc07fe0fff07ff81ffc0ffe07ff03ff83ffc0ffe1fff007f803fc7ffe00ff007f8fffc00fe007f,0x2000f00038000c000e000f0007807fc003e007f000f8007c0006003f001f8007c001e000f000f800fdfffe000700038007c007e003f000f803fc00fe007f003f801fc07fe003f001f803fc03fe001f003f803fc03fe03ff00ff80ffc07fe01ff0fff83ffc0ffe0fff003f801fc1ffe07ff07ff81ffc07fe01ff00ff801fc003e0fff07ff801fc01fe01ff007f807fc03fe00ff0fff81ffc0ffe07ff07ff81ffc0ffe03ffffff800fc007e07ff03ff83ffc3ffe003f0fff807fc07fe003f03ff83ffc1ffe0fff0fff81ffc0ffe1fff0fff83ffc3ffe0fff07ff83ffc1ffe07ff00ff807fc07fe03ff01ff83ffc1ffe07ff007f803fc03fe0fff01ff803fc01fe07ff03ff83ffc0ffe03ff03ff81ffc0ffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe07ff03ff80ffc07fe07ff01ff83ffc07fe1fff01ff80ffc7ffe007f003f8fffc00fe007f,0xe001f00018001c000600070007803fc003e003f000f8003c000e003f001f8007c001e001f001f801fdfffe000f0007800fc00fe007f001f807fc01fe00ff007f803fc0ffe007f003f807fc07fe001f003f803fc03fe03ff00ff80ffc07fe01ff0fff83ffc1ffe0fff003f801fc1ffe0fff07ff81ffc07fe03ff01ff801fc001e07ff03ff800fc00fe00ff003f803fc01fe007f07ff80ffc07fe03ff03ff80ffc07fe01ffffff8007c003e03ff01ff81ffc7ffe003f07ff803fc0ffe007f07ff81ffc0ffe1fff0fff80ffc07fe1fff07ff81ffc1ffe0fff03ff83ffc1ffe0fff01ff80ffc0ffe07ff03ff83ffc3ffe0fff00ff807fc07fe1fff03ff807fc03fe0fff07ff87ffc0ffe07ff03ff81ffc0ffe01ff00ff83ffc0ffe00ff007f81ffc07fe01ff01ff80ffc03fe07ff03ff80ffc07fe0fff01ff83ffc07fe3fff00ff807fcfffe007f003f8fffc01fe00ff] : Array (Nat))[a.val]?.getD 0

private def tag4 (a : Fin 105) : Nat :=
  (#[0,1,2,3,4,5,6,6,6,5,5,7,8,7,7,8,8,9,10,11,12,11,11,12,12,13,14,48,13,13,14,14,15,16,16,16,15,15,17,18,17,17,18,18,19,20,21,22,23,24,25,25,25,24,24,26,27,26,26,27,27,28,29,30,31,32,33,32,32,31,31,34,35,34,34,35,35,36,37,38,39,38,38,39,39,40,41,42,40,40,41,41,43,44,45,44,44,43,43,46,47,46,46,47,47] : Array (Nat))[a.val]?.getD 0

private def members4 (a : Nat) : List (Fin 105) :=
  (#[[0],[1],[2],[3],[4],[5,9,10],[6,7,8],[11,13,14],[12,15,16],[17],[18],[19,21,22],[20,23,24],[25,28,29],[26,30,31],[32,36,37],[33,34,35],[38,40,41],[39,42,43],[44],[45],[46],[47],[48],[49,53,54],[50,51,52],[55,57,58],[56,59,60],[61],[62],[63],[64,69,70],[65,67,68],[66],[71,73,74],[72,75,76],[77],[78],[79,81,82],[80,83,84],[85,88,89],[86,90,91],[87],[92,97,98],[93,95,96],[94],[99,101,102],[100,103,104],[27]] : Array (List (Fin 105)))[a]?.getD []

private def tag8 (a : Fin 105) : Nat :=
  (#[0,1,2,3,4,3,3,3,3,3,3,4,4,4,4,4,4,5,6,6,6,6,6,6,6,7,7,8,7,7,7,7,5,5,5,5,5,5,8,8,8,8,8,8,9,10,11,12,13,12,12,12,12,12,12,13,13,13,13,13,13,14,15,16,14,14,17,14,14,14,14,17,17,17,17,17,17,18,19,19,19,19,19,19,19,20,20,20,20,20,20,20,18,18,21,18,18,18,18,21,21,21,21,21,21] : Array (Nat))[a.val]?.getD 0

private def members8 (a : Nat) : List (Fin 105) :=
  (#[[0],[1],[2],[3,5,6,7,8,9,10],[4,11,12,13,14,15,16],[17,32,33,34,35,36,37],[18,19,20,21,22,23,24],[25,26,27,28,29,30,31],[27,38,39,40,41,42,43],[44],[45],[46],[47,49,50,51,52,53,54],[48,55,56,57,58,59,60],[61,64,65,67,68,69,70],[62],[63],[66,71,72,73,74,75,76],[77,92,93,95,96,97,98],[78,79,80,81,82,83,84],[85,86,87,88,89,90,91],[94,99,100,101,102,103,104]] : Array (List (Fin 105)))[a]?.getD []

private def tag16 (a : Fin 105) : Nat :=
  (#[0,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,3,4,5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,6,7,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,7,7,7,7,7,7,7,7,7,7,7,7,7] : Array (Nat))[a.val]?.getD 0

private def members16 (a : Nat) : List (Fin 105) :=
  (#[[0,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[2,17,27,32,33,34,35,36,37,38,39,40,41,42,43],[44,78,79,80,81,82,83,84,85,86,87,88,89,90,91],[45,47,48,49,50,51,52,53,54,55,56,57,58,59,60],[46],[61,63,64,65,66,67,68,69,70,71,72,73,74,75,76],[62,77,92,93,94,95,96,97,98,99,100,101,102,103,104]] : Array (List (Fin 105)))[a]?.getD []

def graph : SimpleGraphFin 105 where
  adj a b := decide (a ≠ b) && ((neighbors a).contains b && (neighbors b).contains a)
  symm a b := by simp only [(ne_comm : a ≠ b ↔ b ≠ a), Bool.and_comm ((neighbors a).contains b)]
  loopless a := by simp

private theorem mem_of_adj {a b} (h : graph.adj a b = true) : b ∈ neighbors a :=
  List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

private def key (a b : Fin 105) : Nat := (edgeNumbers a)[(neighbors a).idxOf b]?.getD 0

private def Apart (L s t : Nat) := L+s ≤ t ∨ L+t ≤ s
private instance (L s t : Nat) : Decidable (Apart L s t) := inferInstanceAs (Decidable (_ ∨ _))

private def Edge (a b : Fin 105) : Prop := graph.adj a b = true ∧
  ends a b = edgeEnds (key a b) ∧
  bits a &&& allowed (bits b) (key a b) = bits a ∧
  bits b &&& allowed (bits a) (key a b) = bits b ∧
  (Local 27 tag4 members4 a b ∨ Apart 4 (dist (bits a) (key a b)) (dist (bits b) (key a b))) ∧
  (Local 27 tag8 members8 a b ∨ Apart 8 (dist (bits a) (key a b)) (dist (bits b) (key a b))) ∧
  (Local 27 tag16 members16 a b ∨ Apart 16 (dist (bits a) (key a b)) (dist (bits b) (key a b)))
private instance (a b : Fin 105) : Decidable (Edge a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private def Cover (L : Nat) (tag : Fin 105 → Nat) (members : Nat → List (Fin 105)) (a : Fin 105) :=
  a ∈ members (tag a) ∧ (members (tag a)).length < L
private instance (L tag members a) : Decidable (Cover L tag members a) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def Row (a : Fin 105) : Prop := (neighbors a).length=(if a=27 then 4 else 3) ∧ (neighbors a).Nodup ∧
  (neighbors a).all (fun b => decide (Edge a b)) = true ∧
  Cover 4 tag4 members4 a ∧ Cover 8 tag8 members8 a ∧ Cover 16 tag16 members16 a
private instance (a : Fin 105) : Decidable (Row a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))



set_option maxRecDepth 4096 in
private theorem check0 : Row 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check1 : Row 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check2 : Row 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check3 : Row 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check4 : Row 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check5 : Row 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check6 : Row 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check7 : Row 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check8 : Row 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check9 : Row 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check10 : Row 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check11 : Row 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check12 : Row 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check13 : Row 13 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check14 : Row 14 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check15 : Row 15 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check16 : Row 16 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check17 : Row 17 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check18 : Row 18 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check19 : Row 19 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check20 : Row 20 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check21 : Row 21 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check22 : Row 22 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check23 : Row 23 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check24 : Row 24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check25 : Row 25 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check26 : Row 26 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check27 : Row 27 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check28 : Row 28 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check29 : Row 29 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check30 : Row 30 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check31 : Row 31 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check32 : Row 32 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check33 : Row 33 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check34 : Row 34 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check35 : Row 35 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check36 : Row 36 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check37 : Row 37 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check38 : Row 38 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check39 : Row 39 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check40 : Row 40 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check41 : Row 41 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check42 : Row 42 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check43 : Row 43 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check44 : Row 44 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check45 : Row 45 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check46 : Row 46 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check47 : Row 47 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check48 : Row 48 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check49 : Row 49 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check50 : Row 50 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check51 : Row 51 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check52 : Row 52 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check53 : Row 53 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check54 : Row 54 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check55 : Row 55 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check56 : Row 56 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check57 : Row 57 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check58 : Row 58 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check59 : Row 59 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check60 : Row 60 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check61 : Row 61 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check62 : Row 62 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check63 : Row 63 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check64 : Row 64 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check65 : Row 65 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check66 : Row 66 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check67 : Row 67 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check68 : Row 68 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check69 : Row 69 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check70 : Row 70 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check71 : Row 71 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check72 : Row 72 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check73 : Row 73 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check74 : Row 74 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check75 : Row 75 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check76 : Row 76 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check77 : Row 77 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check78 : Row 78 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check79 : Row 79 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check80 : Row 80 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check81 : Row 81 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check82 : Row 82 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check83 : Row 83 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check84 : Row 84 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check85 : Row 85 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check86 : Row 86 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check87 : Row 87 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check88 : Row 88 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check89 : Row 89 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check90 : Row 90 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check91 : Row 91 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check92 : Row 92 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check93 : Row 93 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check94 : Row 94 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check95 : Row 95 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check96 : Row 96 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check97 : Row 97 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check98 : Row 98 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check99 : Row 99 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check100 : Row 100 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check101 : Row 101 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check102 : Row 102 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check103 : Row 103 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem check104 : Row 104 := by decide +kernel
private theorem checkAll (a : Fin 105) : Row a :=
  (join 52 (join 26 (join 13 (join 6 (join 3 (join 1 (single 0 check0) (join 2 (single 1 check1) (single 2 check2))) (join 4 (single 3 check3) (join 5 (single 4 check4) (single 5 check5)))) (join 9 (join 7 (single 6 check6) (join 8 (single 7 check7) (single 8 check8))) (join 11 (join 10 (single 9 check9) (single 10 check10)) (join 12 (single 11 check11) (single 12 check12))))) (join 19 (join 16 (join 14 (single 13 check13) (join 15 (single 14 check14) (single 15 check15))) (join 17 (single 16 check16) (join 18 (single 17 check17) (single 18 check18)))) (join 22 (join 20 (single 19 check19) (join 21 (single 20 check20) (single 21 check21))) (join 24 (join 23 (single 22 check22) (single 23 check23)) (join 25 (single 24 check24) (single 25 check25)))))) (join 39 (join 32 (join 29 (join 27 (single 26 check26) (join 28 (single 27 check27) (single 28 check28))) (join 30 (single 29 check29) (join 31 (single 30 check30) (single 31 check31)))) (join 35 (join 33 (single 32 check32) (join 34 (single 33 check33) (single 34 check34))) (join 37 (join 36 (single 35 check35) (single 36 check36)) (join 38 (single 37 check37) (single 38 check38))))) (join 45 (join 42 (join 40 (single 39 check39) (join 41 (single 40 check40) (single 41 check41))) (join 43 (single 42 check42) (join 44 (single 43 check43) (single 44 check44)))) (join 48 (join 46 (single 45 check45) (join 47 (single 46 check46) (single 47 check47))) (join 50 (join 49 (single 48 check48) (single 49 check49)) (join 51 (single 50 check50) (single 51 check51))))))) (join 78 (join 65 (join 58 (join 55 (join 53 (single 52 check52) (join 54 (single 53 check53) (single 54 check54))) (join 56 (single 55 check55) (join 57 (single 56 check56) (single 57 check57)))) (join 61 (join 59 (single 58 check58) (join 60 (single 59 check59) (single 60 check60))) (join 63 (join 62 (single 61 check61) (single 62 check62)) (join 64 (single 63 check63) (single 64 check64))))) (join 71 (join 68 (join 66 (single 65 check65) (join 67 (single 66 check66) (single 67 check67))) (join 69 (single 68 check68) (join 70 (single 69 check69) (single 70 check70)))) (join 74 (join 72 (single 71 check71) (join 73 (single 72 check72) (single 73 check73))) (join 76 (join 75 (single 74 check74) (single 75 check75)) (join 77 (single 76 check76) (single 77 check77)))))) (join 91 (join 84 (join 81 (join 79 (single 78 check78) (join 80 (single 79 check79) (single 80 check80))) (join 82 (single 81 check81) (join 83 (single 82 check82) (single 83 check83)))) (join 87 (join 85 (single 84 check84) (join 86 (single 85 check85) (single 86 check86))) (join 89 (join 88 (single 87 check87) (single 88 check88)) (join 90 (single 89 check89) (single 90 check90))))) (join 98 (join 94 (join 92 (single 91 check91) (join 93 (single 92 check92) (single 93 check93))) (join 96 (join 95 (single 94 check94) (single 95 check95)) (join 97 (single 96 check96) (single 97 check97)))) (join 101 (join 99 (single 98 check98) (join 100 (single 99 check99) (single 100 check100))) (join 103 (join 102 (single 101 check101) (single 102 check102)) (join 104 (single 103 check103) (single 104 check104)))))))) a (Nat.zero_le _) a.isLt

private theorem edge_ok {a b} (h : graph.adj a b = true) : Edge a b :=
  of_decide_eq_true (List.all_eq_true.mp (checkAll a).2.2.1 b (mem_of_adj h))

theorem degree_profile (a : Fin 105) : graph.degree a = (if a=27 then 4 else 3) := by
  obtain ⟨count,nd,ok,_⟩ := checkAll a
  rw [SimpleGraphFin.degree,List.countP_eq_length_filter,← count]
  apply Nat.le_antisymm
  · exact List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) (fun {_} h =>
      mem_of_adj (List.mem_filter.mp h).2)
  · exact nd.length_le_of_subset (fun {b} hb => List.mem_filter.mpr ⟨List.mem_finRange _,
      (of_decide_eq_true (p := Edge a b) (List.all_eq_true.mp ok b hb)).1⟩)

private theorem along_other {a b x y : Fin 105} (ab : graph.adj a b = true)
    (xy : graph.adj x y = true) (diff : ends x y ≠ ends a b) :
    Close (dist (bits x) (key a b)) (dist (bits y) (key a b)) := by
  have ax := edge_ok ab
  have ay := edge_ok xy
  have ne : key x y ≠ key a b := fun e =>
    diff (ay.2.1.trans ((congrArg edgeEnds e).trans ax.2.1.symm))
  exact ⟨projected_le ay.2.2.1 ne,projected_le ay.2.2.2.1 ne⟩

theorem no_4 : ¬graph.HasCycleOfLen 4 := by
  apply trapped 27 tag4 members4 (fun a => (checkAll a).2.2.2.1)
  intro a b h diff
  exact ⟨fun x => dist (bits x) (key a b),((edge_ok h).2.2.2.2.1).resolve_left diff,fun _ _ => along_other h⟩

theorem no_8 : ¬graph.HasCycleOfLen 8 := by
  apply trapped 27 tag8 members8 (fun a => (checkAll a).2.2.2.2.1)
  intro a b h diff
  exact ⟨fun x => dist (bits x) (key a b),((edge_ok h).2.2.2.2.2.1).resolve_left diff,fun _ _ => along_other h⟩

theorem no_16 : ¬graph.HasCycleOfLen 16 := by
  apply trapped 27 tag16 members16 (fun a => (checkAll a).2.2.2.2.2)
  intro a b h diff
  exact ⟨fun x => dist (bits x) (key a b),((edge_ok h).2.2.2.2.2.2).resolve_left diff,fun _ _ => along_other h⟩



private def ring (a : Fin 32) : Fin 105 :=
  (#[0,20,23,18,4,14,11,1,8,6,3,17,32,36,34,33,35,2,45,52,50,47,61,64,69,67,68,63,78,83,80,44] : Array (Fin 105))[a.val]?.getD 0

private def ringIndex (a : Fin 105) : Nat :=
  (#[0,7,17,10,4,32,9,32,8,32,32,6,32,32,5,32,32,11,3,32,1,32,32,2,32,32,32,32,32,32,32,32,12,15,14,16,13,32,32,32,32,32,32,32,31,18,32,21,32,32,20,32,19,32,32,32,32,32,32,32,32,22,32,27,23,32,32,25,26,24,32,32,32,32,32,32,32,32,28,32,30,32,32,29,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32] : Array (Nat))[a.val]?.getD 0

private def RingRow (i : Fin 32) := ringIndex (ring i) = i.val ∧ graph.adj (ring i) (ring (next i)) = true
private instance (i : Fin 32) : Decidable (RingRow i) := inferInstanceAs (Decidable (_ ∧ _))



set_option maxRecDepth 4096 in
private theorem ringCheck0 : RingRow 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck1 : RingRow 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck2 : RingRow 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck3 : RingRow 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck4 : RingRow 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck5 : RingRow 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck6 : RingRow 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck7 : RingRow 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck8 : RingRow 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck9 : RingRow 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck10 : RingRow 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck11 : RingRow 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck12 : RingRow 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck13 : RingRow 13 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck14 : RingRow 14 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck15 : RingRow 15 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck16 : RingRow 16 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck17 : RingRow 17 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck18 : RingRow 18 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck19 : RingRow 19 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck20 : RingRow 20 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck21 : RingRow 21 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck22 : RingRow 22 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck23 : RingRow 23 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck24 : RingRow 24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck25 : RingRow 25 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck26 : RingRow 26 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck27 : RingRow 27 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck28 : RingRow 28 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck29 : RingRow 29 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck30 : RingRow 30 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem ringCheck31 : RingRow 31 := by decide +kernel
private theorem ringCheckAll (a : Fin 32) : RingRow a :=
  (join 16 (join 8 (join 4 (join 2 (join 1 (single 0 ringCheck0) (single 1 ringCheck1)) (join 3 (single 2 ringCheck2) (single 3 ringCheck3))) (join 6 (join 5 (single 4 ringCheck4) (single 5 ringCheck5)) (join 7 (single 6 ringCheck6) (single 7 ringCheck7)))) (join 12 (join 10 (join 9 (single 8 ringCheck8) (single 9 ringCheck9)) (join 11 (single 10 ringCheck10) (single 11 ringCheck11))) (join 14 (join 13 (single 12 ringCheck12) (single 13 ringCheck13)) (join 15 (single 14 ringCheck14) (single 15 ringCheck15))))) (join 24 (join 20 (join 18 (join 17 (single 16 ringCheck16) (single 17 ringCheck17)) (join 19 (single 18 ringCheck18) (single 19 ringCheck19))) (join 22 (join 21 (single 20 ringCheck20) (single 21 ringCheck21)) (join 23 (single 22 ringCheck22) (single 23 ringCheck23)))) (join 28 (join 26 (join 25 (single 24 ringCheck24) (single 25 ringCheck25)) (join 27 (single 26 ringCheck26) (single 27 ringCheck27))) (join 30 (join 29 (single 28 ringCheck28) (single 29 ringCheck29)) (join 31 (single 30 ringCheck30) (single 31 ringCheck31)))))) a (Nat.zero_le _) a.isLt

theorem cycle_32 : graph.HasCycleOfLen 32 := by
  refine ⟨by decide,ring,?_,fun i => (ringCheckAll i).2⟩
  intro i j e
  apply Fin.ext
  exact (ringCheckAll i).1.symm.trans ((congrArg ringIndex e).trans (ringCheckAll j).1)



theorem minimum_degree (v : Fin 105) : 3≤graph.degree v := by
  rw [degree_profile]; split <;> decide

theorem not_treewidth_three : ¬Round5Proof.Elimination.EliminationOrder graph 3 := by
  intro order
  rcases Round5Proof.WidthThree.four_eight_or_sixteen graph (by decide) minimum_degree order with h|h|h
  · exact no_4 h
  · exact no_8 h
  · exact no_16 h

set_option maxRecDepth 4096 in
theorem degree_counts :
    (List.finRange 105).countP (fun x => graph.degree x == 3) = 104 ∧
    (List.finRange 105).countP (fun x => graph.degree x == 4) = 1 := by
  simp only [degree_profile]
  decide

theorem no_width_three_certificate : ¬Nonempty (EliminationCertificate graph 3) :=
  fun ⟨order⟩ => not_treewidth_three (eliminationOrder_of_certificate order)


private def wholeRank (a : Fin 105) : Nat :=
  (#[104,103,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0] : Array (Nat))[a.val]?.getD 0
private def wholeVertex (a : Nat) : Fin 105 :=
  (#[104,103,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0] : Array (Fin 105))[a]?.getD 0
private def wholeLater (a : Fin 105) : List (Fin 105) :=
  (#[[],[0],[0,1],[0,1,2],[0,1,2,3],[1,3,4],[1,3,4,5],[1,4,5,6],[1,6,7],[1,4,5,7],[1,4,5,9],[1,4,10],[4,10,11],[4,11,12],[4,11,13],[4,12,13],[12,13,15],[0,2,3,4],[0,2,4,17],[0,2,17,18],[0,18,19],[18,19,20],[18,19,21],[18,20,21],[20,21,23],[0,2,17,19],[2,17,19,25],[2,17,25,26],[25,26,27],[25,27,28],[26,27,28],[26,28,30],[2,17,27],[2,17,27,32],[2,27,32,33],[2,33,34],[2,27,32,34],[2,27,32,36],[2,27,37],[27,37,38],[27,38,39],[27,38,40],[27,39,40],[39,40,42],[0,1,2],[1,2,44],[1,44,45],[44,45,46],[44,45,46,47],[45,47,48],[45,47,48,49],[45,48,49,50],[45,50,51],[45,48,49,51],[45,48,49,53],[45,48,54],[48,54,55],[48,55,56],[48,55,57],[48,56,57],[56,57,59],[44,46,47,48],[44,46,48,61],[44,46,61,62],[46,61,63],[46,61,63,64],[46,63,64,65],[63,64,65,66],[63,65,67],[63,64,66,67],[63,64,66,69],[63,66,70],[66,70,71],[66,71,72],[66,71,73],[66,72,73],[72,73,75],[44,46,62,63],[44,62,63,77],[44,62,77,78],[44,78,79],[78,79,80],[78,79,81],[78,80,81],[80,81,83],[44,62,77,79],[62,77,79,85],[62,77,85,86],[85,86,87],[85,87,88],[86,87,88],[86,88,90],[62,77,87],[62,77,87,92],[62,87,92,93],[62,92,93,94],[62,93,95],[62,92,94,95],[62,92,94,97],[62,94,98],[94,98,99],[94,99,100],[94,99,101],[94,100,101],[100,101,103]] : Array (List (Fin 105)))[a.val]?.getD []
private abbrev wholeRow := OrderRow 4 neighbors wholeRank wholeVertex wholeLater
set_option maxRecDepth 4096 in
private theorem wholeCheck0 : wholeRow 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck1 : wholeRow 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck2 : wholeRow 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck3 : wholeRow 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck4 : wholeRow 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck5 : wholeRow 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck6 : wholeRow 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck7 : wholeRow 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck8 : wholeRow 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck9 : wholeRow 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck10 : wholeRow 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck11 : wholeRow 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck12 : wholeRow 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck13 : wholeRow 13 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck14 : wholeRow 14 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck15 : wholeRow 15 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck16 : wholeRow 16 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck17 : wholeRow 17 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck18 : wholeRow 18 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck19 : wholeRow 19 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck20 : wholeRow 20 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck21 : wholeRow 21 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck22 : wholeRow 22 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck23 : wholeRow 23 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck24 : wholeRow 24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck25 : wholeRow 25 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck26 : wholeRow 26 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck27 : wholeRow 27 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck28 : wholeRow 28 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck29 : wholeRow 29 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck30 : wholeRow 30 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck31 : wholeRow 31 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck32 : wholeRow 32 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck33 : wholeRow 33 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck34 : wholeRow 34 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck35 : wholeRow 35 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck36 : wholeRow 36 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck37 : wholeRow 37 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck38 : wholeRow 38 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck39 : wholeRow 39 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck40 : wholeRow 40 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck41 : wholeRow 41 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck42 : wholeRow 42 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck43 : wholeRow 43 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck44 : wholeRow 44 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck45 : wholeRow 45 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck46 : wholeRow 46 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck47 : wholeRow 47 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck48 : wholeRow 48 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck49 : wholeRow 49 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck50 : wholeRow 50 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck51 : wholeRow 51 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck52 : wholeRow 52 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck53 : wholeRow 53 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck54 : wholeRow 54 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck55 : wholeRow 55 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck56 : wholeRow 56 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck57 : wholeRow 57 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck58 : wholeRow 58 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck59 : wholeRow 59 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck60 : wholeRow 60 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck61 : wholeRow 61 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck62 : wholeRow 62 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck63 : wholeRow 63 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck64 : wholeRow 64 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck65 : wholeRow 65 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck66 : wholeRow 66 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck67 : wholeRow 67 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck68 : wholeRow 68 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck69 : wholeRow 69 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck70 : wholeRow 70 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck71 : wholeRow 71 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck72 : wholeRow 72 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck73 : wholeRow 73 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck74 : wholeRow 74 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck75 : wholeRow 75 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck76 : wholeRow 76 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck77 : wholeRow 77 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck78 : wholeRow 78 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck79 : wholeRow 79 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck80 : wholeRow 80 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck81 : wholeRow 81 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck82 : wholeRow 82 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck83 : wholeRow 83 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck84 : wholeRow 84 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck85 : wholeRow 85 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck86 : wholeRow 86 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck87 : wholeRow 87 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck88 : wholeRow 88 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck89 : wholeRow 89 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck90 : wholeRow 90 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck91 : wholeRow 91 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck92 : wholeRow 92 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck93 : wholeRow 93 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck94 : wholeRow 94 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck95 : wholeRow 95 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck96 : wholeRow 96 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck97 : wholeRow 97 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck98 : wholeRow 98 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck99 : wholeRow 99 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck100 : wholeRow 100 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck101 : wholeRow 101 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck102 : wholeRow 102 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck103 : wholeRow 103 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem wholeCheck104 : wholeRow 104 := by decide +kernel
private theorem wholeCheckAll (a : Fin 105) : wholeRow a :=
  (join 52 (join 26 (join 13 (join 6 (join 3 (join 1 (single 0 wholeCheck0) (join 2 (single 1 wholeCheck1) (single 2 wholeCheck2))) (join 4 (single 3 wholeCheck3) (join 5 (single 4 wholeCheck4) (single 5 wholeCheck5)))) (join 9 (join 7 (single 6 wholeCheck6) (join 8 (single 7 wholeCheck7) (single 8 wholeCheck8))) (join 11 (join 10 (single 9 wholeCheck9) (single 10 wholeCheck10)) (join 12 (single 11 wholeCheck11) (single 12 wholeCheck12))))) (join 19 (join 16 (join 14 (single 13 wholeCheck13) (join 15 (single 14 wholeCheck14) (single 15 wholeCheck15))) (join 17 (single 16 wholeCheck16) (join 18 (single 17 wholeCheck17) (single 18 wholeCheck18)))) (join 22 (join 20 (single 19 wholeCheck19) (join 21 (single 20 wholeCheck20) (single 21 wholeCheck21))) (join 24 (join 23 (single 22 wholeCheck22) (single 23 wholeCheck23)) (join 25 (single 24 wholeCheck24) (single 25 wholeCheck25)))))) (join 39 (join 32 (join 29 (join 27 (single 26 wholeCheck26) (join 28 (single 27 wholeCheck27) (single 28 wholeCheck28))) (join 30 (single 29 wholeCheck29) (join 31 (single 30 wholeCheck30) (single 31 wholeCheck31)))) (join 35 (join 33 (single 32 wholeCheck32) (join 34 (single 33 wholeCheck33) (single 34 wholeCheck34))) (join 37 (join 36 (single 35 wholeCheck35) (single 36 wholeCheck36)) (join 38 (single 37 wholeCheck37) (single 38 wholeCheck38))))) (join 45 (join 42 (join 40 (single 39 wholeCheck39) (join 41 (single 40 wholeCheck40) (single 41 wholeCheck41))) (join 43 (single 42 wholeCheck42) (join 44 (single 43 wholeCheck43) (single 44 wholeCheck44)))) (join 48 (join 46 (single 45 wholeCheck45) (join 47 (single 46 wholeCheck46) (single 47 wholeCheck47))) (join 50 (join 49 (single 48 wholeCheck48) (single 49 wholeCheck49)) (join 51 (single 50 wholeCheck50) (single 51 wholeCheck51))))))) (join 78 (join 65 (join 58 (join 55 (join 53 (single 52 wholeCheck52) (join 54 (single 53 wholeCheck53) (single 54 wholeCheck54))) (join 56 (single 55 wholeCheck55) (join 57 (single 56 wholeCheck56) (single 57 wholeCheck57)))) (join 61 (join 59 (single 58 wholeCheck58) (join 60 (single 59 wholeCheck59) (single 60 wholeCheck60))) (join 63 (join 62 (single 61 wholeCheck61) (single 62 wholeCheck62)) (join 64 (single 63 wholeCheck63) (single 64 wholeCheck64))))) (join 71 (join 68 (join 66 (single 65 wholeCheck65) (join 67 (single 66 wholeCheck66) (single 67 wholeCheck67))) (join 69 (single 68 wholeCheck68) (join 70 (single 69 wholeCheck69) (single 70 wholeCheck70)))) (join 74 (join 72 (single 71 wholeCheck71) (join 73 (single 72 wholeCheck72) (single 73 wholeCheck73))) (join 76 (join 75 (single 74 wholeCheck74) (single 75 wholeCheck75)) (join 77 (single 76 wholeCheck76) (single 77 wholeCheck77)))))) (join 91 (join 84 (join 81 (join 79 (single 78 wholeCheck78) (join 80 (single 79 wholeCheck79) (single 80 wholeCheck80))) (join 82 (single 81 wholeCheck81) (join 83 (single 82 wholeCheck82) (single 83 wholeCheck83)))) (join 87 (join 85 (single 84 wholeCheck84) (join 86 (single 85 wholeCheck85) (single 86 wholeCheck86))) (join 89 (join 88 (single 87 wholeCheck87) (single 88 wholeCheck88)) (join 90 (single 89 wholeCheck89) (single 90 wholeCheck90))))) (join 98 (join 94 (join 92 (single 91 wholeCheck91) (join 93 (single 92 wholeCheck92) (single 93 wholeCheck93))) (join 96 (join 95 (single 94 wholeCheck94) (single 95 wholeCheck95)) (join 97 (single 96 wholeCheck96) (single 97 wholeCheck97)))) (join 101 (join 99 (single 98 wholeCheck98) (join 100 (single 99 wholeCheck99) (single 100 wholeCheck100))) (join 103 (join 102 (single 101 wholeCheck101) (single 102 wholeCheck102)) (join 104 (single 103 wholeCheck103) (single 104 wholeCheck104)))))))) a (Nat.zero_le _) a.isLt

def width_four : EliminationCertificate graph 4 :=
  certificateOfRows neighbors (fun _ _ h => mem_of_adj h) wholeRank wholeVertex wholeLater wholeCheckAll

private def down (a : Fin 105) : Fin 104 := ⟨a.val-1,by omega⟩
private def deletedRows (a : Fin 104) :=
  ((neighbors a.succ).filter (fun b => b != 0)).map down

private theorem embed_succ (a : Fin 104) :
    (Structural.deletionVertices (0:Fin 105)).get a = a.succ := by
  change ((List.finRange 105).erase (0:Fin 105))[a.val] = _
  simp only [show List.finRange 105 = (0:Fin 105) :: (List.finRange 104).map Fin.succ from
    List.finRange_succ,List.erase_cons_head,List.getElem_map,List.getElem_finRange]
  rfl

private theorem deletion_cover (x y : Fin 104) (h : (Structural.deletionGraph graph 0).adj x y=true) :
    y ∈ deletedRows x := by
  change graph.adj ((Structural.deletionVertices (0:Fin 105)).get x)
    ((Structural.deletionVertices (0:Fin 105)).get y) = true at h
  rw [embed_succ,embed_succ] at h
  exact List.mem_map.mpr ⟨y.succ,List.mem_filter.mpr ⟨mem_of_adj h, by simp [Fin.succ_ne_zero]⟩,Fin.ext (by simp [down])⟩

private def deletionRank (a : Fin 104) : Nat :=
  (#[14,40,5,12,0,1,2,3,4,6,7,13,8,9,10,11,41,21,15,16,17,18,19,20,22,27,42,23,24,25,26,28,29,30,31,32,33,34,39,35,36,37,38,43,58,73,49,56,44,45,46,47,48,50,51,57,52,53,54,55,72,95,74,59,60,70,61,62,63,64,65,71,66,67,68,69,94,87,75,76,77,78,79,80,85,86,88,81,82,83,84,89,90,100,91,92,93,96,99,101,97,98,102,103] : Array (Nat))[a.val]?.getD 0
private def deletionVertex (a : Nat) : Fin 104 :=
  (#[4,5,6,7,8,2,9,10,12,13,14,15,3,11,0,18,19,20,21,22,23,17,24,27,28,29,30,25,31,32,33,34,35,36,37,39,40,41,42,38,1,16,26,43,48,49,50,51,52,46,53,54,56,57,58,59,47,55,44,63,64,66,67,68,69,70,72,73,74,75,65,71,60,45,62,78,79,80,81,82,83,87,88,89,90,84,85,77,86,91,92,94,95,96,76,61,97,100,101,98,93,99,102,103] : Array (Fin 104))[a]?.getD 0
private def deletionLater (a : Fin 104) : List (Fin 104) :=
  (#[[16,17,45],[16,26,44],[0,9,16],[0,11,17],[2,8,9],[2,6,7],[2,7,8],[0,2,8],[0,2,9],[0,11,16],[0,12,13],[0,16,17],[0,13,15],[0,3,15],[3,11,15],[0,3,11],[26,44,45],[16,25,45],[20,21,25],[22,23],[21,23,25],[17,23,25],[17,23],[17,25],[27,28],[16,26,45],[44,45],[28,30],[26,30],[25,26,30],[25,26],[16,35,36],[16,33,34],[16,34,35],[1,16,35],[1,16,36],[1,16,38],[1,39,40],[1,16,26],[1,40,42],[1,26,42],[26,38,42],[1,26,38],[79,84],[45,60,61],[61,62,76],[44,53,60],[44,55,61],[46,52,53],[46,50,51],[46,51,52],[44,46,52],[44,46,53],[44,55,60],[44,56,57],[44,60,61],[44,57,59],[44,47,59],[47,55,59],[44,47,55],[45,61,62],[93,97,98],[61,76,77],[60,68,69],[60,66,67],[45,62,71],[60,67,68],[60,62,68],[60,62,69],[60,62,71],[62,72,73],[45,60,62],[62,73,75],[62,65,75],[65,71,75],[62,65,71],[61,93,97],[61,76,86],[80,81,85],[82,83,84],[81,83,85],[77,83,85],[77,83,84],[77,84,85],[77,85,86],[77,86],[61,76,93],[84,88,90],[84,86,90],[85,86,90],[84,85,86],[76,96,97],[76,94,95],[99,102,103],[76,95,96],[61,76,96],[61,76,97],[93,98,99],[93,99,103],[102,103],[98,101,103],[93,98,103],[103],[]] : Array (List (Fin 104)))[a.val]?.getD []
private abbrev deletionRow := OrderRow 3 deletedRows deletionRank deletionVertex deletionLater
set_option maxRecDepth 4096 in
private theorem deletionCheck0 : deletionRow 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck1 : deletionRow 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck2 : deletionRow 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck3 : deletionRow 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck4 : deletionRow 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck5 : deletionRow 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck6 : deletionRow 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck7 : deletionRow 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck8 : deletionRow 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck9 : deletionRow 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck10 : deletionRow 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck11 : deletionRow 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck12 : deletionRow 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck13 : deletionRow 13 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck14 : deletionRow 14 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck15 : deletionRow 15 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck16 : deletionRow 16 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck17 : deletionRow 17 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck18 : deletionRow 18 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck19 : deletionRow 19 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck20 : deletionRow 20 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck21 : deletionRow 21 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck22 : deletionRow 22 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck23 : deletionRow 23 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck24 : deletionRow 24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck25 : deletionRow 25 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck26 : deletionRow 26 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck27 : deletionRow 27 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck28 : deletionRow 28 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck29 : deletionRow 29 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck30 : deletionRow 30 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck31 : deletionRow 31 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck32 : deletionRow 32 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck33 : deletionRow 33 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck34 : deletionRow 34 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck35 : deletionRow 35 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck36 : deletionRow 36 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck37 : deletionRow 37 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck38 : deletionRow 38 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck39 : deletionRow 39 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck40 : deletionRow 40 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck41 : deletionRow 41 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck42 : deletionRow 42 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck43 : deletionRow 43 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck44 : deletionRow 44 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck45 : deletionRow 45 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck46 : deletionRow 46 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck47 : deletionRow 47 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck48 : deletionRow 48 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck49 : deletionRow 49 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck50 : deletionRow 50 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck51 : deletionRow 51 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck52 : deletionRow 52 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck53 : deletionRow 53 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck54 : deletionRow 54 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck55 : deletionRow 55 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck56 : deletionRow 56 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck57 : deletionRow 57 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck58 : deletionRow 58 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck59 : deletionRow 59 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck60 : deletionRow 60 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck61 : deletionRow 61 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck62 : deletionRow 62 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck63 : deletionRow 63 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck64 : deletionRow 64 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck65 : deletionRow 65 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck66 : deletionRow 66 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck67 : deletionRow 67 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck68 : deletionRow 68 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck69 : deletionRow 69 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck70 : deletionRow 70 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck71 : deletionRow 71 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck72 : deletionRow 72 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck73 : deletionRow 73 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck74 : deletionRow 74 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck75 : deletionRow 75 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck76 : deletionRow 76 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck77 : deletionRow 77 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck78 : deletionRow 78 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck79 : deletionRow 79 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck80 : deletionRow 80 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck81 : deletionRow 81 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck82 : deletionRow 82 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck83 : deletionRow 83 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck84 : deletionRow 84 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck85 : deletionRow 85 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck86 : deletionRow 86 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck87 : deletionRow 87 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck88 : deletionRow 88 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck89 : deletionRow 89 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck90 : deletionRow 90 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck91 : deletionRow 91 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck92 : deletionRow 92 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck93 : deletionRow 93 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck94 : deletionRow 94 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck95 : deletionRow 95 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck96 : deletionRow 96 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck97 : deletionRow 97 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck98 : deletionRow 98 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck99 : deletionRow 99 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck100 : deletionRow 100 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck101 : deletionRow 101 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck102 : deletionRow 102 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem deletionCheck103 : deletionRow 103 := by decide +kernel
private theorem deletionCheckAll (a : Fin 104) : deletionRow a :=
  (join 52 (join 26 (join 13 (join 6 (join 3 (join 1 (single 0 deletionCheck0) (join 2 (single 1 deletionCheck1) (single 2 deletionCheck2))) (join 4 (single 3 deletionCheck3) (join 5 (single 4 deletionCheck4) (single 5 deletionCheck5)))) (join 9 (join 7 (single 6 deletionCheck6) (join 8 (single 7 deletionCheck7) (single 8 deletionCheck8))) (join 11 (join 10 (single 9 deletionCheck9) (single 10 deletionCheck10)) (join 12 (single 11 deletionCheck11) (single 12 deletionCheck12))))) (join 19 (join 16 (join 14 (single 13 deletionCheck13) (join 15 (single 14 deletionCheck14) (single 15 deletionCheck15))) (join 17 (single 16 deletionCheck16) (join 18 (single 17 deletionCheck17) (single 18 deletionCheck18)))) (join 22 (join 20 (single 19 deletionCheck19) (join 21 (single 20 deletionCheck20) (single 21 deletionCheck21))) (join 24 (join 23 (single 22 deletionCheck22) (single 23 deletionCheck23)) (join 25 (single 24 deletionCheck24) (single 25 deletionCheck25)))))) (join 39 (join 32 (join 29 (join 27 (single 26 deletionCheck26) (join 28 (single 27 deletionCheck27) (single 28 deletionCheck28))) (join 30 (single 29 deletionCheck29) (join 31 (single 30 deletionCheck30) (single 31 deletionCheck31)))) (join 35 (join 33 (single 32 deletionCheck32) (join 34 (single 33 deletionCheck33) (single 34 deletionCheck34))) (join 37 (join 36 (single 35 deletionCheck35) (single 36 deletionCheck36)) (join 38 (single 37 deletionCheck37) (single 38 deletionCheck38))))) (join 45 (join 42 (join 40 (single 39 deletionCheck39) (join 41 (single 40 deletionCheck40) (single 41 deletionCheck41))) (join 43 (single 42 deletionCheck42) (join 44 (single 43 deletionCheck43) (single 44 deletionCheck44)))) (join 48 (join 46 (single 45 deletionCheck45) (join 47 (single 46 deletionCheck46) (single 47 deletionCheck47))) (join 50 (join 49 (single 48 deletionCheck48) (single 49 deletionCheck49)) (join 51 (single 50 deletionCheck50) (single 51 deletionCheck51))))))) (join 78 (join 65 (join 58 (join 55 (join 53 (single 52 deletionCheck52) (join 54 (single 53 deletionCheck53) (single 54 deletionCheck54))) (join 56 (single 55 deletionCheck55) (join 57 (single 56 deletionCheck56) (single 57 deletionCheck57)))) (join 61 (join 59 (single 58 deletionCheck58) (join 60 (single 59 deletionCheck59) (single 60 deletionCheck60))) (join 63 (join 62 (single 61 deletionCheck61) (single 62 deletionCheck62)) (join 64 (single 63 deletionCheck63) (single 64 deletionCheck64))))) (join 71 (join 68 (join 66 (single 65 deletionCheck65) (join 67 (single 66 deletionCheck66) (single 67 deletionCheck67))) (join 69 (single 68 deletionCheck68) (join 70 (single 69 deletionCheck69) (single 70 deletionCheck70)))) (join 74 (join 72 (single 71 deletionCheck71) (join 73 (single 72 deletionCheck72) (single 73 deletionCheck73))) (join 76 (join 75 (single 74 deletionCheck74) (single 75 deletionCheck75)) (join 77 (single 76 deletionCheck76) (single 77 deletionCheck77)))))) (join 91 (join 84 (join 81 (join 79 (single 78 deletionCheck78) (join 80 (single 79 deletionCheck79) (single 80 deletionCheck80))) (join 82 (single 81 deletionCheck81) (join 83 (single 82 deletionCheck82) (single 83 deletionCheck83)))) (join 87 (join 85 (single 84 deletionCheck84) (join 86 (single 85 deletionCheck85) (single 86 deletionCheck86))) (join 89 (join 88 (single 87 deletionCheck87) (single 88 deletionCheck88)) (join 90 (single 89 deletionCheck89) (single 90 deletionCheck90))))) (join 97 (join 94 (join 92 (single 91 deletionCheck91) (join 93 (single 92 deletionCheck92) (single 93 deletionCheck93))) (join 95 (single 94 deletionCheck94) (join 96 (single 95 deletionCheck95) (single 96 deletionCheck96)))) (join 100 (join 98 (single 97 deletionCheck97) (join 99 (single 98 deletionCheck98) (single 99 deletionCheck99))) (join 102 (join 101 (single 100 deletionCheck100) (single 101 deletionCheck101)) (join 103 (single 102 deletionCheck102) (single 103 deletionCheck103)))))))) a (Nat.zero_le _) a.isLt

def deletion_width_three : EliminationCertificate (Structural.deletionGraph graph 0) 3 :=
  certificateOfRows deletedRows deletion_cover deletionRank deletionVertex deletionLater deletionCheckAll

theorem deletion_no_width_two : ¬Nonempty (EliminationCertificate (Structural.deletionGraph graph 0) 2) := by
  rintro ⟨order⟩
  exact (Round5Proof.four_or_eight_of_width_two_cubic_deletion graph 0 minimum_degree
    (degree_profile 0) (eliminationOrder_of_certificate order)).elim no_4 no_8

/-- The supplied 105-vertex graph has exact width four and a cubic deletion of exact width three. -/
theorem width_four_sharpness_witness :
    (∀ x, graph.degree x = if x=27 then 4 else 3) ∧
    Nonempty (EliminationCertificate graph 4) ∧ ¬Nonempty (EliminationCertificate graph 3) ∧
    graph.degree 0=3 ∧ Nonempty (EliminationCertificate (Structural.deletionGraph graph 0) 3) ∧
    ¬Nonempty (EliminationCertificate (Structural.deletionGraph graph 0) 2) ∧
    ¬graph.HasCycleOfLen 4 ∧ ¬graph.HasCycleOfLen 8 ∧ ¬graph.HasCycleOfLen 16 ∧ graph.HasCycleOfLen 32 :=
  ⟨degree_profile,⟨width_four⟩,no_width_three_certificate,degree_profile 0,⟨deletion_width_three⟩,
    deletion_no_width_two,no_4,no_8,no_16,cycle_32⟩

end Minimum105

namespace HeawoodSharp
open Counterexample

private def rows (a : Fin 14) : List (Fin 14) :=
  (#[[7,8,10],[8,9,11],[9,10,12],[10,11,13],[7,11,12],[8,12,13],[7,9,13],[0,4,6],[0,1,5],[1,2,6],[0,2,3],[1,3,4],[2,4,5],[3,5,6]] : Array (List (Fin 14)))[a.val]?.getD []

private def CycleRow (x : Fin 14) : Prop :=
  (∀ y : Fin 14, heawood.adj x y=true → y∈rows x) ∧
  (rows x).all (fun y => !closesBranch rows x y [y,x] 1)=true ∧
  (rows x).all (fun y => !closesBranch rows x y [y,x] 2)=true ∧
  (rows x).all (fun y => !closesBranch rows x y [y,x] 3)=true
private instance (x : Fin 14) : Decidable (CycleRow x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 4096 in
private theorem cycleRow0 : CycleRow 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow1 : CycleRow 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow2 : CycleRow 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow3 : CycleRow 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow4 : CycleRow 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow5 : CycleRow 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow6 : CycleRow 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow7 : CycleRow 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow8 : CycleRow 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow9 : CycleRow 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow10 : CycleRow 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow11 : CycleRow 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow12 : CycleRow 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow13 : CycleRow 13 := by decide +kernel
private theorem cycleRowAll (a : Fin 14) : CycleRow a :=
  (join 7 (join 3 (join 1 (single 0 cycleRow0) (join 2 (single 1 cycleRow1) (single 2 cycleRow2))) (join 5 (join 4 (single 3 cycleRow3) (single 4 cycleRow4)) (join 6 (single 5 cycleRow5) (single 6 cycleRow6)))) (join 10 (join 8 (single 7 cycleRow7) (join 9 (single 8 cycleRow8) (single 9 cycleRow9))) (join 12 (join 11 (single 10 cycleRow10) (single 11 cycleRow11)) (join 13 (single 12 cycleRow12) (single 13 cycleRow13))))) a (Nat.zero_le _) a.isLt

private def bagRank (a : Fin 14) : Nat :=
  (#[0,1,2,3,4,5,8,6,9,7,10,11,12,13] : Array (Nat))[a.val]?.getD 0
private def bagVertex (a : Nat) : Fin 14 :=
  (#[0,1,2,3,4,5,7,9,6,8,10,11,12,13] : Array (Fin 14))[a]?.getD 0
private def bagLater (a : Fin 14) : List (Fin 14) :=
  (#[[7,8,10],[8,9,11],[9,10,12],[10,11,13],[7,11,12],[8,12,13],[8,10,11,12,13],[6,8,10,11,12],[10,11,12,13],[6,8,10,11,12],[11,12,13],[12,13],[13],[]] : Array (List (Fin 14)))[a.val]?.getD []
private abbrev bagRow := OrderRow 5 rows bagRank bagVertex bagLater
set_option maxRecDepth 4096 in
private theorem bagCheck0 : bagRow 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck1 : bagRow 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck2 : bagRow 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck3 : bagRow 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck4 : bagRow 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck5 : bagRow 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck6 : bagRow 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck7 : bagRow 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck8 : bagRow 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck9 : bagRow 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck10 : bagRow 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck11 : bagRow 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck12 : bagRow 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck13 : bagRow 13 := by decide +kernel
private theorem bagCheckAll (a : Fin 14) : bagRow a :=
  (join 7 (join 3 (join 1 (single 0 bagCheck0) (join 2 (single 1 bagCheck1) (single 2 bagCheck2))) (join 5 (join 4 (single 3 bagCheck3) (single 4 bagCheck4)) (join 6 (single 5 bagCheck5) (single 6 bagCheck6)))) (join 10 (join 8 (single 7 bagCheck7) (join 9 (single 8 bagCheck8) (single 9 bagCheck9))) (join 12 (join 11 (single 10 bagCheck10) (single 11 bagCheck11)) (join 13 (single 12 bagCheck12) (single 13 bagCheck13))))) a (Nat.zero_le _) a.isLt

def width_five : EliminationCertificate heawood 5 :=
  certificateOfRows rows (fun x => (cycleRowAll x).1) bagRank bagVertex bagLater bagCheckAll

theorem girth_at_least_six : ¬heawood.HasCycleOfLen 3 ∧ ¬heawood.HasCycleOfLen 4 ∧ ¬heawood.HasCycleOfLen 5 := by
  refine ⟨no_cycle_of_branch_checks rows (fun x => (cycleRowAll x).1) (by decide) ?_,
    no_cycle_of_branch_checks rows (fun x => (cycleRowAll x).1) (by decide) ?_,
    no_cycle_of_branch_checks rows (fun x => (cycleRowAll x).1) (by decide) ?_⟩
  · intro x y hy; simpa using (List.all_eq_true.mp (cycleRowAll x).2.1 y hy)
  · intro x y hy; simpa using (List.all_eq_true.mp (cycleRowAll x).2.2.1 y hy)
  · intro x y hy; simpa using (List.all_eq_true.mp (cycleRowAll x).2.2.2 y hy)


theorem six_cycle : heawood.HasCycleOfLen 6 := checkCycle_sound (xs:=[0,7,4,11,1,8]) (by decide)

theorem no_width_four : ¬Nonempty (EliminationCertificate heawood 4) := by
  rintro ⟨order⟩
  rcases Round6Search.WidthFourGirth.triangle_square_or_pentagon_of_width_four order (by decide)
    (fun x => Nat.le_of_eq (heawood_cubic_and_C8.1 x).symm) with h|h|h
  · exact girth_at_least_six.1 h
  · exact girth_at_least_six.2.1 h
  · exact girth_at_least_six.2.2 h

theorem heawood_width_five_girth_six :
    (∀ x, heawood.degree x=3) ∧ Nonempty (EliminationCertificate heawood 5) ∧
    ¬Nonempty (EliminationCertificate heawood 4) ∧ ¬heawood.HasCycleOfLen 3 ∧
    ¬heawood.HasCycleOfLen 4 ∧ ¬heawood.HasCycleOfLen 5 ∧
    heawood.HasCycleOfLen 6 ∧ heawood.HasCycleOfLen 8 :=
  ⟨heawood_cubic_and_C8.1,⟨width_five⟩,no_width_four,girth_at_least_six.1,
     girth_at_least_six.2.1,girth_at_least_six.2.2,six_cycle,heawood_cubic_and_C8.2⟩
end HeawoodSharp
-- R7 INSTANCE END

-- R7 TRIANGLE30 BEGIN
namespace TriangleFreeThirty
open Counterexample Round5Search

private def neighbors (a : Fin 30) : List (Fin 30) :=
  (#[[7,8,11],[7,9,29],[6,20,28],[9,25,28],[8,16,29],[6,8,9],[2,5,7],[0,1,6],[0,4,5],[1,3,5],[18,24,29],[0,13,23],[21,22,26],[11,19,21],[17,20,21],[18,19,20],[4,17,19],[14,16,18],[10,15,17],[13,15,16],[2,14,15],[12,13,14],[12,27,28],[11,26,27],[10,25,27],[3,24,26],[12,23,25],[22,23,24],[2,3,22],[1,4,10]] : Array (List (Fin 30)))[a.val]?.getD []

def graph : SimpleGraphFin 30 where
  adj a b := decide (a ≠ b) && ((neighbors a).contains b && (neighbors b).contains a)
  symm a b := by simp only [(ne_comm : a ≠ b ↔ b ≠ a), Bool.and_comm ((neighbors a).contains b)]
  loopless a := by simp

private theorem mem_of_adj {a b} (h : graph.adj a b = true) : b ∈ neighbors a :=
  List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

private def CycleRow (x : Fin 30) : Prop :=
  graph.degree x = 3 ∧
  (neighbors x).all (fun y => !closesBranch neighbors x y [y,x] 1)=true ∧
  (neighbors x).all (fun y => !closesBranch neighbors x y [y,x] 2)=true ∧
  (neighbors x).all (fun y => !closesBranch neighbors x y [y,x] 6)=true
private instance (x : Fin 30) : Decidable (CycleRow x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 4096 in
private theorem cycleRow0 : CycleRow 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow1 : CycleRow 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow2 : CycleRow 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow3 : CycleRow 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow4 : CycleRow 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow5 : CycleRow 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow6 : CycleRow 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow7 : CycleRow 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow8 : CycleRow 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow9 : CycleRow 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow10 : CycleRow 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow11 : CycleRow 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow12 : CycleRow 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow13 : CycleRow 13 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow14 : CycleRow 14 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow15 : CycleRow 15 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow16 : CycleRow 16 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow17 : CycleRow 17 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow18 : CycleRow 18 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow19 : CycleRow 19 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow20 : CycleRow 20 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow21 : CycleRow 21 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow22 : CycleRow 22 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow23 : CycleRow 23 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow24 : CycleRow 24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow25 : CycleRow 25 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow26 : CycleRow 26 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow27 : CycleRow 27 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow28 : CycleRow 28 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cycleRow29 : CycleRow 29 := by decide +kernel
private theorem cycleRowAll (a : Fin 30) : CycleRow a :=
  (join 15 (join 7 (join 3 (join 1 (single 0 cycleRow0) (join 2 (single 1 cycleRow1) (single 2 cycleRow2))) (join 5 (join 4 (single 3 cycleRow3) (single 4 cycleRow4)) (join 6 (single 5 cycleRow5) (single 6 cycleRow6)))) (join 11 (join 9 (join 8 (single 7 cycleRow7) (single 8 cycleRow8)) (join 10 (single 9 cycleRow9) (single 10 cycleRow10))) (join 13 (join 12 (single 11 cycleRow11) (single 12 cycleRow12)) (join 14 (single 13 cycleRow13) (single 14 cycleRow14))))) (join 22 (join 18 (join 16 (single 15 cycleRow15) (join 17 (single 16 cycleRow16) (single 17 cycleRow17))) (join 20 (join 19 (single 18 cycleRow18) (single 19 cycleRow19)) (join 21 (single 20 cycleRow20) (single 21 cycleRow21)))) (join 26 (join 24 (join 23 (single 22 cycleRow22) (single 23 cycleRow23)) (join 25 (single 24 cycleRow24) (single 25 cycleRow25))) (join 28 (join 27 (single 26 cycleRow26) (single 27 cycleRow27)) (join 29 (single 28 cycleRow28) (single 29 cycleRow29)))))) a (Nat.zero_le _) a.isLt

private def bagRank (a : Fin 30) : Nat :=
  (#[29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0] : Array (Nat))[a.val]?.getD 0
private def bagVertex (a : Nat) : Fin 30 :=
  (#[29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0] : Array (Fin 30))[a]?.getD 0
private def bagLater (a : Fin 30) : List (Fin 30) :=
  (#[[],[0],[0,1],[0,1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,5],[0,1,6],[0,4,5],[1,3,5],[0,1,2,3,4],[0,2,3,4,10],[2,3,4,10,11],[2,4,10,11,12],[2,4,10,12,13],[2,4,10,13,14],[4,10,13,14,15],[10,14,15,16],[10,15,17],[13,15,16],[2,14,15],[12,13,14],[2,3,10,11,12],[3,10,11,12,22],[3,10,12,22,23],[3,12,23,24],[12,23,25],[22,23,24],[2,3,22],[1,4,10]] : Array (List (Fin 30)))[a.val]?.getD []
private abbrev bagRow := OrderRow 5 neighbors bagRank bagVertex bagLater
set_option maxRecDepth 4096 in
private theorem bagCheck0 : bagRow 0 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck1 : bagRow 1 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck2 : bagRow 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck3 : bagRow 3 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck4 : bagRow 4 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck5 : bagRow 5 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck6 : bagRow 6 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck7 : bagRow 7 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck8 : bagRow 8 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck9 : bagRow 9 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck10 : bagRow 10 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck11 : bagRow 11 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck12 : bagRow 12 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck13 : bagRow 13 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck14 : bagRow 14 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck15 : bagRow 15 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck16 : bagRow 16 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck17 : bagRow 17 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck18 : bagRow 18 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck19 : bagRow 19 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck20 : bagRow 20 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck21 : bagRow 21 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck22 : bagRow 22 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck23 : bagRow 23 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck24 : bagRow 24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck25 : bagRow 25 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck26 : bagRow 26 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck27 : bagRow 27 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck28 : bagRow 28 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem bagCheck29 : bagRow 29 := by decide +kernel
private theorem bagCheckAll (a : Fin 30) : bagRow a :=
  (join 15 (join 7 (join 3 (join 1 (single 0 bagCheck0) (join 2 (single 1 bagCheck1) (single 2 bagCheck2))) (join 5 (join 4 (single 3 bagCheck3) (single 4 bagCheck4)) (join 6 (single 5 bagCheck5) (single 6 bagCheck6)))) (join 11 (join 9 (join 8 (single 7 bagCheck7) (single 8 bagCheck8)) (join 10 (single 9 bagCheck9) (single 10 bagCheck10))) (join 13 (join 12 (single 11 bagCheck11) (single 12 bagCheck12)) (join 14 (single 13 bagCheck13) (single 14 bagCheck14))))) (join 22 (join 18 (join 16 (single 15 bagCheck15) (join 17 (single 16 bagCheck16) (single 17 bagCheck17))) (join 20 (join 19 (single 18 bagCheck18) (single 19 bagCheck19)) (join 21 (single 20 bagCheck20) (single 21 bagCheck21)))) (join 26 (join 24 (join 23 (single 22 bagCheck22) (single 23 bagCheck23)) (join 25 (single 24 bagCheck24) (single 25 bagCheck25))) (join 28 (join 27 (single 26 bagCheck26) (single 27 bagCheck27)) (join 29 (single 28 bagCheck28) (single 29 bagCheck29)))))) a (Nat.zero_le _) a.isLt

def width_five : EliminationCertificate graph 5 :=
  certificateOfRows neighbors (fun _ _ h => mem_of_adj h) bagRank bagVertex bagLater bagCheckAll

theorem cubic (x : Fin 30) : graph.degree x = 3 := (cycleRowAll x).1

theorem short_exclusions : ¬graph.HasCycleOfLen 3 ∧ ¬graph.HasCycleOfLen 4 ∧ ¬graph.HasCycleOfLen 8 := by
  refine ⟨no_cycle_of_branch_checks neighbors (fun _ _ h => mem_of_adj h) (by decide) ?_,
    no_cycle_of_branch_checks neighbors (fun _ _ h => mem_of_adj h) (by decide) ?_,
    no_cycle_of_branch_checks neighbors (fun _ _ h => mem_of_adj h) (by decide) ?_⟩
  · intro x y hy; simpa using (List.all_eq_true.mp (cycleRowAll x).2.1 y hy)
  · intro x y hy; simpa using (List.all_eq_true.mp (cycleRowAll x).2.2.1 y hy)
  · intro x y hy; simpa using (List.all_eq_true.mp (cycleRowAll x).2.2.2 y hy)

theorem no_width_four : ¬Nonempty (EliminationCertificate graph 4) := by
  rintro ⟨order⟩
  exact (Round6Search.WidthFourGirth.four_or_eight_of_triangle_free_width_four order (by decide)
    (fun x => Nat.le_of_eq (cubic x).symm) short_exclusions.1).elim short_exclusions.2.1 short_exclusions.2.2

theorem cycle_five : graph.HasCycleOfLen 5 := checkCycle_sound (xs:=[0,7,6,5,8]) (by decide)

theorem cycle_sixteen : graph.HasCycleOfLen 16 := checkCycle_sound (xs:=[0,7,1,9,3,25,24,10,18,15,20,14,17,16,4,8]) (by decide)

/-- A finite cubic graph of exact elimination width five and girth five
can avoid both a square and an octagon, with a sixteen-cycle. -/
theorem triangle_free_width_five_sharpness :
    (∀ x, graph.degree x = 3) ∧ Nonempty (EliminationCertificate graph 5) ∧
    ¬Nonempty (EliminationCertificate graph 4) ∧ ¬graph.HasCycleOfLen 3 ∧
    ¬graph.HasCycleOfLen 4 ∧ graph.HasCycleOfLen 5 ∧ ¬graph.HasCycleOfLen 8 ∧ graph.HasCycleOfLen 16 :=
  ⟨cubic, ⟨width_five⟩, no_width_four, short_exclusions.1, short_exclusions.2.1,
    cycle_five, short_exclusions.2.2, cycle_sixteen⟩
end TriangleFreeThirty

-- R7 TRIANGLE30 END



end ErdosGyarfas.Round7Search
