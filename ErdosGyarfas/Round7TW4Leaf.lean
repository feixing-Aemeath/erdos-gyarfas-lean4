import ErdosGyarfas.Round6Proof

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Leaf

open Structural

/-- A path decomposition whose final bag contains the attachment vertex. -/
structure EndBags {n} (G : SimpleGraphFin n) (r : Fin n) (w : Nat) where
  last : Nat
  bag : Fin (last+1) → List (Fin n)
  distinct : ∀ i, (bag i).Nodup
  size : ∀ i, (bag i).length ≤ w+1
  vertices : ∀ x, ∃ i, x ∈ bag i
  edges : ∀ a b, G.adj a b=true → ∃ i, a ∈ bag i ∧ b ∈ bag i
  interval : ∀ i j k, i ≤ j → j ≤ k → ∀ x, x ∈ bag i → x ∈ bag k → x ∈ bag j
  terminal : r ∈ bag (Fin.last last)

private abbrev V (q : Nat) := Fin (q+1)
private abbrev W (q : Nat) := Fin (q+q+1)
private def copy {q} (b : Bool) (i : V q) : W q :=
  ⟨if b=true ∧ i.val≠0 then q+i.val else i.val,by split <;> omega⟩

private def lab {q} (v : W q) : V q :=
  ⟨if v.val≤q then v.val else v.val-q,by split <;> omega⟩

private def side {q} (v : W q) := decide (q<v.val)

private theorem lab_copy {q} (b : Bool) (i : V q) : lab (copy b i)=i := by
  apply Fin.ext
  simp only [lab,copy]
  split <;> rename_i h <;> split <;> omega

private theorem copy_inj {q} (b : Bool) : Function.Injective (@copy q b) :=
  fun i j e => (lab_copy b i).symm.trans ((congrArg lab e).trans (lab_copy b j))

private theorem side_copy {q} (b : Bool) (i : V q) (h : i.val≠0) : side (copy b i)=b := by
  cases b <;> simp [side,copy,h] <;> omega

private theorem own {q} (v : W q) : copy (side v) (lab v)=v := by
  apply Fin.ext
  simp only [copy,side,lab,decide_eq_true_eq]
  split <;> split <;> omega

private theorem root {q} (b : Bool) : @copy q b 0=0 := by simp [copy]

private theorem lab_zero {q} {v : W q} : (lab v).val=0 ↔ v.val=0 := by
  simp only [lab]; split <;> omega

private def wedge {q} (G : SimpleGraphFin (q+1)) : SimpleGraphFin (q+q+1) where
  adj a b := decide (a.val=0 ∨ b.val=0 ∨ side a=side b) && G.adj (lab a) (lab b)
  symm a b := by rw [G.symm]; congr 2; apply propext; grind
  loopless a := by simp [G.loopless]

private theorem copy_adj {q} (G : SimpleGraphFin (q+1)) (s : Bool) (a b : V q) :
    (wedge G).adj (copy s a) (copy s b)=G.adj a b := by
  have ok : (copy s a).val=0 ∨ (copy s b).val=0 ∨ side (copy s a)=side (copy s b) := by
    by_cases ha : a.val=0
    · exact .inl (by simp [copy,ha])
    by_cases hb : b.val=0
    · exact .inr (.inl (by simp [copy,hb]))
    exact .inr (.inr ((side_copy s a ha).trans (side_copy s b hb).symm))
  simp only [wedge,lab_copy,ok,decide_true,Bool.true_and]

private theorem ndcopy {q} (s : Bool) {xs : List (V q)} (nd : xs.Nodup) : (xs.map (copy s)).Nodup :=
  List.pairwise_map.mpr (nd.imp (fun ne eq => ne (copy_inj s eq)))

private theorem deg_copy {q} (G : SimpleGraphFin (q+1)) (s : Bool) (a : V q) :
    G.degree a ≤ (wedge G).degree (copy s a) := by
  let ns := (List.finRange (q+1)).filter (G.adj a)
  have nd := ndcopy s ((List.nodup_finRange _).filter (G.adj a))
  have incl : ns.map (copy s) ⊆ (List.finRange _).filter ((wedge G).adj (copy s a)) := by
    rintro v hv
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp hv
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(copy_adj G s a i).trans (List.mem_filter.mp e).2⟩
  have le := nd.length_le_of_subset incl
  simpa [ns,SimpleGraphFin.degree,List.countP_eq_length_filter] using le

private theorem deg_root {q} (G : SimpleGraphFin (q+1)) :
    G.degree 0+G.degree 0 ≤ (wedge G).degree 0 := by
  let ns := (List.finRange (q+1)).filter (G.adj 0)
  have nd : ns.Nodup := (List.nodup_finRange _).filter _
  have nonzero {i : V q} (e : i ∈ ns) : i.val≠0 := by
    intro eq
    have z : i=0 := Fin.ext eq
    simpa [z,G.loopless] using (List.mem_filter.mp e).2
  have nd2 : (ns.map (copy false) ++ ns.map (copy true)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ndcopy _ nd,ndcopy _ nd,?_⟩
    intro v hv w hw same
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    have e := congrArg side same
    simp [side_copy _ i (nonzero hi),side_copy _ j (nonzero hj)] at e
  have sub (s : Bool) : ns.map (copy s) ⊆ (List.finRange _).filter ((wedge G).adj 0) := by
    rintro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    apply List.mem_filter.mpr
    exact ⟨List.mem_finRange _,by simpa [←copy_adj G s 0 i,root] using (List.mem_filter.mp hi).2⟩
  have le := nd2.length_le_of_subset (List.append_subset.mpr ⟨sub false,sub true⟩)
  simpa [ns,SimpleGraphFin.degree,List.countP_eq_length_filter] using le

private def pos {a} (i : Fin ((a+1)+(a+1))) : Fin (a+1) :=
  ⟨if i.val≤a then i.val else a+a+1-i.val,by split <;> omega⟩
private def revSide {a} (i : Fin ((a+1)+(a+1))) := decide (a<i.val)
private def atCopy {a} (s : Bool) (i : Fin (a+1)) : Fin ((a+1)+(a+1)) :=
  ⟨if s then a+a+1-i.val else i.val,by split <;> omega⟩
private theorem recover {a} (s : Bool) (i : Fin (a+1)) :
    pos (atCopy s i)=i ∧ revSide (atCopy s i)=s := by
  cases s with
  | false => simp [atCopy,pos,revSide,show i.val≤a by omega]
  | true =>
    have big : a<a+a+1-i.val := by omega
    simp [atCopy,pos,revSide,Fin.ext_iff,big,show ¬a+a+1-i.val≤a by omega]
    omega

private theorem linear {q w} {G : SimpleGraphFin (q+1)} (D : EndBags G 0 w) :
    Round6Proof.PathDecomposition (wedge G) w := by
  let a := D.last
  let bags := fun i : Fin ((a+1)+(a+1)) => (D.bag (pos i)).map (copy (revSide i))
  have atAux (s : Bool) (i : Fin (a+1)) : bags (atCopy s i)=(D.bag i).map (copy s) := by
    simp [bags,(recover s i).1,(recover s i).2]
  have member {i z} (e : z ∈ bags i) : lab z ∈ D.bag (pos i) ∧ (z.val=0 ∨ side z=revSide i) := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
    refine ⟨by simpa [lab_copy] using hv,?_⟩
    by_cases h : v.val=0
    · exact .inl (by simp [copy,h])
    · exact .inr (side_copy _ _ h)
  refine ⟨_,bags,fun i => ndcopy _ (D.distinct _),fun i => by simpa [bags] using D.size (pos i),?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := D.vertices (lab x)
    exact ⟨atCopy (side x) i,atAux _ _ ▸ List.mem_map.mpr ⟨_,hi,own x⟩⟩
  · intro u v h
    obtain ⟨compat,e⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,hu,hv⟩ := D.edges _ _ e
    have choose : ∃ s : Bool, copy s (lab u)=u ∧ copy s (lab v)=v := by
      rcases of_decide_eq_true compat with h|h|h
      · have eq : u=0 := Fin.ext h
        exact ⟨side v,by simp [eq,lab,root],own v⟩
      · have eq : v=0 := Fin.ext h
        exact ⟨side u,own u,by simp [eq,lab,root]⟩
      · exact ⟨side u,own u,h ▸ own v⟩
    obtain ⟨s,su,sv⟩ := choose
    exact ⟨atCopy s i,atAux _ _ ▸ List.mem_map.mpr ⟨_,hu,su⟩,atAux _ _ ▸ List.mem_map.mpr ⟨_,hv,sv⟩⟩
  · intro i j k ij jk z hi hk
    obtain ⟨ui,si⟩ := member hi
    obtain ⟨uk,sk⟩ := member hk
    have ij' : i.val≤j.val := ij
    have jk' : j.val≤k.val := jk
    by_cases ik : revSide i=revSide k
    · have jj : revSide i=revSide j := by
        simp only [revSide,decide_eq_decide] at ik ⊢
        omega
      have inside : lab z ∈ D.bag (pos j) := by
        by_cases l : i.val≤a
        · have ks : k.val≤a := by simpa [revSide,l,show ¬a<i.val by omega] using ik.symm
          apply D.interval _ _ _ _ _ _ ui uk <;> change (pos _).val≤(pos _).val <;> simp only [pos] <;> (repeat' split) <;> omega
        · apply D.interval _ _ _ _ _ _ uk ui <;> change (pos _).val≤(pos _).val <;> simp only [pos] <;> (repeat' split) <;> omega
      refine List.mem_map.mpr ⟨_,inside,?_⟩
      rcases si with z0|zs
      · have e : z=0 := Fin.ext z0
        simp [e,lab,root]
      · rw [←jj,←zs,own]
    · have cross : z.val=0 := by
        rcases si with h|h <;> rcases sk with t|t <;> first | exact h | exact t | exact (ik (h.symm.trans t)).elim
      have ze : z=0 := Fin.ext cross
      subst z
      have ord : i.val≤a ∧ a<k.val := by
        simp only [revSide,decide_eq_decide] at ik
        omega
      have same0 : lab (0 : W q)=0 := by rw [←root false,lab_copy]
      rw [same0] at ui uk
      refine List.mem_map.mpr ⟨0,?_,root _⟩
      by_cases l : j.val≤a
      · apply D.interval _ _ _ _ _ _ ui D.terminal <;> change (pos _).val≤_ <;> simp only [pos,Fin.val_last] <;> (repeat' split) <;> omega
      · apply D.interval _ _ _ _ _ _ uk D.terminal <;> change (pos _).val≤_ <;> simp only [pos,Fin.val_last] <;> (repeat' split) <;> omega

private theorem cycle_project {q L} (G : SimpleGraphFin (q+1)) (c : (wedge G).HasCycleOfLen L) :
    G.HasCycleOfLen L := by
  obtain ⟨hl,v,inj,edges⟩ := c
  have rotated : ∃ g : Fin L → W q, Function.Injective g ∧
      (∀ i, (wedge G).adj (g i) (g (EdgeContraction.next i))=true) ∧
      (∀ i, 0<i.val → (g i).val≠0) := by
    by_cases hit : ∃ i, (v i).val=0
    · obtain ⟨atRoot,zero⟩ := hit
      obtain ⟨g,gi,ge,g0⟩ := EdgeContraction.rotate_to_first (wedge G) atRoot v inj edges
      refine ⟨g,gi,ge,?_⟩
      intro i pos at0
      have e : g i=g ⟨0,atRoot.pos⟩ := Fin.ext (at0.trans ((congrArg Fin.val g0).trans zero).symm)
      have bad : i.val=0 := congrArg Fin.val (gi e)
      omega
    · exact ⟨v,inj,edges,fun i _ h => hit ⟨i,h⟩⟩
  obtain ⟨g,gi,ge,nz⟩ := rotated
  let one : Fin L := ⟨1,by omega⟩
  have same (k : Nat) (hk : k+1<L) : side (g ⟨k+1,hk⟩)=side (g one) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let prev : Fin L := ⟨k+1,by omega⟩
      have en : EdgeContraction.next prev=⟨k+2,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      have h := ge prev
      rw [en] at h
      have compat := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      exact ((compat.resolve_left (nz prev (by simp [prev]))).resolve_left (nz _ (by simp))).symm.trans (ih (by omega))
  have back (i : Fin L) : copy (side (g one)) (lab (g i))=g i := by
    by_cases isRoot : (g i).val=0
    · have eq : g i=0 := Fin.ext isRoot
      rw [eq,show lab (0 : W q)=0 from by rw [←root false,lab_copy],root]
    have eq : side (g i)=side (g one) := by
      obtain ⟨k,hk⟩ := i
      cases k with
      | succ k => exact same k hk
      | zero =>
        let z : Fin L := ⟨0,by omega⟩
        have e : EdgeContraction.next z=one := Fin.ext (Nat.mod_eq_of_lt one.isLt)
        have edge := ge z
        rw [e] at edge
        exact ((of_decide_eq_true (Bool.and_eq_true_iff.mp edge).1).resolve_left isRoot).resolve_left (nz one (by simp [one]))
    exact eq ▸ own (g i)
  exact ⟨hl,fun i => lab (g i),fun i j e => gi ((back i).symm.trans ((congrArg (copy (side (g one))) e).trans (back j))),
    fun i => (Bool.and_eq_true_iff.mp (ge i)).2⟩

/-- A single terminal may have degree two in a rooted pathwidth-four piece.
Reflecting the decomposition in its last bag gives a graph of minimum degree
three. A simple cycle stays inside one copy. -/
theorem four_eight_or_sixteen_of_one_port {q} (G : SimpleGraphFin (q+1)) (D : EndBags G 0 4)
    (port : 2 ≤ G.degree 0) (others : ∀ v, v.val≠0 → 3 ≤ G.degree v) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 := by
  have minimum (v : W q) : 3≤(wedge G).degree v := by
    by_cases h : v.val=0
    · have e : v=0 := Fin.ext h
      rw [e]
      have := deg_root G
      omega
    · have small := others (lab v) (fun e => h (lab_zero.mp e))
      have large := deg_copy G (side v) (lab v)
      rw [own] at large
      omega
  rcases Round6Proof.pathwidth_le_four_four_eight_or_sixteen (wedge G) (by omega) minimum (linear D) with h|h|h
  · exact .inl (cycle_project G h)
  · exact .inr (.inl (cycle_project G h))
  · exact .inr (.inr (cycle_project G h))

/-- Any host containing such a terminal piece inherits its cycle, regardless of
the number or shape of the other branches. -/
theorem of_embedded_leaf {q n} (H : SimpleGraphFin (q+1)) (G : SimpleGraphFin n)
    (D : EndBags H 0 4) (port : 2≤H.degree 0) (others : ∀ v, v.val≠0 → 3≤H.degree v)
    (f : Fin (q+1) → Fin n) (inj : Function.Injective f)
    (edges : ∀ a b, H.adj a b=true → G.adj (f a) (f b)=true) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 := by
  have lift (l) (c : H.HasCycleOfLen l) : G.HasCycleOfLen l := by
    obtain ⟨d,v,vi,ve⟩ := c
    exact ⟨d,f ∘ v,inj.comp vi,fun i => edges _ _ (ve i)⟩
  rcases four_eight_or_sixteen_of_one_port H D port others with h|h|h
  · exact .inl (lift _ h)
  · exact .inr (.inl (lift _ h))
  · exact .inr (.inr (lift _ h))

end ErdosGyarfas.Round7Proof.WidthFour.Leaf
