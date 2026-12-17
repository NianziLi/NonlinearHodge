import ComplexFiberBundle.Geometry.PeriodMaps.BaseClassSheafification

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  {A B : Type} [AddCommGroup A] [AddCommGroup B] {K : Cech.Coeff X A}
  {U V : Opens S} {s : S} {hf : Continuous f}

/-- Type synonym for the abelian group structure independent of coordinates. -/
def abGerm (hf : Continuous f) (K : Cech.Coeff X A) (s : S) := ContinuousGerm hf K s

def toAbGerm (x : ContinuousGerm hf K s) : abGerm hf K s := x
def abGerm.val (x : abGerm hf K s) : ContinuousGerm hf K s := x

namespace abGerm

def ofOpen (a : HOne K (preOpen hf V)) (hs : s ∈ V) : abGerm hf K s :=
  toAbGerm (openGerm hf K V a hs)

theorem ofOpen_res (i : U ≤ V) (hs : s ∈ U) (a : HOne K (preOpen hf V)) :
    ofOpen (resH (pre_le hf i) a) hs = ofOpen a (i hs) :=
  Eq.symm (Quot.sound (r := Shrinks (s := s) (F := K) hf) ⟨i,rfl⟩)

theorem exists_open (x : abGerm hf K s) :
    ∃ (V : Opens S) (hs : s ∈ V) (a : HOne K (preOpen hf V)), x = ofOpen a hs := by
  refine Quot.inductionOn x ?_
  rintro ⟨V,hs,a⟩
  exact ⟨V,hs,a,rfl⟩

theorem exists_pair (x y : abGerm hf K s) :
    ∃ (V : Opens S) (hs : s ∈ V) (a b : HOne K (preOpen hf V)),
      x = ofOpen a hs ∧ y = ofOpen b hs := by
  obtain ⟨V,hv,a,rfl⟩ := exists_open x
  obtain ⟨W,hw,b,rfl⟩ := exists_open y
  exact ⟨V ⊓ W,⟨hv,hw⟩,_,_,
    (ofOpen_res (U := V ⊓ W) inf_le_left ⟨hv,hw⟩ a).symm,
    (ofOpen_res (U := V ⊓ W) inf_le_right ⟨hv,hw⟩ b).symm⟩

private def PairSum (x y z : abGerm hf K s) : Prop :=
  ∃ (V : Opens S) (hs : s ∈ V) (a b : HOne K (preOpen hf V)),
    x = ofOpen a hs ∧ y = ofOpen b hs ∧ z = ofOpen (classSum a b) hs

private theorem pairSum_exists (x y : abGerm hf K s) : ∃ z, PairSum x y z := by
  obtain ⟨V,hs,a,b,hx,hy⟩ := exists_pair x y
  exact ⟨_,V,hs,a,b,hx,hy,rfl⟩

private theorem pairSum_eq {x y z w : abGerm hf K s} (h : PairSum x y z)
    (k : PairSum x y w) : z = w := by
  obtain ⟨V,hv,a,b,rfl,rfl,rfl⟩ := h
  obtain ⟨W,hw,c,d,e,g,rfl⟩ := k
  obtain ⟨U,hu,i,j,p⟩ := (openGerms_equal hf a c hv hw).mp e
  obtain ⟨T,ht,m,n,q⟩ := (openGerms_equal hf b d hv hw).mp g
  have l : U ⊓ T ≤ U := inf_le_left
  have r : U ⊓ T ≤ T := inf_le_right
  have pe := congrArg (resH (F := K) (pre_le hf l)) p
  have qe := congrArg (resH (F := K) (pre_le hf r)) q
  simp only [resComp] at pe qe
  apply (openGerms_equal hf _ _ hv hw).mpr
  refine ⟨U ⊓ T,⟨hu,ht⟩,le_trans l i,le_trans l j,?_⟩
  rw [classSum_res,classSum_res]
  exact congrArg₂ classSum pe qe

instance : Zero (abGerm hf K s) :=
  ⟨ofOpen (hf := hf) (clQ (unrestricted K _ 0)) (show s ∈ (⊤ : Opens S) from trivial)⟩
instance : Add (abGerm hf K s) := ⟨fun x y => (pairSum_exists x y).choose⟩

theorem ofOpen_add (a b : HOne K (preOpen hf V)) (hs : s ∈ V) :
    ofOpen a hs + ofOpen b hs = ofOpen (classSum a b) hs :=
  pairSum_eq (pairSum_exists (ofOpen a hs) (ofOpen b hs)).choose_spec
    ⟨V,hs,a,b,rfl,rfl,rfl⟩

theorem ofOpen_zero (hs : s ∈ V) :
    ofOpen (hf := hf) (clQ (unrestricted K _ 0)) hs = 0 :=
  ofOpen_res (hf := hf) (le_top : V ≤ ⊤) hs (clQ (unrestricted K _ 0))

private def negCode {D : Opens X} (a : Code K D) : Code K D where
  rep x := -a.rep x
  lift x hx := by
    obtain ⟨v,hv⟩ := a.lift x hx
    refine ⟨-v,?_⟩
    filter_upwards [hv] with y hy
    rw [show -a.rep y - -v = -(a.rep y - v) by abel]
    exact (K y).neg_mem hy

def classNeg {D : Opens X} : HOne K D → HOne K D := by
  refine Quot.lift (fun a => clQ (negCode a)) ?_
  rintro a b ⟨v,hv⟩
  refine Quot.sound ⟨-v,fun x hx => ?_⟩
  change -b.rep x - -a.rep x - -v ∈ K x
  rw [show -b.rep x - -a.rep x - -v = -(b.rep x - a.rep x - v) by abel]
  exact (K x).neg_mem (hv x hx)

private theorem neg_res {D C : Opens X} (i : D ≤ C) (a : HOne K C) :
    resH i (classNeg a) = classNeg (resH i a) := Quot.inductionOn a fun _ => rfl

instance : Neg (abGerm hf K s) := by
  refine ⟨Quot.lift (fun a : NeighborhoodClass hf K s =>
    ofOpen (classNeg a.cls) a.mem) ?_⟩
  rintro p q ⟨i,hi⟩
  apply Quot.sound
  exact ⟨i,(neg_res (pre_le hf i) p.cls).trans (congrArg classNeg hi)⟩

theorem ofOpen_neg (a : HOne K (preOpen hf V)) (hs : s ∈ V) :
    -ofOpen a hs = ofOpen (classNeg a) hs := rfl

def Has (x : abGerm hf K s) (u : X → X → A) : Prop :=
  ∃ (V : Opens S) (hs : s ∈ V) (p : Code K (preOpen hf V)),
    x = ofOpen (clQ p) hs ∧ p.rep = u

lemma has (x : abGerm hf K s) : ∃ u, Has x u := by
  obtain ⟨V,hs,a,rfl⟩ := exists_open x
  refine Quot.inductionOn a ?_
  intro p
  exact ⟨p.rep,V,hs,p,rfl,rfl⟩

variable {x y : abGerm hf K s} {u v : X → X → A}

lemma Has.eq (h : Has x u) (k : Has y v) (e : u = v) : x = y := by
  obtain ⟨U,hu,p,rfl,rfl⟩ := h
  obtain ⟨V,hv,q,rfl,rfl⟩ := k
  apply (openGerms_equal hf _ _ hu hv).mpr
  refine ⟨U ⊓ V,⟨hu,hv⟩,inf_le_left,inf_le_right,?_⟩
  exact congrArg clQ (by cases p; cases q; cases e; rfl)

lemma Has.add (h : Has x u) (k : Has y v) : Has (x + y) (u + v) := by
  obtain ⟨U,hu,p,rfl,rfl⟩ := h
  obtain ⟨V,hv,q,rfl,rfl⟩ := k
  have i : U ⊓ V ≤ U := inf_le_left
  have j : U ⊓ V ≤ V := inf_le_right
  refine ⟨U ⊓ V,⟨hu,hv⟩,codeSum (trim (pre_le hf i) p) (trim (pre_le hf j) q),?_,rfl⟩
  exact (congrArg₂ (· + ·) (ofOpen_res i ⟨hu,hv⟩ (clQ p)).symm
    (ofOpen_res j ⟨hu,hv⟩ (clQ q)).symm).trans (ofOpen_add _ _ _)

lemma Has.neg (h : Has x u) : Has (-x) (-u) := by
  obtain ⟨U,hu,p,rfl,rfl⟩ := h
  exact ⟨U,hu,negCode p,rfl,rfl⟩

lemma has_zero : Has (0 : abGerm hf K s) 0 :=
  ⟨⊤,trivial,unrestricted K _ 0,rfl,rfl⟩

instance : AddCommGroup (abGerm hf K s) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    obtain ⟨u,h⟩ := has x
    obtain ⟨v,k⟩ := has y
    obtain ⟨w,l⟩ := has z
    exact ((h.add k).add l).eq (h.add (k.add l)) (add_assoc _ _ _)
  add_comm x y := by
    obtain ⟨u,h⟩ := has x
    obtain ⟨v,k⟩ := has y
    exact (h.add k).eq (k.add h) (add_comm _ _)
  zero_add x := by
    obtain ⟨u,h⟩ := has x
    exact (has_zero.add h).eq h (zero_add _)
  add_zero x := by
    obtain ⟨u,h⟩ := has x
    exact (h.add has_zero).eq h (add_zero _)
  neg_add_cancel x := by
    obtain ⟨u,h⟩ := has x
    exact (h.neg.add h).eq has_zero (neg_add_cancel _)

end abGerm

theorem openGerm_add (hf : Continuous f) (a b : HOne K (preOpen hf V)) (hs : s ∈ V) :
    toAbGerm (openGerm hf K V (classSum a b) hs) =
      toAbGerm (openGerm hf K V a hs) + toAbGerm (openGerm hf K V b hs) :=
  (abGerm.ofOpen_add a b hs).symm

section Functorial
variable {L : Cech.Coeff X B} {k : A →+ B}
  {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
  {h : Y → T} {e : Y → X} {g : T → S} {t : T} {K' : Cech.Coeff Y B}

theorem abGerm.Has.map (m : MapsCoeff K L k) {x : abGerm hf K s} {u : X → X → A}
    (hx : abGerm.Has x u) :
    abGerm.Has (toAbGerm (m.mapGerm hf s x.val)) (fun i j => k (u i j)) := by
  obtain ⟨V,hs,p,rfl,rfl⟩ := hx
  exact ⟨V,hs,m.mapCode p,rfl,rfl⟩

theorem mapGerm_add (m : MapsCoeff K L k) (hf : Continuous f) (s : S)
    (x y : abGerm hf K s) :
    toAbGerm (m.mapGerm hf s (x+y).val) =
      toAbGerm (m.mapGerm hf s x.val) + toAbGerm (m.mapGerm hf s y.val) := by
  obtain ⟨u,hu⟩ := abGerm.has x
  obtain ⟨v,hv⟩ := abGerm.has y
  exact ((hu.add hv).map m).eq ((hu.map m).add (hv.map m))
    (funext fun i => funext fun j => map_add k (u i j) (v i j))

def mapAbGerm (m : MapsCoeff K L k) (hf : Continuous f) (s : S) :
    abGerm hf K s →+ abGerm hf L s :=
  AddMonoidHom.mk' (fun x => toAbGerm (m.mapGerm hf s x.val)) (mapGerm_add m hf s)

theorem abGerm.Has.pull (q : PullSquare f h e g) (r : PullsCoeff K K' e k)
    {x : abGerm q.hf K (g t)} {u : X → X → A} (hx : abGerm.Has x u) :
    abGerm.Has (toAbGerm (q.pullGerm r t x.val)) (fun i j => k (u (e i) (e j))) := by
  obtain ⟨V,hs,p,rfl,rfl⟩ := hx
  exact ⟨along g q.hg V,hs,q.pullCode r p,rfl,rfl⟩

theorem pullGerm_add (q : PullSquare f h e g) (r : PullsCoeff K K' e k) (t : T)
    (x y : abGerm q.hf K (g t)) :
    toAbGerm (q.pullGerm r t (x+y).val) =
      toAbGerm (q.pullGerm r t x.val) + toAbGerm (q.pullGerm r t y.val) := by
  obtain ⟨u,hu⟩ := abGerm.has x
  obtain ⟨v,hv⟩ := abGerm.has y
  exact ((hu.add hv).pull q r).eq ((hu.pull q r).add (hv.pull q r))
    (funext fun i => funext fun j => map_add k (u (e i) (e j)) (v (e i) (e j)))

def pullAbGerm (q : PullSquare f h e g) (r : PullsCoeff K K' e k) (t : T) :
    abGerm q.hf K (g t) →+ abGerm q.hh K' t :=
  AddMonoidHom.mk' (fun x => toAbGerm (q.pullGerm r t x.val)) (pullGerm_add q r t)

end Functorial

section Sections

variable (hf : Continuous f) (K : Cech.Coeff X A)

def abSectionGroup (V : Opens S) : AddSubgroup (∀ t : V, abGerm hf K t.val) where
  carrier := {u | ∀ s : V, ∃ (W : Opens S) (_ : s.val ∈ W)
      (a : HOne K (preOpen hf W)), ∀ (t : V) (ht : t.val ∈ W), u t = abGerm.ofOpen a ht}
  zero_mem' := fun s => ⟨V,s.property,clQ (unrestricted K _ 0),
    fun _ ht => (abGerm.ofOpen_zero ht).symm⟩
  add_mem' := by
    intro u v hu hv s
    obtain ⟨U,hu₀,a,ha⟩ := hu s
    obtain ⟨W,hv₀,b,hb⟩ := hv s
    have i : U ⊓ W ≤ U := inf_le_left
    have j : U ⊓ W ≤ W := inf_le_right
    refine ⟨U ⊓ W,⟨hu₀,hv₀⟩,classSum (resH (pre_le hf i) a) (resH (pre_le hf j) b),?_⟩
    intro t ht
    rw [Pi.add_apply,ha t (i ht),hb t (j ht),← abGerm.ofOpen_add,
      abGerm.ofOpen_res,abGerm.ofOpen_res]
  neg_mem' := by
    intro u hu s
    obtain ⟨W,hw,a,ha⟩ := hu s
    refine ⟨W,hw,abGerm.classNeg a,fun t ht => ?_⟩
    rw [Pi.neg_apply,ha t ht,abGerm.ofOpen_neg]

abbrev abSections (V : Opens S) := ↥(abSectionGroup hf K V)

def abSectionsEquiv (V : Opens S) :
    abSections hf K V ≃ continuousSections hf K V where
  toFun a := ⟨fun t => (a.val t).val,a.property⟩
  invFun a := ⟨fun t => toAbGerm (a.val t),a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def abSectionsRes (i : U ≤ V) : abSections hf K V →+ abSections hf K U :=
  AddMonoidHom.mk' (fun a => (abSectionsEquiv hf K U).symm
    (continuousRes hf i (abSectionsEquiv hf K V a))) (fun _ _ => rfl)

def abSectionsWith (P : ∀ s : S, AddSubgroup (abGerm hf K s)) (V : Opens S) :
    AddSubgroup (abSections hf K V) where
  carrier := {a | ∀ t : V, a.val t ∈ P t.val}
  zero_mem' := fun t => (P t.val).zero_mem
  add_mem' := fun ha hb t => (P t.val).add_mem (ha t) (hb t)
  neg_mem' := fun ha t => (P t.val).neg_mem (ha t)

variable {K} {B₀ : Cech.Coeff S A} (r : PullsCoeff B₀ K f (AddMonoidHom.id A))

def abBaseSectionsEquiv (V : Opens S) :
    baseQuotientSections hf r V ≃ abSections hf K V :=
  (baseQuotientSectionsEquiv hf r V).trans (abSectionsEquiv hf K V).symm

def abGoodBaseSectionsEquiv (P : ∀ s : S, AddSubgroup (abGerm hf K s)) (V : Opens S) :
    goodBaseQuotientSections hf r (fun s a => toAbGerm a ∈ P s) V ≃
      ↥(abSectionsWith hf K P V) :=
  (goodBaseQuotientSectionsEquiv hf r (fun s a => toAbGerm a ∈ P s) V).trans
    { toFun := fun a => ⟨(abSectionsEquiv hf K V).symm a.val,a.property⟩
      invFun := fun a => ⟨abSectionsEquiv hf K V a.val,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def abSectionsWithRes (P : ∀ s : S, AddSubgroup (abGerm hf K s)) (i : U ≤ V) :
    ↥(abSectionsWith hf K P V) →+ ↥(abSectionsWith hf K P U) :=
  AddMonoidHom.mk' (fun a => ⟨abSectionsRes hf K i a.val,
    fun t => a.property ⟨t.val,i t.property⟩⟩) (fun _ _ => rfl)

theorem abGoodBaseSectionsEquiv_res (P : ∀ s : S, AddSubgroup (abGerm hf K s))
    (i : U ≤ V) (a : goodBaseQuotientSections hf r (fun s z => toAbGerm z ∈ P s) V) :
    abGoodBaseSectionsEquiv hf r P U
      (goodBaseRes hf r (fun s z => toAbGerm z ∈ P s) i a) =
      abSectionsWithRes hf P i (abGoodBaseSectionsEquiv hf r P V a) := rfl

end Sections

section SectionMaps
variable {L : Cech.Coeff X B} {k : A →+ B}
  {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
  {h : Y → T} {e : Y → X} {g : T → S} {K' : Cech.Coeff Y B}

def mapAbSections (m : MapsCoeff K L k) (hf : Continuous f) (V : Opens S) :
    abSections hf K V →+ abSections hf L V := by
  apply AddMonoidHom.mk' (fun a => (abSectionsEquiv hf L V).symm
    (m.mapSections hf V (abSectionsEquiv hf K V a)))
  intro x y
  exact Subtype.ext (funext fun t => mapGerm_add m hf t.val (x.val t) (y.val t))

def pullAbSections (q : PullSquare f h e g) (r : PullsCoeff K K' e k) (V : Opens S) :
    abSections q.hf K V →+ abSections q.hh K' (along g q.hg V) := by
  apply AddMonoidHom.mk' (fun a => (abSectionsEquiv q.hh K' _).symm
    (q.pullSections r V (abSectionsEquiv q.hf K V a)))
  intro x y
  exact Subtype.ext (funext fun t => pullGerm_add q r t.val
    (x.val ⟨g t.val,t.property⟩) (y.val ⟨g t.val,t.property⟩))

theorem mapAbSections_apply (m : MapsCoeff K L k) (hf : Continuous f)
    (V : Opens S) (x : abSections hf K V) (t : V) :
    (mapAbSections m hf V x).val t = mapAbGerm m hf t.val (x.val t) := rfl

theorem pullAbSections_apply (q : PullSquare f h e g) (r : PullsCoeff K K' e k)
    (V : Opens S) (x : abSections q.hf K V) (t : ↥(along g q.hg V)) :
    (pullAbSections q r V x).val t = pullAbGerm q r t.val (x.val ⟨g t.val,t.property⟩) := rfl

end SectionMaps

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
