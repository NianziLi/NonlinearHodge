import ComplexFiberBundle.Geometry.PeriodMaps.RelativeConnectingPull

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
  {A : Type} [AddCommGroup A] {K : Cech.Coeff S A} {L : Cech.Coeff X A}
  {U V : Opens S} {s : S}

/-- Addition in the degree-one resolution, for arbitrary abelian coefficients. -/
def codeSum (a b : Code K V) : Code K V where
  rep x := a.rep x + b.rep x
  lift x hx := by
    obtain ⟨u,hu⟩ := a.lift _ hx
    obtain ⟨v,hv⟩ := b.lift _ hx
    refine ⟨u + v, ?_⟩
    filter_upwards [hu,hv] with y hy hz
    rw [show a.rep y + b.rep y - (u + v) = a.rep y - u + (b.rep y - v) by abel]
    exact (K y).add_mem hy hz

private theorem sum_mod {a b c d : Code K V} (h : Modulo a b) (k : Modulo c d) :
    Modulo (codeSum a c) (codeSum b d) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨u + v,fun x hx => ?_⟩
  change b.rep x + d.rep x - (a.rep x + c.rep x) - (u + v) ∈ K x
  rw [show b.rep x + d.rep x - (a.rep x + c.rep x) - (u + v) =
      b.rep x - a.rep x - u + (d.rep x - c.rep x - v) by abel]
  exact (K x).add_mem (hu x hx) (hv x hx)

def classSum : HOne K V → HOne K V → HOne K V := by
  refine Quot.lift (fun a : Code K V => Quot.lift
    (fun b : Code K V => clQ (codeSum a b))
    (fun b d h => Quot.sound (sum_mod (mod_refl a) h))) ?_
  intro a c h
  funext b
  exact Quot.inductionOn b (fun d => Quot.sound (sum_mod h (mod_refl d)))

theorem classSum_res (i : U ≤ V) (a b : HOne K V) :
    resH i (classSum a b) = classSum (resH i a) (resH i b) :=
  Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))

private lemma code_ext_eq {a b : Code K V} (h : ∀ x, a.rep x = b.rep x) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem classSum_zero (a : HOne K V) :
    classSum a (clQ (unrestricted K V 0)) = a := by
  refine Quot.inductionOn a ?_
  intro p
  exact congrArg clQ (code_ext_eq (a := codeSum p (unrestricted K V 0))
    (b := p) fun x => add_zero _)

variable (hf : Continuous f) (r : PullsCoeff K L f (AddMonoidHom.id A))

def pullBaseCode (a : Code K V) : Code L (preOpen hf V) where
  rep x := a.rep (f x) ∘ f
  lift x hx := by
    obtain ⟨u,hu⟩ := a.lift _ hx
    refine ⟨u ∘ f, ?_⟩
    filter_upwards [(hf.continuousAt (x := x)).eventually hu] with y hy
    exact r y _ hy

/-- Pullback from the base, in the unrestricted-function resolution. -/
def pullBase (V : Opens S) : HOne K V → HOne L (preOpen hf V) := by
  refine Quot.lift (fun a => clQ (pullBaseCode hf r a)) ?_
  rintro a b ⟨u,hu⟩
  exact Quot.sound ⟨u ∘ f,fun x hx => r x _ (hu (f x) hx)⟩

theorem pullBase_res (i : U ≤ V) (a : HOne K V) :
    resH (pre_le hf i) (pullBase hf r V a) = pullBase hf r U (resH i a) :=
  Quot.inductionOn a (fun _ => rfl)

theorem pullBase_germ (a : HOne K V) (hs : s ∈ V) :
    openGerm hf L V (pullBase hf r V a) hs =
      openGerm hf L V (clQ (unrestricted L (preOpen hf V) 0)) hs := by
  refine Quot.inductionOn a ?_
  intro p
  obtain ⟨u,hu⟩ := p.lift s hs
  obtain ⟨W,hW,hopen,hsW⟩ := mem_nhds_iff.mp (hu.and (V.isOpen.eventually_mem hs))
  let B : Opens S := ⟨W,hopen⟩
  have i : B ≤ V := fun _ hx => (hW hx).2
  apply (openGerms_equal hf _ _ hs hs).mpr
  refine ⟨B,hsW,i,i,?_⟩
  exact ((zero_iff_global_lift (trim (pre_le hf i) (pullBaseCode hf r p))).mpr
    ⟨u ∘ f, fun x hx => r x _ (hW hx).1⟩).symm

theorem pullBase_eta (V : Opens S) (a : HOne K V) :
    continuousEta hf L V (pullBase hf r V a) = LocalPrimitives.nullSection hf L V :=
  Subtype.ext (funext fun t => pullBase_germ hf r a t.property)

/-- Tensoring with a class pulled back from V. -/
def BaseTwist (V : Opens S) (a b : HOne L (preOpen hf V)) : Prop :=
  ∃ c : HOne K V, classSum a (pullBase hf r V c) = b

private def oppositeCode (p : Code K V) : Code K V where
  rep x := -p.rep x
  lift x hx := by
    obtain ⟨v,hv⟩ := p.lift x hx
    refine ⟨-v,?_⟩
    filter_upwards [hv] with y hy
    rw [show -p.rep y - -v = -(p.rep y - v) by abel]
    exact (K y).neg_mem hy

private theorem twist_undo (a : HOne L (preOpen hf V)) (c : Code K V) :
    classSum (classSum a (pullBase hf r V (clQ c)))
      (pullBase hf r V (clQ (oppositeCode c))) = a := by
  refine Quot.inductionOn a ?_
  intro p
  change clQ (codeSum (codeSum p (pullBaseCode hf r c))
    (pullBaseCode hf r (oppositeCode c))) = clQ p
  apply congrArg clQ
  apply code_ext_eq
  intro x
  exact add_neg_cancel_right _ _

private theorem twist_compose (a : HOne L (preOpen hf V)) (c d : HOne K V) :
    classSum a (pullBase hf r V (classSum c d)) =
      classSum (classSum a (pullBase hf r V c)) (pullBase hf r V d) := by
  refine Quot.inductionOn a ?_
  intro p
  refine Quot.inductionOn c ?_
  intro q
  refine Quot.inductionOn d ?_
  intro w
  change clQ (codeSum p (pullBaseCode hf r (codeSum q w))) =
    clQ (codeSum (codeSum p (pullBaseCode hf r q)) (pullBaseCode hf r w))
  apply congrArg clQ
  exact code_ext_eq fun x => (add_assoc _ _ _).symm

def baseSetoid (V : Opens S) : Setoid (HOne L (preOpen hf V)) where
  r := BaseTwist hf r V
  iseqv := by
    constructor
    · exact fun a => ⟨clQ (unrestricted K V 0),classSum_zero a⟩
    · rintro a _ ⟨c,rfl⟩
      refine Quot.inductionOn c ?_
      exact fun p => ⟨clQ (oppositeCode p),twist_undo hf r a p⟩
    · rintro a _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
      exact ⟨classSum c d,twist_compose hf r a c d⟩

abbrev BaseQuotient (V : Opens S) := Quotient (baseSetoid hf r V)

abbrev classModuloBase (V : Opens S) (a : HOne L (preOpen hf V)) :
    BaseQuotient hf r V := Quotient.mk (baseSetoid hf r V) a

theorem classModuloBase_eq (V : Opens S) (a b : HOne L (preOpen hf V)) :
    classModuloBase hf r V a = classModuloBase hf r V b ↔ BaseTwist hf r V a b :=
  Quotient.eq

theorem baseTwist_res (i : U ≤ V) {a b : HOne L (preOpen hf V)}
    (h : BaseTwist hf r V a b) :
    BaseTwist hf r U (resH (pre_le hf i) a) (resH (pre_le hf i) b) := by
  obtain ⟨c,rfl⟩ := h
  refine ⟨resH i c,?_⟩
  rw [classSum_res,pullBase_res]

def baseQuotientRes (i : U ≤ V) : BaseQuotient hf r V → BaseQuotient hf r U :=
  Quotient.lift (fun a => classModuloBase hf r U (resH (pre_le hf i) a))
    (fun _ _ h => Quotient.sound (baseTwist_res hf r i h))

theorem baseQuotientRes_self (a : BaseQuotient hf r U) :
    baseQuotientRes hf r (le_refl U) a = a :=
  Quotient.inductionOn a (fun u => congrArg (classModuloBase hf r U) (resSelf u))

theorem baseQuotientRes_comp {W : Opens S} (i : W ≤ U) (j : U ≤ V)
    (a : BaseQuotient hf r V) :
    baseQuotientRes hf r i (baseQuotientRes hf r j a) =
      baseQuotientRes hf r (le_trans i j) a :=
  Quotient.inductionOn a (fun u =>
    congrArg (classModuloBase hf r W) (resComp (pre_le hf j) (pre_le hf i) u))

theorem baseTwist_openGerm {a b : HOne L (preOpen hf V)}
    (h : BaseTwist hf r V a b) (hs : s ∈ V) :
    openGerm hf L V a hs = openGerm hf L V b hs := by
  obtain ⟨c,rfl⟩ := h
  obtain ⟨W,hw,i,j,e⟩ := (openGerms_equal hf _ _ hs hs).mp (pullBase_germ hf r c hs)
  apply (openGerms_equal hf _ _ hs hs).mpr
  refine ⟨W,hw,i,i,?_⟩
  rw [classSum_res,e]
  exact (classSum_zero _).symm

/-- Neighborhood colimit formed after quotienting by base classes. -/
structure BaseNeighborhood (s : S) where
  dom : Opens S
  mem : s ∈ dom
  cls : BaseQuotient hf r dom

def baseShrinks (s : S) (p q : BaseNeighborhood hf r s) : Prop :=
  ∃ i : q.dom ≤ p.dom, baseQuotientRes hf r i p.cls = q.cls

abbrev baseQuotientGerm (s : S) := Quot (baseShrinks hf r s)

def baseOpenGerm (V : Opens S) (a : BaseQuotient hf r V) (hs : s ∈ V) :
    baseQuotientGerm hf r s :=
  Quot.mk (baseShrinks hf r s) ⟨V,hs,a⟩

private def forgetBaseAt (hs : s ∈ V) : BaseQuotient hf r V → ContinuousGerm hf L s :=
  Quotient.lift (fun a => openGerm hf L V a hs)
    (fun _ _ h => baseTwist_openGerm hf r h hs)

private def forgetBase (s : S) :
    baseQuotientGerm hf r s → ContinuousGerm hf L s := by
  refine Quot.lift (fun p : BaseNeighborhood hf r s => forgetBaseAt hf r p.mem p.cls) ?_
  rintro ⟨V,hs,a⟩ ⟨W,ht,b⟩ ⟨i,hi⟩
  change W ≤ V at i
  change baseQuotientRes hf r i a = b at hi
  subst b
  refine Quotient.inductionOn a ?_
  intro u
  exact Quot.sound (show Shrinks hf
    (⟨V,hs,u⟩ : NeighborhoodClass hf L s)
    ⟨W,ht,resH (pre_le hf i) u⟩ from ⟨i,rfl⟩)

private def modBase (s : S) :
    ContinuousGerm hf L s → baseQuotientGerm hf r s := by
  refine Quot.lift (fun p : NeighborhoodClass hf L s =>
    baseOpenGerm hf r p.dom (classModuloBase hf r p.dom p.cls) p.mem) ?_
  rintro p q ⟨i,hi⟩
  apply Quot.sound
  exact ⟨i,congrArg (classModuloBase hf r q.dom) hi⟩

def baseQuotientStalkEquiv (s : S) :
    baseQuotientGerm hf r s ≃ ContinuousGerm hf L s where
  toFun := forgetBase hf r s
  invFun := modBase hf r s
  left_inv := by
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨V,hs,a⟩
    exact Quotient.inductionOn a fun _ => rfl
  right_inv := by
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨V,hs,a⟩
    rfl

theorem baseQuotientStalkEquiv_open (a : HOne L (preOpen hf V)) (hs : s ∈ V) :
    baseQuotientStalkEquiv hf r s
      (baseOpenGerm hf r V (classModuloBase hf r V a) hs) = openGerm hf L V a hs := rfl

/-- The associated sheaf of the presheaf quotient on the base. -/
abbrev baseQuotientSections (V : Opens S) :=
  {g : ((s : V) → baseQuotientGerm hf r s.val) //
    ∀ s : V, ∃ (W : Opens S) (_ : s.val ∈ W) (a : BaseQuotient hf r W),
      ∀ (t : V) (ht : t.val ∈ W), g t = baseOpenGerm hf r W a ht}

def baseSectionsRes (i : U ≤ V) (a : baseQuotientSections hf r V) :
    baseQuotientSections hf r U := by
  refine ⟨fun x => a.val ⟨x.val,i x.property⟩,?_⟩
  intro x
  obtain ⟨W,hw,b,hb⟩ := a.property ⟨x.val,i x.property⟩
  exact ⟨W,hw,b,fun y hy => hb ⟨y.val,i y.property⟩ hy⟩

def baseSectionsEta (V : Opens S) (u : BaseQuotient hf r V) :
    baseQuotientSections hf r V :=
  ⟨fun s => baseOpenGerm hf r V u s.property,
    fun s => ⟨V,s.property,u,fun _ _ => rfl⟩⟩

def baseQuotientSectionsEquiv (V : Opens S) :
    baseQuotientSections hf r V ≃ continuousSections hf L V where
  toFun a := by
    refine ⟨fun t => baseQuotientStalkEquiv hf r t.val (a.val t),?_⟩
    intro s
    obtain ⟨W,hw,b,hb⟩ := a.property s
    obtain ⟨u,rfl⟩ := Quotient.exists_rep b
    exact ⟨W,hw,u,fun t ht => congrArg (baseQuotientStalkEquiv hf r t.val) (hb t ht)⟩
  invFun a := by
    refine ⟨fun t => (baseQuotientStalkEquiv hf r t.val).symm (a.val t),?_⟩
    intro s
    obtain ⟨W,hw,b,hb⟩ := a.property s
    exact ⟨W,hw,classModuloBase hf r W b,fun t ht =>
      congrArg (baseQuotientStalkEquiv hf r t.val).symm (hb t ht)⟩
  left_inv a := Subtype.ext (funext fun t =>
    (baseQuotientStalkEquiv hf r t.val).symm_apply_apply (a.val t))
  right_inv a := Subtype.ext (funext fun t =>
    (baseQuotientStalkEquiv hf r t.val).apply_symm_apply (a.val t))

theorem baseQuotientSectionsEquiv_res (i : U ≤ V) (a : baseQuotientSections hf r V) :
    baseQuotientSectionsEquiv hf r U (baseSectionsRes hf r i a) =
      continuousRes hf i (baseQuotientSectionsEquiv hf r V a) := rfl

theorem baseQuotientSectionsEquiv_eta (V : Opens S) (a : HOne L (preOpen hf V)) :
    baseQuotientSectionsEquiv hf r V (baseSectionsEta hf r V (classModuloBase hf r V a)) =
      continuousEta hf L V a := rfl

theorem baseSectionsRes_eta (i : U ≤ V) (a : BaseQuotient hf r V) :
    baseSectionsRes hf r i (baseSectionsEta hf r V a) =
      baseSectionsEta hf r U (baseQuotientRes hf r i a) := by
  apply (baseQuotientSectionsEquiv hf r U).injective
  refine Quotient.inductionOn a ?_
  intro b
  exact continuousRes_eta hf L i b

section Locus

variable (P : ∀ s : S, ContinuousGerm hf L s → Prop)

/-- A locus condition, checked in every stalk of the represented class. -/
def GoodBaseClass (V : Opens S) (a : BaseQuotient hf r V) : Prop :=
  ∀ (s : S) (hs : s ∈ V),
    P s (baseQuotientStalkEquiv hf r s (baseOpenGerm hf r V a hs))

theorem goodBaseClass_res (i : U ≤ V) {a : BaseQuotient hf r V}
    (h : GoodBaseClass hf r P V a) :
    GoodBaseClass hf r P U (baseQuotientRes hf r i a) := by
  intro s hs
  have e : baseOpenGerm hf r V a (i hs) =
      baseOpenGerm hf r U (baseQuotientRes hf r i a) hs :=
    Quot.sound ⟨i,rfl⟩
  rw [← e]
  exact h s (i hs)

/-- The equivalence relation computing the stalk of the subpresheaf uses
the same common restrictions as in the ambient presheaf. -/
theorem goodBaseClass_germ_eq {a : BaseQuotient hf r U} {b : BaseQuotient hf r V}
    (ha : GoodBaseClass hf r P U a) (hs : s ∈ U) (ht : s ∈ V) :
    baseOpenGerm hf r U a hs = baseOpenGerm hf r V b ht ↔
      ∃ W : Opens S, s ∈ W ∧ ∃ (i : W ≤ U) (j : W ≤ V),
        GoodBaseClass hf r P W (baseQuotientRes hf r i a) ∧
        baseQuotientRes hf r i a = baseQuotientRes hf r j b := by
  constructor
  · intro he
    have e := congrArg (baseQuotientStalkEquiv hf r s) he
    obtain ⟨p,rfl⟩ := Quotient.exists_rep a
    obtain ⟨q,rfl⟩ := Quotient.exists_rep b
    obtain ⟨W,hw,i,j,h⟩ := (openGerms_equal hf p q hs ht).mp e
    exact ⟨W,hw,i,j,goodBaseClass_res hf r P i ha,congrArg (classModuloBase hf r W) h⟩
  · rintro ⟨W,hw,i,j,_,h⟩
    apply Eq.trans (b := baseOpenGerm hf r W (baseQuotientRes hf r i a) hw)
    · exact Quot.sound ⟨i,rfl⟩
    · exact (Quot.sound (r := baseShrinks hf r s) ⟨j,h.symm⟩).symm

/-- Sections of the associated sheaf of the subpresheaf. Each local
representative is required to lie in the locus on its entire domain. -/
abbrev goodBaseQuotientSections (V : Opens S) :=
  {g : ((s : V) → baseQuotientGerm hf r s.val) //
    ∀ s : V, ∃ (W : Opens S) (_ : s.val ∈ W) (a : BaseQuotient hf r W),
      GoodBaseClass hf r P W a ∧
      ∀ (t : V) (ht : t.val ∈ W), g t = baseOpenGerm hf r W a ht}

def goodBaseRes (i : U ≤ V) (a : goodBaseQuotientSections hf r P V) :
    goodBaseQuotientSections hf r P U := by
  refine ⟨fun s => a.val ⟨s.val,i s.property⟩,?_⟩
  intro s
  obtain ⟨W,hw,b,hb,he⟩ := a.property ⟨s.val,i s.property⟩
  exact ⟨W,hw,b,hb,fun t ht => he ⟨t.val,i t.property⟩ ht⟩

def goodContinuousRes (i : U ≤ V)
    (a : {a : continuousSections hf L V // ∀ s : V, P s.val (a.val s)}) :
    {a : continuousSections hf L U // ∀ s : U, P s.val (a.val s)} :=
  ⟨continuousRes hf i a.val,fun t => a.property ⟨t.val,i t.property⟩⟩

def goodBaseEta (V : Opens S) (a : BaseQuotient hf r V)
    (ha : GoodBaseClass hf r P V a) : goodBaseQuotientSections hf r P V :=
  ⟨fun s => baseOpenGerm hf r V a s.property,
    fun s => ⟨V,s.property,a,ha,fun _ _ => rfl⟩⟩

def goodBaseQuotientSectionsEquiv (V : Opens S) :
    goodBaseQuotientSections hf r P V ≃
      {a : continuousSections hf L V // ∀ s : V, P s.val (a.val s)} where
  toFun a := by
    let u : baseQuotientSections hf r V :=
      ⟨a.val, fun s => by
        obtain ⟨W,hw,b,_,he⟩ := a.property s
        exact ⟨W,hw,b,he⟩⟩
    refine ⟨baseQuotientSectionsEquiv hf r V u,fun s => ?_⟩
    obtain ⟨W,hw,b,hb,he⟩ := a.property s
    change P s.val (baseQuotientStalkEquiv hf r s.val (a.val s))
    rw [he s hw]
    exact hb s.val hw
  invFun a := by
    refine ⟨fun t => (baseQuotientStalkEquiv hf r t.val).symm (a.val.val t),?_⟩
    intro s
    obtain ⟨W,hw,i,b,he⟩ := locally_continuousEta hf V a.val s
    have eq (t : S) (ht : t ∈ W) :
        a.val.val ⟨t,i ht⟩ = openGerm hf L W b ht :=
      congrArg (fun z : continuousSections hf L W => z.val ⟨t,ht⟩) he
    refine ⟨W,hw,classModuloBase hf r W b,?_,fun t ht => ?_⟩
    · intro t ht
      rw [baseQuotientStalkEquiv_open,← eq t ht]
      exact a.property ⟨t,i ht⟩
    · exact congrArg (baseQuotientStalkEquiv hf r t.val).symm (eq t.val ht)
  left_inv a := Subtype.ext (funext fun t =>
    (baseQuotientStalkEquiv hf r t.val).symm_apply_apply (a.val t))
  right_inv a := Subtype.ext (Subtype.ext (funext fun t =>
    (baseQuotientStalkEquiv hf r t.val).apply_symm_apply (a.val.val t)))

theorem goodBaseQuotientSectionsEquiv_res (i : U ≤ V)
    (a : goodBaseQuotientSections hf r P V) :
    goodBaseQuotientSectionsEquiv hf r P U (goodBaseRes hf r P i a) =
      goodContinuousRes hf P i (goodBaseQuotientSectionsEquiv hf r P V a) := rfl

theorem goodBaseQuotientSectionsEquiv_eta (V : Opens S) (a : HOne L (preOpen hf V))
    (ha : GoodBaseClass hf r P V (classModuloBase hf r V a)) :
    (goodBaseQuotientSectionsEquiv hf r P V
      (goodBaseEta hf r P V (classModuloBase hf r V a) ha)).val =
      continuousEta hf L V a := rfl

end Locus

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
