import ComplexFiberBundle.Geometry.AssociatedBundles.PrincipalConnectionChartLaws

noncomputable section
open Filter NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections (Conj toConj)
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219 (unbarVector)
open NzLean.Arithmetic.AssociatedTau
open NzLean.DifferentialGeometry.AssociatedActionOnOneForms
open NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections (atlasOf EffectiveQuotient)
open scoped Manifold ContDiff Topology Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.DifferentialGeometry.AssociatedCharts231
universe u v w
attribute [local instance] realModel
attribute [local instance] modelTower
attribute [local instance] Submersion.underlyingRealManifold
variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] (D : SmoothPrincipal S G E P)
variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

section EffectiveRecognition

variable {H : ComplexManifold.{u}} [Group H.carrier]

def quotientLog (q : EffectiveQuotient G H Y) (i j s : S.carrier) (b : S.model) : H.model :=
  fderiv ℝ (fun z => unitChart H
    (q.hom (frameChange D i j ((chartAt S.model s).symm z)) * (q.hom (frameChange D i j s))⁻¹))
    (chartAt S.model s s) b

theorem quotientLog_eq (q : EffectiveQuotient G H Y) (i j s : S.carrier)
    (hi : active D i s) (hj : active D j s) (b : S.model) :
    quotientLog D q i j s b = dpi q (rightLog D i j s b) := by
  let c := chartAt S.model s
  let g := frameChange D i j
  let φ : S.model → G.carrier := fun z => g (c.symm z) * (g s)⁻¹
  have hs : s ∈ c.source := mem_chart_source _ _
  have h0 : φ (c s) = 1 := by
    change g (c.symm (c s)) * (g s)⁻¹ = 1
    rw [c.left_inv hs,mul_inv_cancel]
  obtain ⟨hl,hc⟩ := logSmooth D i j s hi hj
  have ht : ContinuousAt (fun t => g t * (g s)⁻¹) (c.symm (c s)) := by
    rw [c.left_inv hs]
    exact hc
  have hp : ContinuousAt φ (c s) := ht.comp (c.symm.continuousAt (c.map_source hs))
  have hm : ∀ᶠ z in 𝓝 (c s),φ z ∈ (unitChart G).source := by
    have h1 : φ (c s) ∈ (unitChart G).source := by
      rw [h0]
      exact mem_chart_source _ _
    exact hp.eventually ((unitChart G).open_source.mem_nhds h1)
  have he := throughDerivative q φ (c s) _ h0 hm (hl.differentiableAt (by simp)).hasFDerivAt
  have hv := DFunLike.congr_fun he b
  simp only [φ,map_mul,map_inv] at hv
  exact hv

def modelPoint (h : HolAction G Y) (q : EffectiveQuotient G H Y) (x : Effective h) : H.model :=
  dpi q (Classical.choose (quotientOnto h x))

theorem modelPoint_mk (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) (ξ : G.model) :
    modelPoint h q (quotientMap h ξ) = dpi q ξ :=
  ((quotientDifferential hg h q).2 _ _).mpr (Classical.choose_spec (quotientOnto h (quotientMap h ξ)))

theorem modelPoint_bijective (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) : Function.Bijective (modelPoint h q) := by
  constructor
  · intro x y he
    obtain ⟨ξ,rfl⟩ := quotientOnto h x
    obtain ⟨η,rfl⟩ := quotientOnto h y
    rw [modelPoint_mk hg,modelPoint_mk hg] at he
    exact ((quotientDifferential hg h q).2 ξ η).mp he
  · intro y
    obtain ⟨ξ,rfl⟩ := (quotientDifferential hg h q).1 y
    exact ⟨quotientMap h ξ,modelPoint_mk hg h q ξ⟩

theorem modelPoint_zero (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) : modelPoint h q 0 = 0 := by
  have e := modelPoint_mk hg h q 0
  rw [map_zero,map_zero] at e
  exact e

theorem modelPoint_add (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) (x y : Effective h) :
    modelPoint h q (x + y) = modelPoint h q x + modelPoint h q y := by
  obtain ⟨ξ,rfl⟩ := quotientOnto h x
  obtain ⟨η,rfl⟩ := quotientOnto h y
  rw [← map_add,modelPoint_mk hg,modelPoint_mk hg,modelPoint_mk hg,map_add]

theorem modelPoint_real (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) (r : ℝ) (x : Effective h) :
    modelPoint h q ((r : ℂ) • x) = r • modelPoint h q x := by
  obtain ⟨ξ,rfl⟩ := quotientOnto h x
  rw [← map_smul,modelPoint_mk hg,modelPoint_mk hg]
  exact map_smul (dpi q) r ξ

theorem quotientSplitting (h : HolAction G Y) :
    ∃ L : Effective h →ₗ[ℂ] G.model,∀ x,quotientMap h (L x) = x := by
  let b := Module.Free.chooseBasis ℂ (Effective h)
  choose p hp using fun i => quotientOnto h (b i)
  let L := b.constr ℂ p
  have he : (quotientMap h).comp L = LinearMap.id := by
    apply b.ext
    intro i
    change quotientMap h (b.constr ℂ p (b i)) = b i
    rw [Module.Basis.constr_basis,hp]
  exact ⟨L,fun x => DFunLike.congr_fun he x⟩

/-- In quotient charts the coefficients take values in H.model.
Smoothness is tested using local lifts through the surjective quotient
differential. The adjoint term differentiates conjugation in H, and the
shift differentiates the H-valued transition. -/
def QuotientLaw (q : EffectiveQuotient G H Y) (a : FormTable S H.model) : Prop :=
  (∀ i s,¬ active D i s → ∀ b,a i s b = 0) ∧
  (∀ i c s,active D i s → s ∈ (chartAt S.model c).source → ∀ b,
    ∃ v : S.model → G.model,v ∈ smoothCoordinates G.model (chartAt S.model c s) ∧
      ∀ z,dpi q (v z) = sample S a i c b z) ∧
  (∀ i s b d,a i s (b + d) = a i s b + a i s d) ∧
  (∀ i s (r : ℝ) b,a i s ((r : ℂ) • b) = r • a i s b) ∧
  ∀ i j s,active D i s → active D j s → ∀ b,
    ∃ ξ,dpi q ξ = a i s b ∧
      quotientAd q (frameChange D i j s) ξ = a j s b + quotientLog D q i j s b

abbrev QuotientPrincipal (q : EffectiveQuotient G H Y) :=
  {a : FormTable S H.model // QuotientLaw D q a}

def changeTable (h : HolAction G Y) (q : EffectiveQuotient G H Y)
    (a : FormTable S (Effective h)) : FormTable S H.model :=
  fun i s b => modelPoint h q (a i s b)

theorem quotientLaw_iff (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) (a : FormTable S (Effective h)) :
    ((1 : ℂ),a) ∈ effectiveSpace D h ↔ QuotientLaw D q (changeTable h q a) := by
  obtain ⟨L,hL⟩ := quotientSplitting h
  have inj := (modelPoint_bijective hg h q).1
  have step (i j s : S.carrier) (hi : active D i s) (hj : active D j s) (b : S.model) :
      (a i s b,a j s b + (1 : ℂ) • quotientMap h (rightLog D i j s b)) ∈
        graphImage (quotientMap h) (adjoint G (frameChange D i j s)) ↔
      ∃ ξ,dpi q ξ = modelPoint h q (a i s b) ∧ quotientAd q (frameChange D i j s) ξ =
        modelPoint h q (a j s b) + quotientLog D q i j s b := by
    rw [one_smul,projectedGraph]
    apply exists_congr
    intro ξ
    rw [quotientAd_eq hg,quotientLog_eq D q i j s hi hj,
      ← modelPoint_mk hg h q ξ,
      ← modelPoint_mk hg h q (adjoint G (frameChange D i j s) ξ),
      ← modelPoint_mk hg h q (rightLog D i j s b),← modelPoint_add hg h q,
      inj.eq_iff,inj.eq_iff]
  constructor
  · rintro ⟨ha,ac⟩
    change a ∈ localForms D (smoothCoordinates (Effective h)) at ha
    obtain ⟨a0,asmooth,aa,ar⟩ := ha
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i s hi b
      exact (congrArg (modelPoint h q) (a0 i s hi b)).trans (modelPoint_zero hg h q)
    · intro i c s hi hc b
      refine ⟨fun z => L (sample S a i c b z),?_,?_⟩
      · intro l
        exact asmooth i c s hi hc b (l.comp L)
      · intro z
        change dpi q (L (sample S a i c b z)) = modelPoint h q (sample S a i c b z)
        rw [← modelPoint_mk hg h q,hL]
    · intro i s b d
      exact (congrArg (modelPoint h q) (aa i s b d)).trans
        (modelPoint_add hg h q (a i s b) (a i s d))
    · intro i s r b
      exact (congrArg (modelPoint h q) (ar i s r b)).trans
        (modelPoint_real hg h q r (a i s b))
    · intro i j s hi hj b
      exact (step i j s hi hj b).mp (ac i j s hi hj b)
  · rintro ⟨a0,asmooth,aa,ar,ac⟩
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · intro i s hi b
      apply inj
      exact (a0 i s hi b).trans (modelPoint_zero hg h q).symm
    · intro i c s hi hc b
      obtain ⟨v,hv,ev⟩ := asmooth i c s hi hc b
      have e : sample S a i c b = fun z => quotientMap h (v z) := by
        funext z
        apply inj
        rw [modelPoint_mk hg]
        exact (ev z).symm
      change sample S a i c b ∈ smoothCoordinates (Effective h) (chartAt S.model c s)
      rw [e]
      intro l
      exact hv (l.comp (quotientMap h))
    · intro i s b d
      apply inj
      exact (aa i s b d).trans (modelPoint_add hg h q (a i s b) (a i s d)).symm
    · intro i s r b
      apply inj
      exact (ar i s r b).trans (modelPoint_real hg h q r (a i s b)).symm
    · intro i j s hi hj b
      exact (step i j s hi hj b).mpr (ac i j s hi hj b)

/-- The comparison covers every quotient principal connection. -/
theorem quotientRecognition (hg : ComplexGroup G) (h : HolAction G Y)
    (q : EffectiveQuotient G H Y) :
    ∃ e : EffectivePrincipal D h ≃ QuotientPrincipal D q,
      (∀ A i s b,(e A).val i s b = modelPoint h q (A.val i s b)) ∧
      ∀ (A : EffectivePrincipal D h) (α : Directions (effectiveSpace D h)) i s b,
        (e (translate A α)).val i s b = (e A).val i s b + modelPoint h q (α.val i s b) := by
  let f : EffectivePrincipal D h → QuotientPrincipal D q :=
    fun a => ⟨changeTable h q a.val,(quotientLaw_iff D hg h q a.val).mp a.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      apply Subtype.ext
      funext i s v
      apply (modelPoint_bijective hg h q).1
      exact congrArg (fun t : QuotientPrincipal D q => t.val i s v) he
    · intro w
      let a : FormTable S (Effective h) :=
        fun i s b => Classical.choose ((modelPoint_bijective hg h q).2 (w.val i s b))
      have he : changeTable h q a = w.val := by
        funext i s b
        exact Classical.choose_spec ((modelPoint_bijective hg h q).2 (w.val i s b))
      have hw := w.property
      rw [← he] at hw
      exact ⟨⟨a,(quotientLaw_iff D hg h q a).mpr hw⟩,Subtype.ext he⟩
  refine ⟨Equiv.ofBijective f hf,fun _ _ _ _ => rfl,?_⟩
  intro A α i s b
  exact modelPoint_add hg h q (A.val i s b) (α.val i s b)

end EffectiveRecognition

/-! The field bundle and the three spaces of forms. -/

def vectorGraph (g : G.carrier) : Submodule ℂ (H0 Y × H0 Y) where
  carrier := {p | ∀ y : Y.carrier,p.2.val (g • y) = leftDerivative G Y g y (p.1.val y)}
  zero_mem' := by
    intro y
    exact (map_zero (leftDerivative G Y g y)).symm
  add_mem' := by
    intro p q hp hq y
    change p.2.val (g • y) + q.2.val (g • y) = leftDerivative G Y g y (p.1.val y + q.1.val y)
    rw [hp y,hq y,map_add]
  smul_mem' := by
    intro z p hp y
    change z • p.2.val (g • y) = leftDerivative G Y g y (z • p.1.val y)
    rw [hp y,map_smul]

abbrev fieldSpace (h : HolAction G Y) : Submodule ℂ (ℂ × FormTable S (H0 Y)) :=
  chartSpace D (smoothFields Y) (vectorGraph (G := G) (Y := Y)) (tau0 h)

theorem graphCompatibility (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) (x y : Effective h) :
    (x,y) ∈ graphImage (quotientMap h) (adjoint G g) ↔
      (tauHat0 h x,tauHat0 h y) ∈ vectorGraph (G := G) (Y := Y) g :=
  effective_transition_iff hg h g x y

def RealGluing (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (a : FormTable S (H0 Y)) : Prop :=
  ∀ i j s,active D i s → active D j s → ∀ b y,
    (a j s b).val (gamma D Y i j s y) =
      fiberD D Y i j s y ((a i s b).val y) + baseVariation D Y i j s b y

theorem field_iff (h : HolAction G Y) (a : FormTable S (H0 Y)) :
    ((1 : ℂ),a) ∈ fieldSpace D h ↔
      a ∈ localForms D (smoothFields Y) ∧ RealGluing D Y a := by
  have step (i j s : S.carrier) (hi : active D i s) (hj : active D j s) (b : S.model) :
      (a i s b,a j s b + (1 : ℂ) • tau0 h (rightLog D i j s b)) ∈
        vectorGraph (G := G) (Y := Y) (frameChange D i j s) ↔
      ∀ y,(a j s b).val (gamma D Y i j s y) =
        fiberD D Y i j s y ((a i s b).val y) + baseVariation D Y i j s b y := by
    rw [one_smul]
    change (∀ y,(a j s b).val (gamma D Y i j s y) +
      (tau0 h (rightLog D i j s b)).val (gamma D Y i j s y) =
      fiberD D Y i j s y ((a i s b).val y)) ↔ _
    apply forall_congr'
    intro y
    rw [variation_eq D h i j s hi hj b y,← sub_eq_add_neg,eq_sub_iff_add_eq]
  constructor
  · rintro ⟨ha,hc⟩
    exact ⟨ha,fun i j s hi hj b => (step i j s hi hj b).mp (hc i j s hi hj b)⟩
  · rintro ⟨ha,hc⟩
    exact ⟨ha,fun i j s hi hj b => (step i j s hi hj b).mpr (hc i j s hi hj b)⟩

/-- The homogeneous law is precisely transport of vertical vector fields.
It describes the modeling space A¹(S,f_*T_{X/S}). -/
theorem fieldDirection_iff (h : HolAction G Y) (a : FormTable S (H0 Y)) :
    a ∈ Directions (fieldSpace D h) ↔
      a ∈ localForms D (smoothFields Y) ∧
      ∀ i j s,active D i s → active D j s → ∀ b y,
        (a j s b).val (gamma D Y i j s y) = fiberD D Y i j s y ((a i s b).val y) := by
  change ((0 : ℂ),a) ∈ fieldSpace D h ↔ _
  have step (i j s : S.carrier) (b : S.model) :
      (a i s b,a j s b + (0 : ℂ) • tau0 h (rightLog D i j s b)) ∈
        vectorGraph (G := G) (Y := Y) (frameChange D i j s) ↔
      ∀ y,(a j s b).val (gamma D Y i j s y) = fiberD D Y i j s y ((a i s b).val y) := by
    rw [zero_smul,add_zero]
    rfl
  constructor
  · rintro ⟨ha,hc⟩
    exact ⟨ha,fun i j s hi hj b => (step i j s b).mp (hc i j s hi hj b)⟩
  · rintro ⟨ha,hc⟩
    exact ⟨ha,fun i j s hi hj b => (step i j s b).mpr (hc i j s hi hj b)⟩

theorem quotientOK (h : HolAction G Y) :
    Carries (principalSpace D) (effectiveSpace D h) (coeffMap (quotientMap h)) := by
  refine transportCharts D (quotientMap h) ?_ ?_ ?_
  · intro x a ha l
    exact ha (l.comp (quotientMap h))
  · intro g x y hxy
    obtain ⟨ξ,hx,hy⟩ := (graphImage_iff
      (LinearMap.id : G.model →ₗ[ℂ] G.model) (adjoint G g) x y).mp hxy
    apply (graphImage_iff (quotientMap h) (adjoint G g) _ _).mpr
    exact ⟨ξ,congrArg (quotientMap h) hx,congrArg (quotientMap h) hy⟩
  · intro ξ
    rfl

theorem effectiveOK (hg : ComplexGroup G) (h : HolAction G Y) :
    Carries (effectiveSpace D h) (fieldSpace D h) (coeffMap (tauHat0 h)) := by
  refine transportCharts D (tauHat0 h) ?_ ?_ ?_
  · intro x a ha
    exact smoothFields_of_coordinates (tauHat0 h) ha
  · intro g x y hxy
    exact (graphCompatibility hg h g x y).mp hxy
  · exact tauHat0_quotient h

theorem factorCoefficients {I U : Type u} (h : HolAction G Y) (a : Table I U G.model) :
    coeffMap (tauHat0 h) (coeffMap (quotientMap h) a) = coeffMap (tau0 h) a := by
  funext i s b
  exact tauHat0_quotient h (a i s b)

theorem principalOK (hg : ComplexGroup G) (h : HolAction G Y) :
    Carries (principalSpace D) (fieldSpace D h) (coeffMap (tau0 h)) := by
  intro z a ha
  rw [← factorCoefficients h a]
  exact effectiveOK D hg h z _ (quotientOK D h z a ha)

def invHat (h : HolAction G Y) (h0 : Function.Bijective (tauHat0 h)) : H0 Y →ₗ[ℂ] Effective h :=
  (LinearEquiv.ofBijective (tauHat0 h) h0).symm.toLinearMap

theorem invHat_spec (h : HolAction G Y) (h0 : Function.Bijective (tauHat0 h)) (x : H0 Y) :
    tauHat0 h (invHat h h0 x) = x := (LinearEquiv.ofBijective (tauHat0 h) h0).apply_symm_apply x

/-- Smoothness and the inhomogeneous overlap law are preserved by
inverting the infinitesimal action on every coefficient. -/
theorem inverseOK (hg : ComplexGroup G) (h : HolAction G Y)
    (h0 : Function.Bijective (tauHat0 h)) :
    Carries (fieldSpace D h) (effectiveSpace D h) (coeffMap (invHat h h0)) := by
  refine transportCharts D (invHat h h0) ?_ ?_ ?_
  · intro x a ha
    apply coordinates_of_smoothFields (tauHat0 h) h0.1
    simpa only [invHat_spec] using ha
  · intro g x y hxy
    apply (graphCompatibility hg h g _ _).mpr
    simpa only [invHat_spec] using hxy
  · intro ξ
    apply h0.1
    rw [invHat_spec,tauHat0_quotient]

/-! Product-chart tests for a full horizontal lift and its induced operator. -/

abbrev FullLift (S Y : ComplexManifold.{u}) :=
  S.carrier → S.carrier → Y.carrier → S.model → Y.model × Conj Y.model

abbrev FullLift01 (S Y : ComplexManifold.{u}) :=
  S.carrier → S.carrier → Y.carrier → Conj S.model → Y.model × Conj Y.model

abbrev Entry (S Y : ComplexManifold.{u}) :=
  S.carrier → S.carrier → Y.carrier → S.model → Y.model

abbrev FullOperator (S Y : ComplexManifold.{u}) :=
  S.carrier → S.carrier → Y.carrier → S.model × Conj S.model → Y.model × Conj S.model

def firstEntry (c : FullLift S Y) : Entry S Y := fun i s y b => (c i s y b).1

def conjugated (c : FullLift S Y) : FullLift01 S Y :=
  fun i s y d => (unbarVector (c i s y (unbarVector d)).2,toConj (c i s y (unbarVector d)).1)

def secondEntry (c : FullLift S Y) : Entry S Y :=
  fun i s y b => (conjugated c i s y (toConj b)).1

def operatorOf (c : FullLift S Y) : FullOperator S Y := fun i s y => onSum (c i s y)

def diagonal (q : FullOperator S Y) : Entry S Y :=
  fun i s y b => (q i s y (b,toConj b)).1

def values (a : FormTable S (H0 Y)) : Entry S Y := fun i s y b => (a i s b).val y

/-- Vector field in a fixed fiber chart. The Jacobian converts from
preferred tangent coordinates to the chart at c. -/
def fieldComponent (Y : ComplexManifold.{u}) (c : Y.carrier) (z : Y.model)
    (w : Y.carrier → Y.model) : Y.model :=
  let t := (chartAt Y.model c).symm z
  fderiv ℂ (fun u => chartAt Y.model c ((chartAt Y.model t).symm u))
    (chartAt Y.model t t) (w t)

theorem fieldComponent_eq (Y : ComplexManifold.{u}) (c : Y.carrier) (z : Y.model)
    (w : Y.carrier → Y.model) :
    fieldComponent Y c z w = NzLean.Arithmetic.AssociatedTau.component Y c z w := rfl

theorem holomorphicField_iff (Y : ComplexManifold.{u}) (w : Y.carrier → Y.model) :
    w ∈ H0 Y ↔ ∀ c,ContDiffAt ℂ ∞ (fun z => fieldComponent Y c z w) (chartAt Y.model c c) := by
  rfl

end NzLean.DifferentialGeometry.AssociatedCharts231
end
