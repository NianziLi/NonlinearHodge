import Mathlib.GroupTheory.GroupAction.Quotient
import NonlinearBKNMorphism.Geometry.KahlerFibrations.GroupModeledMetric
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.EquivariantFiberMetric

/-
Li–Sheng, arXiv:2602.13838v3, §5, Corollary 5.13,
cor:fib_Kah_orbit_equivalence, source line 1962.

The parent correspondence is Lemma512.fiberwiseKahlerEquivalence.
We restrict both sides to the orbit of the reference Kähler form.
The metric branch of Definition 4.18 is written on the suspension
using its principal-frame pullbacks and Atlas420.push on tangent pairs.
The comparison with the real coordinate pullback is proved below.

Smoothness of the orbit-valued family is the joint coefficient
smoothness of Lemma 5.12, tested in all local covering sections.
The later existence of harmonic representatives is separate.
The parent Theorem 1.16 (= 6.32) still requires the geometry of arbitrary
curve families, the moduli spaces and the nonabelian Hodge comparison.
-/

noncomputable section

namespace NzLean.NonlinearHarmonicMetrics.Corollary513

open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NzLean.RelativelyKahlerFibrations
open NzLean.NonlinearHarmonicMetrics.Lemma511
open NzLean.NonlinearHarmonicMetrics.Lemma512
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

universe u v

abbrev FormField (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Type u) := Y → E →L[ℝ] E →L[ℝ] ℝ

/-- Evaluation on the tangent pairs of Definition 4.18. -/
def evalForm (Y : ComplexManifold.{u}) [NormedSpace ℝ Y.model]
    (w : FormField Y.model Y.carrier) (t : Atlas420.Directions Y) : ℝ :=
  w t.1 t.2.1 t.2.2

section CoverCharts

variable {S D : Type u} [TopologicalSpace S] [TopologicalSpace D]

/-- A covering chart through every lift, with both inverse identities. -/
def SheetsThroughEveryLift (π : D → S) : Prop :=
  ∀ d : D, ∃ (U : Set S) (σ : S → D),
    (IsOpen U ∧ ∀ s ∈ U, ContinuousAt σ s ∧ π (σ s) = s) ∧
    π d ∈ U ∧ σ (π d) = d ∧ (∀ᶠ x in 𝓝 d, σ (π x) = x)

private theorem coveringSheets (π : D → S) (hp : IsCoveringMap π) :
    SheetsThroughEveryLift π := by
  intro d
  obtain ⟨e, h₁, h₂⟩ := hp.isLocalHomeomorph d
  have hd : d ∈ e.source := by assumption
  have he (x : D) (hx : x ∈ e.source) : π x = e x := by
    first
    | exact congrFun h₂ x
    | exact (congrFun h₂ x).symm
    | exact h₂ hx
    | exact (h₂ hx).symm
    | exact h₂ x hx
    | exact (h₂ x hx).symm
    | exact congrFun h₁ x
    | exact (congrFun h₁ x).symm
    | exact h₁ hx
    | exact (h₁ hx).symm
  refine ⟨e.target, e.symm, ⟨e.open_target, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨e.symm.continuousAt hs,
      (he _ (e.symm.map_source hs)).trans (e.right_inv hs)⟩
  · rw [he d hd]
    exact e.map_source hd
  · rw [he d hd]
    exact e.left_inv hd
  · filter_upwards [e.open_source.mem_nhds hd] with x hx
    rw [he x hx]
    exact e.left_inv hx

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F S]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]

/-- The covering-chart test of Lemma 5.12 is equivalent to its
    simultaneous test in every local section. Local inverses through
    a common lift agree on a neighborhood of the base point. -/
private theorem smoothCoverInCharts (π : D → S) (hp : IsCoveringMap π)
    (W : D → FormField E Y) :
    SmoothCover F π W ↔ InSheets F π W := by
  constructor
  · intro h U σ hσ s hs
    obtain ⟨V, τ, _, _, hl, hτ⟩ := h (σ s)
    rw [(hσ.2 s hs).2] at hτ
    have he : ∀ᶠ t in 𝓝 s, σ t = τ t := by
      have ht : ∀ᶠ t in 𝓝 s, τ (π (σ t)) = σ t :=
        (hσ.2 s hs).1.eventually hl
      filter_upwards [ht, hσ.1.mem_nhds hs] with t ht' hu
      rw [(hσ.2 t hu).2] at ht'
      exact ht'.symm
    have hx := mem_chart_source F s
    have he' : ∀ᶠ t in 𝓝 ((chartAt F s).symm (chartAt F s s)),
        σ t = τ t := by
      rw [(chartAt F s).left_inv hx]
      exact he
    have hb := ((chartAt F s).symm.continuousAt
      ((chartAt F s).map_source hx)).eventually he'
    intro b z hz
    have hf : ContinuousAt (Prod.fst : F × E → F) (chartAt F s s, z) :=
      continuous_fst.continuousAt
    have eq : (fun q : F × E =>
        twoChart (W (σ ((chartAt F s).symm q.1))) b q.2) =ᶠ[𝓝 (chartAt F s s,z)]
        (fun q : F × E =>
          twoChart (W (τ ((chartAt F s).symm q.1))) b q.2) := by
      filter_upwards [hf.eventually hb] with q hq
      exact congrArg (fun d : D => twoChart (W d) b q.2) hq
    exact (hτ b z hz).congr_of_eventuallyEq eq
  · intro h d
    obtain ⟨U, σ, hσ, hd, _, hl⟩ := coveringSheets π hp d
    exact ⟨U, σ, hσ, hd, hl, h U σ hσ _ hd⟩

end CoverCharts

private def mapInChart (E : Type v) [TopologicalSpace E]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]
    (f : Y → Y) (x : Y) : E → E :=
  fun z => chartAt E (f x) (f ((chartAt E x).symm z))

section RealPullbacks

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]

private theorem pullIdentity (w : FormField E Y) :
    pullTwo w (id : Y → Y) = w := by
  funext x
  have he : (fun z : E => chartAt E x ((chartAt E x).symm z))
      =ᶠ[𝓝 (chartAt E x x)] (id : E → E) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x))] with z hz
    exact (chartAt E x).right_inv hz
  let L : E →L[ℝ] E := fderiv ℝ
    (fun z : E => chartAt E x ((chartAt E x).symm z)) (chartAt E x x)
  have hL : L = ContinuousLinearMap.id ℝ E := by
    dsimp only [L]
    rw [he.fderiv_eq, fderiv_id]
  apply ContinuousLinearMap.ext
  intro v₁
  apply ContinuousLinearMap.ext
  intro v₂
  change w x (L v₁) (L v₂) = w x v₁ v₂
  rw [hL]
  rfl

/-- The chain rule for the real coordinate pullback of two-forms. -/
private theorem pullCompose (w : FormField E Y) (f k : Y → Y)
    (ck : Continuous k)
    (df : ∀ x : Y, DifferentiableAt ℝ (mapInChart E f x) (chartAt E x x))
    (dk : ∀ x : Y, DifferentiableAt ℝ (mapInChart E k x) (chartAt E x x)) :
    pullTwo (pullTwo w f) k = pullTwo w (f ∘ k) := by
  funext x
  let L (a : Y → Y) (y : Y) : E →L[ℝ] E :=
    fderiv ℝ (mapInChart E a y) (chartAt E y y)
  have hnear : ∀ᶠ z in 𝓝 (chartAt E x x),
      k ((chartAt E x).symm z) ∈ (chartAt E (k x)).source := by
    have hx := mem_chart_source E x
    have hc : ContinuousAt (fun z : E => k ((chartAt E x).symm z))
        (chartAt E x x) :=
      ck.continuousAt.comp ((chartAt E x).symm.continuousAt
        ((chartAt E x).map_source hx))
    have hx' : k ((chartAt E x).symm (chartAt E x x)) ∈
        (chartAt E (k x)).source := by
      rw [(chartAt E x).left_inv hx]
      exact mem_chart_source E (k x)
    exact hc.eventually ((chartAt E (k x)).open_source.mem_nhds hx')
  have he : mapInChart E (f ∘ k) x =ᶠ[𝓝 (chartAt E x x)]
      (mapInChart E f (k x) ∘ mapInChart E k x) := by
    filter_upwards [hnear] with z hz
    simp only [mapInChart, Function.comp_apply, (chartAt E (k x)).left_inv hz]
  have hcenter : mapInChart E k x (chartAt E x x) =
      chartAt E (k x) (k x) := by
    simp only [mapInChart, (chartAt E x).left_inv (mem_chart_source E x)]
  have hL : L (f ∘ k) x = (L f (k x)).comp (L k x) := by
    have hf : DifferentiableAt ℝ (mapInChart E f (k x))
        (mapInChart E k x (chartAt E x x)) := by
      rw [hcenter]
      exact df (k x)
    have h := (hf.hasFDerivAt.comp (chartAt E x x) (dk x).hasFDerivAt).fderiv
    rw [hcenter] at h
    change fderiv ℝ (mapInChart E (f ∘ k) x) (chartAt E x x) = _
    rw [he.fderiv_eq]
    exact h
  apply ContinuousLinearMap.ext
  intro v₁
  apply ContinuousLinearMap.ext
  intro v₂
  change w (f (k x)) (L f (k x) (L k x v₁)) (L f (k x) (L k x v₂)) =
    w (f (k x)) (L (f ∘ k) x v₁) (L (f ∘ k) x v₂)
  rw [hL]
  rfl

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The real derivative of a holomorphic coordinate map acts on
    tangent vectors by its complex derivative. -/
private theorem complexDerivative {f : E → E} {x : E}
    (hd : DifferentiableAt ℝ f x)
    (hi : ∀ v : E, fderiv ℝ f x (Complex.I • v) =
      Complex.I • fderiv ℝ f x v) :
    ∃ L : E →L[ℂ] E, HasFDerivAt f L x ∧
      ∀ v : E, L v = fderiv ℝ f x v := by
  let T := fderiv ℝ f x
  have hre (r : ℝ) (v : E) : (r : ℂ) • v = r • v := by
    have h : (r : ℂ) = r • (1 : ℂ) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [h, smul_assoc, one_smul]
  have expandScalar (c : ℂ) (v : E) :
      c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [← hre c.re v, ← hre c.im (Complex.I • v),
      ← mul_smul, ← add_smul, Complex.re_add_im]
  have hlin (c : ℂ) (v : E) : T (c • v) = c • T v := by
    rw [expandScalar c v, expandScalar c (T v), map_add, map_smul, map_smul]
    exact congrArg (fun z : E => c.re • T v + c.im • z) (hi v)
  let L : E →L[ℂ] E :=
    { toFun := fun v => T v
      map_add' := fun u v => map_add T u v
      map_smul' := hlin
      cont := T.continuous }
  refine ⟨L, ?_, fun _ => rfl⟩
  first
  | exact hd.hasFDerivAt
  | (have hr := hd.hasFDerivAt
     rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hr ⊢
     exact hr)
  | (have hr := hd.hasFDerivAt
     unfold HasFDerivAt at hr ⊢
     exact ⟨hr.isLittleO⟩)

end RealPullbacks

section Action

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]
    {A : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℂ A]
    {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace A G]
    [MulAction G Y]

/-- Restrict the joint holomorphic action to one group element. -/
private theorem actionChart (hol : HolomorphicAction A E G Y)
    (a : G) (x : Y) :
    DifferentiableAt ℝ (mapInChart E (fun y : Y => a • y) x)
      (chartAt E x x) ∧
    ∀ v : E,
      fderiv ℝ (mapInChart E (fun y : Y => a • y) x) (chartAt E x x)
        (Complex.I • v) =
      Complex.I • fderiv ℝ (mapInChart E (fun y : Y => a • y) x)
        (chartAt E x x) v := by
  have ha := mem_chart_source A a
  have hx := mem_chart_source E x
  have hm : (chartAt A a).symm (chartAt A a a) •
      (chartAt E x).symm (chartAt E x x) ∈ (chartAt E (a • x)).source := by
    rw [(chartAt A a).left_inv ha, (chartAt E x).left_inv hx]
    exact mem_chart_source E (a • x)
  have h₀ := hol.2 a x (a • x) (chartAt A a a) (chartAt E x x)
    ((chartAt A a).map_source ha) ((chartAt E x).map_source hx) hm
  have hd := h₀.1
  have hi := h₀.2.2
  let Φ := fun (g : G) (z : E) =>
    chartAt E (a • x) (g • (chartAt E x).symm z)
  change ContDiffAt ℝ ∞ (fun q : A × E => Φ ((chartAt A a).symm q.1) q.2)
    (chartAt A a a, chartAt E x x) at hd
  have hs : ContDiffAt ℝ ∞ (fun z : E => (chartAt A a a, z))
      (chartAt E x x) := by
    fun_prop
  have ht := hd.comp (chartAt E x x) hs
  change ContDiffAt ℝ ∞ (Φ ((chartAt A a).symm (chartAt A a a)))
    (chartAt E x x) at ht
  change ∀ v : E,
    fderiv ℝ (Φ ((chartAt A a).symm (chartAt A a a))) (chartAt E x x)
      (Complex.I • v) =
    Complex.I • fderiv ℝ (Φ ((chartAt A a).symm (chartAt A a a)))
      (chartAt E x x) v at hi
  rw [(chartAt A a).left_inv ha] at ht hi
  exact ⟨ht.differentiableAt (by simp), hi⟩

private theorem pullProduct (hol : HolomorphicAction A E G Y)
    (w : FormField E Y) (g a : G) :
    pullTwo w (fun y : Y => (g * a) • y) =
      pullTwo (pullTwo w (fun y : Y => g • y)) (fun y : Y => a • y) := by
  have hm : (fun y : Y => (g * a) • y) =
      (fun y : Y => g • y) ∘ (fun y : Y => a • y) := by
    funext y
    exact mul_smul g a y
  have hp : Continuous (fun y : Y => (a,y)) := by fun_prop
  have hc : Continuous (fun y : Y => a • y) := hol.1.comp hp
  rw [hm]
  exact (pullCompose w (fun y : Y => g • y) (fun y : Y => a • y)
    hc (fun x => (actionChart hol g x).1)
      (fun x => (actionChart hol a x).1)).symm

/-- The left action on forms is inverse pullback, in accordance with
    the equivariance convention in Lemma 5.12. -/
abbrev inversePullAction (hol : HolomorphicAction A E G Y) :
    MulAction G (FormField E Y) where
  smul a w := pullTwo w (fun y : Y => a⁻¹ • y)
  one_smul w := by
    change pullTwo w (fun y : Y => (1 : G)⁻¹ • y) = w
    have hi : (fun y : Y => (1 : G)⁻¹ • y) = (id : Y → Y) := by
      funext y
      simp
    rw [hi]
    exact pullIdentity w
  mul_smul a b w := by
    change pullTwo w (fun y : Y => (a * b)⁻¹ • y) =
      pullTwo (pullTwo w (fun y : Y => b⁻¹ • y)) (fun y : Y => a⁻¹ • y)
    rw [mul_inv_rev]
    exact pullProduct hol w b⁻¹ a⁻¹

abbrev metricOrbit (hol : HolomorphicAction A E G Y) (w : FormField E Y) :
    Set (FormField E Y) :=
  letI : MulAction G (FormField E Y) := inversePullAction hol
  MulAction.orbit G w

abbrev metricStabilizer (hol : HolomorphicAction A E G Y) (w : FormField E Y) :
    Subgroup G :=
  letI : MulAction G (FormField E Y) := inversePullAction hol
  MulAction.stabilizer G w

private theorem pullInOrbit (hol : HolomorphicAction A E G Y)
    (w t : FormField E Y) (ht : t ∈ metricOrbit hol w) (g : G) :
    pullTwo t (fun y : Y => g • y) ∈ metricOrbit hol w := by
  letI : MulAction G (FormField E Y) := inversePullAction hol
  change t ∈ MulAction.orbit G w at ht
  obtain ⟨a, ha⟩ := ht
  have hm : g⁻¹ • t ∈ MulAction.orbit G w := by
    refine ⟨g⁻¹ * a, ?_⟩
    exact (mul_smul g⁻¹ a w).trans
      (congrArg (fun s : FormField E Y => g⁻¹ • s) ha)
  change pullTwo t (fun y : Y => (g⁻¹)⁻¹ • y) ∈ metricOrbit hol w at hm
  rw [inv_inv] at hm
  exact hm

/-- The orbit-stabilizer identification sends gK to the inverse
    pullback of the reference form by g. -/
private theorem quotientOrbit (hol : HolomorphicAction A E G Y)
    (w : FormField E Y) :
    ∃ q : (G ⧸ metricStabilizer hol w) ≃ ↥(metricOrbit hol w),
      ∀ g : G, (q (QuotientGroup.mk g)).val =
        pullTwo w (fun y : Y => g⁻¹ • y) := by
  letI : MulAction G (FormField E Y) := inversePullAction hol
  refine ⟨(MulAction.orbitEquivQuotientStabilizer G w).symm, ?_⟩
  intro g
  rfl

variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 Y] [T2Space Y] [SecondCountableTopology Y]
    [IsScalarTower ℝ ℂ A] [FiniteDimensional ℂ A]
    [LieGroup 𝓘(ℂ,A) ∞ G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [FaithfulSMul G Y]

/-- The reference form represents its own class by the zero primitive.
    Preservation of the class by the connected holomorphic action
    then puts the entire orbit inside the domain of Lemma 5.12. -/
private theorem orbitInClass (hol : HolomorphicAction A E G Y)
    (w : FormField E Y) (hw : IsKahler w) :
    metricOrbit hol w ⊆ H0 w := by
  have hself : w ∈ H0 w := by
    refine (kahlerClassInCharts w w).mpr ⟨hw, fun _ => 0, ?_, ?_⟩
    · intro a z _
      change ContDiffAt ℝ ∞ (fun _ : E => (0 : E →L[ℝ] ℝ)) z
      exact contDiff_const.contDiffAt
    · intro y v₁ v₂
      let z := chartAt E y y
      change w y v₁ v₂ - w y v₁ v₂ =
        fderiv ℝ (fun _ : E => (0 : E →L[ℝ] ℝ)) z v₁ v₂ -
        fderiv ℝ (fun _ : E => (0 : E →L[ℝ] ℝ)) z v₂ v₁
      rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : E →L[ℝ] ℝ) z).fderiv]
      simp
  rintro t ⟨a, ha⟩
  rw [← ha]
  have hs : ∀ θ ∈ H0 w, pullTwo θ (fun y : Y => a⁻¹ • y) ∈ H0 w := by
    obtain ⟨_, _, _, hclass, _⟩ :=
      preserveClass (A := A) (E := E) hol w hw a⁻¹
    exact hclass
  exact hs w hself

section Representatives

variable {Γ D S : Type u} [Group Γ] [MulAction Γ D]

/-- The principal point [d,g] induces y ↦ [d,g • y]. A single orbit
    witness is required for the whole pullback form in that frame. -/
def MetricInFrames (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (w : FormField E Y)
    (η : FlatTotal D ρ Y → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ (d : D) (g : G), ∃ a : G, ∀ (y : Y) (u v : E),
    let f : Y → Y := fun z => (C (xRep ρ d (g • z))).2
    let k : Y → Y := fun z => a⁻¹ • z
    let L := fderiv ℝ
      (fun z : E => chartAt E (f y) (f ((chartAt E y).symm z)))
      (chartAt E y y)
    let R := fderiv ℝ
      (fun z : E => chartAt E (k y) (k ((chartAt E y).symm z)))
      (chartAt E y y)
    η (xRep ρ d (g • y)) (L u) (L v) = w (k y) (R u) (R v)

/-- Quotient induction passes from representatives to every point
    of the flat principal bundle. -/
theorem principalOrbitCriterion (hol : HolomorphicAction A E G Y)
    (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (w : FormField E Y)
    (η : FlatTotal D ρ Y → E →L[ℝ] E →L[ℝ] ℝ) :
    (∀ p, principalForm ρ C η p ∈ metricOrbit hol w) ↔
      MetricInFrames ρ C w η := by
  constructor
  · intro h d g
    obtain ⟨a, ha⟩ := h (pRep ρ d g)
    change pullTwo w (fun z : Y => a⁻¹ • z) =
      principalForm ρ C η (pRep ρ d g) at ha
    refine ⟨a, ?_⟩
    intro y u v
    have huv : principalForm ρ C η (pRep ρ d g) y u v =
        pullTwo w (fun z : Y => a⁻¹ • z) y u v :=
      congrArg (fun t : FormField E Y => t y u v) ha.symm
    rw [principalFrameEvaluation, pullTwoEvaluation] at huv
    exact huv
  · intro h p
    refine Quotient.inductionOn p ?_
    rintro ⟨d,g⟩
    change principalForm ρ C η (pRep ρ d g) ∈ metricOrbit hol w
    obtain ⟨a, ha⟩ := h d g
    refine ⟨a, ?_⟩
    change pullTwo w (fun z : Y => a⁻¹ • z) =
      principalForm ρ C η (pRep ρ d g)
    symm
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [principalFrameEvaluation, pullTwoEvaluation]
    exact ha y u v

end Representatives
end Action

section FrameComparison

variable (G Y : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]

/-- Compare the actual manifold differential used in Atlas420.push
    with the real coordinate differential used in pullTwo. -/
theorem evalPull (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (w : FormField Y.model Y.carrier) (a : G.carrier)
    (t : Atlas420.Directions Y) :
    evalForm Y (pullTwo w (fun y : Y.carrier => a • y)) t =
      evalForm Y w (Atlas420.push Y (fun y => a • y) t) := by
  rcases t with ⟨x,u,v⟩
  have hp : Continuous (fun y : Y.carrier => (a,y)) := by fun_prop
  have hc : Continuous (fun y : Y.carrier => a • y) := hol.1.comp hp
  obtain ⟨hd,hi⟩ := actionChart hol a x
  obtain ⟨L,hL,he⟩ := complexDerivative hd hi
  have hm : HasMFDerivAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun y : Y.carrier => a • y) x L := by
    refine ⟨hc.continuousAt, ?_⟩
    exact hL.hasFDerivWithinAt
  have ht : Atlas420.push Y (fun y => a • y) ⟨x,u,v⟩ =
      (⟨a • x,L u,L v⟩ : Atlas420.Directions Y) := by
    unfold Atlas420.push
    rw [hm.mfderiv] <;> rfl
  rw [he u, he v] at ht
  rw [ht]
  rfl

/-- The tangent-pair test in the metric branch of Definition 4.18
    is precisely orbit membership for each principal pullback.
    The group element is independent of the point and both vectors. -/
theorem frameTestIffOrbit
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    {P : Type*} (w : FormField Y.model Y.carrier)
    (read : P → FormField Y.model Y.carrier) :
    (∀ p : P, ∃ a : G.carrier, ∀ t : Atlas420.Directions Y,
      evalForm Y (read p) t =
        evalForm Y w (Atlas420.push Y (fun y => a⁻¹ • y) t)) ↔
      ∀ p, read p ∈ metricOrbit hol w := by
  constructor
  · intro h p
    obtain ⟨a,ha⟩ := h p
    refine ⟨a, ?_⟩
    change pullTwo w (fun y : Y.carrier => a⁻¹ • y) = read p
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (evalPull G Y hol w a⁻¹ ⟨y,u,v⟩).trans (ha ⟨y,u,v⟩).symm
  · intro h p
    obtain ⟨a,ha⟩ := h p
    change pullTwo w (fun y : Y.carrier => a⁻¹ • y) = read p at ha
    refine ⟨a, ?_⟩
    intro t
    rw [← ha]
    exact evalPull G Y hol w a⁻¹ t

end FrameComparison

/-- Li–Sheng, Corollary 5.13. The smooth fiberwise Kähler forms on
    the suspension satisfying the metric test in every principal frame
    correspond naturally to smooth equivariant maps into the orbit.

    The orbit is identified with the quotient by the stabilizer.
    The two inverse maps are characterized by their pullbacks in flat
    frames, including the readout at every representative [d,g]. -/
theorem fiberwiseKahlerOrbitEquivalence
    (S G Y : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck : (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
      ∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)
    (ωY : {w : FormField Y.model Y.carrier // IsKahler w}) :
    let C := fiberCoordinates ρ π cover.2 deck.1 deck.2 Y.carrier
    let O := metricOrbit hol ωY.val
    let K := metricStabilizer hol ωY.val
    let M := {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
      (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
      SmoothVertical S.model ρ π C η ∧
      ∀ p, ∃ a : G.carrier, ∀ t : Atlas420.Directions Y,
        evalForm Y (principalForm ρ C η p) t =
          evalForm Y ωY.val (Atlas420.push Y (fun y => a⁻¹ • y) t)}
    let H := {h : D → ↥O //
      InSheets S.model π (fun d => (h d).val) ∧
      ∀ (γ : FundamentalGroup S.carrier s₀) (d : D),
        (h (γ • d)).val = pullTwo (h d).val
          (fun y : Y.carrier => (ρ γ)⁻¹ • y)}
    (∃ q : (G.carrier ⧸ K) ≃ ↥O,
      ∀ g : G.carrier, (q (QuotientGroup.mk g)).val =
        pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
    SheetsThroughEveryLift π ∧
    (∀ (d : D) (y : Y.carrier), (C (xRep ρ d y)).1 = π d) ∧
    (∀ η : M,
      MetricInFrames ρ C ωY.val η.val ∧
      InSheets S.model π (flatForm ρ C η.val) ∧
      (∀ p, IsKahler (principalForm ρ C η.val p)) ∧
      ∀ (d : D) (g a : G.carrier) (t : Atlas420.Directions Y),
        evalForm Y (principalForm ρ C η.val (pRep ρ d (g * a))) t =
          evalForm Y (principalForm ρ C η.val (pRep ρ d g))
            (Atlas420.push Y (fun y => a • y) t)) ∧
    ∃! e : M ≃ H,
      (∀ (η : M) (d : D), ((e η).val d).val = flatForm ρ C η.val d) ∧
      (∀ (h : H) (d : D), flatForm ρ C (e.symm h).val d = (h.val d).val) ∧
      (∀ (h : H) (d : D) (g : G.carrier),
        principalForm ρ C (e.symm h).val (pRep ρ d g) =
          pullTwo (h.val d).val (fun y : Y.carrier => g • y)) ∧
      (∀ (η : M) (d : D) (y : Y.carrier) (u v : Y.model),
        let f : Y.carrier → Y.carrier := fun z => (C (xRep ρ d z)).2
        let L := fderiv ℝ
          (fun z : Y.model => chartAt Y.model (f y)
            (f ((chartAt Y.model y).symm z))) (chartAt Y.model y y)
        ((e η).val d).val y u v = η.val (xRep ρ d y) (L u) (L v)) ∧
      ∀ (h : H) (σ : S.model → D) (a : S.model → G.carrier) (x : S.model),
        Joint (fun t => principalForm ρ C (e.symm h).val
          (pRep ρ (σ t) (a t))) x ↔
        ∀ (b : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model b).target →
          ContDiffAt ℝ ∞ (fun q : S.model × Y.model =>
            twoChart (pullTwo (h.val (σ q.1)).val
              (fun y : Y.carrier => a q.1 • y)) b q.2) (x,z) := by
  intro C O K M H
  refine ⟨quotientOrbit hol ωY.val, coveringSheets π cover.1, ?_, ?_⟩
  · intro d y
    rfl
  obtain ⟨e, ⟨readMetric, readMap, frames⟩, _⟩ :=
    fiberwiseKahlerEquivalence S G Y hol s₀ ρ π cover deck ωY
  have hO := orbitInClass hol ωY.val ωY.property
  have principal (η : M) : ∀ p, principalForm ρ C η.val p ∈ O :=
    (frameTestIffOrbit G Y hol ωY.val (principalForm ρ C η.val)).mp
      η.property.2.2
  -- Orbit membership supplies the class condition on both sides.
  let iM : M → ModeledMetrics S.model ρ π C ωY.val := fun η =>
    ⟨η.val, η.property.1, η.property.2.1,
      fun p => hO (principal η p)⟩
  let iH : H → SmoothClassMaps S.model ρ π ωY.val := fun h =>
    ⟨fun d => ⟨(h.val d).val, hO (h.val d).property⟩,
      (smoothCoverInCharts S.model π cover.1
        (fun d => (h.val d).val)).mpr h.property.1,
      h.property.2⟩
  have readFrame (η : M) (d : D) (g : G.carrier) :
      principalForm ρ C η.val (pRep ρ d g) =
        pullTwo (flatForm ρ C η.val d) (fun y : Y.carrier => g • y) := by
    have he := frames (e (iM η)) d g
    rw [e.symm_apply_apply, readMetric] at he
    exact he
  -- The frame [d,1] recovers the map value from a modeled metric.
  have atOne (η : M) (d : D) : flatForm ρ C η.val d ∈ O := by
    have he := readFrame η d (1 : G.carrier)
    have hi : (fun y : Y.carrier => (1 : G.carrier) • y) =
        (id : Y.carrier → Y.carrier) := funext fun y => one_smul G.carrier y
    rw [hi, pullIdentity] at he
    rw [← he]
    exact principal η (pRep ρ d (1 : G.carrier))
  -- Conversely the pullback at [d,g] is g* h(d), still in the orbit.
  have allFrames (h : H) :
      ∀ p, principalForm ρ C (e.symm (iH h)).val p ∈ O := by
    intro p
    refine Quotient.inductionOn p ?_
    rintro ⟨d, g⟩
    change principalForm ρ C (e.symm (iH h)).val (pRep ρ d g) ∈ O
    rw [frames (iH h) d g]
    exact pullInOrbit hol ωY.val (h.val d).val (h.val d).property g
  have readEq (η : M) :
      (fun d => ((e (iM η)).val d).val) = flatForm ρ C η.val :=
    funext (readMetric (iM η))
  have smoothRead (η : M) : InSheets S.model π (flatForm ρ C η.val) := by
    rw [← readEq η]
    exact (smoothCoverInCharts S.model π cover.1
      (fun d => ((e (iM η)).val d).val)).mp (e (iM η)).property.1
  have equivRead (η : M) (γ : FundamentalGroup S.carrier s₀) (d : D) :
      flatForm ρ C η.val (γ • d) = pullTwo (flatForm ρ C η.val d)
        (fun y : Y.carrier => (ρ γ)⁻¹ • y) := by
    rw [← readEq η]
    exact (e (iM η)).property.2 γ d
  refine ⟨?_, ?_⟩
  · intro η
    refine ⟨(principalOrbitCriterion hol ρ C ωY.val η.val).mp (principal η),
      smoothRead η, ?_, ?_⟩
    · intro p
      exact ((kahlerClassInCharts ωY.val (principalForm ρ C η.val p)).mp
        (hO (principal η p))).1
    · intro d g a t
      rw [readFrame η d (g * a), readFrame η d g,
        pullProduct hol (flatForm ρ C η.val d) g a]
      exact evalPull G Y hol
        (pullTwo (flatForm ρ C η.val d) (fun y : Y.carrier => g • y)) a t
  let forward : M → H := fun η =>
    ⟨fun d => ⟨flatForm ρ C η.val d, atOne η d⟩,
      smoothRead η, equivRead η⟩
  -- Descent is the actual smooth vertical form of Lemma 5.12.
  let backward : H → M := fun h =>
    ⟨(e.symm (iH h)).val, (e.symm (iH h)).property.1,
      (e.symm (iH h)).property.2.1,
      (frameTestIffOrbit G Y hol ωY.val
        (principalForm ρ C (e.symm (iH h)).val)).mpr (allFrames h)⟩
  have liftForward (η : M) : iH (forward η) = e (iM η) := by
    apply Subtype.ext
    funext d
    apply Subtype.ext
    exact (readMetric (iM η) d).symm
  let correspondence : M ≃ H :=
    { toFun := forward
      invFun := backward
      left_inv := by
        intro η
        apply Subtype.ext
        change (e.symm (iH (forward η))).val = η.val
        rw [liftForward, e.symm_apply_apply]
      right_inv := by
        intro h
        apply Subtype.ext
        funext d
        apply Subtype.ext
        exact readMap (iH h) d }
  refine ⟨correspondence, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro η d
    rfl
  · intro h d
    exact readMap (iH h) d
  · intro h d g
    exact frames (iH h) d g
  · intro η d y u v
    exact coveringFrameEvaluation ρ C η.val d y u v
  · intro h σ a x
    have he : (fun t : S.model => principalForm ρ C
        (correspondence.symm h).val (pRep ρ (σ t) (a t))) =
        (fun t : S.model => pullTwo (h.val (σ t)).val
          (fun y : Y.carrier => a t • y)) := by
      funext t
      exact frames (iH h) (σ t) (a t)
    rw [he] <;> exact Iff.rfl
  · intro e' he'
    apply Equiv.ext
    intro η
    apply Subtype.ext
    funext d
    apply Subtype.ext
    exact he'.1 η d

end NzLean.NonlinearHarmonicMetrics.Corollary513

end
