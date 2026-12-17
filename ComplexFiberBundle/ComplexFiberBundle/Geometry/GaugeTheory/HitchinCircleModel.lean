import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinFiberPotential
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinHamiltonian
import ComplexFiberBundle.Geometry.HiggsBundles.HiggsStokes
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Phase rotation in the Higgs configurations and its metric pairing -/

noncomputable section

open Complex Filter
open scoped Topology Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.HitchinPotential

variable {H K V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The circle acts only on the Higgs component of a configuration or
a configuration tangent. -/
def phaseConfiguration (t : ℝ) (u : H × K) : H × K :=
  (u.1,higgsPhase t • u.2)

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] in
/-- The configuration holomorphic symplectic form has weight one
under the phase on Higgs fields. -/
theorem configurationSymplectic_phase (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (t : ℝ) (u v : H × K) :
    configurationSymplectic pair (phaseConfiguration t u) (phaseConfiguration t v) =
      higgsPhase t * configurationSymplectic pair u v := by
  simp only [configurationSymplectic, phaseConfiguration, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

omit [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H] in
theorem phaseConfiguration_hasDerivAt (u : H × K) :
    HasDerivAt (fun t => phaseConfiguration t u) (0,I • u.2) 0 :=
  (hasDerivAt_const (0 : ℝ) u.1).prodMk (higgsPhase_hasDerivAt.smul_const u.2)

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] in
private theorem harmonicAB (adj : H ≃ₛₗ[starRingEnd ℂ] K)
    (A B : V →L[ℝ] V) (L : V →L[ℝ] H × K)
    (repA : ∀ v, L (A v) = harmonicJ adj (L v))
    (repB : ∀ v, L (B v) = I • L v) (u : V) :
    L (A (B u)) = (adj.symm (L u).2,-adj (L u).1) := by
  rw [repA, repB, harmonicJ]
  apply Prod.ext
  · change I • adj.symm (I • (L u).2) = _
    rw [adj.symm.map_smulₛₗ, Complex.conj_I, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  · change (-I) • adj (I • (L u).1) = _
    rw [adj.map_smulₛₗ, Complex.conj_I, smul_smul, neg_mul_neg, I_mul_I, neg_one_smul]

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] in
/-- The real and imaginary parts of the configuration two-form give
the C and A metric forms on harmonic representatives. -/
theorem holomorphicPair_of_harmonic (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (adj : H ≃ₛₗ[starRingEnd ℂ] K) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (A B : V →L[ℝ] V) (L : V →L[ℝ] H × K)
    (metric : ∀ u v, g u v = configurationRealInner (L u) (L v))
    (repA : ∀ v, L (A v) = harmonicJ adj (L v))
    (repB : ∀ v, L (B v) = I • L v)
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (adj.symm k)))
    (antiunitary : ∀ h k, @inner ℂ K _ (adj h) (adj k) =
      starRingEnd ℂ (@inner ℂ H _ h k))
    (u v : V) :
    configurationSymplectic pair (L u) (L v) = Complex.mk (-(g (A (B u)) v)) (-(g (A u) v)) := by
  have repAB := harmonicAB adj A B L repA repB u
  have first : I * pair (L u).2 (L v).1 = @inner ℂ H _ (adj.symm (L u).2) (L v).1 :=
    (compatible (L v).1 (L u).2).trans (inner_conj_symm _ _)
  have second : I * pair (L v).2 (L u).1 = @inner ℂ K _ (adj (L u).1) (L v).2 := by
    rw [compatible, ← antiunitary, adj.apply_symm_apply]
  rw [configurationSymplectic, mul_sub, first, second, metric (A (B u)) v, metric (A u) v, repAB, repA u]
  apply Complex.ext
  · change (@inner ℂ K _ (adj (L u).1) (L v).2 - @inner ℂ H _ (adj.symm (L u).2) (L v).1).re =
      -((@inner ℂ H _ (adj.symm (L u).2) (L v).1).re + (@inner ℂ K _ (-adj (L u).1) (L v).2).re)
    rw [sub_re, inner_neg_left, neg_re]
    ring
  · change (@inner ℂ K _ (adj (L u).1) (L v).2 - @inner ℂ H _ (adj.symm (L u).2) (L v).1).im =
      -((@inner ℂ H _ (I • adj.symm (L u).2) (L v).1).re +
        (@inner ℂ K _ ((-I) • adj (L u).1) (L v).2).re)
    rw [sub_im, @inner_smul_left ℂ H _ _ _ (adj.symm (L u).2) (L v).1 I,
      @inner_smul_left ℂ K _ _ _ (adj (L u).1) (L v).2 (-I)]
    simp only [map_neg, Complex.conj_I, neg_neg, neg_mul, neg_re, Complex.I_mul_re]
    ring

/-- The constant real configuration two-form that descends to
the C component of the hyperkähler structure. -/
def configurationRealSymplectic (pair : K →L[ℂ] H →L[ℂ] ℂ) :
    (H × K) →L[ℝ] (H × K) →L[ℝ] ℝ :=
  let p := (ContinuousLinearMap.compL ℝ H ℂ ℝ reCLM).comp
    ((I • pair).bilinearRestrictScalars ℝ)
  let b := p.bilinearComp (ContinuousLinearMap.snd ℝ H K) (ContinuousLinearMap.fst ℝ H K)
  b - b.flip

theorem configurationRealSymplectic_apply (pair : K →L[ℂ] H →L[ℂ] ℂ) (u v : H × K) :
    configurationRealSymplectic pair u v = -(configurationSymplectic pair u v).re := by
  change (I * pair u.2 v.1).re - (I * pair v.2 u.1).re = _
  rw [configurationSymplectic, mul_sub, sub_re, neg_sub]

private theorem configurationRealSymplectic_inner (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (adj : H ≃ₛₗ[starRingEnd ℂ] K)
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (adj.symm k)))
    (antiunitary : ∀ h k, @inner ℂ K _ (adj h) (adj k) =
      starRingEnd ℂ (@inner ℂ H _ h k)) (u v : H × K) :
    configurationRealSymplectic pair u v = configurationRealInner (adj.symm u.2,-adj u.1) v := by
  have first : I * pair u.2 v.1 = @inner ℂ H _ (adj.symm u.2) v.1 :=
    (compatible v.1 u.2).trans (inner_conj_symm _ _)
  have second : I * pair v.2 u.1 = @inner ℂ K _ (adj u.1) v.2 := by
    rw [compatible, ← antiunitary, adj.apply_symm_apply]
  rw [configurationRealSymplectic_apply, configurationSymplectic, mul_sub, first, second]
  change -(@inner ℂ K _ (adj u.1) v.2 - @inner ℂ H _ (adj.symm u.2) v.1).re =
    (@inner ℂ H _ (adj.symm u.2) v.1).re + (@inner ℂ K _ (-adj u.1) v.2).re
  rw [sub_re, inner_neg_left, neg_re, neg_sub, sub_eq_add_neg]

private theorem configurationRealSymplectic_skew (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (u v : H × K) :
    configurationRealSymplectic pair u v = -configurationRealSymplectic pair v u := by
  rw [configurationRealSymplectic_apply, configurationRealSymplectic_apply, neg_neg]
  unfold configurationSymplectic
  rw [mul_sub, mul_sub, sub_re, sub_re, neg_sub]

section GaugeIsotropy

variable {X G M N Z : Type*} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]
  [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup Z] [Module ℂ Z]

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] in
/-- Tangents to the unitary gauge orbit are isotropic for the
configuration symplectic form on the holomorphic solution locus. -/
theorem gauge_isotropic_of_trace
    {C : SurfaceStokes.ChartIntegration (X := X) (A := M) (B := N)}
    {pair : K →L[ℂ] H →L[ℂ] ℂ} {d₀ : Z →ₗ[ℂ] H × K} {Φ : K}
    (trace : SurfaceStokes.HolomorphicGaugeTrace (G := G) C pair d₀ Φ)
    (orbit : Submodule ℝ (H × K)) (representative : ∀ u ∈ orbit, ∃ ζ, d₀ ζ = u)
    (action : Z → H → H) (bracket : Z → Z → Z)
    (invariant : ∀ ζ h, pair (d₀ ζ).2 h = pair Φ (action ζ h))
    (leibniz : ∀ ζ η, (d₀ (bracket ζ η)).1 = action ζ (d₀ η).1 - action η (d₀ ζ).1) :
    ∀ u ∈ orbit, ∀ v ∈ orbit, configurationSymplectic pair u v = 0 := by
  intro u hu v hv
  obtain ⟨ζ, rfl⟩ := representative u hu
  obtain ⟨η, rfl⟩ := representative v hv
  rw [configurationSymplectic, trace.gaugePairing_swap action bracket invariant leibniz η ζ,
    sub_self, mul_zero]

end GaugeIsotropy

/-- The squared Higgs norm gives the negative of twice the moment
map. A local section of the solution quotient can differ from the
harmonic lift by a tangent to the unitary gauge orbit. -/
theorem moment_of_configuration (E : V → ℝ) (configuration : V → H × K) (y : V)
    (g : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] V) (L : V →L[ℝ] H × K)
    (R : V) (gauge : Submodule ℝ (H × K))
    (configuration_diff : DifferentiableAt ℝ configuration y)
    (energy_on_section : E =ᶠ[𝓝 y] fun z => ‖(configuration z).2‖ ^ 2)
    (metric : ∀ u v, g u v = configurationRealInner (L u) (L v))
    (repB : ∀ v, L (B v) = I • L v)
    (section_difference : ∀ v, fderiv ℝ configuration y v - L v ∈ gauge)
    (rotation_difference : L R - (0,I • (configuration y).2) ∈ gauge)
    (orthogonal : ∀ w ∈ gauge, ∀ v, configurationRealInner w (L v) = 0)
    (preserves_energy : ∀ w ∈ gauge, configurationRealInner (0,(configuration y).2) w = 0)
    (v : V) :
    fderiv ℝ E y v = -2 * g (B R) v := by
  let p := (configuration y).2
  let π := (ContinuousLinearMap.snd ℂ H K).restrictScalars ℝ
  have dΦ : HasFDerivAt (fun z : V => (configuration z).2)
      (π.comp (fderiv ℝ configuration y)) y :=
    π.hasFDerivAt.comp y configuration_diff.hasFDerivAt
  have dnorm := Complex.reCLM.hasFDerivAt.comp y (dΦ.inner ℂ dΦ)
  have dE : HasFDerivAt E _ y :=
    dnorm.congr_of_eventuallyEq (energy_on_section.mono fun z hz =>
      hz.trans (@norm_sq_eq_re_inner ℂ K _ _ _ (configuration z).2))
  have he : fderiv ℝ E y v =
      (@inner ℂ K _ p (fderiv ℝ configuration y v).2 +
        @inner ℂ K _ (fderiv ℝ configuration y v).2 p).re :=
    congrArg (fun d : V →L[ℝ] ℝ => d v) dE.fderiv
  have hsection := preserves_energy _ (section_difference v)
  simp only [configurationRealInner, inner_zero_left, zero_re, zero_add, Prod.snd_sub,
    inner_sub_right, sub_re] at hsection
  have hrotation := orthogonal _ rotation_difference (B v)
  rw [repB v] at hrotation
  have inner_rot (a b : K) : @inner ℂ K _ (I • a) (I • b) = @inner ℂ K _ a b := by
    rw [@inner_smul_left ℂ K _ _ _ a (I • b) I, @inner_smul_right ℂ K _ _ _ a b I,
      Complex.conj_I, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  change ((@inner ℂ H _ ((L R).1 - (0 : H)) (I • (L v).1)).re +
    (@inner ℂ K _ ((L R).2 - I • p) (I • (L v).2)).re) = 0 at hrotation
  rw [sub_zero, inner_sub_left, sub_re, inner_rot] at hrotation
  have hs : (@inner ℂ K _ (fderiv ℝ configuration y v).2 p).re =
      (@inner ℂ K _ p (fderiv ℝ configuration y v).2).re :=
    @inner_re_symm ℂ K _ _ _ (fderiv ℝ configuration y v).2 p
  rw [he, add_re, hs, metric, repB R]
  change _ = -2 * ((@inner ℂ H _ (I • (L R).1) (L v).1).re +
    (@inner ℂ K _ (I • (L R).2) (L v).2).re)
  have moveH : (@inner ℂ H _ (I • (L R).1) (L v).1).re =
      -(@inner ℂ H _ (L R).1 (I • (L v).1)).re := by
    rw [@inner_smul_left ℂ H _ _ _ (L R).1 (L v).1 I,
      @inner_smul_right ℂ H _ _ _ (L R).1 (L v).1 I, Complex.conj_I, neg_mul, neg_re]
  have moveK : (@inner ℂ K _ (I • (L R).2) (L v).2).re =
      -(@inner ℂ K _ (L R).2 (I • (L v).2)).re := by
    rw [@inner_smul_left ℂ K _ _ _ (L R).2 (L v).2 I,
      @inner_smul_right ℂ K _ _ _ (L R).2 (L v).2 I, Complex.conj_I, neg_mul, neg_re]
  rw [moveH, moveK]
  change (@inner ℂ K _ p (fderiv ℝ configuration y v).2).re -
    (@inner ℂ K _ p (L v).2).re = 0 at hsection
  linarith

/-- The local configuration and harmonic representatives for the
circle action. The phase action is represented in flat coordinates
of the Hitchin solution quotient. -/
structure FiberCircleCore (energy : V → ℝ) (A : V → V →L[ℝ] V) (x : V) where
  B : V → V →L[ℝ] V
  g : V → V →L[ℝ] V →L[ℝ] ℝ
  rotate : ℝ × V → V
  pair : K →L[ℂ] H →L[ℂ] ℂ
  adj : H ≃ₛₗ[starRingEnd ℂ] K
  configuration : V → H × K
  gauge : V → Submodule ℝ (H × K)
  lift : V → V →L[ℝ] H × K
  rotation_smooth : ContDiffAt ℝ 2 rotate (0,x)
  atZero : (fun y => rotate (0,y)) =ᶠ[𝓝 x] id
  compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (adj.symm k))
  antiunitary : ∀ h k, @inner ℂ K _ (adj h) (adj k) = starRingEnd ℂ (@inner ℂ H _ h k)
  metric : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = configurationRealInner (lift y u) (lift y v)
  lift_A : ∀ᶠ y in 𝓝 x, ∀ v, lift y (A y v) = harmonicJ adj (lift y v)
  lift_B : ∀ᶠ y in 𝓝 x, ∀ v, lift y (B y v) = I • lift y v
  configuration_smooth : ContDiffAt ℝ 2 configuration x
  energy_on_section : energy =ᶠ[𝓝 x] fun y => ‖(configuration y).2‖ ^ 2
  section_difference : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ configuration y v - lift y v ∈ gauge y
  rotation_difference : ∀ᶠ y in 𝓝 x,
    lift y (rotationVector rotate y) - (0,I • (configuration y).2) ∈ gauge y
  orthogonal : ∀ᶠ y in 𝓝 x, ∀ w ∈ gauge y, ∀ v, configurationRealInner w (lift y v) = 0
  gauge_preserves_energy : ∀ᶠ y in 𝓝 x, ∀ w ∈ gauge y,
    configurationRealInner (0,(configuration y).2) w = 0
  gauge_isotropic : ∀ᶠ y in 𝓝 x, ∀ u ∈ gauge y, ∀ v ∈ gauge y,
    configurationSymplectic pair u v = 0
/-- The circle model adds the transport law for harmonic representatives. -/
structure FiberCircleModel (energy : V → ℝ) (A : V → V →L[ℝ] V) (x : V)
    extends FiberCircleCore (H := H) (K := K) energy A x where
  harmonic_rotation : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ changeGauge : H × K → H × K,
    (∀ u v, configurationSymplectic pair (changeGauge u) (changeGauge v) =
      configurationSymplectic pair u v) ∧
    ∀ v, lift (rotate (t,x)) (fderiv ℝ (fun y => rotate (t,y)) x v) =
      changeGauge (phaseConfiguration t (lift x v))

namespace FiberCircleModel

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : S × V → ℝ} {s : S} {A : V → V →L[ℝ] V} {x : V}
  (m : FiberCircleModel (H := H) (K := K) (fun y => E (s,y)) A x)

local notation "ωA" => metricForm m.g A
local notation "ωC" => metricForm m.g (composeStructures A m.B)
local notation "R" => rotationVector m.rotate

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] [NormedAddCommGroup S] [NormedSpace ℝ S] in
private theorem holomorphic_pair :
    ∀ᶠ y in 𝓝 x, ∀ a b, holomorphicPair ωA ωC y a b =
      configurationSymplectic m.pair (m.lift y a) (m.lift y b) := by
  filter_upwards [m.metric, m.lift_A, m.lift_B] with y hg hA hB
  intro a b
  exact (holomorphicPair_of_harmonic m.pair m.adj _ _ _ _ hg hA hB m.compatible m.antiunitary a b).symm

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Pulling back the constant configuration form along a smooth
local section gives the C form. Harmonic and gauge summands pair
to zero by orthogonality. Two gauge summands pair to zero on the
zero moment level. -/
theorem form_eq_pullback :
    ωC =ᶠ[𝓝 x] fun y => pullbackBilinear (configurationRealSymplectic m.pair)
      (fderiv ℝ m.configuration y) (fderiv ℝ m.configuration y) := by
  filter_upwards [m.holomorphic_pair, m.lift_A, m.lift_B, m.section_difference,
    m.orthogonal, m.gauge_isotropic] with y pair repA repB sectionDiff orthogonal isotropic
  ext u v
  let σ := configurationRealSymplectic m.pair
  have harmonic (a b : V) : σ (m.lift y a) (m.lift y b) = ωC y a b := by
    change configurationRealSymplectic m.pair (m.lift y a) (m.lift y b) = _
    rw [configurationRealSymplectic_apply, ← pair]
    exact neg_neg _
  have left (a : V) (w : H × K) (hw : w ∈ m.gauge y) :
      σ (m.lift y a) w = 0 := by
    change configurationRealSymplectic m.pair (m.lift y a) w = _
    rw [configurationRealSymplectic_inner m.pair m.adj m.compatible m.antiunitary,
      ← harmonicAB m.adj (A y) (m.B y) (m.lift y) repA repB a]
    let z := m.lift y (A y (m.B y a))
    have h : configurationRealInner w z = 0 := orthogonal w hw (A y (m.B y a))
    have symmH : (@inner ℂ H _ z.1 w.1).re = (@inner ℂ H _ w.1 z.1).re :=
      @inner_re_symm ℂ H _ _ _ z.1 w.1
    have symmK : (@inner ℂ K _ z.2 w.2).re = (@inner ℂ K _ w.2 z.2).re :=
      @inner_re_symm ℂ K _ _ _ z.2 w.2
    change (@inner ℂ H _ z.1 w.1).re + (@inner ℂ K _ z.2 w.2).re = 0
    rw [symmH, symmK]
    exact h
  let U := fderiv ℝ m.configuration y u - m.lift y u
  let V' := fderiv ℝ m.configuration y v - m.lift y v
  have hu : U ∈ m.gauge y := sectionDiff u
  have hv : V' ∈ m.gauge y := sectionDiff v
  have hh : σ U (m.lift y v) = 0 := by
    change configurationRealSymplectic m.pair U (m.lift y v) = _
    rw [configurationRealSymplectic_skew, left v U hu, neg_zero]
  have hgg : σ U V' = 0 := by
    change configurationRealSymplectic m.pair U V' = _
    rw [configurationRealSymplectic_apply, isotropic U hu V' hv, zero_re, neg_zero]
  have eqU : fderiv ℝ m.configuration y u = m.lift y u + U := by
    dsimp [U]
    abel
  have eqV : fderiv ℝ m.configuration y v = m.lift y v + V' := by
    dsimp [V']
    abel
  change ωC y u v = σ (fderiv ℝ m.configuration y u) (fderiv ℝ m.configuration y v)
  rw [eqU, eqV]
  simp only [map_add, ContinuousLinearMap.add_apply, harmonic, left u V' hv, hh, hgg, add_zero]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Differentiability and closedness of the C form follow from the local
solution section and the constant configuration pairing. -/
theorem form_differentiable_closed : DifferentiableAt ℝ ωC x ∧ ClosedAt ωC x := by
  obtain ⟨diff, closed⟩ := differentiable_closed_pullback
    (configurationRealSymplectic m.pair) (configurationRealSymplectic_skew m.pair)
    m.configuration x m.configuration_smooth
  refine ⟨DifferentiableAt.congr_of_eventuallyEq (𝕜 := ℝ) diff m.form_eq_pullback, ?_⟩
  unfold ClosedAt at *
  rw [m.form_eq_pullback.fderiv_eq (𝕜 := ℝ)]
  exact closed

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] [NormedAddCommGroup S] [NormedSpace ℝ S] in
private theorem phase_weight (a b : V) : ∀ᶠ t in 𝓝 (0 : ℝ),
    holomorphicPair ωA ωC (m.rotate (t,x)) (fderiv ℝ (fun y => m.rotate (t,y)) x a)
      (fderiv ℝ (fun y => m.rotate (t,y)) x b) = higgsPhase t * holomorphicPair ωA ωC x a b := by
  have atZero : m.rotate (0,x) = x := m.atZero.eq_of_nhds
  have hrot := (rotation_hasDerivAt m.rotate x (m.rotation_smooth.differentiableAt (by norm_num))).continuousAt
  have near : Tendsto (fun t : ℝ => m.rotate (t,x)) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt, atZero] using hrot
  filter_upwards [near.eventually m.holomorphic_pair, m.harmonic_rotation] with t form lift
  obtain ⟨_, preserves, rotates⟩ := lift
  rw [form, rotates a, rotates b, preserves, configurationSymplectic_phase,
    ← m.holomorphic_pair.self_of_nhds a b]

/-- The normalized energy is a Kähler potential on the flat fiber
chart of the Hitchin circle model. -/
theorem fiber_potential (I₀ : S →ₗ[ℝ] S) (a b : V)
    (smooth : ContDiffAt ℝ 2 E (s,x)) (A_diff : DifferentiableAt ℝ A x) :
    productLeviForm E I₀ A (s,x) (0,a) (0,b) = ωA x a b := by
  have skew : ∀ᶠ y in 𝓝 x, ∀ u v,
      ωC y u v = -ωC y v u ∧ ωA y u v = -ωA y v u := by
    filter_upwards [m.holomorphic_pair] with y form
    intro u v
    have h : holomorphicPair ωA ωC y u v = -holomorphicPair ωA ωC y v u := by
      rw [form u v, form v u]
      unfold configurationSymplectic
      ring
    constructor
    · have r := congrArg Complex.re h
      simp only [holomorphicPair, neg_re, neg_neg] at r
      linarith
    · have r := congrArg Complex.im h
      simp only [holomorphicPair, neg_im, neg_neg] at r
      linarith
  have a_skew : ∀ᶠ y in 𝓝 x, ∀ u v, m.g y u (A y v) = -m.g y (A y u) v := by
    filter_upwards [skew, m.metric] with y sk g
    intro u v
    have symmetric : m.g y u (A y v) = m.g y (A y v) u := by
      rw [g u (A y v), g (A y v) u]
      simp only [configurationRealInner]
      exact congrArg₂ (fun p q : ℝ => p + q)
        (@inner_re_symm ℂ H _ _ _ (m.lift y u).1 (m.lift y (A y v)).1)
        (@inner_re_symm ℂ K _ _ _ (m.lift y u).2 (m.lift y (A y v)).2)
    exact symmetric.trans (sk v u).2
  have moment : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ (fun w => E (s,w)) y v =
      -2 * m.g y (m.B y (R y)) v := by
    have cfg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ m.configuration y :=
      (m.configuration_smooth.eventually (by norm_num)).mono fun y hy =>
        hy.differentiableAt (by norm_num)
    filter_upwards [cfg, m.energy_on_section.eventually_nhds,
      m.metric, m.lift_B, m.section_difference, m.rotation_difference, m.orthogonal,
      m.gauge_preserves_energy] with y hcfg hE hg hB hd hR ho hn
    intro v
    exact moment_of_configuration _ m.configuration y (m.g y) (m.B y) (m.lift y)
      (R y) (m.gauge y) hcfg hE hg hB hd hR ho hn v
  obtain ⟨form_diff, form_closed⟩ := m.form_differentiable_closed
  exact fiberPotential_of_moment E I₀ A m.B m.g R s x a b smooth A_diff
    (rotationVector_differentiableAt m.rotate x m.rotation_smooth) form_diff
    (skew.mono fun _ h u v => (h u v).1) form_closed a_skew moment
    (lieTwo_of_circle_weight ωA ωC m.rotate x a b form_diff m.rotation_smooth m.atZero (m.phase_weight a b))

end FiberCircleModel

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.HitchinPotential

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {S V W H K Z : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K]
  [AddCommGroup Z] [Module ℂ Z]
  {energy : S × V → ℝ} {q : S → H × K → W} {transition : S → W → V}
  {field : S → S → W → W} {s : S} {y : H × K}

/-- Adjoin the fiber potential to the reconstruction chart using the
Higgs circle action and the harmonic L² metric. -/
def SmoothChartCoreAt.withCirclePotential
    (c : SmoothChartCoreAt energy q transition field Z s y)
    (m : HitchinPotential.FiberCircleModel (H := H) (K := K) (fun v => energy (s,v)) c.AFamily
      (transition s (q s y)))
    (metric_at : ∀ u v, m.g (transition s (q s y)) u v = @inner ℝ V _ u v) :
    SmoothChartDataAt energy q transition field Z s y where
  toSmoothChartCoreAt := c
  fiber_potential := by
    intro a b
    rw [m.fiber_potential baseJ a b c.energy_smooth c.AFamily_differentiable]
    change m.g (transition s (q s y)) (c.AFamily (transition s (q s y)) a) b = _
    rw [c.AFamily_at, metric_at]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
