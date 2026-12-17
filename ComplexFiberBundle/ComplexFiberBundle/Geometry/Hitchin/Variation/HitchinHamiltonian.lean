import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleReconstruction
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # The quadratic Hitchin Hamiltonian and the energy correction -/

noncomputable section

open Complex Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]

section Quadratic

variable [NormedSpace ℂ H] [NormedSpace ℂ K]

/-- The holomorphic symplectic pairing of configuration tangents,
using the bilinear wedge and Killing-form pairing on a fixed fiber. -/
def configurationSymplectic (pair : K →L[ℂ] H →L[ℂ] ℂ) (u v : H × K) : ℂ :=
  I * (pair v.2 u.1 - pair u.2 v.1)

/-- With contraction μ/(2i), this is one quarter of the Killing
quadratic differential paired with μ. -/
def quadraticHamiltonian (pair : K →L[ℂ] H →L[ℂ] ℂ) (contract : K →L[ℂ] H)
    (z : H × K) : ℂ :=
  (I / 2) * pair z.2 (contract z.2)

/-- Differentiating the quadratic Hamiltonian on configuration space
gives contraction of the symplectic form with the Higgs field. -/
theorem quadraticHamiltonian_hasFDerivAt
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (contract : K →L[ℂ] H)
    (symmetric : ∀ a b, pair a (contract b) = pair b (contract a)) (z : H × K) :
    HasFDerivAt (quadraticHamiltonian pair contract)
      (I • ((pair z.2).comp (contract.comp (ContinuousLinearMap.snd ℂ H K)))) z := by
  let π := ContinuousLinearMap.snd ℂ H K
  have h₁ : HasFDerivAt (fun v : H × K => pair v.2) (pair.comp π) z :=
    pair.hasFDerivAt.comp z π.hasFDerivAt
  have h₂ : HasFDerivAt (fun v : H × K => contract v.2) (contract.comp π) z :=
    contract.hasFDerivAt.comp z π.hasFDerivAt
  have h := (h₁.clm_apply h₂).const_mul (I / 2)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change (I / 2) * (pair z.2 (contract v.2) + pair v.2 (contract z.2)) =
    I * pair z.2 (contract v.2)
  rw [symmetric v.2 z.2]
  ring

theorem quadraticHamiltonian_fderiv
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (contract : K →L[ℂ] H)
    (symmetric : ∀ a b, pair a (contract b) = pair b (contract a)) (z v : H × K) :
    fderiv ℂ (quadraticHamiltonian pair contract) z v =
      configurationSymplectic pair (configurationField contract z) v := by
  rw [(quadraticHamiltonian_hasFDerivAt pair contract symmetric z).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    configurationSymplectic, configurationField, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, map_zero, sub_zero, smul_eq_mul]
  change I * pair z.2 (contract v.2) = I * pair v.2 (contract z.2)
  rw [symmetric]

/-- If the Beltrami direction is multiplied by i, so is the quadratic
Hamiltonian on the same fiber. -/
theorem quadraticHamiltonian_smul
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (contract : K →L[ℂ] H) (c : ℂ) (z : H × K) :
    quadraticHamiltonian pair (c • contract) z = c * quadraticHamiltonian pair contract z := by
  unfold quadraticHamiltonian
  rw [ContinuousLinearMap.smul_apply,map_smul]
  change (I / 2) * (c * pair z.2 (contract z.2)) = c * ((I / 2) * pair z.2 (contract z.2))
  ring

section Descend

variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A lifted tangent suffices to compute the derivative of a Hamiltonian
defined on the flat chart by a local configuration section. -/
theorem hamiltonianForm_of_section
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (contract : K →L[ℂ] H)
    (symmetric : ∀ a b, pair a (contract b) = pair b (contract a))
    (σ : V → H × K) (x : V) (A B : V →ₗ[ℝ] V) (θ : V)
    (hσ : DifferentiableAt ℝ σ x)
    (form : ∀ v, configurationSymplectic pair (configurationField contract (σ x))
      (fderiv ℝ σ x v) = hamiltonianForm A B θ v) :
    ∀ v, fderiv ℝ (quadraticHamiltonian pair contract ∘ σ) x v =
      hamiltonianForm A B θ v := by
  intro v
  have hd := quadraticHamiltonian_hasFDerivAt pair contract symmetric (σ x)
  rw [(hd.restrictScalars ℝ |>.comp x hσ.hasFDerivAt).fderiv]
  have relation := quadraticHamiltonian_fderiv pair contract symmetric (σ x) (fderiv ℝ σ x v)
  rw [hd.fderiv] at relation
  exact relation.trans (form v)

end Descend

end Quadratic

/-- A split derivative gives a local section with the prescribed
continuous linear right inverse as its derivative. -/
theorem exists_section_of_strictFDeriv {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (r : E → V) (y : E) (D : E →L[ℝ] V) (L : V →L[ℝ] E)
    (hr : HasStrictFDerivAt r D y) (right : D.comp L = ContinuousLinearMap.id ℝ V) :
    ∃ σ : V → E, σ (r y) = y ∧ HasFDerivAt σ L (r y) ∧ r ∘ σ =ᶠ[𝓝 (r y)] id := by
  let p : V → E := fun v => y + L v
  have hp : p 0 = y := by simp [p]
  have dp (v : V) : HasStrictFDerivAt p L v := L.hasStrictFDerivAt.const_add y
  let f := r ∘ p
  have base : f 0 = r y := congrArg r hp
  have df : HasStrictFDerivAt f
      (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 := by
    have h := (show HasStrictFDerivAt r D (p 0) by rw [hp]; exact hr).comp 0 (dp 0)
    rw [right] at h
    exact h
  let j := df.localInverse f (ContinuousLinearEquiv.refl ℝ V) 0
  have atBase : j (r y) = 0 := base ▸ df.localInverse_apply_image
  have dj : HasStrictFDerivAt j (ContinuousLinearMap.id ℝ V) (r y) := by
    rw [← base]
    exact df.to_localInverse
  refine ⟨p ∘ j, ?_, ?_, ?_⟩
  · exact (congrArg p atBase).trans hp
  · simpa only [ContinuousLinearMap.comp_id] using! ((dp (j (r y))).comp (r y) dj).hasFDerivAt
  · rw [← base]
    exact df.eventually_right_inverse

section HarmonicMetric

variable [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
  [NormedSpace ℝ H] [NormedSpace ℝ K]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real L² pairing on the two components of a configuration tangent. -/
def configurationRealInner (a b : H × K) : ℝ :=
  (@inner ℂ H _ a.1 b.1).re + (@inner ℂ K _ a.2 b.2).re

private theorem inner_neg_complexStructure (A : V →L[ℝ] V)
    (square : ∀ v, A (A v) = -v)
    (orthogonal : ∀ a b, @inner ℝ V _ (A a) (A b) = @inner ℝ V _ a b)
    (u v : V) : @inner ℝ V _ (-(A u)) v = @inner ℝ V _ u (A v) := by
  rw [← orthogonal (-(A u)) v, map_neg, square, neg_neg]

/-- The configuration contraction with a pure connection coefficient
equals the real and imaginary metric pairings used in Lemma 6.29.
The two complex structures only need to act on harmonic representatives. -/
theorem configurationSymplectic_harmonic
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (adj : H ≃ₛₗ[starRingEnd ℂ] K)
    (D : H × K →L[ℝ] V) (L : V →L[ℝ] H × K) (A B : V →L[ℝ] V)
    (right : ∀ v, D (L v) = v)
    (metric : ∀ u v, @inner ℝ V _ u v = configurationRealInner (L u) (L v))
    (orthogonal : ∀ w, D w = 0 → ∀ v, configurationRealInner w (L v) = 0)
    (repA : ∀ v, L (A v) = harmonicJ adj (L v))
    (repB : ∀ v, L (B v) = I • L v)
    (squareA : ∀ v, A (A v) = -v) (squareB : ∀ v, B (B v) = -v)
    (anticommute : ∀ v, B (A v) = -(A (B v)))
    (orthA : ∀ a b, @inner ℝ V _ (A a) (A b) = @inner ℝ V _ a b)
    (orthB : ∀ a b, @inner ℝ V _ (B a) (B b) = @inner ℝ V _ a b)
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (adj.symm k)))
    (h : H) (v : V) :
    configurationSymplectic pair (h,0) (L v) =
      hamiltonianForm A.toLinearMap B.toLinearMap (D (h,0)) v := by
  have pairing (w : H × K) (u : V) :
      @inner ℝ V _ (D w) u = configurationRealInner w (L u) := by
    rw [metric]
    have hk : D (w - L (D w)) = 0 := by rw [map_sub, right, sub_self]
    have ho := orthogonal (w - L (D w)) hk u
    simp only [configurationRealInner, Prod.fst_sub, Prod.snd_sub, inner_sub_left, Complex.sub_re]
      at ho ⊢
    linarith
  have repAB : (L (A (B v))).1 = adj.symm (L v).2 := by
    rw [repA, repB]
    change I • adj.symm (I • (L v).2) = adj.symm (L v).2
    rw [adj.symm.map_smulₛₗ, Complex.conj_I, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have skewA := inner_neg_complexStructure A squareA orthA
  have skewB := inner_neg_complexStructure B squareB orthB
  have realPart : @inner ℝ V _ (-(A (B (D (h,0))))) v =
      @inner ℝ V _ (D (h,0)) (A (B v)) := by
    rw [skewA, ← neg_neg (B (D (h,0))), inner_neg_left, skewB, anticommute, inner_neg_right, neg_neg]
  have base : configurationSymplectic pair (h,0) (L v) =
      starRingEnd ℂ (@inner ℂ H _ h (adj.symm (L v).2)) := by
    simpa only [configurationSymplectic, map_zero, ContinuousLinearMap.zero_apply, sub_zero]
      using compatible h (L v).2
  rw [base]
  apply Complex.ext
  · change (starRingEnd ℂ (@inner ℂ H _ h (adj.symm (L v).2))).re =
      @inner ℝ V _ (-(A (B (D (h,0))))) v
    rw [realPart, pairing, configurationRealInner, repAB]
    change (starRingEnd ℂ (@inner ℂ H _ h (adj.symm (L v).2))).re =
      (@inner ℂ H _ h (adj.symm (L v).2)).re + (@inner ℂ K _ 0 (L (A (B v))).2).re
    rw [inner_zero_left, Complex.zero_re, add_zero]
    exact Complex.conj_re _
  · change (starRingEnd ℂ (@inner ℂ H _ h (adj.symm (L v).2))).im =
      @inner ℝ V _ (-(A (D (h,0)))) v
    rw [skewA, pairing, repA, configurationRealInner]
    change (starRingEnd ℂ (@inner ℂ H _ h (adj.symm (L v).2))).im =
      (@inner ℂ H _ h (I • adj.symm (L v).2)).re + (@inner ℂ K _ 0 (harmonicJ adj (L v)).2).re
    rw [inner_zero_left, Complex.zero_re, add_zero,
      @inner_smul_right ℂ H _ _ _ h (adj.symm (L v).2) I, Complex.I_mul_re]
    rfl

end HarmonicMetric

section Reconstruction

variable [NormedSpace ℂ H] [NormedSpace ℂ K]
variable {S V W Z : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K]
  [AddCommGroup Z] [Module ℂ Z]
variable {energy : S × V → ℝ} {q : S → H × K → W} {transition : S → W → V}
  {field : S → S → W → W} {s : S} {y : H × K}
  (c : SmoothChartGeometryAt energy q transition field Z s y)

/-- A smooth local choice of configurations for the flat chart. The metric
comparison is required on the derivative of this choice. The sole energy
input is the real first variation on the configuration family. -/
structure QuadraticHamiltonianData where
  pair : K →L[ℂ] H →L[ℂ] ℂ
  contraction_complex : ∀ μ, c.contraction (I • μ) = I • c.contraction μ
  symmetric : ∀ μ a b, pair a (c.contraction μ b) = pair b (c.contraction μ a)
  sectionMap : V → H × K
  section_at : sectionMap (transition s (q s y)) = y
  section_diff : DifferentiableAt ℝ sectionMap (transition s (q s y))
  section_right : (transition s ∘ q s) ∘ sectionMap
    =ᶠ[𝓝 (transition s (q s y))] id
  form : ∀ μ v, configurationSymplectic pair (configurationField (c.contraction μ) y)
    (fderiv ℝ sectionMap (transition s (q s y)) v) =
    hamiltonianForm c.A.toLinearMap c.B.toLinearMap (c.comparison (field s μ (q s y))) v
  firstVariation : ∀ μ, energyRate energy s μ ∘ (transition s ∘ q s)
    =ᶠ[𝓝 y] fun z => 4 * (quadraticHamiltonian pair (c.contraction μ) z).re

namespace QuadraticHamiltonianData

variable {c} (d : QuadraticHamiltonianData c)

/-- The flat-chart Hamiltonian evaluated through the chosen configurations. -/
def hamiltonian (μ : S) : V → ℂ :=
  quadraticHamiltonian d.pair (c.contraction μ) ∘ d.sectionMap

theorem hamiltonian_diff (μ : S) :
    DifferentiableAt ℝ (d.hamiltonian μ) (transition s (q s y)) :=
  ((quadraticHamiltonian_hasFDerivAt d.pair (c.contraction μ) (d.symmetric μ) _).restrictScalars ℝ
    |>.comp _ d.section_diff.hasFDerivAt).differentiableAt

theorem hamiltonian_fderiv (μ : S) :
    ∀ v, fderiv ℝ (d.hamiltonian μ) (transition s (q s y)) v =
      hamiltonianForm c.A.toLinearMap c.B.toLinearMap (c.comparison (field s μ (q s y))) v :=
  hamiltonianForm_of_section d.pair (c.contraction μ) (d.symmetric μ) d.sectionMap _
    c.A.toLinearMap c.B.toLinearMap _ d.section_diff (by rw [d.section_at]; exact d.form μ)

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] in
theorem energy_real (μ : S) : energyRate energy s μ =ᶠ[𝓝 (transition s (q s y))]
    fun z => 4 * (d.hamiltonian μ z).re := by
  have h := d.section_diff.continuousAt
  rw [ContinuousAt, d.section_at] at h
  filter_upwards [h.eventually (d.firstVariation μ), d.section_right] with z hz hright
  change transition s (q s (d.sectionMap z)) = z at hright
  change energyRate energy s μ (transition s (q s (d.sectionMap z))) = _ at hz
  rw [hright] at hz
  exact hz

omit [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K] in
theorem energy_imaginary (μ : S) : energyRate energy s (I • μ)
    =ᶠ[𝓝 (transition s (q s y))] fun z => -4 * (d.hamiltonian μ z).im := by
  filter_upwards [d.energy_real (I • μ)] with z hz
  rw [hz]
  change 4 * (quadraticHamiltonian d.pair (c.contraction (I • μ)) (d.sectionMap z)).re =
    -4 * (quadraticHamiltonian d.pair (c.contraction μ) (d.sectionMap z)).im
  rw [d.contraction_complex, quadraticHamiltonian_smul, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- The semisimple reconstruction chart obtained from the normalized
quadratic Hamiltonian and a single first-variation identity. -/
def reconstructionChart : SmoothChartAt energy q transition field Z s y where
  toSmoothChartGeometryAt := c
  hamiltonian := d.hamiltonian
  hamiltonian_smooth := d.hamiltonian_diff
  ctw_hamiltonian := d.hamiltonian_fderiv
  ctw_energy_re := d.energy_real
  ctw_energy_im := d.energy_imaginary

theorem reconstruction : d.reconstructionChart.Reconstruction :=
  d.reconstructionChart.reconstruction

/-- The actual flat configuration map has a local section once its
continuous linear right inverse on harmonic representatives is supplied. -/
def ofSplitDerivative [IsScalarTower ℝ ℂ W] [CompleteSpace V]
    (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (contraction_complex : ∀ μ, c.contraction (I • μ) = I • c.contraction μ)
    (symmetric : ∀ μ a b, pair a (c.contraction μ b) = pair b (c.contraction μ a))
    (L : V →L[ℝ] H × K)
    (right : c.comparison.toContinuousLinearMap.comp ((fderiv ℂ (q s) y).restrictScalars ℝ |>.comp L) =
      ContinuousLinearMap.id ℝ V)
    (form : ∀ μ v, configurationSymplectic pair (configurationField (c.contraction μ) y) (L v) =
      hamiltonianForm c.A.toLinearMap c.B.toLinearMap (c.comparison (field s μ (q s y))) v)
    (firstVariation : ∀ μ, energyRate energy s μ ∘ (transition s ∘ q s)
      =ᶠ[𝓝 y] fun z => 4 * (quadraticHamiltonian pair (c.contraction μ) z).re) :
    QuadraticHamiltonianData c := by
  have htransition : ContDiffAt ℝ 2 (transition s) (q s y) :=
    c.transition_smooth.comp (q s y) (contDiffAt_const.prodMk contDiffAt_id)
  have ht := htransition.hasStrictFDerivAt c.vertical_derivative (by norm_num)
  have hq := (c.quotient_smooth.hasStrictFDerivAt_fderiv (by norm_num)).restrictScalars ℝ
  have hr := ht.comp y hq
  have split := exists_section_of_strictFDeriv (transition s ∘ q s) y _ L hr
    (by simpa only [ContinuousLinearMap.comp_assoc] using right)
  let σ := Classical.choose split
  have hσ := Classical.choose_spec split
  exact {
    pair := pair
    contraction_complex := contraction_complex
    symmetric := symmetric
    sectionMap := σ
    section_at := hσ.1
    section_diff := hσ.2.1.differentiableAt
    section_right := hσ.2.2
    form := by
      have derivative : fderiv ℝ σ (transition s (q s y)) = L := hσ.2.1.fderiv
      rw [derivative]
      exact form
    firstVariation := firstVariation }

end QuadraticHamiltonianData

end Reconstruction

section HarmonicReconstruction

variable [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
variable {S V W Z : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K]
  [AddCommGroup Z] [Module ℂ Z]
variable {energy : S × V → ℝ} {q : S → H × K → W} {transition : S → W → V}
  {field : S → S → W → W} {s : S} {y : H × K}
  (c : SmoothChartGeometryAt energy q transition field Z s y)

/-- Derivative of the quotient map followed by the actual flat chart change. -/
def flatConfigurationDerivative : H × K →L[ℝ] V :=
  c.comparison.toContinuousLinearMap.comp ((fderiv ℂ (q s) y).restrictScalars ℝ)

/-- The harmonic model of the tangent and metric at the chosen smooth
point. These are inputs from the geometric construction of the quotient. -/
structure HarmonicRepresentativeData where
  lift : V →L[ℝ] H × K
  right : (flatConfigurationDerivative c).comp lift = ContinuousLinearMap.id ℝ V
  metric : ∀ u v, @inner ℝ V _ u v = configurationRealInner (lift u) (lift v)
  orthogonal : ∀ w, flatConfigurationDerivative c w = 0 →
    ∀ v, configurationRealInner w (lift v) = 0
  lift_A : ∀ v, lift (c.A v) = harmonicJ c.adjoint (lift v)
  lift_B : ∀ v, lift (c.B v) = I • lift v

variable {c}

/-- On the smooth quotient, the Hamiltonian and both mixed variations
follow from the harmonic representative model and the first variation
for the real energy on configurations. -/
def QuadraticHamiltonianData.ofHarmonicRepresentatives [CompleteSpace V]
    (m : HarmonicRepresentativeData c)
    (pair : K →L[ℂ] H →L[ℂ] ℂ)
    (contraction_complex : ∀ μ, c.contraction (I • μ) = I • c.contraction μ)
    (symmetric : ∀ μ a b, pair a (c.contraction μ b) = pair b (c.contraction μ a))
    (compatible : ∀ h k, I * pair k h = starRingEnd ℂ (@inner ℂ H _ h (c.adjoint.symm k)))
    (firstVariation : ∀ μ, energyRate energy s μ ∘ (transition s ∘ q s)
      =ᶠ[𝓝 y] fun z => 4 * (quadraticHamiltonian pair (c.contraction μ) z).re) :
    QuadraticHamiltonianData c := by
  have squareB (v : V) : c.B (c.B v) = -v := by
    obtain ⟨w,rfl⟩ := c.comparison.surjective v
    rw [c.B_on_chart, c.B_on_chart, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  refine ofSplitDerivative pair contraction_complex symmetric m.lift
    (by simpa only [flatConfigurationDerivative, ContinuousLinearMap.comp_assoc] using m.right)
    ?_ firstVariation
  intro μ v
  have hθ : flatConfigurationDerivative c (configurationField (c.contraction μ) y) =
      c.comparison (field s μ (q s y)) := by
    change c.comparison (fderiv ℂ (q s) y (configurationField (c.contraction μ) y)) = _
    rw [(c.field_descends μ).eq_of_nhds]
    rfl
  rw [← hθ]
  exact configurationSymplectic_harmonic pair c.adjoint (flatConfigurationDerivative c) m.lift c.A c.B
    (fun u => congrArg (fun T : V →L[ℝ] V => T u) m.right) m.metric m.orthogonal m.lift_A m.lift_B
    c.A_square squareB c.anticommute c.A_orthogonal c.B_orthogonal compatible _ v

end HarmonicReconstruction

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
