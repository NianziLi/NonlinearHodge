import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinBeltramiBracket
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinManifoldOrbit

/-! # Holomorphicity and the local slice in a joint Beltrami chart -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open HitchinSlice Filter
open scoped ContDiff Manifold Topology

variable {H K Z F V M U Y P : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}
  {D : GaugeDeformationComplex (Z := Z) (F := F) adj} {C : JointDeformation D V M}
  {B : JointHolomorphicityModel C U Y}

/-- Bounded affine parameters for a joint chart. The shift acts on
one-forms by precomposition with the complex-antilinear tangent
operator. The actual Chern–Singer offset is recorded separately. -/
structure JointBeltramiChart (B : JointHolomorphicityModel C U Y) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℂ P] where
  connectionParameter : P →L[ℂ] U
  higgsParameter : P →L[ℂ] U
  shift : P →L[ℂ] U →L[ℂ] U
  offset : P → U

namespace JointBeltramiChart

variable (T : JointBeltramiChart B P)

def referenceHiggs (p : P) : U := B.oneForm (0, B.reference) + T.higgsParameter p

def higgs (p : P) : U := T.referenceHiggs p - T.shift p (T.referenceHiggs p)

/-- The holomorphicity equation with the actual Chern–Singer offset. -/
def equation (p : P) : Y := B.equation (T.offset p) (T.higgs p)

/-- The equivalent quadratic expression after cancelling the two
varying types in the bracket. -/
def polynomial (p : P) : Y :=
  B.exterior (T.higgs p) +
    B.bracket ((1 / (2 * Complex.I)) • T.connectionParameter p) (T.referenceHiggs p)

/-- The pointwise identifications used for the exterior bracket.
Faithfulness of evaluation on pairs of real tangent vectors makes
the local cancellation an identity in the residual space. -/
structure Evaluation (T : JointBeltramiChart B P) (X A : Type*)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] where
  form : U →ₗ[ℂ] (X → ℂ →L[ℝ] A)
  mixed : Y →ₗ[ℂ] (X → ℂ → ℂ → A)
  faithful : Function.Injective mixed
  bracket : A →ₗ[ℂ] A →ₗ[ℂ] A
  bracket_eval : ∀ a h x u v, mixed (B.bracket a h) x u v =
    exteriorBracketAt bracket (form a x) (form h x) u v
  adjoint : A →L[ℝ] A
  conjugateLinear : ∀ (z : ℂ) (a : A), adjoint (z • a) = star z • adjoint a
  parameter : P → X → ℂ
  connectionCoeff : P → X → A
  higgsCoeff : P → X → A
  agrees : ∀ᶠ p in 𝓝 (0 : P), ∀ x,
    beltramiDet (parameter p x) ≠ 0 ∧
    form (T.offset p) x =
      chernSingerOffset adjoint (curveConnectionInChart (parameter p x) (connectionCoeff p x)) ∧
    form (T.connectionParameter p) x = curveConnectionForm (connectionCoeff p x) ∧
    form (T.referenceHiggs p) x = curveHiggsForm (higgsCoeff p x) ∧
    form (T.shift p (T.referenceHiggs p)) x =
      (curveHiggsForm (higgsCoeff p x)).comp (beltramiAntilinear (parameter p x))

section Evaluation

variable {X A : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
  (e : Evaluation T X A)

include e in
/-- The determinant cancellation removes the inverse and the adjoint
from the exterior bracket in the chart equation. -/
theorem equation_eventuallyEq_polynomial : T.equation =ᶠ[𝓝 (0 : P)] T.polynomial := by
  filter_upwards [e.agrees] with p hp
  unfold equation polynomial JointHolomorphicityModel.equation
  congr 1
  apply e.faithful
  funext x u v
  obtain ⟨unit, offset, β, ref, hShift⟩ := hp x
  have h : e.form (T.higgs p) x = curveHiggsInChart (e.parameter p x) (e.higgsCoeff p x) := by
    simp only [higgs, map_sub, Pi.sub_apply, ref, hShift, curveHiggsInChart,
      ContinuousLinearMap.comp_sub]
    rfl
  rw [e.bracket_eval, e.bracket_eval, offset, h, map_smul, Pi.smul_apply, β, ref]
  rw [exteriorBracketAt_chernSinger_curveChart _ _ e.conjugateLinear _ unit]
  simp only [exteriorBracketAt, ContinuousLinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_sub]

end Evaluation

/-- The moves of both exterior-bracket factors are complex-linear
or bilinear in the affine parameters. -/
theorem polynomial_contDiff {n : WithTop ℕ∞} : ContDiff ℂ n T.polynomial := by
  have h : ContDiff ℂ n T.referenceHiggs := contDiff_const.add T.higgsParameter.contDiff
  have hφ : ContDiff ℂ n T.higgs := h.sub (T.shift.contDiff.clm_apply h)
  have hβ : ContDiff ℂ n (fun p => (1 / (2 * Complex.I)) • T.connectionParameter p) :=
    T.connectionParameter.contDiff.const_smul _
  exact (B.exterior.contDiff.comp hφ).add ((B.bracket.contDiff.comp hβ).clm_apply h)

section Holomorphic

variable {X A : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
  (e : Evaluation T X A)

include e in
/-- CTW Lemma 4.2 in the bounded chart, using the exact local
polynomial expression. -/
theorem equation_contDiffAt {n : WithTop ℕ∞} : ContDiffAt ℂ n T.equation 0 :=
  T.polynomial_contDiff.contDiffAt.congr_of_eventuallyEq (T.equation_eventuallyEq_polynomial e)

end Holomorphic

def linearization : P →L[ℂ] Y :=
  (B.exterior.comp (T.higgsParameter - T.shift.flip (B.oneForm (0, B.reference)))) +
    ((B.bracket.flip (B.oneForm (0, B.reference))).comp
      ((1 / (2 * Complex.I)) • T.connectionParameter))

theorem polynomial_hasFDerivAt : HasFDerivAt T.polynomial T.linearization 0 := by
  let ref := B.oneForm (0, B.reference)
  have h := (T.higgsParameter.hasFDerivAt (x := (0 : P))).const_add ref
  have hφ := h.sub ((T.shift.hasFDerivAt (x := (0 : P))).clm_apply h)
  have hExterior := B.exterior.hasFDerivAt.comp (0 : P) hφ
  have hβ := (((1 / (2 * Complex.I)) • T.connectionParameter).hasFDerivAt (x := (0 : P)))
  have hBracket := (B.bracket.hasFDerivAt.comp (0 : P) hβ).clm_apply h
  refine (hExterior.add hBracket).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply,
    map_zero, zero_add, add_zero, ContinuousLinearMap.zero_apply, linearization, ref]

/-- The complex derivative of the polynomial is the residual of
the joint deformation complex in the normalized coefficients. -/
theorem linearization_eq_jointResidual
    (coordinates : P →ₗ[ℂ] (H × K) × M)
    (connection_formula : ∀ p, T.connectionParameter p = B.oneForm ((coordinates p).1.1, 0))
    (higgs_formula : ∀ p, T.higgsParameter p = B.oneForm (0, (coordinates p).1.2))
    (shift_formula : ∀ p, -(T.shift p (B.oneForm (0, B.reference))) =
      B.oneForm (C.beltramiHiggs (coordinates p).2))
    (p : P) : T.linearization p = B.twoForm (C.residual (coordinates p)) := by
  have eq := B.jointResidual_eq (coordinates p).1.1 (coordinates p).1.2 (coordinates p).2
  rw [JointHolomorphicityModel.connectionVelocity, JointHolomorphicityModel.higgsVelocity] at eq
  rw [show ((coordinates p).1.1, adj (coordinates p).1.1) =
    ((coordinates p).1.1, 0) + (0, adj (coordinates p).1.1) by simp] at eq
  simp only [map_add, smul_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    B.pure_bracket, smul_zero, add_zero] at eq
  change B.exterior (T.higgsParameter p - T.shift p (B.oneForm (0, B.reference))) +
    B.bracket ((1 / (2 * Complex.I)) • T.connectionParameter p) (B.oneForm (0, B.reference)) = _
  rw [sub_eq_add_neg, shift_formula, higgs_formula, connection_formula, map_smul,
    ContinuousLinearMap.smul_apply, map_add]
  exact eq

section Slice

variable {G E X A : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [CompleteSpace Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]

/-- Apply the local Hilbert slice theorem to the joint equation.
The residual is holomorphic by the polynomial formula, and its
linear part supplies the normal derivative in the implicit graph. -/
theorem exists_jointSolutionProduct
    (chart : JointBeltramiChart B E) (e : chart.Evaluation X A)
    (complex : HilbertDeformation (𝕜 := ℂ) G E Y)
    (reference_solves : B.exterior (B.oneForm (0, B.reference)) = 0)
    (derivative_eq : complex.residual = chart.linearization)
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (act : G × E → E) (action_smooth : ContDiffAt ℂ n act 0)
    (action_derivative : HasFDerivAt act
      (complex.gauge.coprod (ContinuousLinearMap.id ℂ E)) 0)
    (invariant : ∀ᶠ p : G × (complex.Harmonic × complex.Normal) in 𝓝 0,
      chart.equation (act (p.1, complex.harmonicInclusion p.2.1 + (p.2.2 : E))) = 0 ↔
      chart.equation (complex.harmonicInclusion p.2.1 + (p.2.2 : E)) = 0)
    (identity : ∀ᶠ p : complex.Harmonic × complex.Normal in 𝓝 0,
      act (0, complex.harmonicInclusion p.1 + (p.2 : E)) = complex.harmonicInclusion p.1 + (p.2 : E)) :
    Nonempty (SolutionProduct n act (fun p => chart.equation p = 0) 0 complex.harmonicInclusion) := by
  let preSlice := complex.harmonicInclusion.coprod complex.Normal.subtypeL
  have atZero : chart.equation 0 = 0 := by
    rw [(chart.equation_eventuallyEq_polynomial e).self_of_nhds]
    simp [polynomial, higgs, referenceHiggs, reference_solves]
  have deriv : HasFDerivAt chart.equation complex.residual 0 := by
    rw [derivative_eq]
    exact chart.polynomial_hasFDerivAt.congr_of_eventuallyEq (chart.equation_eventuallyEq_polynomial e)
  exact complex.exists_solution_product_of_operators hn act preSlice chart.equation 0
    (map_zero preSlice) atZero (chart.equation_contDiffAt e) deriv preSlice.contDiff.contDiffAt
    preSlice.hasFDerivAt action_smooth action_derivative invariant identity

/-- At a regularly stable point the bounded equation chart provides
a complex chart of the actual orbit quotient, given compatibility of
the solution and action germs and the proper free action there. -/
theorem exists_jointOrbitChart
    {Config Q : Type*} [TopologicalSpace Config] [ChartedSpace E Config]
    [Group Q] [TopologicalSpace Q] {solution : Config → Prop}
    [MulAction Q (Subtype solution)] [ProperSMul Q (Subtype solution)]
    {n : WithTop ℕ∞} [IsManifold 𝓘(ℂ,E) n Config] (hn : 1 ≤ n) (hn' : n ≠ ∞)
    (x : Subtype solution)
    (coordinate : OpenPartialHomeomorph Config E)
    (coordinate_mem : coordinate ∈ IsManifold.maximalAtlas 𝓘(ℂ,E) n Config)
    (source : x.val ∈ coordinate.source) (center : coordinate x.val = 0)
    (chart : JointBeltramiChart B E) (e : chart.Evaluation X A)
    (complex : HilbertDeformation (𝕜 := ℂ) G E Y)
    (reference_solves : B.exterior (B.oneForm (0, B.reference)) = 0)
    (derivative_eq : complex.residual = chart.linearization)
    (act : G × E → E) (action_smooth : ContDiffAt ℂ n act 0)
    (action_derivative : HasFDerivAt act
      (complex.gauge.coprod (ContinuousLinearMap.id ℂ E)) 0)
    (invariant : ∀ᶠ p : G × (complex.Harmonic × complex.Normal) in 𝓝 0,
      chart.equation (act (p.1, complex.harmonicInclusion p.2.1 + (p.2.2 : E))) = 0 ↔
      chart.equation (complex.harmonicInclusion p.2.1 + (p.2.2 : E)) = 0)
    (identity : ∀ᶠ p : complex.Harmonic × complex.Normal in 𝓝 0,
      act (0, complex.harmonicInclusion p.1 + (p.2 : E)) = complex.harmonicInclusion p.1 + (p.2 : E))
    (ambientAction : G × Config → Config)
    (solution_chart : ∀ᶠ z in 𝓝 (0 : E), chart.equation z = 0 ↔ solution (coordinate.symm z))
    (action_chart : ∀ᶠ p in 𝓝 (0 : G × E),
      coordinate.symm (act p) = ambientAction (p.1, coordinate.symm p.2))
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0) (ambient_identity : ∀ z, ambientAction (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = ambientAction (a,z.val))
    (freeAt : ∀ g : Q, g • x = x → g = 1) :
    ∃ R : ManifoldOrbitChart (E := E) n Q solution complex.Harmonic,
      orbitMk (G := Q) x ∈ R.chart.source := by
  obtain ⟨P₀⟩ := chart.exists_jointSolutionProduct e complex reference_solves derivative_eq
    hn act action_smooth action_derivative invariant identity
  have P₁ : SolutionProduct n act (fun z => chart.equation z = 0) (coordinate x.val)
      complex.harmonicInclusion := center.symm ▸ P₀
  have origin : act (0,0) = 0 := by simpa using identity.self_of_nhds
  obtain ⟨product,sectionHol,labelHol⟩ := P₁.exists_manifold_product_germ_of_chart
    (ambientAction := ambientAction) coordinate coordinate_mem source hn'
    (by simpa only [center] using solution_chart) (by simpa only [center] using! action_chart)
    (by simpa only [center] using! action_smooth.continuousAt) (by simpa only [center] using origin)
  exact product.exists_manifold_orbit_chart x.property sectionHol labelHol
    groupChart one_mem chart_one ambient_identity compatible freeAt

end Slice

end JointBeltramiChart

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
