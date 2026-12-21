import NonlinearBKNMorphism.Analysis.Integration.BalancedSmooth
import NonlinearBKNMorphism.Analysis.Integration.JacobianChange
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# A single frame for the balanced pushforward in Remark 5.36

Choose a unitary frame in one base chart at each point, using the
given reference volume. Pull the frame back to the tangent space and
take its coordinates in every chart. The bivector density transforms
by congruence divided by the absolute Jacobian. The change of the
reference density cancels this factor. The integrated closed columns
therefore represent the transported pairs in every chart.

The argument works for any reference volume atlas with the stated
coordinate Jacobians, including a volume obtained after normalization.
No regularity of the chosen pointwise frame is used.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling Graphs.Hamiltonian MeasureTheory
open scoped Manifold ContDiff

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


namespace VolumeAtlas

variable (A : VolumeAtlas σ τ)

/-- Jacobian law in the form furnished by `VolumeAtlas.jac_change`. -/
def JacobianLaw : Prop :=
  ∀ i j s, s ∈ (A.patch i).chart.source → s ∈ (A.patch j).chart.source →
    (A.patch j).jac s = (A.patch i).jac s *
      |(fderiv ℝ ((A.patch j).chart ∘ (A.patch i).chart.symm) ((A.patch i).chart s)).det|

theorem jacobianLaw_of_continuous [BorelSpace B] [FiniteDimensional ℝ B] [τ.IsAddHaarMeasure]
    (density : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (transition : ∀ i j, ContDiffOn ℝ 1 ((A.patch j).chart ∘ (A.patch i).chart.symm)
      ((A.patch i).chart.symm.trans (A.patch j).chart).source) :
    A.JacobianLaw :=
  A.jac_change density transition

theorem baseChange_eq (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    (A.baseChange i j s hi hj).toContinuousLinearMap =
      fderiv ℝ ((A.patch j).chart ∘ (A.patch i).chart.symm) ((A.patch i).chart s) := by
  let p := (A.patch i).chart
  let q := (A.patch j).chart
  have hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) q (p.symm (p s)) := by
    rw [p.left_inv hi]
    exact A.chart_diff j s hj
  have e := mfderiv_comp (p s) hd (A.inverse_diff i _ (p.map_source hi))
  rw [mfderiv_eq_fderiv] at e
  ext u
  have h : fderiv ℝ (q ∘ p.symm) (p s) u =
      Global.D B B q (p.symm (p s)) (Global.D B B p.symm (p s) u) :=
    DFunLike.congr_fun e u
  rw [p.left_inv hi] at h
  exact h.symm

theorem jac_baseChange (jac : A.JacobianLaw) (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    (A.patch j).jac s = (A.patch i).jac s * A.baseAbsDet (A.baseChange i j s hi hj) := by
  rw [jac i j s hi hj, baseAbsDet, PositiveBivector.change, LinearMap.det_toMatrix,
    A.baseChange_eq i j s hi hj]

end VolumeAtlas

namespace FiberBlocks.ComplexProjection

variable {P : FiberBlocks g A C π} (D : P.ComplexProjection)
    [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] [Nonempty F]
    [FiniteDimensional ℝ B]

local notation "N" => Module.finrank ℝ B / 2

/-- At each point use one chart to choose the normalized frame. -/
def coherentVector (s : S) (r : Fin N) : B :=
  let i := (A.covers s).choose
  let hi := (A.covers s).choose_spec
  (A.tangentCoords i s hi).symm ((D.normalized i s hi).unitary.frame r)

def coherentMate (s : S) (r : Fin N) : B :=
  let i := (A.covers s).choose
  let hi := (A.covers s).choose_spec
  (A.tangentCoords i s hi).symm (D.J i s ((D.normalized i s hi).unitary.frame r))

variable (O : P.Transitions) (jac : A.JacobianLaw)

include O jac in
/-- Cancellation of the two density factors on a chart overlap. -/
theorem transported_inverse (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (q : B →L[ℝ] B →L[ℝ] ℝ) :
    let t := A.baseChange i j s hi hj
    let u := (D.normalized i s hi).unitary.frame
    (A.patch j).jac s *
      (∑ a, ∑ b, P.push j a b ((A.patch j).chart s) * q (A.basis a) (A.basis b)) =
      ∑ r, (q (t (u r)) (t (D.J i s (u r))) - q (t (D.J i s (u r))) (t (u r))) := by
  intro t u
  have hp := (O i j s hi hj).push q
  rw [A.jac_baseChange jac i j s hi hj, mul_assoc, hp]
  have h := (D.normalized i s hi).unitary_inverse
    (q.bilinearComp t.toContinuousLinearMap t.toContinuousLinearMap)
  simp only [normalized, mul_assoc, ← Finset.mul_sum] at h
  exact h

/-- The coordinate representative of one frame over the entire base.
Its matrix is still the integral of the source horizontal block. -/
def coherentBalance (O : P.Transitions) (jac : A.JacobianLaw) : Balanced A N where
  D := P.push
  v j s r := Global.D B B (A.patch j).chart s (D.coherentVector s r)
  w j s r := Global.D B B (A.patch j).chart s (D.coherentMate s r)
  smooth := P.smooth
  closed := P.closed
  inverse j s hj q :=
    D.transported_inverse O jac (A.covers s).choose j s (A.covers s).choose_spec hj q

theorem coherent_first (j : Fin A.count) (s : S) (hj : s ∈ (A.patch j).chart.source)
    (r : Fin N) :
    Global.D B B (A.patch j).chart.symm ((A.patch j).chart s)
      ((D.coherentBalance O jac).v j s r) = D.coherentVector s r :=
  (A.tangentCoords j s hj).symm_apply_apply (D.coherentVector s r)

theorem coherent_second (j : Fin A.count) (s : S) (hj : s ∈ (A.patch j).chart.source)
    (r : Fin N) :
    Global.D B B (A.patch j).chart.symm ((A.patch j).chart s)
      ((D.coherentBalance O jac).w j s r) = D.coherentMate s r :=
  (A.tangentCoords j s hj).symm_apply_apply (D.coherentMate s r)

theorem coherent_pair (j : Fin A.count) (s : S) (hj : s ∈ (A.patch j).chart.source)
    (r : Fin N) :
    (D.coherentBalance O jac).w j s r = D.J j s ((D.coherentBalance O jac).v j s r) :=
  (O (A.covers s).choose j s (A.covers s).choose_spec hj).complex D
    ((D.normalized _ s (A.covers s).choose_spec).unitary.frame r)

theorem coherent_spans (s : S) :
    Submodule.span ℝ (Set.range (D.coherentVector s) ∪ Set.range (D.coherentMate s)) = ⊤ := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  let e : B ≃ₗ[ℝ] B := (A.tangentCoords i s hi).symm.toLinearEquiv
  have he := congrArg (Submodule.map e.toLinearMap) (D.normalized i s hi).unitary.spans
  rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.surjective] at he
  exact he

include O jac in
/-- The normalized tensor with respect to the reference volume has
the ordinary transformation law of a bivector. -/
theorem normalized_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    let M := PositiveBivector.change A.basis (A.baseChange i j s hi hj)
    (D.normalized j s hj).matrix = M * (D.normalized i s hi).matrix * M.transpose := by
  let t := A.baseChange i j s hi hj
  rw [← one_smul ℝ (D.normalized j s hj).matrix]
  apply PositiveBivector.matrix_change
  intro q
  simp only [one_mul, normalized, mul_assoc, ← Finset.mul_sum]
  rw [A.jac_baseChange jac i j s hi hj, mul_assoc, (O i j s hi hj).push q]
  rfl

include O jac in
/-- Transport preserves the Hermitian form recovered using the given
reference volume, in every complex dimension. -/
theorem normalized_metric_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) (u v : B) :
    let t := A.baseChange i j s hi hj
    (D.normalized j s hj).metric.form (t u) (t v) =
      (D.normalized i s hi).metric.form u v := by
  intro t
  let M := PositiveBivector.change A.basis t
  let R := D.normalized i s hi
  let Q := D.normalized j s hj
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (A.baseAbsDet_pos t))
  have he : Q.matrix = M * R.matrix * M.transpose :=
    D.normalized_change O jac i j s hi hj
  have hf : M.transpose * Q.fundamental * M = R.fundamental := by
    apply Matrix.transpose_injective
    have h : M * (R.matrix * (M.transpose * Q.fundamental * M).transpose) =
        M * (R.matrix * R.fundamental.transpose) := by
      rw [R.matrix_mul_fundamental, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he,
        ← Matrix.mul_assoc, Q.matrix_mul_fundamental, Matrix.one_mul, Matrix.mul_one]
    have e := congrArg (M⁻¹ * ·) h
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul] at e
    have hR := isUnit_iff_ne_zero.mpr R.det_positive.ne'
    have e' := congrArg (R.matrix⁻¹ * ·) e
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul] at e'
  have him := R.imaginary_change Q t.toContinuousLinearMap hf
  apply Complex.ext
  · have h := him u (D.J i s v)
    change (Q.metric.form (t u) (t (D.J i s v))).im =
      (R.metric.form u ((D.J i s).toLinearMap v)).im at h
    rw [(O i j s hi hj).complex D v] at h
    change (Q.metric.form (t u) ((D.J j s).toLinearMap (t v))).im = _ at h
    rwa [Q.metric.linear_I, R.metric.linear_I, Complex.I_mul_im, Complex.I_mul_im] at h
  · exact him u v

theorem coherent_unitary (j : Fin A.count) (s : S) (hj : s ∈ (A.patch j).chart.source)
    (r l : Fin N) :
    (D.normalized j s hj).metric.form ((D.coherentBalance O jac).v j s r)
      ((D.coherentBalance O jac).v j s l) = if r = l then 1 else 0 := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  let e := (D.normalized i s hi).unitary
  exact (D.normalized_metric_change O jac i j s hi hj (e.frame r) (e.frame l)).trans
    (e.unitary _ _)

variable [NormedSpace ℂ B]

/-- The actual tangent map of the inverse chart intertwines the local
complex structure with the canonical complex scalar multiplication. -/
def InverseComplex : Prop :=
  ∀ i s, s ∈ (A.patch i).chart.source → ∀ u,
    Global.D B B (A.patch i).chart.symm ((A.patch i).chart s) (D.J i s u) =
      Complex.I • Global.D B B (A.patch i).chart.symm ((A.patch i).chart s) u

omit [BorelSpace V] [Measure.IsAddHaarMeasure dV] [FiniteDimensional ℝ V] [Nonempty F]
    [FiniteDimensional ℝ B] in
theorem inverseComplex_of_standard
    (standard : ∀ i s, s ∈ (A.patch i).chart.source → ∀ u, D.J i s u = Complex.I • u)
    (linear : ∀ i s, s ∈ (A.patch i).chart.source → ∀ u,
      Global.D B B (A.patch i).chart.symm ((A.patch i).chart s) (Complex.I • u) =
        Complex.I • Global.D B B (A.patch i).chart.symm ((A.patch i).chart s) u) :
    D.InverseComplex := by
  intro i s hi u
  rw [standard i s hi, linear i s hi]

variable (hI : D.InverseComplex)

include hI in
theorem coherentMate_eq (s : S) (r : Fin N) :
    D.coherentMate s r = Complex.I • D.coherentVector s r :=
  hI _ s (A.covers s).choose_spec ((D.normalized _ s (A.covers s).choose_spec).unitary.frame r)

variable [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]

omit [FiniteDimensional ℂ B] in
include hI in
theorem coherent_complex_span (s : S) :
    (⊤ : Submodule ℂ B) ≤ Submodule.span ℂ (Set.range (D.coherentVector s)) := by
  let W := Submodule.span ℂ (Set.range (D.coherentVector s))
  have hu : (⊤ : Submodule ℝ B) ≤ W.restrictScalars ℝ := by
    rw [← D.coherent_spans s, Submodule.span_le]
    rintro _ (⟨r,rfl⟩ | ⟨r,rfl⟩)
    · exact Submodule.subset_span ⟨r,rfl⟩
    · change D.coherentMate s r ∈ W
      rw [D.coherentMate_eq hI s r]
      exact W.smul_mem _ (Submodule.subset_span ⟨r,rfl⟩)
  exact fun x _ => hu (Submodule.mem_top (x := x))

/-- One basis of the complex tangent space at each point. -/
def coherentBasis (hI : D.InverseComplex) (s : S) : Module.Basis (Fin N) ℂ B :=
  basisOfTopLeSpanOfCardEqFinrank (D.coherentVector s) (D.coherent_complex_span hI s) (by
    rw [Fintype.card_fin, ← Module.finrank_mul_finrank ℝ ℂ B, Complex.finrank_real_complex]
    omega)

theorem coherentBasis_eq (s : S) : ⇑(D.coherentBasis hI s) = D.coherentVector s :=
  coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

/-- The bases used in the degree formula have the same coordinates as
the balanced frame in every volume chart. -/
theorem coherentFrameCharts
    (smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart.symm
      (A.patch i).chart.target)
    (density : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source) :
    FrameCharts (D.coherentBalance O jac) (D.coherentBasis hI) where
  smooth := smooth
  density := density
  first i s hi r := by rw [D.coherent_first O jac i s hi r, D.coherentBasis_eq hI s]
  second i s hi r := by
    rw [D.coherent_second O jac i s hi r, D.coherentMate_eq hI s r, D.coherentBasis_eq hI s]

end FiberBlocks.ComplexProjection
end NonlinearBKNMorphism.Bochner
