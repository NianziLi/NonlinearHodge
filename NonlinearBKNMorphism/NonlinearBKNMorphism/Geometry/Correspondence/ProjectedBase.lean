import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionRoot

/-!
# Integration frames for a positive pushforward

The pushforward determines a family of pointwise frames compatible
with one fixed smooth volume. Its Jacobian factor cancels that of the
volume in every pair of overlapping charts. This construction applies
also when the base is a curve, where no positive root is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionTensor

open Coupling Graphs.Hamiltonian MeasureTheory FiberBlocks
open scoped Manifold ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [MeasurableSpace B]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {σ : Measure S} {τ : Measure B} {A : VolumeAtlas σ τ} (P : SubmersionTensor A)

def normalized (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    PositiveBivector A.basis (chartJ A i s) := by
  let L := P.raw i s hs
  refine ⟨fun j l => (A.patch i).jac s * L.D j l, L.square, ?_, ?_, ?_⟩
  · intro q
    simp only [mul_assoc, ← Finset.mul_sum, L.skew q, mul_neg]
  · intro q
    simp only [mul_assoc, ← Finset.mul_sum, L.invariant q]
  · intro c hc
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_pos ((A.patch i).positive s hs) (L.positive c hc)

variable [FiniteDimensional ℝ B]

local notation "N" => Module.finrank ℝ B / 2

def vector (s : S) (r : Fin N) : B :=
  let i := (A.covers s).choose
  let hi := (A.covers s).choose_spec
  (A.tangentCoords i s hi).symm ((P.normalized i s hi).unitary.frame r)

def mate (s : S) (r : Fin N) : B :=
  let i := (A.covers s).choose
  let hi := (A.covers s).choose_spec
  (A.tangentCoords i s hi).symm (chartJ A i s ((P.normalized i s hi).unitary.frame r))

theorem mate_eq (s : S) (r : Fin N) :
    P.mate s r = Complex.I • P.vector s r :=
  chartJ_inverse (A := A) _ s (A.covers s).choose_spec _

theorem span (s : S) :
    Submodule.span ℝ (Set.range (P.vector s) ∪ Set.range (P.mate s)) = ⊤ := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  let e : B ≃ₗ[ℝ] B := (A.tangentCoords i s hi).symm.toLinearEquiv
  have he := congrArg (Submodule.map e.toLinearMap) (P.normalized i s hi).unitary.spans
  rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.surjective] at he
  exact he

theorem complex_span (s : S) :
    (⊤ : Submodule ℂ B) ≤ Submodule.span ℂ (Set.range (P.vector s)) := by
  let W := Submodule.span ℂ (Set.range (P.vector s))
  have hu : (⊤ : Submodule ℝ B) ≤ W.restrictScalars ℝ := by
    rw [← P.span s, Submodule.span_le]
    rintro _ (⟨r,rfl⟩ | ⟨r,rfl⟩)
    · exact Submodule.subset_span ⟨r,rfl⟩
    · change P.mate s r ∈ W
      rw [P.mate_eq s r]
      exact W.smul_mem _ (Submodule.subset_span ⟨r,rfl⟩)
  exact fun x _ => hu (Submodule.mem_top (x := x))

def basis [FiniteDimensional ℂ B] (s : S) : Module.Basis (Fin N) ℂ B :=
  basisOfTopLeSpanOfCardEqFinrank (P.vector s) (P.complex_span s) (by
    rw [Fintype.card_fin, ← Module.finrank_mul_finrank ℝ ℂ B, Complex.finrank_real_complex]
    omega)

theorem basis_eq [FiniteDimensional ℂ B] (s : S) : ⇑(P.basis s) = P.vector s :=
  coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

variable (jac : A.JacobianLaw)

include jac in
theorem inverse_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (q : B →L[ℝ] B →L[ℝ] ℝ) :
    let t := A.baseChange i j s hi hj
    let u := (P.normalized i s hi).unitary.frame
    (A.patch j).jac s *
      (∑ a, ∑ b, P.D j a b ((A.patch j).chart s) * q (A.basis a) (A.basis b)) =
      ∑ r, (q (t (u r)) (t (chartJ A i s (u r))) - q (t (chartJ A i s (u r))) (t (u r))) := by
  intro t u
  simp only [← P.raw_coeff j s hj]
  rw [A.jac_baseChange jac i j s hi hj, mul_assoc, P.change i j s hi hj q]
  have h := (P.normalized i s hi).unitary_inverse
    (q.bilinearComp t.toContinuousLinearMap t.toContinuousLinearMap)
  simp only [normalized, mul_assoc, ← Finset.mul_sum] at h
  exact h

def balance (jac : A.JacobianLaw) : Balanced A N where
  D := P.D
  v i s r := Global.D B B (A.patch i).chart s (P.vector s r)
  w i s r := Global.D B B (A.patch i).chart s (P.mate s r)
  smooth i j l y hy := (P.smooth i j l y hy).of_le (by simp)
  closed := P.closed
  inverse j s hj q := P.inverse_change jac (A.covers s).choose j s (A.covers s).choose_spec hj q

theorem frameCharts [FiniteDimensional ℂ B] (reg : A.Regular) :
    FrameCharts (P.balance jac) P.basis where
  smooth := reg.inverse
  density := reg.jac
  first i s hi r := by
    rw [P.basis_eq s]
    exact (A.tangentCoords i s hi).symm_apply_apply (P.vector s r)
  second i s hi r := by
    rw [P.basis_eq s, ← P.mate_eq s r]
    exact (A.tangentCoords i s hi).symm_apply_apply (P.mate s r)

end NonlinearBKNMorphism.Bochner.SubmersionTensor
