import ComplexFiberBundle.Geometry.ChernConnections.ChernVerticalForm
import ComplexFiberBundle.Geometry.ChernConnections.ChernEvaluationSmooth
import ComplexFiberBundle.Geometry.DolbeaultOperators.GlobalDolbeaultOperator

/-! # The Chern lift from smooth Dolbeault coefficients -/

noncomputable section

open Complex
open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0) {f : X → S}
  (A : TangentUnitaryAtlas (E := E) (B := B) direct ι f)
  (Ω : VerticalForm (E := E) (B := B) f) (form : V → V →L[ℝ] V →L[ℝ] ℝ)

/-- Proposition 4.12 in the unitary product atlas. Smooth evaluation
of the Dolbeault coefficients on each chart suffices. The finite frame
for their real and imaginary parts is constructed within the proof. -/
theorem TangentUnitaryAtlas.chern_of_joint_evaluation
    [FiniteDimensional ℝ K] [FiniteDimensional ℂ V]
    (unitary : A.IsUnitaryFor direct Ω form)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (eval : ∀ i, ContDiffOn ℝ ∞
      (fun t : (B × V) × B => (A.coeff i).field t.1.1 (toConj t.2) t.1.2)
      ((A.charts i).chart.target ×ˢ Set.univ))
    (hform : ∀ z, DifferentiableAt ℝ form z)
    (infinitesimal : ∀ a : K, ∀ z u v, UnitaryProduct.lieDerivative form a.val z u v = 0) :
    A.ChernLiftConditions direct Ω := by
  apply A.chern_in_unitary_frames direct Ω form
    (fun i => SmoothFrameCoefficients.of_joint_evaluation direct
      (A.charts i).chart.open_target hol (eval i)) unitary hol
  · intro z u v
    exact ((hform z).clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  · intro a ha
    exact infinitesimal ⟨a,ha⟩

section GlobalOperator

universe v

variable {H T : X → Type v} [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
  [∀ x, AddCommGroup (T x)] [∀ x, Module ℂ (T x)]
  {df : ∀ x, H x →ₗ[ℂ] T x}
  {F : RelativeFrames (E := H) (B := T) df (B × V) B V ι}
  (sameChart : ∀ i : ι, F.chart i = (A.charts i).chart)
  {d : ∀ x, DolbeaultOperator (df x)}

include sameChart

/-- If the local operators are the coordinates of one smooth global
quotient splitting, the evaluated differences from the product
Dolbeault operators are jointly smooth. -/
theorem TangentUnitaryAtlas.joint_evaluation_of_smooth_operator
    (smooth : F.OperatorSmooth d)
    (rep : ∀ i (x : (F.chart i).source) (b : T x.val),
      (F.tangent i x (((d x.val).val (toConj b)).1)).2 =
        (A.coeff i).field (F.chart i x.val).1 (toConj (F.base i x b))
          (F.chart i x.val).2) (i : ι) :
    ContDiffOn ℝ ∞ (fun t : (B × V) × B => (A.coeff i).field t.1.1 (toConj t.2) t.1.2)
      ((A.charts i).chart.target ×ˢ Set.univ) := by
  rw [← sameChart i]
  obtain ⟨g,hg,eq⟩ := smooth i
  apply (contDiff_snd.comp_contDiffOn hg).congr
  intro z hz
  let x : (F.chart i).source := ⟨(F.chart i).symm z.1, (F.chart i).map_target hz.1⟩
  let b := (F.base i x).symm z.2
  have hp : F.chart i x.val = z.1 := (F.chart i).right_inv hz.1
  have hb : F.base i x b = z.2 := (F.base i x).apply_symm_apply z.2
  have h := (rep i x b).symm.trans (congrArg Prod.snd (eq x b))
  rw [hp,hb] at h
  exact h

/-- Chern construction for a smooth prescribed quotient operator in
compatible unitary charts. The chart representation supplies the
coefficient even when its smooth frame is not given. -/
theorem TangentUnitaryAtlas.chern_of_smooth_operator
    [FiniteDimensional ℝ K] [FiniteDimensional ℂ V]
    (unitary : A.IsUnitaryFor direct Ω form)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (smooth : F.OperatorSmooth d)
    (rep : ∀ i (x : (F.chart i).source) (b : T x.val),
      (F.tangent i x (((d x.val).val (toConj b)).1)).2 =
        (A.coeff i).field (F.chart i x.val).1 (toConj (F.base i x b))
          (F.chart i x.val).2)
    (hform : ∀ z, DifferentiableAt ℝ form z)
    (infinitesimal : ∀ a : K, ∀ z u v, UnitaryProduct.lieDerivative form a.val z u v = 0) :
    A.ChernLiftConditions direct Ω :=
  A.chern_of_joint_evaluation direct Ω form unitary hol
    (A.joint_evaluation_of_smooth_operator direct sameChart smooth rep) hform infinitesimal

end GlobalOperator

end NonlinearHodge.PaperGeometry.ChernConnection
