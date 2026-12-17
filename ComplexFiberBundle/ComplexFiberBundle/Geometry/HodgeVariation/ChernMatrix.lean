import ComplexFiberBundle.Geometry.HodgeVariation.ChernRightVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGreen

noncomputable section
open Set Filter
open scoped ContDiff Topology ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G κ η Z : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {j : CurveAtlas S κ}

open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] {f : ℂ → G} {z : ℂ}
open ProductChart

private theorem smooth_conjugate {n : ℕ} (b : Z ≃ₗ[ℂ] Column n)
    {D : ℂ → Column n →L[ℝ] Column n} (hD : ContDiffAt ℝ ∞ D z) :
    ∃ A : ℂ → Z →L[ℝ] Z, ContDiffAt ℝ ∞ A z ∧
      ∀ x v, A x v = -b.symm (D x (b v)) := by
  let B := b.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  let C := b.symm.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨fun x => -(C.comp ((D x).comp B)),?_,fun _ _ => rfl⟩
  exact (contDiffAt_const.clm_comp (hD.clm_comp contDiffAt_const)).neg

omit [IsTopologicalGroup G] in
theorem smooth_chern_matrix (hg : ComplexSemisimple H e) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ {J : AdjointFrames j Z} (P : HiggsData J) (i : κ) (z : ℂ), z ∈ (j.e i).target →
      ∃ A : ℂ → Z →L[ℝ] Z, ContDiffAt ℝ ∞ A z ∧ ∀ x v, A x v = P.dag i x v := by
  let := hg.chartRing
  let := hg.chartAlgebra
  intro J P i z hz
  let R := reductionAtlas P
  obtain ⟨A,hA,he⟩ := smooth_conjugate R.frame (R.smooth i z hz)
  refine ⟨A,hA,fun x v => ?_⟩
  rw [he,← reductionAtlas_adj]
  rfl

omit [FiniteDimensional ℂ Z] in
theorem derivative_fixed_vector {A : ℂ → Z →L[ℝ] Z} {u v : ℂ → Z}
    (hA : DifferentiableAt ℝ A z) (hu : DifferentiableAt ℝ u z)
    (he : ∀ᶠ x in 𝓝 z, A x (u x) = v x) (d : ℂ) :
    fderiv ℝ (fun x => A x (u z)) z d =
      fderiv ℝ v z d - A z (fderiv ℝ u z d) := by
  have he' : (fun x => A x (u x)) =ᶠ[𝓝 z] v := he
  rw [← he'.fderiv_eq, (hA.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv,
    (hA.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (u z) z)).fderiv]
  simp

theorem chernCoefficient_smooth (hg : ComplexSemisimple H e) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ {J : AdjointFrames j Z} (P : HiggsData J) (c : κ → ℂ → G),
      (∀ i z, z ∈ (j.e i).target → Into H (c i) z) →
      ∀ i z, z ∈ (j.e i).target → ∀ l : Z →ₗ[ℂ] ℂ,
        ContDiffAt ℝ ∞ (fun w => l (chernCoefficient P H e c i w)) z := by
  let := hg.chartRing
  let := hg.chartAlgebra
  intro J P c hc i z hz l
  obtain ⟨A,hA,he⟩ := smooth_chern_matrix hg P i z hz
  have ho := rightOne_smooth hg (hc i z hz)
  have hb := rightBar_smooth hg (hc i z hz)
  have hf : ContDiffAt ℝ ∞ (fun x => -rightOne H e (c i) x - A x (rightBar H e (c i) x)) z :=
    ho.neg.sub (hA.clm_apply hb)
  have hl := (l.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt (n := ∞)
    (x := -rightOne H e (c i) z - A z (rightBar H e (c i) z))
  apply (hl.comp (f := fun x => -rightOne H e (c i) x - A x (rightBar H e (c i) x)) z hf).congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
  rw [chernCoefficient_on P H e c i w hw,Function.comp_apply,he]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
