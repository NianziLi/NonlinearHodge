import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuTraceSign
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixReductionForm
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFlowDifferentialEvolution

open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open scoped ComplexOrder

noncomputable section
open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ



local instance matrixTopologySP : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance matrixModuleSP : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule


variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] {x : E}
  {H R : E → HMat n}
  {g : E → E →L[ℝ] E →L[ℝ] ℝ}


theorem rotateFrame (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (hg : ∀ u v, g x (J u) (J v) = g x u v)
    {e : ι → E} (he : SpatialFrame g x e) :
    SpatialFrame g x (fun i => J (e i)) := by
  refine ⟨fun i => (hg _ _).trans (he.unit i),
    fun i j hij => (hg _ _).trans (he.orth i j hij),?_⟩
  intro u
  have hh := congrArg J (he.expand (-J u))
  rw [map_sum,map_neg J,hJ,neg_neg] at hh
  have hw (v : E) : g x (-J u) v = g x u (J v) := by
    rw [← hg (-J u) v,map_neg,hJ,neg_neg]
  simpa only [map_smul,hw] using hh

/-- Taking the real trace in the original frame and in its rotation
cancels the source Christoffel terms in complex coordinates. -/
theorem primitive (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (hg : ∀ u v, g x (J u) (J v) = g x u v)
    (Γ : E → E → E) (hΓ : ∀ u, Γ (J u) (J u) = -Γ u u)
    (B : E → E →L[ℝ] HMat n)
    (ht : ∀ e : ι → E, SpatialFrame g x e →
      (∑ i, (fderiv ℝ B x (e i) (e i) - B x (Γ (e i) (e i)))) = 0)
    {e : ι → E} (he : SpatialFrame g x e) :
    (∑ i, T J B x (e i) (J (e i))) = 0 := by
  have hi (u : E) : T J B x u (J u) = -(fderiv ℝ B x u u - B x (Γ u u)) -
      (fderiv ℝ B x (J u) (J u) - B x (Γ (J u) (J u))) := by
    simp only [T,U,hJ,hΓ,map_neg,br,mul_neg,neg_mul,sub_self,smul_zero]
    abel
  simp only [hi,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  have ht₁ := ht e he
  have ht₂ := ht _ (rotateFrame J hJ hg he)
  rw [Finset.sum_sub_distrib] at ht₁ ht₂
  rw [ht₁,ht₂,neg_zero,sub_zero]

/-- The local matrix Siu sign criterion. A positive Hermitian matrix
field with harmonic logarithmic derivative gives a nonpositive double
trace. At a point where the trace vanishes, all the mixed components
and both real components of the Higgs commutator vanish there. -/
theorem matrixSiuLocalSign
    (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (hg : ∀ u v, g x (J u) (J v) = g x u v)
    (Γ : E → E → E) (hΓ : ∀ u, Γ (J u) (J u) = -Γ u u)
    (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x)
    (hHR : ∀ᶠ y in 𝓝 x, H y * R y = 1) (hpos : ∀ᶠ y in 𝓝 x, (H y).PosDef)
    (ht : ∀ e : ι → E, SpatialFrame g x e →
      (∑ i, (fderiv ℝ (reductionForm H R) x (e i) (e i) -
        reductionForm H R x (Γ (e i) (e i)))) = 0)
    {e : ι → E} (he : SpatialFrame g x e) :
    let B := reductionForm H R
    let S := ∑ i, ∑ j, dC J B x (e i) (J (e i)) (e j) (J (e j))
    S ≤ 0 ∧ (S = 0 → ∀ u v, Vanishing J B x u v) := by
  let B := reductionForm H R
  have hmc : FlatAt B x := fun u v => reductionForm_mc hH hR hHR u v
  have hsa (u : E) : (B x u)ᴴ * H x = H x * B x u :=
    B_selfAdjoint hpos hHR.self_of_nhds (hH.differentiableAt (by simp)) u
  have hu (u v : E) : (U J B x u v)ᴴ * H x = H x * U J B x u v :=
    reductionForm_selfAdjoint hH hR hHR hpos u (J v)
  have hts (u v : E) : (T J B x u v)ᴴ * H x = H x * T J B x u v := by
    unfold T
    rw [Matrix.conjTranspose_sub,sub_mul,hu,hu,mul_sub]
  have hr : (R x).PosDef := by
    rw [← Matrix.inv_eq_right_inv hHR.self_of_nhds]
    exact hpos.self_of_nhds.inv
  exact siuSign J hJ (reductionForm_smooth hH hR) hmc hr hpos.self_of_nhds
    (mul_eq_one_comm.mp hHR.self_of_nhds) hsa hts e
    (fun u => ⟨fun i => g x u (e i),he.expand u⟩) (primitive J hJ hg Γ hΓ B ht he)

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
