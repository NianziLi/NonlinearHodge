import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault

/-! # Dolbeault differentiation with a holomorphic right factor -/

noncomputable section

set_option maxHeartbeats 2500000

namespace NonlinearHodge.PaperGeometry.LocalDolbeault

variable {M A B C : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedSpace ℂ M] [IsScalarTower ℝ ℂ M]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C] [IsScalarTower ℝ ℂ C]

/-- Composition of continuous linear maps differentiates only the smooth
left factor when the right factor is holomorphic. -/
theorem dbar_operator_comp {f : M → (B →L[ℂ] C)} {q : M → (A →L[ℂ] B)} {x : M}
    (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℂ q x) (v : M) :
    dbar (fun z => (f z).comp (q z)) x v = (dbar f x v).comp (q x) := by
  let g : (B →L[ℂ] C) × (A →L[ℂ] B) → (A →L[ℂ] C) :=
    fun pair => pair.1.comp pair.2
  have hg : IsBoundedBilinearMap ℂ g := isBoundedBilinearMap_comp
  have hp : DifferentiableAt ℝ (fun z => (f z, q z)) x := hf.prodMk (hq.restrictScalars ℝ)
  change dbar (g ∘ fun z => (f z, q z)) x v = _
  rw [dbar_holomorphic_comp (f := fun z : M => (f z, q z)) ((hg.hasFDerivAt (f x, q x)).differentiableAt) hp,
    (hg.hasFDerivAt (f x, q x)).fderiv, dbar_prodMk hf (hq.restrictScalars ℝ),
    dbar_eq_zero_of_differentiableAt hq, ContinuousLinearMap.zero_apply]
  change (f x).comp 0 + (dbar f x v).comp (q x) = _
  simp

end NonlinearHodge.PaperGeometry.LocalDolbeault
