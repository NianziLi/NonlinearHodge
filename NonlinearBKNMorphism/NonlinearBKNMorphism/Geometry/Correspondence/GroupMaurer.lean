import NonlinearBKNMorphism.Geometry.Correspondence.GroupSlice

/-!
# The differential of the equivariant slice

A tangent vector to the left orbit of a matrix b is of the form
ρ(a) b. Equivariance identifies the image of this vector both in
ambient coordinates and in the exponential chart after right translation
to the group identity.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearBKNMorphism.Dolbeault NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.ClassicalBundles.Principal Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate

variable (G : ReductiveGroup)

private theorem orbit_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {b : Square G.n} {ψ : Square G.n → F} (hψ : DifferentiableAt ℂ ψ b)
    {D : G.Lie →L[ℂ] F}
    (hd : HasFDerivAt (fun t => ψ (G.matrixRep (G.matrixExp t) * b)) D 0)
    (a : G.Lie) : fderiv ℂ ψ b (G.lieRep a * b) = D a := by
  let m : Square G.n →L[ℂ] Square G.n :=
    (LinearMap.mulRight ℂ b).toContinuousLinearMap
  let c := fun t => G.matrixRep (G.matrixExp t) * b
  have hc : HasFDerivAt c (m.comp G.lieRep) 0 :=
    m.hasFDerivAt.comp 0 G.matrixRep_exp_deriv
  have h₀ : c 0 = b := by simp [c,G.matrixExp_zero,G.matrixRep_one]
  have hp : DifferentiableAt ℂ ψ (c 0) := by rwa [h₀]
  have eq := DFunLike.congr_fun ((hp.hasFDerivAt.comp 0 hc).unique hd) a
  change fderiv ℂ ψ (c 0) (G.lieRep a * b) = D a at eq
  rwa [h₀] at eq

variable {r : Square G.n → G.Lie} {b : Square G.n}
    (hr : DifferentiableAt ℂ r b)
    (he : ∀ᶠ v in 𝓝 0,
      G.matrixExp (r (G.matrixRep (G.matrixExp v) * b)) = G.matrixExp v * G.matrixExp (r b))

include hr he in
theorem group_slice_ambient (a : G.Lie) :
    fderiv ℂ (G.ambientExp ∘ r) b (G.lieRep a * b) =
      G.ambientMul a.val (G.ambientExp (r b)) := by
  have eq : (fun t => G.ambientExp (r (G.matrixRep (G.matrixExp t) * b))) =ᶠ[𝓝 0]
      (G.ambientMul.flip (G.ambientExp (r b))) ∘ G.ambientExp := by
    filter_upwards [he] with t ht
    unfold ambientExp
    rw [ht,G.embed_mul]
    rfl
  have hd := (G.ambientMul.flip (G.ambientExp (r b))).hasFDerivAt.comp 0 G.ambientExp_deriv
  exact G.orbit_deriv ((G.ambientExp_diff _).comp b hr) (hd.congr_of_eventuallyEq eq) a

include hr in
theorem group_slice_log_diff :
    DifferentiableAt ℂ
      (fun z => G.matrixChart 1 (G.matrixExp (r z) * (G.matrixExp (r b))⁻¹)) b := by
  let p := fun z => G.matrixExp (r z) * (G.matrixExp (r b))⁻¹
  have hp : p b ∈ (G.matrixChart 1).source := by
    unfold p
    rw [mul_inv_cancel]
    exact G.matrixChart_mem 1
  apply G.chart_differentiableAt 1 hp
  change DifferentiableAt ℂ (fun z => G.embed (G.matrixExp (r z) * (G.matrixExp (r b))⁻¹)) b
  simp only [G.embed_mul]
  exact (G.ambientMul.flip (G.embed (G.matrixExp (r b))⁻¹)).differentiableAt.comp b
    ((G.ambientExp_diff _).comp b hr)

include hr he in
theorem group_slice_log (a : G.Lie) :
    fderiv ℂ (fun z => G.matrixChart 1 (G.matrixExp (r z) * (G.matrixExp (r b))⁻¹)) b
      (G.lieRep a * b) = a := by
  have eq : (fun t => G.matrixChart 1
      (G.matrixExp (r (G.matrixRep (G.matrixExp t) * b)) * (G.matrixExp (r b))⁻¹)) =ᶠ[𝓝 0]
      id := by
    filter_upwards [he,G.logPatch.cod_open.eventually_mem G.logPatch.zero] with t ht hz
    rw [ht,mul_inv_cancel_right,G.matrixChart_read,inv_one,one_mul]
    exact G.logPatch.right t hz
  have hd : HasFDerivAt id (ContinuousLinearMap.id ℂ G.Lie) 0 := hasFDerivAt_id _
  exact G.orbit_deriv (G.group_slice_log_diff hr) (hd.congr_of_eventuallyEq eq) a

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
