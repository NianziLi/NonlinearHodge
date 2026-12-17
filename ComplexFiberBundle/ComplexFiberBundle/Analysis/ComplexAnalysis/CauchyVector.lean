import ComplexFiberBundle.Analysis.ComplexAnalysis.CauchyLocal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local Dolbeault primitives in a finite holomorphic frame on a curve -/

noncomputable section
namespace NonlinearHodge.PaperGeometry.CauchyTransform

open Set
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]

/-- Every smooth vector-valued (0,1)-form on an open set in the complex
plane has a smooth local primitive. The function g is its coefficient on 1.
All antiholomorphic directions are recovered by conjugate linearity. -/
theorem exists_vector_primitive {O : Set ℂ} (openO : IsOpen O) (g : ℂ → F)
    (hg : ContDiffOn ℝ ∞ g O) {x : ℂ} (hx : x ∈ O) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ∃ u : ℂ → F,
      ContDiff ℝ ∞ u ∧ ∀ z ∈ U, ∀ w : ℂ, LocalDolbeault.dbar u z w = (starRingEnd ℂ w) • g z := by
  classical
  let I := Fin (Module.finrank ℂ F)
  let e : F ≃L[ℂ] (I → ℂ) := (Module.finBasis ℂ F).equivFunL
  let ev (i : I) := (ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).comp e.toContinuousLinearMap
  have hc (i : I) : ContDiffOn ℝ ∞ (ev i ∘ g) O :=
    ((ev i).restrictScalars ℝ).contDiff.comp_contDiffOn hg
  choose W hW hxW _ a ha hda using fun i : I => exists_local_primitive openO _ (hc i) hx
  let U := O ∩ ⋂ i, W i
  let b (z : ℂ) : I → ℂ := fun i => a i z
  have hb : ContDiff ℝ ∞ b := contDiff_pi.mpr ha
  let u := e.symm ∘ b
  have hu : ContDiff ℝ ∞ u := (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hb
  refine ⟨U, openO.inter (isOpen_iInter_of_finite hW), ⟨hx, mem_iInter.mpr hxW⟩,
    inter_subset_left, u, hu, ?_⟩
  intro z hz w
  have hv : LocalDolbeault.dbar u z 1 = g z := by
    apply e.injective
    funext i
    have hd := LocalDolbeault.dbar_holomorphic_comp (f := u) (g := ev i) (x := z)
      (ev i).differentiableAt (hu.differentiable (by simp) z) 1
    rw [(ev i).fderiv] at hd
    have eq : ev i ∘ u = a i := funext (fun t => congrFun (e.apply_symm_apply (b t)) i)
    rw [eq] at hd
    exact hd.symm.trans (hda i z (mem_iInter.mp hz.2 i))
  have hw := LocalDolbeault.antiPart_smul (fderiv ℝ u z) w (1 : ℂ)
  change LocalDolbeault.dbar u z (w • (1 : ℂ)) = (starRingEnd ℂ w) • LocalDolbeault.dbar u z 1 at hw
  simpa only [smul_eq_mul, mul_one, hv] using hw

end NonlinearHodge.PaperGeometry.CauchyTransform
