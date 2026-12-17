import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Basic

/-! Extending a boundary parametrization over the closed disk. -/

noncomputable section
open Filter Topology Set Metric
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts


private def direction (z : ℂ) : ↥(sphere (0:ℂ) 1) :=
  if hz : z = 0 then ⟨1,by simp⟩
  else ⟨‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private lemma direction_nonzero {z : ℂ} (hz : z ≠ 0) :
    (direction z).val = ‖z‖⁻¹ • z := by simp [direction,hz]

private lemma direction_smul (z : ℂ) : ‖z‖ • (direction z).val = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [direction_nonzero hz, smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]

private lemma continuousAt_direction {z : ℂ} (hz : z ≠ 0) : ContinuousAt direction z := by
  have hc : ContinuousAt (fun w : ℂ => ‖w‖⁻¹ • w) z :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuousAt_id
  have he : (fun w => (direction w).val) =ᶠ[𝓝 z] (fun w => ‖w‖⁻¹ • w) := by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz] with w hw
    exact direction_nonzero hw
  exact IsEmbedding.subtypeVal.continuousAt_iff.mpr (hc.congr_of_eventuallyEq he)

private def coneMap (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) (z : ℂ) := ‖z‖ • (h (direction z)).val

private lemma norm_coneMap (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) (z : ℂ) : ‖coneMap h z‖ = ‖z‖ := by
  rw [coneMap,norm_smul, Real.norm_of_nonneg (norm_nonneg _),
    mem_sphere_zero_iff_norm.mp (h (direction z)).property, mul_one]

private lemma continuous_coneMap (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) : Continuous (coneMap h) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro w hw
    rw [show coneMap h 0 = 0 by simp [coneMap], dist_zero_right, norm_coneMap]
    rwa [dist_zero_right] at hw
  exact continuousAt_id.norm.smul
    (continuous_subtype_val.continuousAt.comp
      (h.continuous.continuousAt.comp (continuousAt_direction hz)))

private lemma coneMap_inv (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) (z : ℂ) :
    coneMap h.symm (coneMap h z) = z := by
  by_cases hz : z = 0
  · simp [hz,coneMap]
  have hn : coneMap h z ≠ 0 := norm_ne_zero_iff.mp (by
    rw [norm_coneMap]; exact norm_ne_zero_iff.mpr hz)
  have he : direction (coneMap h z) = h (direction z) := by
    apply Subtype.ext
    rw [direction_nonzero hn, norm_coneMap, coneMap,
      inv_smul_smul₀ (norm_ne_zero_iff.mpr hz)]
  rw [coneMap, norm_coneMap, he, h.symm_apply_apply, direction_smul]

/-- Radial extension of a homeomorphism of the unit circle. -/
def diskRadialExtension (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) : ↥(closedBall (0:ℂ) 1) ≃ₜ ↥(closedBall (0:ℂ) 1) where
  toFun z := ⟨coneMap h z,by
    rw [mem_closedBall_zero_iff, norm_coneMap]
    exact mem_closedBall_zero_iff.mp z.property⟩
  invFun z := ⟨coneMap h.symm z,by
    rw [mem_closedBall_zero_iff, norm_coneMap]
    exact mem_closedBall_zero_iff.mp z.property⟩
  left_inv z := Subtype.ext (coneMap_inv h z)
  right_inv z := Subtype.ext (coneMap_inv h.symm z)
  continuous_toFun := ((continuous_coneMap h).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_coneMap h.symm).comp continuous_subtype_val).subtype_mk _

theorem diskRadialExtension_norm (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) (z : ↥(closedBall (0:ℂ) 1)) :
    ‖(diskRadialExtension h z).val‖ = ‖z.val‖ := norm_coneMap h z

theorem diskRadialExtension_boundary (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) (z : ↥(closedBall (0:ℂ) 1)) (hz : z.val ∈ sphere (0:ℂ) 1) :
    (diskRadialExtension h z).val = (h ⟨z.val,hz⟩).val := by
  have hn := mem_sphere_zero_iff_norm.mp hz
  have he : direction z.val = ⟨z.val,hz⟩ := by
    apply Subtype.ext
    simpa [hn] using direction_smul z.val
  change coneMap h z.val = _
  rw [coneMap,hn,he,one_smul]

theorem diskRadialExtension_zero (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(sphere (0:ℂ) 1)) :
    (diskRadialExtension h ⟨0,by simp⟩).val = 0 := by
  change coneMap h 0 = 0
  simp [coneMap]

/-- A prescribed homeomorphism to the frontier of a compact convex body
extends to a homeomorphism onto the whole body. -/
theorem diskToConvex {K : Set ℂ} (hc : Convex ℝ K) (hk : IsCompact K)
    (hi : (interior K).Nonempty) (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(frontier K)) :
    ∃ e : ↥(closedBall (0:ℂ) 1) ≃ₜ ↥K, ∀ x hx, (e x).val = (h ⟨x.val,hx⟩).val := by
  obtain ⟨g,_,hg,hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hi hk.isBounded
  rw [hk.isClosed.closure_eq] at hg
  let a : ↥(frontier K) ≃ₜ ↥(sphere (0:ℂ) 1) :=
    (g.image (frontier K)).trans (Homeomorph.setCongr hs)
  let e : ↥K ≃ₜ ↥(closedBall (0:ℂ) 1) := (g.image K).trans (Homeomorph.setCongr hg)
  let d := diskRadialExtension (h.trans a)
  refine ⟨d.trans e.symm,?_⟩
  intro x hx
  apply g.injective
  change (e (e.symm (d x))).val = _
  rw [e.apply_symm_apply]
  exact diskRadialExtension_boundary (h.trans a) x hx

theorem extend_convex_boundary {K : Set ℂ} (hc : Convex ℝ K) (hk : IsCompact K)
    (hi : (interior K).Nonempty) (h : ↥(sphere (0:ℂ) 1) ≃ₜ ↥(frontier K)) :
    ∃ f : ↥(closedBall (0:ℂ) 1) → ℂ, Continuous f ∧ Function.Injective f ∧ Set.range f = K ∧
      ∀ x hx, f x = (h ⟨x.val,hx⟩).val := by
  obtain ⟨e,he⟩ := diskToConvex hc hk hi h
  refine ⟨fun x => (e x).val,e.continuous.subtype_val,
    Subtype.val_injective.comp e.injective,?_,he⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x).property
  · intro hz
    obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩
    exact ⟨x,congrArg Subtype.val hx⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
