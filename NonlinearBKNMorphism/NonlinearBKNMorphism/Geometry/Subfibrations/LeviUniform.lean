module

public import NonlinearBKNMorphism.Geometry.Subfibrations.Positive
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Uniform bounds for the quartic cutoff in the Levi estimate

For Li–Sheng, §5, `lem:Sigma_kahler_k0`. On the compact part of one
coordinate patch, the first and second derivatives of a smooth real
function give a bounded coefficient. A positive form controls the squared
coordinate norm uniformly by compactness of the model unit sphere.
-/

@[expose] public section

open Filter Set Topology Bundle FiberBundle
open scoped Manifold ContDiff

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Coefficient in the lower bound for the quartic Levi calculation. -/
def leviCoeff (r : B → ℝ) (x : B) : ℝ :=
  4 * |r x| * ‖fderiv ℝ (fderiv ℝ r) x‖ + 64 * ‖fderiv ℝ r x‖ ^ 2

theorem leviCoeff_bound {r : B → ℝ} {K U : Set B}
    (hr : ContDiffOn ℝ ∞ r U) (hU : IsOpen U) (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, leviCoeff r x ≤ C := by
  have h₁ := hr.fderiv_of_isOpen hU (m := ∞) (by simp)
  have h₂ := h₁.fderiv_of_isOpen hU (m := ∞) (by simp)
  have h : ContinuousOn (leviCoeff r) U :=
    ((continuousOn_const.mul hr.continuousOn.abs).mul h₂.continuousOn.norm).add
      (continuousOn_const.mul (h₁.continuousOn.norm.pow 2))
  obtain ⟨C,hC⟩ := hK.bddAbove_image (h.mono hs)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx => (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ B]
  {K : Set S} {J : AlmostComplex B S} {Ω : TwoForm B S}

local notation "I" => 𝓘(ℝ,B)

/-- On a compact subset of a single coordinate patch the Hermitian norm
dominates the chart norm uniformly. This includes an empty patch and
zero-dimensional fibers. -/
theorem diagonal_chart_lower (hΩ : Hermitian J Ω) (hc : Continuous (diagonal J Ω))
    (s : S) (hK : IsCompact K) (hs : K ⊆ (chartAt B s).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ v : TangentSpace I x,
      δ * ‖(show B from mfderiv I I (chartAt B s) x v)‖ ^ 2 ≤ Ω x ![v,J.J x v] := by
  let e := trivializationAt B (TangentSpace I) s
  let g := e.toOpenPartialHomeomorph.symm
  let D := K ×ˢ Metric.sphere (0 : B) 1
  have hD : IsCompact D := hK.prod (isCompact_sphere _ _)
  have hd : ContinuousOn (diagonal J Ω ∘ g) D := by
    intro z hz
    have hg : ContinuousAt g z :=
      e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr (hs hz.1))
    exact (hc.continuousAt.comp hg).continuousWithinAt
  have hp : ∀ z ∈ D, 0 < (diagonal J Ω ∘ g) z := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    have he : x ∈ e.baseSet := hs hx
    have hn : u ≠ 0 := by
      rintro rfl
      simp at hu
    apply hΩ.2.2
    dsimp only [g]
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ he u]
    exact (map_ne_zero_iff _ (e.continuousLinearEquivAt ℝ x he).symm.injective).2 hn
  obtain ⟨δ,hδ,hd'⟩ := hD.exists_forall_le' hd hp
  refine ⟨δ,hδ,?_⟩
  intro x hx v
  have he : x ∈ e.baseSet := hs hx
  let A := e.continuousLinearEquivAt ℝ x he
  have ha : (show B from mfderiv I I (chartAt B s) x v) = A v := by
    change _ = e.continuousLinearEquivAt ℝ x he v
    rw [e.coe_continuousLinearEquivAt_eq he]
    dsimp only [e]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (hs hx)]
    rfl
  change δ * ‖(show B from mfderiv I I (chartAt B s) x v)‖ ^ 2 ≤ diagonal J Ω ⟨x,v⟩
  rw [ha]
  by_cases hv : v = 0
  · have h := diagonal_smul J Ω x v 0
    simp only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    rw [hv,h,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have hn : 0 < ‖A v‖ := norm_pos_iff.mpr ((map_ne_zero_iff A A.injective).2 hv)
  have hm : ‖A v‖⁻¹ • A v ∈ Metric.sphere (0 : B) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have h := hd' (x, ‖A v‖⁻¹ • A v) ⟨hx,hm⟩
  have hg : g (x, ‖A v‖⁻¹ • A v) = ⟨x, ‖A v‖⁻¹ • v⟩ := by
    dsimp only [g]
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ he]
    change TotalSpace.mk x (A.symm (‖A v‖⁻¹ • A v)) = _
    rw [map_smul, A.symm_apply_apply]
  rw [Function.comp_apply,hg,diagonal_smul,inv_pow,mul_comm,← div_eq_mul_inv] at h
  exact (le_div_iff₀ (sq_pos_of_pos hn)).mp h

/-- The same constant works for all points of the compact set and all
tangent vectors, with the derivatives taken in the selected chart. -/
theorem leviCoeff_chart_bound {r : S → ℝ}
    (hr : ContMDiff I 𝓘(ℝ,ℝ) ∞ r) (hΩ : Hermitian J Ω) (hc : Continuous (diagonal J Ω))
    (s : S) (hK : IsCompact K) (hs : K ⊆ (chartAt B s).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v : TangentSpace I x,
      leviCoeff (r ∘ (chartAt B s).symm) (chartAt B s x) *
        ‖(show B from mfderiv I I (chartAt B s) x v)‖ ^ 2 ≤ C * Ω x ![v,J.J x v] := by
  let c := chartAt B s
  have hi : IsCompact (c '' K) := hK.image_of_continuousOn (c.continuousOn.mono hs)
  have ht : c '' K ⊆ c.target := image_subset_iff.mpr (fun _ hx => c.map_source (hs hx))
  have hd : ContDiffOn ℝ ∞ (r ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp (hr.comp_contMDiffOn (contMDiffOn_chart_symm (x := s)))
  obtain ⟨M,hM,hm⟩ := leviCoeff_bound hd c.open_target hi ht
  obtain ⟨δ,hδ,hp⟩ := diagonal_chart_lower hΩ hc s hK hs
  have hC := div_pos hM hδ
  refine ⟨M / δ,hC,?_⟩
  intro x hx v
  have hs' := mul_le_mul_of_nonneg_left (hp x hx v) hC.le
  rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne'] at hs'
  exact (mul_le_mul_of_nonneg_right (hm _ (mem_image_of_mem _ hx)) (sq_nonneg _)).trans hs'

end NonlinearBKNMorphism.Subfibrations

