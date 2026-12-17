import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernel

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ} {φ : Coord n → ℝ}

/-- An estimate originally tested only on a dense space of formal Laplacians
controls the distance to its orthogonal complement. -/
theorem distance_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : Submodule ℂ E) (u : E) (b : ℝ)
    (h : ∀ v ∈ U, 2 * (⟪v,u⟫_ℂ).re ≤ b + ‖v‖ ^ 2) :
    ∃ f ∈ U.topologicalClosureᗮ, ‖u - f‖ ^ 2 ≤ b := by
  let K := U.topologicalClosure
  let : CompleteSpace K := U.isClosed_topologicalClosure.completeSpace_coe
  let v := K.starProjection u
  have hv : v ∈ K := K.starProjection_apply_mem u
  have ho : u-v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hp : ∀ x ∈ K, 2 * (⟪x,u⟫_ℂ).re ≤ b + ‖x‖ ^ 2 := by
    have hcl : IsClosed {x : E | 2 * (⟪x,u⟫_ℂ).re ≤ b + ‖x‖ ^ 2} :=
      isClosed_le (continuous_const.mul
        (Complex.continuous_re.comp (continuous_id.inner continuous_const)))
        (continuous_const.add (continuous_norm.pow 2))
    exact fun x hx => closure_minimal (fun y hy => h y hy) hcl hx
  have hz : ⟪v,u-v⟫_ℂ = 0 := ho v hv
  rw [inner_sub_right,sub_eq_zero] at hz
  have h' := hp v hv
  rw [hz,inner_self_eq_norm_sq_to_K] at h'
  norm_cast at h'
  change 2 * ‖v‖ ^ 2 ≤ b + ‖v‖ ^ 2 at h'
  refine ⟨u-v,ho,?_⟩
  rw [sub_sub_cancel]
  linarith

theorem test_distance (u : Lp ℂ 2 (wVol φ)) (b : ℝ)
    (h : ∀ v ∈ Submodule.span ℂ (tests φ), 2 * (⟪v,u⟫_ℂ).re ≤ b + ‖v‖ ^ 2) :
    ∃ f ∈ bergman φ, ‖u - f‖ ^ 2 ≤ b :=
  distance_bound _ _ _ h

/-- Existence of a minimum under one continuous affine constraint. -/
theorem affine_minimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : Submodule ℂ E) (hK : IsClosed (K : Set E))
    (ℓ : E →L[ℂ] ℂ) (u : E) (hu : u ∈ K) (he : ℓ u = 1) :
    ∃ f ∈ K, ℓ f = 1 ∧ 0 < ‖f‖ ^ 2 ∧ ∀ g ∈ K, ℓ g = 1 → ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  let N := K ⊓ ℓ.ker
  have hN : IsClosed (N : Set E) := hK.inter ℓ.isClosed_ker
  let : CompleteSpace N := hN.completeSpace_coe
  let v := N.starProjection u
  let f := u - v
  have hv : v ∈ K ∧ ℓ v = 0 := N.starProjection_apply_mem u
  have hf : f ∈ K := K.sub_mem hu hv.1
  have hl : ℓ f = 1 := by simp only [f,map_sub,hv.2,he,sub_zero]
  have hn : f ≠ 0 := fun hz => by simp [hz] at hl
  refine ⟨f,hf,hl,pow_pos (norm_pos_iff.mpr hn) _,?_⟩
  intro g hg h
  have hp : g - f ∈ N := ⟨K.sub_mem hg hf,by change ℓ (g-f) = 0; rw [map_sub,h,hl,sub_self]⟩
  have ho : f ∈ Nᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hz : ⟪g-f,f⟫_ℂ = 0 := ho (g-f) hp
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (g-f) f hz
  rw [sub_add_cancel] at hsq
  simp only [← sq] at hsq
  rw [hsq]
  exact le_add_of_nonneg_left (sq_nonneg _)

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
