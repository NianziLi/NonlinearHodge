import ComplexFiberBundle.Geometry.HodgeVariation.VelocityTransition

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J}

/-- Componentwise bounds in the Chern splitting, in one holomorphic frame. -/
def unit_coeffs (s : semiharmonicTriples P) (k : ι) (z : ℂ) (B : ℝ) : Prop :=
  ‖s.val.1 k z‖ ≤ B ∧
    (∀ l : Fin (Module.finrank ℂ L), ‖(Module.finBasis ℂ L).coord l (s.val.2.1.val k z)‖ ≤ B) ∧
    (∀ l : Fin (Module.finrank ℂ L), ‖(Module.finBasis ℂ L).coord l (s.val.2.2.val k z)‖ ≤ B)

theorem unit_coeffs.mono {s : semiharmonicTriples P} {k : ι} {z : ℂ} {B C : ℝ}
    (h : unit_coeffs s k z B) (hBC : B ≤ C) : unit_coeffs s k z C :=
  ⟨h.1.trans hBC,fun l => (h.2.1 l).trans hBC,fun l => (h.2.2 l).trans hBC⟩

/-- The sum of the absolute values of the transition matrix entries. -/
def adjoint_size (g : L ≃ₗ[ℂ] L) : ℝ :=
  ∑ l, ∑ r, ‖(Module.finBasis ℂ L).coord l (g ((Module.finBasis ℂ L) r))‖

theorem adjoint_size_bound (g : L ≃ₗ[ℂ] L) (y : L)
    (hy : ∀ r, ‖(Module.finBasis ℂ L).coord r y‖ ≤ 1)
    (l : Fin (Module.finrank ℂ L)) :
    ‖(Module.finBasis ℂ L).coord l (g y)‖ ≤ adjoint_size g := by
  let e := Module.finBasis ℂ L
  calc
    _ = ‖∑ r, e.coord r y * e.coord l (g (e r))‖ := by
      conv_lhs => rw [← e.sum_repr y]
      simp only [map_sum,map_smul,smul_eq_mul]
      rfl
    _ ≤ ∑ r, ‖e.coord r y * e.coord l (g (e r))‖ := norm_sum_le _ _
    _ ≤ ∑ r, ‖e.coord l (g (e r))‖ := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hy r)
    _ ≤ adjoint_size g :=
      Finset.single_le_sum (f := fun m => ∑ r, ‖e.coord m (g (e r))‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l)

/-- Cost of changing from frame i to frame k at the k-coordinate z. -/
def transition_cost (J : AdjointFrames j L) (k i : ι) (z : ℂ) : ℝ :=
  1 + ‖deriv (fun w => j.e i ((j.e k).symm w)) z‖ *
    adjoint_size (J.g k i ((j.e k).symm z))

theorem transition_unit {s : semiharmonicTriples P} {k i : ι} {x : X}
    (hk : x ∈ (j.e k).source) (hi : x ∈ (j.e i).source)
    (hu : unit_coeffs s i (j.e i x) 1) :
    unit_coeffs s k (j.e k x) (transition_cost J k i (j.e k x)) := by
  have hν : ‖s.val.1 k (j.e k x)‖ = ‖s.val.1 i (j.e i x)‖ := by
    have hj : j.jac k i x ≠ 0 := left_ne_zero_of_mul_eq_one
      (OrbitDefect.FramedJet.Coordinates.jac_chain (j := j) i k x hi hk)
    obtain ⟨m,β,ψ,_,hs⟩ := s.property
    rw [hs]
    have h := congrArg norm (m.law k i x hk hi)
    rw [norm_mul,norm_mul,Complex.norm_conj] at h
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hj) h
  unfold transition_cost
  rw [(j.e k).left_inv hk]
  change unit_coeffs s k (j.e k x) (1 + ‖j.jac k i x‖ * adjoint_size (J.g k i x))
  refine ⟨hν.trans_le (hu.1.trans (le_add_of_nonneg_right ?_)),?_,?_⟩
  · exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · intro l
    rw [s.val.2.1.property.2.2 k i x hk hi,map_smul,smul_eq_mul,norm_mul,norm_star]
    exact (mul_le_mul_of_nonneg_left (adjoint_size_bound _ _ hu.2.1 l)
      (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
  · intro l
    rw [s.val.2.2.property.2.2 k i x hk hi,map_smul,smul_eq_mul,norm_mul,id_eq]
    exact (mul_le_mul_of_nonneg_left (adjoint_size_bound _ _ hu.2.2 l)
      (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
