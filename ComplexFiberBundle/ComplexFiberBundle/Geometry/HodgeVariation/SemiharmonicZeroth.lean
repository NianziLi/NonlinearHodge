import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicFrameTransition
import ComplexFiberBundle.Geometry.HodgeVariation.ZerothOrderBounds

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel.FirstOrder

theorem compact_scalar {I : Type*} [Finite I] {A : Set ℂ} {f : I → ℂ → ℂ}
    (ha : IsCompact A) (hf : ∀ i, ContinuousOn (f i) A) (B : ℝ) :
    ∃ C : ℝ, ∀ z ∈ A, ∀ v : ℂ, ‖v‖ ≤ B → ∀ i, ‖v * f i z‖ ≤ C := by
  choose a h using fun i => (ha.bddAbove_image (hf i).norm)
  obtain ⟨M,hM⟩ := (finite_range a).bddAbove
  refine ⟨|B| * M,?_⟩
  intro z hz v hv i
  rw [norm_mul]
  exact mul_le_mul (hv.trans (le_abs_self _))
    ((h i (mem_image_of_mem _ hz)).trans (hM (mem_range_self i))) (norm_nonneg _) (abs_nonneg _)

/-- On a compact subset of a frame domain, the prescribed base equation
and the semiharmonic equations bound all three scalar derivatives by
zeroth-order bounds on the coefficients. -/
theorem compact_zeroth (M : HitchinConnection P D) (lam : ι → ℂ → ℂ)
    (hlam : ∀ i, ContinuousOn (lam i) (j.e i).target)
    (k : ι) (A : Set ℂ) (ha : IsCompact A) (hk : A ⊆ (j.e k).target) (B : ℝ) :
    ∃ C : ℝ, ∀ s : semiharmonicTriples P, base_condition s lam → ∀ z ∈ A,
      unit_coeffs s k z B → ‖lam k z * s.val.1 k z‖ ≤ C ∧
      ∀ l : Fin (Module.finrank ℂ L), let ℓ := (Module.finBasis ℂ L).coord l;
        (∃ d, ScalarBar (fun w => star (ℓ (s.val.2.1.val k w))) z d ∧ ‖d‖ ≤ C) ∧
        ∃ d, ScalarBar (fun w => ℓ (s.val.2.2.val k w)) z d ∧ ‖d‖ ≤ C := by
  let e := Module.finBasis ℂ L
  obtain ⟨C₀,h₀⟩ := compact_scalar (f := fun _ : Unit => lam k) ha
    (fun _ => (hlam k).mono hk) B
  obtain ⟨C₁,h₁⟩ := compact_ad ((adjoint_continuous M k).mono hk) ha B
  obtain ⟨C₂,h₂⟩ := compact_ad ((connection_continuous M k).mono hk) ha B
  obtain ⟨C₃,h₃⟩ := compact_ad ((q_continuous P k).mono hk) ha B
  obtain ⟨C₄,h₄⟩ := compact_scalar (f := fun l => baseTerm M lam k (e.coord l)) ha
    (fun l => (term_continuous M k (hlam k) (e.coord l)).mono hk) B
  refine ⟨max C₀ (max (C₁ + C₂) (C₃ + C₄)),?_⟩
  intro s hs z hz hu
  refine ⟨?_,?_⟩
  · rw [mul_comm]
    exact (h₀ z hz _ hu.1 ()).trans (le_max_left _ _)
  intro l
  refine ⟨⟨_,beta M s k z (hk hz) (e.coord l),?_⟩,⟨_,psi M s hs k z (hk hz) (e.coord l),?_⟩⟩
  · rw [norm_star]
    exact ((norm_sub_le _ _).trans (add_le_add (h₁ z hz _ hu.2.2 l)
      (h₂ z hz _ hu.2.1 l))).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact ((norm_add_le _ _).trans (add_le_add (h₃ z hz _ hu.2.1 l)
      (h₄ z hz _ hu.1 l))).trans ((le_max_right _ _).trans (le_max_right _ _))

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
