import NonlinearBKNMorphism.Geometry.HolomorphicConnections.MixedBracket
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import Mathlib.Algebra.Lie.Basic

/-! # Local pseudo-curvature in the nonlinear Higgs construction -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PseudoCurvature

section Canonical

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- The (1,1) coefficient in an adapted holomorphic chart, with the
holomorphic argument first as in the paper. -/
def canonicalMixed (θ : B × V → V) (p : B × V) (u : B) : V :=
  -MixedBracket.projected θ 0 p (u, 0)

theorem canonicalMixed_eq {θ : B × V → V} {p : B × V}
    (smooth : DifferentiableAt ℝ θ p) (u : B) :
    canonicalMixed θ p u = -LocalDolbeault.dbar (fun z => θ (z,p.2)) p.1 u := by
  unfold canonicalMixed
  rw [MixedBracket.projected_eq_dbar smooth, ← LocalDolbeault.dbar_baseSlice smooth]

/-- For a relatively holomorphic field, vanishing of the mixed
pseudo-curvature is equivalent to holomorphy of its entire coefficient. -/
theorem holomorphic_iff_canonicalMixed_eq_zero {θ : B × V → V} {p : B × V}
    (smooth : DifferentiableAt ℝ θ p)
    (relative : DifferentiableAt ℂ (fun z => θ (p.1,z)) p.2) :
    DifferentiableAt ℂ θ p ↔ ∀ u, canonicalMixed θ p u = 0 := by
  rw [LocalDolbeault.differentiableAt_iff_dbar_eq_zero smooth]
  constructor
  · intro h u
    rw [canonicalMixed, MixedBracket.projected_eq_dbar smooth, h,
      ContinuousLinearMap.zero_apply, neg_zero]
  · intro mixed
    apply ContinuousLinearMap.ext
    intro v
    change LocalDolbeault.dbar θ p v = 0
    have hv := LocalDolbeault.dbar_eq_base_add_vertical θ p v
    have hbase : LocalDolbeault.dbar θ p (v.1, 0) = 0 := by
      have h := mixed v.1
      rw [canonicalMixed, MixedBracket.projected_eq_dbar smooth] at h
      exact neg_eq_zero.mp h
    have hfiber : LocalDolbeault.dbar θ p (0, v.2) = 0 := by
      rcases p with ⟨b,z⟩
      rw [← LocalDolbeault.dbar_verticalSlice smooth,
        LocalDolbeault.dbar_eq_zero_of_differentiableAt relative]
      rfl
    rw [hv, hbase, hfiber, add_zero]

end Canonical

section Associated

variable {B L K : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L] [Bracket L L]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace ℂ K] [IsScalarTower ℝ ℂ K] [Bracket K K]

/-- Mixed pseudo-curvature in the local bracket formula, after contraction
against one (1,0) and one (0,1) base direction. -/
def mixed (θ A : B → L) (x w : B) : L :=
  -LocalDolbeault.dbar θ x w + ⁅θ x, A x⁆

/-- The (0,2) terms of the local curvature after contraction against two
fixed antiholomorphic base directions. -/
def zeroTwo (A₁ A₂ : B → L) (x u v : B) : L :=
  LocalDolbeault.dbar A₂ x u - LocalDolbeault.dbar A₁ x v + ⁅A₁ x, A₂ x⁆

variable (τ : L →L[ℂ] K)
  (preservesBracket : ∀ a b : L, τ ⁅a,b⁆ = ⁅τ a, τ b⁆)

include preservesBracket in
theorem mixed_associated {θ A : B → L} {x : B} (hθ : DifferentiableAt ℝ θ x) (w : B) :
    mixed (τ ∘ θ) (τ ∘ A) x w = τ (mixed θ A x w) := by
  unfold mixed
  rw [LocalDolbeault.dbar_holomorphic_comp (f := θ) τ.differentiableAt hθ, τ.fderiv,
    map_add, map_neg, preservesBracket]
  rfl

include preservesBracket in
theorem zeroTwo_associated {A₁ A₂ : B → L} {x : B}
    (h₁ : DifferentiableAt ℝ A₁ x) (h₂ : DifferentiableAt ℝ A₂ x) (u v : B) :
    zeroTwo (τ ∘ A₁) (τ ∘ A₂) x u v = τ (zeroTwo A₁ A₂ x u v) := by
  unfold zeroTwo
  rw [LocalDolbeault.dbar_holomorphic_comp (f := A₂) τ.differentiableAt h₂,
    LocalDolbeault.dbar_holomorphic_comp (f := A₁) τ.differentiableAt h₁, τ.fderiv, τ.fderiv,
    map_add, map_sub, preservesBracket]
  rfl

end Associated
end NonlinearHodge.PaperGeometry.PseudoCurvature
