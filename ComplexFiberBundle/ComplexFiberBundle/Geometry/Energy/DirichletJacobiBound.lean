import ComplexFiberBundle.Geometry.Energy.InfinitesimalHitchinEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set

/-- For squared norm P of a Jacobi field in nonpositive curvature,
the second derivative of P divided by a positive affine function is
nonnegative. The last inequality is the square completion, multiplied
by the cube of that function. -/
theorem affine_bound {P V W : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt P (V t) t)
    (hv : ∀ t, HasDerivAt V (W t) t)
    (h : ∀ t a b : ℝ, 0 ≤ a^2 * W t + 2 * a * b * V t + 2 * b^2 * P t)
    {c : ℝ} (hc : -(1/2:ℝ) ≤ c) :
    (1 + c - 2*c^2) * P 0 + V 0 ≤ (1+c) * P 1 := by
  let d := fun t : ℝ => 1 + c - t*c
  have hd (t : ℝ) : HasDerivAt d (-c) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const c).const_sub (1+c)
  have hpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < d t := by
    dsimp [d]
    nlinarith [ht.1,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hc)]
  let f := fun t => P t / d t
  let g := fun t => (V t * d t - P t * (-c)) / (d t)^2
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    (hp t).div (hd t) (hpos t ht).ne'
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g
      (((d t)^2 * W t + 2 * d t * c * V t + 2 * c^2 * P t) / (d t)^3) t := by
    have hn := (((hv t).mul (hd t)).sub ((hp t).mul_const (-c))).div
      ((hd t).pow 2) (pow_ne_zero 2 (hpos t ht).ne')
    apply hn.congr_deriv
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    have hne := (hpos t ht).ne'
    field_simp
    ring
  have mon : MonotoneOn g (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hg t (interior_subset ht)).deriv]
    exact div_nonneg (h t _ _) (pow_nonneg (hpos t (interior_subset ht)).le _)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have he' := mon (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hs) hs.1.le
  rw [he] at he'
  have hk : 0 < 1+c := by linarith
  have hl : (1 + c/(1+c)) * P 0 + V 0 ≤ (1+c)*P 1 := by
    simp only [g,f,d,zero_mul,sub_zero,one_mul,add_sub_cancel_right,div_one] at he'
    field_simp at he' ⊢
    nlinarith
  apply le_trans _ hl
  have h₀ : 0 ≤ P 0 := by linarith [h 0 0 1]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ h₀
  field_simp
  nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc)]

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
