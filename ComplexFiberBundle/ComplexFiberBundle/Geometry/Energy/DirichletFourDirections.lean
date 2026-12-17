import ComplexFiberBundle.Geometry.Energy.DirichletKillingJacobi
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

def tilt (b : ℂ) (x : ℝ) := (2 * normSq b + 4 * x) / det b

theorem tilt_bound {b : ℂ} (hb : ‖b‖ ≤ 1/16) {x : ℝ} (hx : |x| ≤ ‖b‖) :
    -(1/2:ℝ) ≤ tilt b x ∧ (tilt b x)^2 ≤ 64 * normSq b := by
  have h := det_pos (show ‖b‖ < 1 from by linarith)
  have h₁ := norm_nonneg b
  have he : |tilt b x| ≤ 8*‖b‖ := by
    rw [tilt,abs_div,abs_of_pos h,div_le_iff₀ h,det,normSq_eq_norm_sq]
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    have h₂ := mul_nonneg h₁ (sub_nonneg.mpr hb)
    have h₃ := mul_nonneg (sq_nonneg ‖b‖) (sub_nonneg.mpr hb)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg ‖b‖]
  constructor
  · linarith [(abs_le.mp he).1]
  · rw [normSq_eq_norm_sq]
    nlinarith [sq_le_sq.mpr (he.trans (le_abs_self _))]

/-- A positive decomposition of the energy tensor using the two coordinate
directions and the two diagonals. Each coefficient is a small perturbation
of a constant, independent of the section being varied. -/
def four (b : ℂ) (p : ℂ → ℝ) :=
    (1+tilt b (-b.re)) * p 1 + (1+tilt b b.re) * p I +
    ((1+tilt b (-b.im)) * p (1+I) + (1+tilt b b.im) * p (1-I))/2

theorem four_zero (p : ℂ → ℝ) :
    four 0 p = p 1 + p I + (p (1+I) + p (1-I))/2 := by
  simp [four,tilt]

theorem four_compare {b : ℂ} (hb : ‖b‖ ≤ 1/16) {p r v : ℂ → ℝ}
    (hp : ∀ x, 0 ≤ p x)
    (he : ∀ x c, -(1/2:ℝ) ≤ c → (1+c-2*c^2)*p x + v x ≤ (1+c)*r x) :
    four b p + four 0 v - 128 * normSq b * four 0 p ≤ four b r := by
  have ha (x : ℂ) (u : ℝ) (hu : |u| ≤ ‖b‖) :
      (1+tilt b u)*p x + v x - 128 * normSq b * p x ≤ (1+tilt b u)*r x := by
    obtain ⟨hc,hd⟩ := tilt_bound hb hu
    linarith [he x _ hc,mul_le_mul_of_nonneg_right hd (hp x)]
  rw [four_zero,four_zero]
  unfold four
  linarith [ha 1 (-b.re) (by rw [abs_neg]; exact abs_re_le_norm _),
    ha I b.re (abs_re_le_norm _),ha (1+I) (-b.im) (by rw [abs_neg]; exact abs_im_le_norm _),
    ha (1-I) b.im (abs_im_le_norm _)]

omit [FiniteDimensional ℂ L] in
theorem split_plane (q r : L) (v : ℂ) :
    splitCoeff q r v = (v.re:ℂ) • splitCoeff q r 1 + (v.im:ℂ) • splitCoeff q r I := by
  simp only [splitCoeff,map_one,one_smul,conj_I,smul_add,smul_smul]
  rw [add_add_add_comm ((v.re:ℂ) • q) _ _ _,← add_smul,← add_smul,re_add_im]
  have h := congrArg (starRingEnd ℂ) (re_add_im v)
  rw [map_add,map_mul,conj_ofReal,conj_ofReal,conj_I] at h
  rw [h]

omit [FiniteDimensional ℂ L] in
theorem dot_split (q r u : L) (v : ℂ) :
    dot u (splitCoeff q r v) =
      v.re * dot u (splitCoeff q r 1) + v.im * dot u (splitCoeff q r I) := by
  rw [split_plane q r v]
  simp only [dot,kill,map_add,map_smul,smul_eq_mul,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

omit [FiniteDimensional ℂ L] in
theorem dot_cross (q r a b : L) (v : ℂ) :
    dot (splitCoeff q r v) (splitCoeff a b v) =
      v.re^2 * dot (splitCoeff q r 1) (splitCoeff a b 1) +
      v.im^2 * dot (splitCoeff q r I) (splitCoeff a b I) +
      v.re*v.im*(dot (splitCoeff q r 1) (splitCoeff a b I) +
        dot (splitCoeff q r I) (splitCoeff a b 1)) := by
  rw [dot_split,dot_comm _ (splitCoeff a b 1),dot_comm _ (splitCoeff a b I),
    dot_split q r _ v,dot_split q r _ v]
  rw [dot_comm (splitCoeff a b 1) (splitCoeff q r 1),
      dot_comm (splitCoeff a b 1) (splitCoeff q r I),
      dot_comm (splitCoeff a b I) (splitCoeff q r 1),
      dot_comm (splitCoeff a b I) (splitCoeff q r I)]
  ring

theorem structure_entries (b : ℂ) :
    (structureAt b 1).re = -2*b.im/det b ∧
    (structureAt b 1).im = (1+normSq b+2*b.re)/det b ∧
    (structureAt b I).re = (-1-normSq b+2*b.re)/det b ∧
    (structureAt b I).im = 2*b.im/det b := by
  simp only [structure_apply,backward_apply,coframe_apply,← ofReal_inv,
    mul_re,mul_im,add_re,add_im,sub_re,sub_im,one_re,one_im,conj_re,conj_im,
    I_re,I_im,ofReal_re,ofReal_im,normSq_apply]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

omit [FiniteDimensional ℂ L] in
theorem four_wedge (q r : L) {b : ℂ} (hb : ‖b‖ < 1) :
    four b (fun v => dot (splitCoeff q r v) (splitCoeff q r v)) =
      wedgeDensity (splitCoeff q r) (fun v => splitCoeff q r (structureAt b v)) := by
  have hw (f g : ℂ → L) : wedgeDensity f g = -2 * (dot (f 1) (g I) - dot (f I) (g 1)) := by
    simp [wedgeDensity,dot,mul_re]
  obtain ⟨h1,h2,h3,h4⟩ := structure_entries b
  have hn := (det_pos hb).ne'
  rw [hw,dot_split _ _ _ (structureAt b I),dot_split _ _ _ (structureAt b 1),h1,h2,h3,h4]
  simp only [four,tilt]
  rw [dot_cross _ _ _ _ (1+I),dot_cross _ _ _ _ (1-I),
    dot_comm (splitCoeff q r I) (splitCoeff q r 1)]
  simp only [add_re,add_im,sub_re,sub_im,I_re,I_im,one_re,one_im]
  field_simp
  unfold det
  ring

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
