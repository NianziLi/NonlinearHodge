import ComplexFiberBundle.Geometry.Energy.DirichletJacobiBound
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

/-- Derivative in the finite dimensional complex adjoint space, expressed
without equipping a Lie algebra with an auxiliary norm. -/
def RateAt (f : ℝ → L) (u : L) (t : ℝ) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, HasDerivAt (fun r => l (f r)) (l u) t

def dot (x y : L) : ℝ := (kill x y).re

omit [FiniteDimensional ℂ L] in
theorem dot_comm (x y : L) : dot x y = dot y x := by
  unfold dot kill
  rw [LieModule.traceForm_comm]

theorem dot_deriv {f g : ℝ → L} {u w : L} {t : ℝ}
    (h : RateAt f u t) (k : RateAt g w t) :
    HasDerivAt (fun r => dot (f r) (g r)) (dot u (g t) + dot (f t) w) t := by
  have hh : HasDerivAt (fun r => kill (f r) (g r)) (kill u (g t) + kill (f t) w) t := by
    let b := Module.finBasis ℂ L
    have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (h (b.coord i)).mul (k (LieModule.traceForm ℂ L L (b i))))
    rw [show (fun r => kill (f r) (g r)) = _ from funext
      (fun r => killing_expansion (f r) (g r)), killing_expansion u, killing_expansion (f t)]
    simpa only [Finset.sum_add_distrib,Pi.mul_apply,b,kill] using H
  simp only [dot,← Complex.add_re]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh

theorem dot_pos (C : HitchinConnection P D) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {x : L} (h : P.dag i z x = x) : 0 ≤ dot x x := by
  by_cases hn : x = 0
  · simp [hn,dot,kill]
  have he := (fiberMetric_pos P i z hz x hn).le
  rwa [fiberMetric,h,metric_killing C] at he

theorem curvature_pos (C : HitchinConnection P D) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {x s : L} (hx : P.dag i z x = x) (hs : P.dag i z s = s) :
    0 ≤ dot x ⁅⁅x,s⁆,s⁆ := by
  rw [dot_comm,dot,kill,LieModule.traceForm_apply_lie_apply,← lie_skew s x,map_neg]
  have hd : P.dag i z ⁅x,s⁆ = -⁅x,s⁆ := by rw [dag_bracket P i z hz,hx,hs,← lie_skew s x]
  by_cases hn : ⁅x,s⁆ = 0
  · simp [hn]
  have he := (fiberMetric_pos P i z hz _ hn).le
  rwa [fiberMetric,hd,metric_killing C,kill,map_neg,LinearMap.neg_apply] at he

theorem square_pos (C : HitchinConnection P D) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {x u s : L} (hx : P.dag i z x = x) (hu : P.dag i z u = u) (hs : P.dag i z s = s)
    (a b : ℝ) :
    0 ≤ a^2 * (2 * (dot u u + dot x ⁅⁅x,s⁆,s⁆)) +
      2 * a * b * (2 * dot x u) + 2 * b^2 * dot x x := by
  have hi := dot_pos C hz (x := (a:ℂ) • u + (b:ℂ) • x)
    (by simp only [map_add,map_smulₛₗ,conj_ofReal,hx,hu])
  have he : dot ((a:ℂ) • u + (b:ℂ) • x) ((a:ℂ) • u + (b:ℂ) • x) =
      a^2*dot u u + 2*a*b*dot x u + b^2*dot x x := by
    have he := dot_comm u x
    simp only [dot,kill,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at he ⊢
    rw [he]
    ring
  rw [he] at hi
  linarith [mul_nonneg (sq_nonneg a) (curvature_pos C hz hx hs)]

theorem endpoint (C : HitchinConnection P D) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {s : L} (hs : P.dag i z s = s) {f g : ℝ → L}
    (hf : ∀ t, P.dag i z (f t) = f t) (hg : ∀ t, P.dag i z (g t) = g t)
    (h : ∀ t, RateAt f (g t) t) (k : ∀ t, RateAt g ⁅⁅f t,s⁆,s⁆ t)
    {c : ℝ} (hc : -(1/2:ℝ) ≤ c) :
    (1+c-2*c^2)*dot (f 0) (f 0) + 2 * dot (f 0) (g 0) ≤ (1+c)*dot (f 1) (f 1) := by
  refine affine_bound (P := fun t => dot (f t) (f t))
    (V := fun t => 2 * dot (f t) (g t))
    (W := fun t => 2 * (dot (g t) (g t) + dot (f t) ⁅⁅f t,s⁆,s⁆)) ?_ (fun t =>
      (dot_deriv (h t) (k t)).const_mul 2) (fun t => square_pos C hz (hf t) (hg t) hs) hc
  intro t
  have hh := dot_deriv (h t) (h t)
  rw [dot_comm (g t) (f t),← two_mul] at hh
  exact hh

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
