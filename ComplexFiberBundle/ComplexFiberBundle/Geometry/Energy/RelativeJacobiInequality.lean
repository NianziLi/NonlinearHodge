import ComplexFiberBundle.Geometry.Energy.RelativeGaugeDolbeault
import Mathlib.Analysis.SpecialFunctions.Exponential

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

namespace Reduction
open Evolution
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
variable {R : HiggsData J}

namespace Harmonic
open MetricJet

/-- Only the Killing pairing and compact positivity of R enter the
curvature inequality. R need not be the central harmonic reduction. -/
def HasPair (R : HiggsData J) := ∀ x y, R.reduction.pair x y = kill x y

theorem dot_pos (C : HasPair P) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {x : L} (h : P.dag i z x = x) : 0 ≤ dot x x := by
  by_cases hn : x = 0
  · simp [hn,dot,kill]
  have he := (fiberMetric_pos P i z hz x hn).le
  rwa [fiberMetric,h,C] at he

theorem curvature_pos (C : HasPair P) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {x s : L} (hx : P.dag i z x = x) (hs : P.dag i z s = s) :
    0 ≤ dot x ⁅⁅x,s⁆,s⁆ := by
  rw [dot_comm,dot,kill,LieModule.traceForm_apply_lie_apply,← lie_skew s x,map_neg]
  have hd : P.dag i z ⁅x,s⁆ = -⁅x,s⁆ := by rw [dag_bracket P i z hz,hx,hs,← lie_skew s x]
  by_cases hn : ⁅x,s⁆ = 0
  · simp [hn]
  have he := (fiberMetric_pos P i z hz _ hn).le
  rwa [fiberMetric,hd,C,kill,map_neg,LinearMap.neg_apply] at he

theorem square_pos (C : HasPair P) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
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

theorem endpoint (C : HasPair P) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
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


def realBar (R : HiggsData J) (i : ι) (z : ℂ) (b : L) (v : ℂ) :=
  splitCoeff b (R.dag i z b) (conj v)

theorem realBar_adjoint (R : HiggsData J) (i : ι) (z : ℂ) (x : L) (v : ℂ) :
    realBar R i z (R.dag i z x) v = splitCoeff x (R.dag i z x) v := by
  simp only [realBar,splitCoeff,dag_square,conj_conj,add_comm]

theorem realBar_herm (R : HiggsData J) (i : ι) (z : ℂ) (x : L) (v : ℂ) :
    R.dag i z (realBar R i z x v) = realBar R i z x v := by
  simp only [realBar,splitCoeff,map_smulₛₗ,map_add,dag_square,conj_conj,add_comm]

theorem field_endpoint (hp : HasPair R) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {s : L} (hs : R.dag i z s = s) {f g : ℝ → L}
    (h : ∀ t, Velocity f (g t) t) (k : ∀ t, Velocity g ⁅⁅f t,s⁆,s⁆ t) (v : ℂ) :
    let y := realBar R i z (f 0) v
    let x := realBar R i z (f 1) v
    dot y y + 2 * dot y (realBar R i z (g 0) v) ≤ dot x x := by
  let F := fun t => realBar R i z (f t) v
  let G := fun t => realBar R i z (g t) v
  have hh (r : ℝ) : RateAt F (G r) r := split_rate (h r) (R.dag i z).toLinearMap (conj v)
  have kk (r : ℝ) : RateAt G ⁅⁅F r,s⁆,s⁆ r := by
    unfold F realBar
    rw [← split_double R hz hs]
    exact split_rate (k r) (R.dag i z).toLinearMap (conj v)
  have he := endpoint hp hz hs (f := F) (g := G)
    (fun t => realBar_herm _ _ _ _ _) (fun t => realBar_herm _ _ _ _ _) hh kk
    (c := 0) (by norm_num)
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero,one_mul] using he

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
