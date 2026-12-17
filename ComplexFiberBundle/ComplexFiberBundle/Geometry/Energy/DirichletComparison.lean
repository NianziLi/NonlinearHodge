import ComplexFiberBundle.Geometry.Energy.DirichletHermitianRays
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

theorem admissible_near [CompactSpace X] (m : BeltramiRep j) :
    ∀ᶠ t : ℝ in 𝓝 0, admissible m t := by
  filter_upwards [small_near (scaleBeltrami (16:ℂ) m)] with t ht
  intro i z hz
  have h := ht i z hz
  change ‖(t:ℂ)*higgsFactor*((16:ℂ)*m.v i z)‖ < 1 at h
  rw [mul_left_comm,norm_mul,show ‖(16:ℂ)‖ = 16 by norm_num] at h
  linarith

theorem admissible_zero (m : BeltramiRep j) : admissible m 0 := by
  intro i z _
  norm_num

theorem form_cont (P : HiggsData J) (a : Hol J) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (f : ℂ → ℂ) (hf : ContDiffAt ℝ ∞ f z)
    (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (realForm P a i w (f w))) z := by
  simp only [realForm,splitCoeff,map_add,map_smul,smul_eq_mul]
  exact (hf.mul (a.property.2.1 i z hz l)).add
    ((Complex.conjCLE.contDiff.contDiffAt.comp z hf).mul
      ((barStar P a).property.2.1 i z hz l))

theorem density_cont (P : HiggsData J) (a : Hol J) {m : BeltramiRep j} {t : ℝ}
    (h : admissible m t) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContinuousAt (density P a m t i) z := by
  let b := fun w => (t:ℂ)*higgsFactor*m.v i w
  have hb : ‖b z‖ < 1 := by unfold b; linarith [h i z hz]
  have hc (u : ℂ) : ContDiffAt ℝ ∞ (fun w => structureAt (b w) u) z := by
    have hd : ContDiffAt ℝ ∞ b z := contDiffAt_const.mul (m.smooth i z hz)
    exact (structure_smooth (b z) u hb).comp
      (f := fun w => (b w,u)) z (hd.prodMk contDiffAt_const)
  have he (v u : ℂ) : ContDiffAt ℝ ∞
      (fun w => kill (realForm P a i w v) (realForm P a i w (structureAt (b w) u))) z := by
    rw [show (fun w => kill (realForm P a i w v) (realForm P a i w (structureAt (b w) u))) = _
      from funext fun w => killing_expansion _ _]
    apply ContDiffAt.sum
    intro n _
    exact (form_cont P a hz (fun _ => v) contDiffAt_const ((Module.finBasis ℂ L).coord n)).mul
      (form_cont P a hz _ (hc u) (LieModule.traceForm ℂ L L ((Module.finBasis ℂ L) n)))
  exact Complex.continuous_re.continuousAt.comp
    ((continuousAt_const (y := (-2:ℂ))).mul ((he 1 I).continuousAt.sub (he I 1).continuousAt))

def errorDensity (P : HiggsData J) (m : BeltramiRep j) (i : ι) (z : ℂ) :=
  128 * normSq (higgsFactor*m.v i z) * density P (central P) m 0 i z

theorem error_cont (P : HiggsData J) (m : BeltramiRep j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContinuousAt (errorDensity P m i) z :=
  (continuousAt_const.mul (Complex.continuous_normSq.continuousAt.comp
    (continuousAt_const.mul (m.smooth i z hz).continuousAt))).mul
    (density_cont P _ (admissible_zero m) i z hz)

def energy (P : HiggsData J) (M : Partition j) (m : BeltramiRep j)
    (a : Hol J) (t : ℝ) := M.integral (density P a m t)

theorem central_energy (P : HiggsData J) (M : Partition j) (m : BeltramiRep j) :
    energy P M m (central P) = FixedEnergy.energy P M 0 m := by
  funext t
  apply M.congr_density
  intro i z _
  have hf (v : ℂ) : FixedEnergy.field P 0 i z t v = realForm P (central P) i z v := by
    simp [FixedEnergy.field,FixedEnergy.increment,FixedEnergy.symmetric,holStar,barStar,
      dagger,splitCoeff,central,realForm,adjointPart]
  change _ = wedgeDensity (fun v => FixedEnergy.field P 0 i z t v)
    (fun v => FixedEnergy.rotated P 0 m i z t v)
  simp only [density,FixedEnergy.rotated,hf]

theorem integral_mono (M : Partition j) (f g : ι → ℂ → ℝ)
    (hf : ∀ i z, z ∈ (j.e i).target → ContinuousAt (f i) z)
    (hg : ∀ i z, z ∈ (j.e i).target → ContinuousAt (g i) z)
    (h : ∀ i z, z ∈ (j.e i).target → f i z ≤ g i z) :
    M.integral f ≤ M.integral g := by
  unfold Partition.integral
  apply Finset.sum_le_sum
  intro a _
  apply setIntegral_mono_on (M.integrable _ hf a) (M.integrable _ hg a)
    (M.compact a).measurableSet
  intro z hz
  exact mul_le_mul_of_nonneg_left (h _ _ (M.inside a hz))
    (div_nonneg ((M.win a).nn _) (M.mass_pos _).le)


theorem integrate [T2Space X] (M : Partition j) (f g u : ι → ℂ → ℝ)
    (pr : ScalarOneForm j) (c : ℝ)
    (hf : ∀ i z, z ∈ (j.e i).target → ContinuousAt (f i) z)
    (hg : ∀ i z, z ∈ (j.e i).target → ContinuousAt (g i) z)
    (hu : ∀ i z, z ∈ (j.e i).target → ContinuousAt (u i) z)
    (h : ∀ i z, z ∈ (j.e i).target → f i z + 16 * pr.divergence i z + (-c)*u i z ≤ g i z) :
    M.integral f - c*M.integral u ≤ M.integral g := by
  let d := fun i z => 16 * pr.divergence i z
  let e := fun i z => (-c)*u i z
  have hd (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ContinuousAt (d i) z :=
    continuousAt_const.mul (pr.divergence_cont i z hz)
  have he (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ContinuousAt (e i) z :=
    continuousAt_const.mul (hu i z hz)
  have hfd (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContinuousAt (fun w => f i w + d i w) z := (hf i z hz).add (hd i z hz)
  have ht := integral_mono M (fun i z => f i z + d i z + e i z)
    g (fun i z hz => (hfd i z hz).add (he i z hz)) hg h
  rw [M.integral_add' (fun i z => f i z + d i z) e hfd he,M.integral_add' f d hf hd,
    show M.integral d = _ from M.integral_scale 16 pr.divergence,
    show M.integral e = _ from M.integral_scale (-c) u,
    M.stokes pr,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] at ht
  exact ht

theorem comparison [T2Space X] (C : HitchinConnection P D) (M : Partition j)
    {m : BeltramiRep j} {t : ℝ} (ht : admissible m t) (R : Ray P) :
    energy P M m (central P) t - t^2 * M.integral (errorDensity P m) ≤
      energy P M m (R.q 1) t := by
  refine integrate M (density P (central P) m t) (density P (R.q 1) m t) (errorDensity P m)
    (traceSection P R.s) (t^2) (density_cont P _ ht) (density_cont P _ ht) (error_cont P m) ?_
  intro i z hz
  have he := pointwise C R ht hz
  rw [mul_assoc (t:ℂ),normSq_mul,normSq_ofReal] at he
  refine le_trans (le_of_eq ?_) he
  unfold errorDensity
  ring

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
