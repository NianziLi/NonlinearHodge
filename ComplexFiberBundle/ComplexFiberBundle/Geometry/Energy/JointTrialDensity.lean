import ComplexFiberBundle.Geometry.Energy.SmoothBeltramiParameters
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


namespace Parametric
open Reduction Reduction.Harmonic MetricJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniform_small [CompactSpace X] (F : Family E j) :
    ∀ᶠ x in 𝓝 0, admissible (F.m x) 1 := by
  choose k hk using j.cover
  let f := fun p : E × X => ‖higgsFactor * (F.m p.1).v (k p.2) (j.e (k p.2) p.2)‖
  have he (x : E) (w : X) (i : ι) (hi : w ∈ (j.e i).source) :
      f (x,w) = ‖higgsFactor * (F.m x).v i (j.e i w)‖ := by
    change ‖higgsFactor * (F.m x).v (k w) (j.e (k w) w)‖ = _
    rw [norm_mul,norm_mul,norm_change _ _ _ w (hk w) hi]
  have hf (w : X) : ContinuousAt f (0,w) := by
    have hw : ContinuousAt (fun p : E × X => (p.1,j.e (k w) p.2)) (0,w) :=
      continuousAt_fst.prodMk_nhds (((j.e (k w)).continuousAt (hk w)).comp continuousAt_snd)
    have hp := (continuousAt_const (y := higgsFactor) |>.mul
      ((F.smooth (k w) _ ((j.e (k w)).map_source (hk w))).continuousAt.comp (f := fun p : E × X => (p.1,j.e (k w) p.2)) hw)).norm
    apply hp.congr
    filter_upwards [continuousAt_snd.eventually ((j.e (k w)).open_source.mem_nhds (hk w))]
      with p hu
    exact (he p.1 p.2 _ hu).symm
  have hin : ({0} : Set E) ×ˢ (univ : Set X) ⊆ interior {p | f p < 1/16} := by
    rintro ⟨x,w⟩ ⟨hx,_⟩
    change x = 0 at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 ((0:E),w), f p < (1/16:ℝ)
    apply (hf w).eventually (gt_mem_nhds _)
    simp only [f,F.center (k w) _ ((j.e (k w)).map_source (hk w)),mul_zero,norm_zero]
    positivity
  obtain ⟨U,V,hu,_,h₀,hv,hw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hin
  filter_upwards [hu.mem_nhds (h₀ (mem_singleton 0))] with x hx
  intro i z hz
  have he' := he x ((j.e i).symm z) i ((j.e i).map_target hz)
  rw [(j.e i).right_inv hz] at he'
  rw [ofReal_one,one_mul,← he']
  exact le_of_lt (interior_subset (hw ⟨hx,hv (mem_univ _)⟩))

theorem joint_density (P : HiggsData J) (a : Hol J)
    (F : Family E j) (t : ℝ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => density P a (F.m p.1) t i p.2) (0,z) := by
  let b := fun p : E × ℂ => (t:ℂ)*higgsFactor*(F.m p.1).v i p.2
  have hs (v : ℂ) : ContDiffAt ℝ ∞ (fun p => structureAt (b p) v) (0,z) := by
    have hb : ContDiffAt ℝ ∞ b (0,z) := contDiffAt_const.mul (F.smooth i z hz)
    exact (structure_smooth (b (0,z)) v (by simp [b,F.center i z hz])).comp
      (f := fun p => (b p,v)) (0,z) (hb.prodMk contDiffAt_const)
  have hf (f : E × ℂ → ℂ) (h : ContDiffAt ℝ ∞ f (0,z)) (l : L →ₗ[ℂ] ℂ) :
      ContDiffAt ℝ ∞ (fun p : E × ℂ => l (realForm P a i p.2 (f p))) (0,z) := by
    simp only [realForm,splitCoeff,map_add,map_smul,smul_eq_mul]
    exact (h.mul ((a.property.2.1 i z hz l).comp (f := Prod.snd) _ contDiffAt_snd)).add
      ((Complex.conjCLE.contDiff.contDiffAt.comp _ h).mul
        (((barStar P a).property.2.1 i z hz l).comp (f := Prod.snd) _ contDiffAt_snd))
  have hw (v u : ℂ) : ContDiffAt ℝ ∞
      (fun p : E × ℂ => kill (realForm P a i p.2 v)
        (realForm P a i p.2 (structureAt (b p) u))) (0,z) := by
    rw [show (fun p : E × ℂ => kill (realForm P a i p.2 v)
        (realForm P a i p.2 (structureAt (b p) u))) = _
      from funext fun _ => killing_expansion _ _]
    apply ContDiffAt.sum
    intro n _
    exact (hf (fun _ => v) contDiffAt_const ((Module.finBasis ℂ L).coord n)).mul
      (hf _ (hs u) (LieModule.traceForm ℂ L L ((Module.finBasis ℂ L) n)))
  exact (Complex.reCLM.contDiff.contDiffAt).comp (0,z)
    ((contDiffAt_const (c := (-2:ℂ))).mul ((hw 1 I).sub (hw I 1)))

theorem joint_error (P : HiggsData J) (F : Family E j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => errorDensity P (F.m p.1) i p.2) (0,z) := by
  have hn : ContDiff ℝ ∞ normSq := by
    have e : (fun v => normSq v) = fun v => 1 - det v := by
      funext v
      simp [det]
    rw [show ⇑normSq = _ from e]
    exact contDiff_const.sub det_smooth
  exact (contDiffAt_const.mul (hn.contDiffAt.comp _
    (contDiffAt_const.mul (F.smooth i z hz)))).mul (joint_density P _ F 0 i z hz)

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
