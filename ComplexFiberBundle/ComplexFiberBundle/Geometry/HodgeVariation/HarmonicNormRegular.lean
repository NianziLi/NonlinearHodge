import ComplexFiberBundle.Geometry.Energy.PartialEnergy
import ComplexFiberBundle.Geometry.Energy.EnergyFirstVariation
import Mathlib.Analysis.Calculus.ParametricIntegral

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
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ProductVariation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint local regularity on individual curve charts suffices for
regularity of the weighted integral at a given parameter. -/
theorem weighted_regular (N : Partition j) {f : V → ι → ℂ → ℝ} {y : V}
    (hf : ∀ i z, z ∈ (j.e i).target →
      ContDiffAt ℝ 2 (fun p : V × ℂ => f p.1 i p.2) (y,z)) :
    ContDiffAt ℝ 2 (fun t => N.integral (f t)) y := by
  unfold Partition.integral
  apply ContDiffAt.sum
  intro a _
  let L := fun t z => N.wt a z * f t (N.win a).idx z
  have hN : IsOpen {p | ContDiffAt ℝ 2 (Function.uncurry L) p} :=
    isOpen_iff_mem_nhds.mpr fun p (hp : ContDiffAt ℝ 2 (Function.uncurry L) p) =>
      hp.eventually (by simp)
  have hin : ({y} : Set V) ×ˢ N.support a ⊆ {p | ContDiffAt ℝ 2 (Function.uncurry L) p} := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t = y at ht
    subst t
    have hw : ContDiffAt ℝ 2 (N.wt a) z :=
      (N.smoothWeight a _ z (N.inside a hz)).of_le (by simp)
    exact (hw.comp (y,z) contDiffAt_snd).mul (hf _ _ (N.inside a hz))
  obtain ⟨U,R,hU,_,hy,hR,h⟩ :=
    generalized_tube_lemma isCompact_singleton (N.compact a) hN hin
  have hd : ContDiffOn ℝ 2 (Function.uncurry L) (U ×ˢ N.support a) := by
    intro p hp
    exact (show ContDiffAt ℝ 2 (Function.uncurry L) p from
      h ⟨hp.1,hR hp.2⟩).contDiffWithinAt
  have hI := ContDiffOn.parametric_integral (μ := volume) (f := L) (n := 2)
    hU (N.compact a) Subset.rfl hd (N.compact a).measure_lt_top.ne
  exact hI.contDiffAt (hU.mem_nhds (hy (mem_singleton y)))

/-- Read each coefficient in the algebraic dual. No norm or auxiliary
metric on the Lie algebra is used. -/
def RegularField (j : CurveAtlas X ι) (y : V) (a : V → ι → ℂ → L) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ 2 (fun p : V × ℂ => l (a p.1 i p.2)) (y,z)

theorem regular_killing {y : V} {a b : V → ι → ℂ → L}
    (ha : RegularField j y a) (hb : RegularField j y b)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ 2 (fun p : V × ℂ => (kill (a p.1 i p.2) (b p.1 i p.2)).re) (y,z) := by
  let e := Module.finBasis ℂ L
  let f := fun p : V × ℂ => kill (a p.1 i p.2) (b p.1 i p.2)
  have h : f = fun p => ∑ k, e.coord k (a p.1 i p.2) * kill (e k) (b p.1 i p.2) :=
    funext fun _ => killing_expansion _ _
  apply Complex.reCLM.contDiff.contDiffAt.comp (f := f) (y,z)
  rw [h]
  refine ContDiffAt.sum fun k _ => ?_
  exact (ha i z hz (e.coord k)).mul (hb i z hz (LieModule.traceForm ℂ L L (e k)))

variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The norm density in a moving coframe, written with separate
coefficient functions for Φ and its compact adjoint. -/
def frameDensity (F : Family M j) (a b : M × W → ι → ℂ → L)
    (v : M × W) (i : ι) (z : ℂ) : ℝ :=
  2 * det ((beltrami F v.1).v i z) * (kill (a v i z) (b v i z)).re

theorem frame_integral_regular (F : Family M j) (N : Partition j)
    {a b : M × W → ι → ℂ → L}
    (ha : RegularField j (0,0) a) (hb : RegularField j (0,0) b) :
    ContDiffAt ℝ 2 (fun v => N.integral (frameDensity F a b v)) (0,0) := by
  refine weighted_regular N (f := frameDensity F a b) ?_
  intro i z hz
  have hc : ContDiffAt ℝ 2 (fun p : (M × W) × ℂ => (F.m p.1.1).v i p.2) ((0,0),z) :=
    by
      have hs : ContDiffAt ℝ 2 (fun p : M × ℂ => (F.m p.1).v i p.2) (0,z) :=
        (F.smooth i z hz).of_le (by simp)
      exact hs.comp (f := fun p : (M × W) × ℂ => (p.1.1,p.2)) ((0,0),z)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ 2 (fun p : (M × W) × ℂ => (beltrami F p.1.1).v i p.2) ((0,0),z) :=
    contDiffAt_const.mul hc
  have hd : ContDiffAt ℝ 2 (fun p : (M × W) × ℂ => det ((beltrami F p.1.1).v i p.2)) ((0,0),z) := by
    simp only [det, Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff.contDiffAt.comp _ hg
    have hi := Complex.imCLM.contDiff.contDiffAt.comp _ hg
    exact contDiffAt_const.sub ((hr.mul hr).add (hi.mul hi))
  exact (contDiffAt_const.mul hd).mul (regular_killing ha hb i z hz)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
