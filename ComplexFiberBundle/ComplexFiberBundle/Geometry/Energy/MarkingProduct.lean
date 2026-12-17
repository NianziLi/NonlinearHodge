import ComplexFiberBundle.Geometry.Energy.GaugeEnergyCharts
import ComplexFiberBundle.Geometry.Energy.MarkedSemiharmonicEnergy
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
namespace ProductVariation
variable {X ι Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {j : CurveAtlas X ι}
open Set

/-- Change of marking by pulling the chosen coordinates themselves back.
No choice of an isotopy, lift along parameter curves, or chart Jacobians
is required. -/
def remarked (j : CurveAtlas X ι) (σ : Z ≃ₜ X) : CurveAtlas Z ι where
  e i := σ.toOpenPartialHomeomorph.trans (j.e i)
  cover x := by
    obtain ⟨i,hi⟩ := j.cover (σ x)
    exact ⟨i,mem_univ _,hi⟩
  compatible i k x hi hk := by
    change DifferentiableAt ℂ (fun z => j.e k (σ (σ.symm ((j.e i).symm z)))) (j.e i (σ x))
    simp only [Homeomorph.apply_symm_apply]
    exact j.compatible i k _ hi.2 hk.2

variable (σ : Z ≃ₜ X) (M : Partition j)

theorem remarked_target (i : ι) :
    ((remarked j σ).e i).target = (j.e i).target := by
  ext z
  exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

def remarkedPartition : Partition (remarked j σ) where
  win a := {
    idx := (M.win (σ a)).idx
    K := σ ⁻¹' (M.win (σ a)).K
    f x := (M.win (σ a)).f (σ x)
    compact := σ.isCompact_preimage.mpr (M.win (σ a)).compact
    inside := fun _ hx => ⟨mem_univ _,(M.win (σ a)).inside hx⟩
    smooth := by
      intro i z hz
      rw [remarked_target] at hz
      change ContDiffAt ℝ 1 (fun w => (M.win (σ a)).f (σ (σ.symm ((j.e i).symm w)))) z
      simp only [Homeomorph.apply_symm_apply]
      exact (M.win (σ a)).smooth i z hz
    nn := fun x => (M.win (σ a)).nn (σ x)
    off := fun x hx => (M.win (σ a)).off (σ x) hx
    center := (M.win (σ a)).center }
  patches := M.patches.map σ.symm.toEquiv.toEmbedding
  cover := by
    intro x
    obtain ⟨a,ha,hp⟩ := M.cover (σ x)
    refine ⟨σ.symm a,Finset.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
    change 0 < (M.win (σ (σ.symm a))).f (σ x)
    rwa [Homeomorph.apply_symm_apply]
  smooth := by
    intro a i z hz
    rw [remarked_target] at hz
    change ContDiffAt ℝ ∞ (fun w => (M.win (σ a)).f (σ (σ.symm ((j.e i).symm w)))) z
    simp only [Homeomorph.apply_symm_apply]
    exact M.smooth (σ a) i z hz

theorem remarked_support (a : X) :
    (remarkedPartition σ M).support (σ.symm a) = M.support a := by
  change (fun x => j.e (M.win (σ (σ.symm a))).idx (σ x)) ''
    (σ ⁻¹' (M.win (σ (σ.symm a))).K) = M.support a
  rw [Homeomorph.apply_symm_apply]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨σ x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨σ.symm x,?_,?_⟩
    · simpa using! hx
    · simp

theorem remarked_mass (x : Z) :
    (remarkedPartition σ M).mass x = M.mass (σ x) := by
  change (∑ a ∈ M.patches.map σ.symm.toEquiv.toEmbedding, (M.win (σ a)).f (σ x)) = _
  rw [Finset.sum_map]
  change (∑ a ∈ M.patches, (M.win (σ (σ.symm a))).f (σ x)) = _
  unfold Windows.mass
  apply Finset.sum_congr rfl
  intro a _
  rw [Homeomorph.apply_symm_apply]

theorem remarked_wt (a : X) (z : ℂ) :
    (remarkedPartition σ M).wt (σ.symm a) z = M.wt a z := by
  unfold Partition.wt Windows.weight
  rw [remarked_mass]
  change (M.win (σ (σ.symm a))).f (σ (σ.symm ((j.e (M.win (σ (σ.symm a))).idx).symm z))) /
    M.mass (σ (σ.symm ((j.e (M.win (σ (σ.symm a))).idx).symm z))) = _
  rw [σ.apply_symm_apply a]
  simp only [Homeomorph.apply_symm_apply]

theorem remarked_integral (d : ι → ℂ → ℝ) :
    (remarkedPartition σ M).integral d = M.integral d := by
  unfold Partition.integral
  rw [show (remarkedPartition σ M).patches = M.patches.map σ.symm.toEquiv.toEmbedding from rfl,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  have he : σ.symm.toEquiv.toEmbedding a = σ.symm a := rfl
  rw [he,remarked_support]
  have hi : ((remarkedPartition σ M).win (σ.symm a)).idx = (M.win a).idx := by
    change (M.win (σ (σ.symm a))).idx = _
    rw [Homeomorph.apply_symm_apply]
  simp only [hi,remarked_wt]

end ProductVariation
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
