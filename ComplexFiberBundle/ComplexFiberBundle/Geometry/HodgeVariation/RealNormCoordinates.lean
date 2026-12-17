import ComplexFiberBundle.Geometry.HodgeVariation.FixedNormCoordinates
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private mixed_term split_integral restrict_term from ComplexFiberBundle.Geometry.HodgeVariation.FixedNormCoordinates
open private directional_values from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
open private plane_det from ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

variable {X ι Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {j' : CurveAtlas Y κ}

private theorem swap_term_real (A : Partition j) (B : Partition j') (f : X ≃ₜ Y)
    (h : ι → ℂ → ℝ) (h' : κ → ℂ → ℝ)
    (hd : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k (f ((j.e i).symm w))) z)
    (hg : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      h i z =
        |(fderiv ℝ (fun w => j'.e k (f ((j.e i).symm w))) z).det| *
        h' k (j'.e k (f ((j.e i).symm z))))
    (a : X) (b : Y) :
    (∫ z in A.support a, mixed_term A B f h a b z) =
      ∫ z in B.support b, mixed_term B A f.symm h' b a z := by
  let i := (A.win a).idx
  let k := (B.win b).idx
  let e := ((j.e i).symm.trans f.toOpenPartialHomeomorph).trans (j'.e k)
  have hs (z : ℂ) : z ∈ e.source ↔
      z ∈ (j.e i).target ∧ f ((j.e i).symm z) ∈ (j'.e k).source :=
    ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,Set.mem_univ _⟩,hz.2⟩⟩
  have ht (z : ℂ) : z ∈ e.target ↔
      z ∈ (j'.e k).target ∧ f.symm ((j'.e k).symm z) ∈ (j.e i).source :=
    ⟨fun hz => ⟨hz.1,hz.2.2⟩,fun hz => ⟨hz.1,Set.mem_univ _,hz.2⟩⟩
  rw [restrict_term A B f h a b e.source e.open_source.measurableSet hs,
    restrict_term B A f.symm h' b a e.target e.open_target.measurableSet ht]
  have he (z : ℂ) (hz : z ∈ e.source) : ContDiffAt ℝ ∞ e z := hd i k z hz.1.1 hz.2
  have hf : ∀ z ∈ e.source, HasFDerivAt e (fderiv ℝ e z) z :=
    fun z hz => ((he z hz).differentiableAt (by simp)).hasFDerivAt
  rw [integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    (f := e) (f' := fun z => fderiv ℝ e z) hf (mixed_term B A f.symm h' b a)]
  refine setIntegral_congr_fun e.open_source.measurableSet fun z hz => ?_
  have hinv : (j'.e k).symm (e z) = f ((j.e i).symm z) := (j'.e k).left_inv hz.2
  have hh : h i z = |(fderiv ℝ e z).det| * h' k (e z) := hg i k z hz.1.1 hz.2
  change A.weight a ((j.e i).symm z) * h i z * B.weight b (f ((j.e i).symm z)) =
    |(fderiv ℝ e z).det| * (B.weight b ((j'.e k).symm (e z)) * h' k (e z) *
      A.weight a (f.symm ((j'.e k).symm (e z))))
  rw [hh,hinv,f.symm_apply_apply]
  ring

/-- Change smooth real coordinates and both partitions simultaneously. -/
theorem partition_integral_transfer_real (A : Partition j) (B : Partition j') (f : X ≃ₜ Y)
    (h : ι → ℂ → ℝ) (h' : κ → ℂ → ℝ)
    (hc : ∀ i z, z ∈ (j.e i).target → ContinuousAt (h i) z)
    (hc' : ∀ k z, z ∈ (j'.e k).target → ContinuousAt (h' k) z)
    (hd : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k (f ((j.e i).symm w))) z)
    (hg : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      h i z = |(fderiv ℝ (fun w => j'.e k (f ((j.e i).symm w))) z).det| *
        h' k (j'.e k (f ((j.e i).symm z)))) :
    A.integral h = B.integral h' := by
  rw [split_integral A B f h hc,split_integral B A f.symm h' hc',Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    swap_term_real A B f h h' hd hg a b

/-- The real Jacobian of a Beltrami coordinate with complex linear
derivative r and complex antilinear derivative μr. -/
theorem scalar_bar_det {f : ℂ → ℂ} {z μ r : ℂ}
    (h : ScalarBar f z (μ*r)) (h' : ScalarBar (fun w => conj (f w)) z (conj r))
    (hs : ‖μ‖ < 1) :
    |(fderiv ℝ f z).det| = BeltramiEnergy.det μ * normSq r := by
  obtain ⟨h₁,h₂⟩ := directional_values h h'
  have he : (fderiv ℝ f z).det = BeltramiEnergy.det μ * normSq r := by
    rw [plane_det,h₁,h₂]
    simp only [BeltramiEnergy.det,normSq_apply,mul_re,mul_im,
      I_re,I_im,add_re,add_im,sub_re,sub_im]
    ring
  rw [he,abs_of_nonneg (mul_nonneg (BeltramiEnergy.det_pos hs).le (normSq_nonneg _))]

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
