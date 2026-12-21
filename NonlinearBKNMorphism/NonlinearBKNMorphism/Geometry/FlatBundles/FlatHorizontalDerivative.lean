import NonlinearBKNMorphism.Geometry.FlatBundles.FlatComparisonCharts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # From horizontal chart differentials to flat transition functions -/

noncomputable section
open Filter Set Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u
variable (B Y : ComplexManifold.{u})

/-- The coordinate-free zero-derivative criterion on an open set of a
complex manifold. Both the source and target may require several charts. -/
theorem locallyConstant_of_mfderiv_zero {U : Set B.carrier} (openU : IsOpen U)
    (f : B.carrier → Y.carrier)
    (diff : ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model) f x)
    (zero : ∀ x ∈ U, mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model) f x = 0) :
    IsLocallyConstant (fun x : U => f x.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  let e := chartAt B.model x.val
  let d := chartAt Y.model (f x.val)
  let U' := U ∩ f ⁻¹' d.source
  let V := e.target ∩ e.symm ⁻¹' U'
  let g : B.model → Y.model := d ∘ f ∘ e.symm
  have hU' : IsOpen U' :=
    (show ContinuousOn f U from fun z hz => (diff z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage openU d.open_source
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hU'
  have d0 (z : B.model) (hz : z ∈ V) : HasMFDerivAt 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model) g z 0 := by
    have h1 : MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) e.symm z :=
      (mdifferentiable_chart _).symm.mdifferentiableAt hz.1
    have h2 := (diff (e.symm z) hz.2.1).hasMFDerivAt
    rw [zero _ hz.2.1] at h2
    have h3 : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) d (f (e.symm z)) :=
      (mdifferentiable_chart _).mdifferentiableAt hz.2.2
    simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] using
      h3.hasMFDerivAt.comp z (h2.comp z h1.hasMFDerivAt)
  have hdiff : DifferentiableOn ℂ g V := fun z hz =>
    (mdifferentiableAt_iff_differentiableAt.mp (d0 z hz).mdifferentiableAt).differentiableWithinAt
  have hz : V.EqOn (fderiv ℂ g) 0 := by
    intro z hv
    have hd : HasFDerivAt g (0 : B.model →L[ℂ] Y.model) z := (d0 z hv).hasFDerivAt
    exact hd.fderiv
  let L := V ∩ g ⁻¹' {d (f x.val)}
  have openL : IsOpen L := hV.isOpen_inter_preimage_of_fderiv_eq_zero hdiff hz _
  have ex : x.val ∈ e.source := mem_chart_source _ _
  have dx : f x.val ∈ d.source := mem_chart_source _ _
  have inL : e x.val ∈ L := by
    refine ⟨⟨e.map_source ex, ?_⟩, ?_⟩
    · change e.symm (e x.val) ∈ U'
      rw [e.left_inv ex]
      exact ⟨x.property, dx⟩
    · change d (f (e.symm (e x.val))) = _
      rw [e.left_inv ex]
  have nb := (e.isOpen_inter_preimage openL).mem_nhds (show x.val ∈ e.source ∩ e ⁻¹' L from ⟨ex,inL⟩)
  filter_upwards [(continuous_subtype_val.continuousAt (x := x)).preimage_mem_nhds nb] with z h
  have hsrc := h.2.1.2.2
  have eq := h.2.2
  change f (e.symm (e z.val)) ∈ d.source at hsrc
  change d (f (e.symm (e z.val))) = d (f x.val) at eq
  rw [e.left_inv h.1] at hsrc eq
  exact d.injOn hsrc dx eq

/-- For a complex product atlas it suffices to check that derivatives of
the fiber-coordinate changes along horizontal base vectors vanish. -/
theorem flat_of_mfderiv_zero {ι : Type u} (Z : FiberBundleCore ι B.carrier Y.carrier)
    (diff : ∀ i j (y : Y.carrier) (b : B.carrier), b ∈ Z.baseSet i ∩ Z.baseSet j →
      MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model) (fun z => Z.coordChange i j z y) b)
    (zero : ∀ i j (y : Y.carrier) (b : B.carrier), b ∈ Z.baseSet i ∩ Z.baseSet j →
      mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model) (fun z => Z.coordChange i j z y) b = 0) :
    Flat Z :=
  fun i j y => locallyConstant_of_mfderiv_zero B Y ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j))
    _ (diff i j y) (zero i j y)

end NonlinearHodge.PaperGeometry.FlatCharts
