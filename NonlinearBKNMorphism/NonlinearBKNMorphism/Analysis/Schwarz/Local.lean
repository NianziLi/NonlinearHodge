module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# Vanishing differential on a complex manifold

The local constancy proof specializes the proof of
FlatCharts.locallyConstant_of_mfderiv_zero to the whole manifold, avoiding
the dependencies on suspension reconstruction.
-/

public noncomputable section

open Set Filter
open scoped Manifold Topology

namespace NonlinearBKNMorphism.Schwarz

variable {M N E F : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℂ, F) 1 N]

/-- Vanishing of the holomorphic derivative implies local constancy, in
arbitrary target and source charts. -/
theorem locallyConstant_of_zero {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f)
    (hz : ∀ x, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x = 0) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  let e := chartAt E x
  let d := chartAt F (f x)
  let U := e.target ∩ e.symm ⁻¹' (f ⁻¹' d.source)
  let g : E → F := d ∘ f ∘ e.symm
  have ho : IsOpen U := e.isOpen_inter_preimage_symm (d.open_source.preimage hf.continuous)
  have hd (z : E) (h : z ∈ U) : HasFDerivAt g (0 : E →L[ℂ] F) z := by
    have he : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm z :=
      (mdifferentiable_chart _).symm.mdifferentiableAt h.1
    have hf := (hf (e.symm z)).hasMFDerivAt
    rw [hz] at hf
    have h' : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,F) d (f (e.symm z)) :=
      (mdifferentiable_chart _).mdifferentiableAt h.2
    have hd' : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,F) g z 0 := by
      simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] using
        h'.hasMFDerivAt.comp z (hf.comp z he.hasMFDerivAt)
    exact hd'.hasFDerivAt
  let L := U ∩ g ⁻¹' {d (f x)}
  have hol : IsOpen L := ho.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun z h => (hd z h).differentiableAt.differentiableWithinAt)
    (fun z h => (hd z h).fderiv) _
  have ex : x ∈ e.source := mem_chart_source _ _
  have dx : f x ∈ d.source := mem_chart_source _ _
  have hL : e x ∈ L := by
    refine ⟨⟨e.map_source ex, ?_⟩, ?_⟩
    · change f (e.symm (e x)) ∈ d.source
      rwa [e.left_inv ex]
    · change d (f (e.symm (e x))) = _
      rw [e.left_inv ex]
  filter_upwards [(e.isOpen_inter_preimage hol).mem_nhds
    (show x ∈ e.source ∩ e ⁻¹' L from ⟨ex, hL⟩)] with z h
  have hs : f (e.symm (e z)) ∈ d.source := h.2.1.2
  have he : d (f (e.symm (e z))) = d (f x) := h.2.2
  rw [e.left_inv h.1] at hs he
  exact d.injOn hs dx he


end NonlinearBKNMorphism.Schwarz
