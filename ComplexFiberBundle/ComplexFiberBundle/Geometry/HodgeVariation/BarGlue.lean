import Mathlib

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A local smooth representative is unique pointwise on overlaps because
Lebesgue measure charges every nonempty open subset. A countable subcover
suffices for the assertion almost everywhere. -/
theorem glue_smooth_representative_on {U : Set ℂ} {w : ℂ → ℂ}
    (hlocal : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g V ∧ w =ᵐ[volume.restrict V] g) :
    ∃ h : ℂ → ℂ, ContDiffOn ℝ ∞ h U ∧ h =ᵐ[volume.restrict U] w := by
  classical
  choose V hV hx hs he using fun x : U => hlocal x.val x.property
  choose g hg hw using he
  let h := fun y : ℂ => if hy : y ∈ U then g ⟨y,hy⟩ y else 0
  have e (x : U) : EqOn h (g x) (V x) := by
    intro y hy
    let t : U := ⟨y,hs x hy⟩
    have h₁ : g t =ᵐ[volume.restrict (V t ∩ V x)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hw t).symm
    have h₂ : w =ᵐ[volume.restrict (V t ∩ V x)] g x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hw x)
    have hh := h₁.trans h₂
    have eq := Measure.eqOn_open_of_ae_eq hh ((hV t).inter (hV x))
      ((hg t).continuousOn.mono inter_subset_left) ((hg x).continuousOn.mono inter_subset_right)
    rw [show h y = g t y from dite_eq_left (hs x hy)]
    exact eq (show y ∈ V t ∩ V x from ⟨hx t,hy⟩)
  refine ⟨h,?_,?_⟩
  · intro y hy
    let x : U := ⟨y,hy⟩
    have hh : h =ᶠ[𝓝 y] g x :=
      Filter.eventually_of_mem ((hV x).mem_nhds (hx x)) fun _ ht => e x ht
    exact (((hg x).contDiffAt ((hV x).mem_nhds (hx x))).congr_of_eventuallyEq hh).contDiffWithinAt
  · obtain ⟨T,hT,hc⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
    have hu : U = ⋃ i, V i := by
      refine Subset.antisymm (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩) (iUnion_subset hs)
    have H : h =ᵐ[volume.restrict (⋃ i ∈ T, V i)] w := by
      refine (ae_eq_restrict_biUnion_iff V hT _ _).mpr ?_
      intro x _
      filter_upwards [ae_restrict_mem (hV x).measurableSet,hw x] with y hy hy'
      exact (e x hy).trans hy'.symm
    rwa [hc,← hu] at H

/-- A useful specialization for global smooth cutoffs representing the function locally. -/
theorem glue_smooth_representative {U : Set ℂ} {w : ℂ → ℂ}
    (hlocal : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ w =ᵐ[volume.restrict V] g) :
    ∃ h : ℂ → ℂ, ContDiffOn ℝ ∞ h U ∧ h =ᵐ[volume.restrict U] w := by
  apply glue_smooth_representative_on
  intro x hx
  obtain ⟨V,hV,hx',hs,g,hg,he⟩ := hlocal x hx
  exact ⟨V,hV,hx',hs,g,hg.contDiffOn,he⟩

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
