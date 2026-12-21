import NonlinearBKNMorphism.Examples.Sections.Torus
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The quotient atlas in Example 4.18

The chart inverses are restrictions of the quotient map. Changes of
coordinates are locally translations. We verify the derivative of the
descended section in this atlas, including the non-holomorphicity.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square
open Complex Filter Topology
open scoped Manifold ContDiff

def chart (z : ℂ) : OpenPartialHomeomorph Torus ℂ :=
  (covering.isLocalHomeomorph π lattice).localInverseAt z

theorem chart_symm (z : ℂ) : ⇑(chart z).symm = π :=
  IsLocalHomeomorph.localInverseAt_symm _ _

theorem chart_right (z : ℂ) {s : Torus} (h : s ∈ (chart z).source) : π (chart z s) = s := by
  rw [← chart_symm z]
  exact (chart z).left_inv h

scoped instance charts : ChartedSpace ℂ Torus where
  atlas := Set.range chart
  chartAt s := chart (covering.surjective s).choose
  mem_chart_source s := by
    generalize h : (covering.surjective s).choose = z
    have hz : π z = s := h ▸ (covering.surjective s).choose_spec
    rw [← hz]
    exact (covering.isLocalHomeomorph π lattice).apply_self_mem_localInverseAt_source
  chart_mem_atlas _ := Set.mem_range_self _

theorem chart_translation (z a : ℂ) (h : π a ∈ (chart z).source) :
    ∃ c : ℂ, (fun y => chart z (π y)) =ᶠ[𝓝 a] fun y => y + c := by
  let c := chart z (π a) - a
  have hc : π c = 0 := by rw [show c = _ from rfl, map_sub, chart_right _ h, sub_self]
  have ha : a + c ∈ (chart z).target := by
    rw [show a + c = chart z (π a) from add_sub_cancel _ _]
    exact (chart z).map_source h
  refine ⟨c, ?_⟩
  have ht := (continuousAt_id.add (continuousAt_const (y := c)) : ContinuousAt
    (fun y : ℂ => y + c) a).preimage_mem_nhds ((chart z).open_target.mem_nhds ha)
  filter_upwards [ht] with y hy
  have e := (chart z).right_inv (show y + c ∈ (chart z).target from hy)
  rwa [chart_symm, map_add, hc, add_zero] at e

private theorem manifold (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ] : IsManifold 𝓘(𝕜, ℂ) ∞ Torus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ z hz
  have h : (chart a).symm z ∈ (chart b).source := hz.1.2
  rw [chart_symm] at h
  obtain ⟨c, hc⟩ := chart_translation b z h
  have hd : ContDiffAt 𝕜 ∞ (fun w => chart b (π w)) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc
  change ContDiffWithinAt 𝕜 ∞ (fun w => chart b ((chart a).symm w)) _ z
  rw [chart_symm]
  exact hd.contDiffWithinAt

scoped instance complexManifold : IsManifold 𝓘(ℂ, ℂ) ∞ Torus := manifold ℂ

scoped instance realManifold : IsManifold 𝓘(ℝ, ℂ) ∞ Torus := manifold ℝ

theorem u_in_charts (x : Torus) :
    ∃ c : ℂ, (fun y => chartAt ℂ (u x) (u ((chartAt ℂ x).symm y))) =ᶠ[𝓝 (chartAt ℂ x x)]
      fun y => lift y + c := by
  let a := (covering.surjective x).choose
  let b := (covering.surjective (u x)).choose
  have hx : x ∈ (chart a).source := mem_chart_source ℂ x
  have hu : u x ∈ (chart b).source := mem_chart_source ℂ (u x)
  have hl : π (lift (chart a x)) ∈ (chart b).source := by
    rw [← u_mk, chart_right _ hx]; exact hu
  obtain ⟨c, hc⟩ := chart_translation b _ hl
  refine ⟨c, ?_⟩
  change (fun y => chart b (u ((chart a).symm y))) =ᶠ[𝓝 (chart a x)] _
  simp only [chart_symm, u_mk]
  exact hc.comp_tendsto lift.continuous.continuousAt

theorem smooth_u : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u := by
  intro x
  obtain ⟨c, hc⟩ := u_in_charts x
  refine contMDiffAt_iff.mpr ⟨continuous_u.continuousAt, ?_⟩
  exact ((lift.contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt

theorem smooth_section : ContMDiff 𝓘(ℝ, ℂ) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) ∞ sectionMap :=
  contMDiff_id.prodMk smooth_u

theorem derivative_u (x : Torus) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u x : ℂ →L[ℝ] ℂ) = lift := by
  obtain ⟨c, hc⟩ := u_in_charts x
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u x lift :=
    ⟨continuous_u.continuousAt,
     ((lift.hasFDerivAt.add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩
  exact hd.mfderiv

def torusComponents (x : Torus) : Components ℂ :=
  let d : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u x
  ⟨partial10 d, partial01 d, -1, 1⟩

/-- Example 4.18. The section in the product has second component u.
The two constant Higgs coefficients are -1 and +1. -/
theorem example418 :
    CompactSpace Torus ∧ Function.RightInverse sectionMap Prod.fst ∧
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u ∧
    ∀ x, (torusComponents x).IsFlat ∧ ¬ (torusComponents x).IsHiggs := by
  refine ⟨compact, section_right, smooth_u, fun x => ?_⟩
  have e : torusComponents x = coefficients 0 := by
    unfold torusComponents coefficients
    rw [derivative_u, lift.hasFDerivAt.fderiv]
  rw [e]
  exact ⟨(flat_not_higgs 0).1, (flat_not_higgs 0).2.1⟩

end NonlinearBKNMorphism.Examples.Square
