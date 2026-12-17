import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : OpenPartialHomeomorph G V) (h1 : 1 ∈ e.source) (h0 : e 1 = 0)

namespace IdentityCoordinates

omit [IsTopologicalGroup G] [Group G] [TopologicalSpace G] in
theorem analytic_of_diff_near {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {f : W → V} {x : W}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : AnalyticAt ℂ f x := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let : IsScalarTower ℝ ℂ V :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  let : IsScalarTower ℝ ℂ W :=
    ⟨fun r c w => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c w⟩
  obtain ⟨U,hU,ho,hx⟩ := _root_.eventually_nhds_iff.mp h
  exact MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (fun y hy => (hU y hy).differentiableWithinAt) x hx

def productCoord (x : V × V) := e (e.symm x.1 * e.symm x.2)

/-- Both multiplications needed to recenter an overlap are regular:
first remove the old parameter, then insert the new one. -/
def Good (g : G) : Prop :=
  g ∈ e.source ∧ g⁻¹ ∈ e.source ∧
  AnalyticAt ℂ (productCoord e) (e g⁻¹,e g) ∧
  AnalyticAt ℂ (productCoord e) (e g,0)

include h1 h0 in
theorem good_near_one (hm : AnalyticAt ℂ (productCoord e) (0,0)) :
    ∀ᶠ g in 𝓝 (1 : G), Good e g := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have h : Tendsto e (𝓝 1) (𝓝 0) := h0 ▸ (e.continuousAt h1).tendsto
  have hi : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using (continuous_inv.tendsto (1 : G))
  have h₂ := hm.eventually_analyticAt
  exact (e.open_source.eventually_mem h1).and
    ((hi.eventually (e.open_source.eventually_mem h1)).and
      ((((h.comp hi).prodMk_nhds h).eventually h₂).and
        ((h.prodMk_nhds tendsto_const_nhds).eventually h₂)))

include h1 h0 in
omit [FiniteDimensional ℂ V] in
/-- At any point of an overlap write the transition as two products
in the identity chart. This needs no differentiability at arbitrary
parameters of the originally given chart. -/
theorem overlap (c : G) (x : V) (hx : x ∈ e.target)
    (hg : Good e (e.symm x)) (hb : Good e (c * e.symm x)) :
    AnalyticAt ℂ (fun z => e (c * e.symm z)) x := by
  let g := e.symm x
  let b := c * g
  let d := fun z => productCoord e (e g⁻¹,z)
  have hd : AnalyticAt ℂ d x := hg.2.2.1.comp_of_eq
    (analyticAt_const.prod analyticAt_id) (Prod.ext rfl (e.right_inv hx).symm)
  have de (z : V) : d z = e (g⁻¹ * e.symm z) := by
    change e (e.symm (e g⁻¹) * e.symm z) = _
    rw [e.left_inv hg.2.1]
  have hdx : d x = 0 := by
    rw [de,show e.symm x = g from rfl,inv_mul_cancel,h0]
  have ht : Tendsto (fun z => g⁻¹ * e.symm z) (𝓝 x) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := g⁻¹)).mul (e.continuousAt_symm hx).tendsto
    rwa [show e.symm x = g from rfl,inv_mul_cancel] at h
  apply (hb.2.2.2.comp_of_eq (analyticAt_const.prod hd) (Prod.ext rfl hdx)).congr
  filter_upwards [ht.eventually (e.eventually_left_inverse h1)] with z hz
  change e (e.symm (e b) * e.symm (d z)) = _
  rw [e.left_inv hb.1,de,hz]
  simp only [g,mul_assoc,mul_inv_cancel_left]

def translate (a : G) : OpenPartialHomeomorph G V :=
  (Homeomorph.mulLeft a).symm.toOpenPartialHomeomorph.trans e

abbrev atlasOfIdentity (h1 : (1 : G) ∈ e.source) : ChartedSpace V G where
  atlas := range (translate e)
  chartAt := translate e
  mem_chart_source := by
    intro a
    refine ⟨Set.mem_univ _,?_⟩
    change a⁻¹ * a ∈ e.source
    rwa [inv_mul_cancel]
  chart_mem_atlas a := ⟨a,rfl⟩

include h1 h0 in
/-- Restrict the source only, so that the formulas for reading and
writing coordinates are unchanged everywhere. -/
theorem compatible (U : Set G) (ho : IsOpen U) (hu : (1 : G) ∈ U)
    (hU : ∀ g ∈ U, Good e g) :
    letI := atlasOfIdentity (e.restrOpen U ho) ⟨h1,hu⟩
    IsManifold 𝓘(ℂ,V) ⊤ G := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let p := e.restrOpen U ho
  let : ChartedSpace V G := atlasOfIdentity p ⟨h1,hu⟩
  apply isManifold_of_contDiffOn
  intro f k hf hk
  obtain ⟨a,rfl⟩ := (show f ∈ range (translate p) from hf)
  obtain ⟨b,rfl⟩ := (show k ∈ range (translate p) from hk)
  intro x hx
  have hx' : x ∈ (translate p a).target ∧
      (translate p a).symm x ∈ (translate p b).source := hx.1
  have ht : x ∈ e.target := hx'.1.1.1
  have ha : e.symm x ∈ U := (p.map_target hx'.1.1).2
  have hb : b⁻¹ * (a * e.symm x) ∈ U := hx'.2.2.2
  rw [← mul_assoc] at hb
  have hr := overlap e h1 h0 (b⁻¹ * a) x ht (hU _ ha) (hU _ hb)
  have hh : ContDiffAt ℂ ⊤ (fun z => e (b⁻¹ * (a * e.symm z))) x := by
    simp only [← mul_assoc]
    exact hr.contDiffAt
  exact hh.contDiffWithinAt

end IdentityCoordinates
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
