import NonlinearBKNMorphism.Examples.Sections.TorusCharts
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The real connection of Example 4.18

The tangent charts on the product torus have identity fiber transition.
Thus a constant splitting in these coordinates defines a smooth connection
in the sense used for Sections 2 and 3.
-/
noncomputable section

namespace NonlinearBKNMorphism.Examples.Square
open NonlinearBKNMorphism.Sections
open NzLean.DifferentialGeometry.Bundle214
open Complex Filter Topology
open scoped Manifold ContDiff

local notation "B" => (ℂ × ℂ)
local notation "X" => (Torus × Torus)
local notation "I₀" => 𝓘(ℝ, ℂ)
local notation "I₁" => 𝓘(ℝ, B)
local notation "I₂" => (ModelWithCorners.prod I₁ I₁)
local notation "TX" => (TangentBundle I₁ X)

scoped instance productCharts : ChartedSpace B X := prodChartedSpace ℂ Torus ℂ Torus

scoped instance productManifold : IsManifold I₁ ∞ X := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := I₀) (I' := I₀) (n := ∞) Torus Torus

private theorem translated (x y : Torus) (hx : y ∈ (chartAt ℂ x).source) :
    ∃ c : ℂ, ((chartAt ℂ x) ∘ (chartAt ℂ y).symm) =ᶠ[𝓝 (chartAt ℂ y y)] fun z => z + c := by
  let a := (covering.surjective x).choose
  let b := (covering.surjective y).choose
  have hy : y ∈ (chart b).source := mem_chart_source ℂ y
  have hp : π (chart b y) ∈ (chart a).source := by rw [chart_right _ hy]; exact hx
  change ∃ c : ℂ, ((chart a) ∘ (chart b).symm) =ᶠ[𝓝 (chart b y)] fun z => z + c
  rw [chart_symm]
  exact chart_translation _ _ hp

theorem product_transition (x y : X) (hy : y ∈ (chartAt B x).source) :
    fderiv ℝ ((chartAt B x) ∘ (chartAt B y).symm) (chartAt B y y) =
      ContinuousLinearMap.id ℝ B := by
  obtain ⟨c,hc⟩ := translated x.1 y.1 hy.1
  obtain ⟨d,hd⟩ := translated x.2 y.2 hy.2
  have eq : ((chartAt B x) ∘ (chartAt B y).symm) =ᶠ[𝓝 (chartAt B y y)]
      (fun z : B => z + (c,d)) := by
    filter_upwards [continuous_fst.continuousAt.eventually hc,
      continuous_snd.continuousAt.eventually hd] with z hz hw
    exact Prod.ext hz hw
  have hh : HasFDerivAt (fun z : B => z + (c,d)) (ContinuousLinearMap.id ℝ B)
      (chartAt B y y) := (hasFDerivAt_id _).add_const _
  exact eq.fderiv_eq.trans hh.fderiv

theorem coordinate (x : X) (p : TX) (hp : p.1 ∈ (chartAt B x).source) :
    (trivializationAt B (TangentSpace I₁) x p).2 = p.2 := by
  rw [TangentBundle.trivializationAt_apply]
  change fderivWithin ℝ ((chartAt B x) ∘ (chartAt B p.1).symm) (Set.range (id : B → B))
    (chartAt B p.1 p.1) p.2 = _
  rw [Set.range_id, fderivWithin_univ, product_transition _ _ hp]
  rfl

theorem smooth_on_tangent (L : B →L[ℝ] B) :
    ContMDiff I₂ I₂ ∞ (fun p : TX => (⟨p.1, L p.2⟩ : TX)) := by
  intro p
  have hid : ContMDiffAt I₂ I₂ ∞ (fun q : TX => q) p := contMDiffAt_id
  obtain ⟨hproj, hvec⟩ := Bundle.contMDiffAt_totalSpace_iff.mp hid
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hproj, ?_⟩
  have h := (L.contDiff.contMDiff.contMDiffAt.comp p hvec :
    ContMDiffAt I₂ I₁ ∞ (fun q : TX => L (trivializationAt B
      (TangentSpace I₁) p.1 q).2) p)
  apply h.congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt.preimage_mem_nhds ((chartAt B p.1).open_source.mem_nhds
    (mem_chart_source B p.1))] with q hq
  change (trivializationAt B (TangentSpace I₁) p.1 (⟨q.1, L q.2⟩ : TX)).2 =
    L (trivializationAt B (TangentSpace I₁) p.1 q).2
  rw [coordinate _ q hq]
  exact coordinate p.1 ⟨q.1, L q.2⟩ hq

theorem derivative_fst (x : X) :
    (mfderiv I₁ I₀ Prod.fst x : B →L[ℝ] ℂ) = ContinuousLinearMap.fst ℝ ℂ ℂ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

def graphSection : SmoothSection ℂ ℂ (@Prod.fst Torus Torus) where
  map := sectionMap
  smooth := by rw [modelWithCornersSelf_prod]; exact smooth_section
  right := section_right

/-- Horizontal lift for the graph of a real-linear map in the two
translation frames. Zero gives the product connection. -/
def graphConnection (A : ℂ →L[ℝ] ℂ) : RealConnection ℂ ℂ (@Prod.fst Torus Torus) where
  smoothProjection := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  lift _ := (LinearMap.id : ℂ →ₗ[ℝ] ℂ).prod A.toLinearMap
  right x b := DFunLike.congr_fun (derivative_fst x) (b, A b)
  smooth := by
    let L : B →L[ℝ] B := ContinuousLinearMap.id ℝ B -
      ((ContinuousLinearMap.id ℝ ℂ).prod A).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
    convert smooth_on_tangent L using 1
    funext p
    simp only [bundleD, derivative_fst]
    rfl

theorem graph_du (s : Torus) (v : ℂ) : du graphSection s v = (v, lift v) := by
  have h := mfderiv_prodMk (mdifferentiableAt_id (I := I₀) (x := s))
    (smooth_u.mdifferentiable (by decide) s)
  rw [mfderiv_id] at h
  change mfderiv I₀ I₁ sectionMap s v = _
  rw [modelWithCornersSelf_prod]
  exact (DFunLike.congr_fun h v).trans (Prod.ext rfl (DFunLike.congr_fun (derivative_u s) v))

theorem flatSection : Sections.IsFlat graphSection (graphConnection lift) := by
  apply (isFlat_iff _ _).mpr
  exact graph_du

/-- Along the section, the untwisted product connection differentiates
the second component, whereas the connection shifted by θ + θ̄ makes
the derivative vanish. -/
theorem product_derivative (s : Torus) (v : ℂ) :
    (realDerivative graphSection (graphConnection 0) s v).val = (0, lift v) := by
  rw [realDerivative_apply, graph_du]
  change (v, lift v) - (v, (0 : ℂ)) = _
  exact Prod.ext (sub_self v) (sub_zero _)

theorem shift (v : ℂ) : lift v = -1 * v + 1 * (starRingEnd ℂ) v := by
  rw [lift_apply, neg_mul, one_mul, one_mul]
  abel

theorem flat_connection_iff (A : ℂ →L[ℝ] ℂ) :
    Sections.IsFlat graphSection (graphConnection A) ↔ A = lift := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have h₀ := (isFlat_iff _ _).mp h 0 v
    rw [graph_du] at h₀
    exact (congrArg Prod.snd h₀).symm
  · rintro rfl
    exact flatSection

/-- The actual flatness condition on a smooth section and failure
of the Higgs equations for the same section. -/
theorem flat_section_not_higgs :
    Sections.IsFlat graphSection (graphConnection lift) ∧
    ∀ x, ¬ (torusComponents x).IsHiggs :=
  ⟨flatSection, fun x => (example418.2.2.2 x).2⟩

end NonlinearBKNMorphism.Examples.Square
