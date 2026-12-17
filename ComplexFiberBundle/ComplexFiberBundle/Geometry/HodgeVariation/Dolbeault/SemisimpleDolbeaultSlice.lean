import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleCompatiblePatch

/-! # Dolbeault coordinates on a fixed fiber

In a holomorphic adapted chart, fixing the base point gives a smooth
parametrization of the fiber whose real differential is complex linear.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

universe u v
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} (m : LocalVariation.{u,v} D x)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IW" => 𝓘(ℝ,m.W)
local notation "JX" => 𝓘(ℂ,D.total.model)
local notation "JW" => 𝓘(ℂ,m.W)

def fiberB (w : m.W) : D.total.carrier := m.a.chart.symm (w,D.projection x)

def coordB (y : D.total.carrier) : m.W := (m.a.chart y).1

/-- Finite dimensionality of the fiber coordinates follows from the
vertical tangent frame of the adapted chart. -/
theorem finiteW_complex : FiniteDimensional ℂ m.W := by
  letI : FiniteDimensional ℂ (TangentSpace JX x) := inferInstanceAs (FiniteDimensional ℂ D.total.model)
  exact FiniteDimensional.of_surjective (m.a.verticalFrame m.hx).toLinearMap
    (m.a.verticalFrame m.hx).surjective

theorem coordB_smooth : ContMDiffAt IX IW ∞ m.coordB x := by
  letI : FiniteDimensional ℂ m.W := m.finiteW_complex
  letI : CompleteSpace m.W := FiniteDimensional.complete ℂ m.W
  let e := chartAt D.total.model x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hp := e.map_source hx
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt hp).tendsto
  have hol (y) (hy : y ∈ m.a.chart.source) : MDifferentiableAt JX JW m.coordB y :=
    mdifferentiableAt_fst.comp y (m.a.holChart y hy)
  have h : ∀ᶠ t in 𝓝 (e x), DifferentiableAt ℂ (m.coordB ∘ e.symm) t := by
    filter_upwards [e.open_target.mem_nhds hp,
      ht (m.a.chart.open_source.mem_nhds m.hx)] with t ht hy
    exact mdifferentiableAt_iff_differentiableAt.mp ((hol _ hy).comp t
      ((mdifferentiable_chart (I := JX) x).mdifferentiableAt_symm ht))
  have d := MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt h
  apply contMDiffAt_iff.mpr
  exact ⟨(hol _ m.hx).continuousAt, by
    simpa [e, mfld_simps] using d.contDiffWithinAt (s := Set.range IX)⟩

theorem fiberB_through : m.fiberB (m.coordB x) = x := by
  unfold fiberB coordB
  rw [← m.a.adapted x m.hx, Prod.mk.eta, m.a.chart.left_inv m.hx]

theorem fiberB_back :
    ∀ᶠ y in 𝓝 x, D.projection y = D.projection x → m.fiberB (m.coordB y) = y := by
  filter_upwards [m.a.chart.open_source.mem_nhds m.hx] with y hy
  intro he
  unfold fiberB coordB
  rw [← he, ← m.a.adapted y hy, Prod.mk.eta, m.a.chart.left_inv hy]

/-- The fiber slice is a holomorphic parametrization over a constant base point. -/
theorem fiberB_local :
    ∀ᶠ w in 𝓝 (m.coordB x), ContMDiffAt IW IX ∞ m.fiberB w ∧
      D.projection (m.fiberB w) = D.projection x ∧
      ∀ u : m.W, mfderiv IW IX m.fiberB w (Complex.I • u) =
        Complex.I • (show D.total.model from mfderiv IW IX m.fiberB w u) := by
  letI : FiniteDimensional ℂ m.W := m.finiteW_complex
  let i : m.W → m.W × S.carrier := fun w => (w,D.projection x)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hm : i (m.coordB x) ∈ m.a.chart.target := by
    have he : i (m.coordB x) = m.a.chart x := Prod.ext rfl (m.a.adapted x m.hx).symm
    rw [he]
    exact m.a.chart.map_source m.hx
  have op := m.a.chart.open_target.preimage hi
  have hol (w) (hw : w ∈ i ⁻¹' m.a.chart.target) : MDifferentiableAt JW JX m.fiberB w :=
    (m.a.holInverse _ hw).comp w (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  filter_upwards [op.mem_nhds hm] with w hw
  refine ⟨Submersion.smoothAt_of_holomorphicCoordinate op hol w hw, ?_, ?_⟩
  · change D.projection (m.a.chart.symm (i w)) = D.projection x
    rw [← m.a.adapted _ (m.a.chart.map_target hw), m.a.chart.right_inv hw]
  · intro u
    rw [(ChernConnection.mfderiv_real_of_holomorphic (hol w hw)).mfderiv]
    exact map_smul (show m.W →L[ℂ] D.total.model from mfderiv JW JX m.fiberB w) Complex.I u

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation
