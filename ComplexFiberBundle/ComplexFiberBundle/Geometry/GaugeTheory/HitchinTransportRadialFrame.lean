import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinMatrixConnectionAtlas
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinGlobalAdjointGauge

/-! # The radial input to global adjoint reconstruction -/

noncomputable section

open CategoryTheory Set Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

universe u
variable {ι M A : Type u} [TopologicalSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  {cover : TransportCover ι M} {family : ℝ → MatrixConnectionAtlas E cover A}

/-- Restricting the global transport variation to a compatible
coordinate chart supplies the radial transport proof used in global
adjoint reconstruction. The assumed smoothness here concerns the
connection and its first variation as spatial one-forms. -/
def MatrixConnectionAtlas.FixedFrameFamily.toAdjointRadialFrameAt
    (data : MatrixConnectionAtlas.FixedFrameFamily family) (i : ι) (x : M)
    (center : chartAt E x x ∈ ((family 0).chart i).target)
    (agree : EqOn ((family 0).chart i).symm (chartAt E x).symm ((family 0).chart i).target)
    (smooth : ContDiffOn ℝ ∞ ((family 0).connection i) ((family 0).chart i).target)
    (variationSmooth : ContDiffOn ℝ ∞ (data.variation i) ((family 0).chart i).target) :
    AdjointRadialFrameAt (E := E) (data.localTransport i) x where
  domain := ((family 0).chart i).target
  openDomain := ((family 0).chart i).open_target
  center := center
  connection := (family 0).connection i
  variation := data.variation i
  connection_smooth := smooth
  variation_smooth := variationSmooth
  paths := by
    intro y hy
    let e := (family 0).chart i
    have cont : Continuous (fun v : E => y + v) := continuous_const.add continuous_id
    have near : ∀ᶠ v : E in 𝓝 0, y + v ∈ e.target :=
      ((e.open_target.preimage cont).mem_nhds (by simpa only [mem_preimage, add_zero] using hy))
    filter_upwards [near] with v hv
    have segment (t : Time) : y + t.val • v ∈ e.target := by
      have h := ((family 0).convex i).lineMap_mem hy hv t.property
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left] at h
      simpa only [add_comm y] using h
    let radial := radialPath y v segment
    let γ : Path (e.symm y) (e.symm (y + v)) :=
      ⟨⟨fun t => e.symm (radial t).val, e.continuousOn_symm.restrict.comp radial.continuous⟩,
        by change e.symm (y + (0 : ℝ) • v) = e.symm y; simp,
        by change e.symm (y + (1 : ℝ) • v) = e.symm (y + v); simp⟩
    have patch (t : unitInterval) : γ t ∈ cover.domain i := by
      rw [← (family 0).source_eq i]
      exact e.map_target (segment t)
    have h := data.localTransport_path_of_range_subset γ i patch
    dsimp only at h
    have left : e (e.symm y) = y := e.right_inv hy
    have right : e (e.symm (y + v)) = y + v := e.right_inv hv
    change _ = radialTransport ((family 0).connection i) (e (e.symm y))
        (e (e.symm (y + v)) - e (e.symm y)) ∧
      _ = radialTransportVariation ((family 0).connection i) (data.variation i) (e (e.symm y))
        (e (e.symm (y + v)) - e (e.symm y)) at h
    rw [left, right, add_sub_cancel_left] at h
    rw [← agree hy, ← agree hv]
    exact ⟨⟦γ⟧,h⟩

end NonlinearHodge.PaperGeometry.RelativeHolonomy
