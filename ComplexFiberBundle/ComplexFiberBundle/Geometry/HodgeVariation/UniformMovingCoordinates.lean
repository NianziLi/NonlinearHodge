import ComplexFiberBundle.Geometry.HodgeVariation.MotionCoordinateSmoothness
import ComplexFiberBundle.Geometry.HodgeVariation.UnifiedDiskPatch
import ComplexFiberBundle.Geometry.HodgeVariation.AcrossHiggsFamilies

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas OrbitDefect
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

private theorem axes_det (L : Plane →L[ℝ] Plane) :
    LinearMap.det (axes.toContinuousLinearMap.comp
      (L.comp axes.symm.toContinuousLinearMap)).toLinearMap = jacobian L := by
  have e0 : axes.symm (Pi.single 0 (1:ℝ)) = axisX := by
    ext <;> simp [axes,LinearEquiv.finTwoArrow,axisX]
  have e1 : axes.symm (Pi.single 1 (1:ℝ)) = axisY := by
    ext <;> simp [axes,LinearEquiv.finTwoArrow,axisY]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, e0, e1]
  change (L axisX).1 * (L axisY).2 - (L axisY).1 * (L axisX).2 = _
  rw [mul_comm (L axisY).1]
  rfl

theorem oriented {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (a : ComplexAtlas S) :
    Oriented (surfaceAtlas a) := by
  intro i j z hz hy
  let p := real (chartAt ℂ i)
  let q := real (chartAt ℂ j)
  let x := p.symm (axes.symm z)
  have hp : axes.symm z ∈ p.target := hz
  have hx : x ∈ (chartAt ℂ i).source := p.map_target hp
  have hx' : x ∈ (chartAt ℂ j).source := hy
  have hd : DirectAt (q ∘ p.symm) (p x) :=
    change_direct hx hx' (a i j x hx hx') (a j i x hx' hx)
  rw [show p x = axes.symm z from p.right_inv hp] at hd
  obtain ⟨L,dL,hL⟩ := hd.pos
  have hf := axes.hasFDerivAt.comp z (dL.comp z axes.symm.hasFDerivAt)
  change 0 < LinearMap.det (fderiv ℝ (axes ∘ (q ∘ p.symm) ∘ axes.symm) z).toLinearMap
  rw [hf.fderiv,axes_det]
  exact hL

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison.UnifiedDiskPatch
open SurfaceMarking SurfaceMarking.MarkedAtlas SurfaceMarking.RadialMark
open DeRhamCharts OrbitDefect OrbitDefect.ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- In each uniform patch the complex motion of every point of the
reference surface appears in the moving charts of the given family. -/
theorem marked_atlas (a : ComplexAtlas S) :
    let _ := smoothCharts S
    ∀ A : UnifiedDiskPatch.{u,v} (orientation a) g,
      Oriented (surfaceAtlas a) ∧
      MarkedCoordinates (manifoldBase A.R.base (3*g-3))
        (surfaceAtlas a) (A.R.familyCharts A.m) ∧
      BundleTypes.SurfaceCharts (surfaceAtlas a) (A.R.familyCharts A.m) ∧
      ∀ (b : A.R.base) x i, AnalyticAt ℂ
        (fun q => A.R.familyCharts A.m ((chartAt (Coord (3*g-3)) b).symm q) i x) b.val := by
  intro _ A
  have h := A.R.marked_coordinates a A.hm
  refine ⟨oriented a,h,⟨?_,?_,?_,?_⟩,?_⟩
  · exact h.hol.1
  · intro i
    exact (h.op i).preimage continuous_swap
  · intro i p hp
    exact (h.cont i p.swap hp).comp (f := Prod.swap) continuous_swap.continuousAt
  · intro b i j x hi hj
    let u := chartAt (Coord (3*g-3)) b
    have h₀ := A.R.forward_smooth a A.hm b i j x hi hj
    have he : u.symm b.val = b := u.left_inv (mem_chart_source _ _)
    have hd := h₀.comp ((surfaceAtlas a).c j x)
      (f := fun y : Fin 2 → ℝ => (b.val,y)) (contDiffAt_const.prodMk contDiffAt_id)
    change ContDiffAt ℝ ∞ (fun y => A.R.familyCharts A.m (u.symm b.val) i
      (((surfaceAtlas a).c j).symm y)) _ at hd
    rw [he] at hd
    exact hd
  · intro b x i
    let u := chartAt (Coord (3*g-3)) b
    apply (A.R.analytic_parameter A.m b x i).congr
    have hb : b.val ∈ u.target := u.map_source (mem_chart_source _ b)
    filter_upwards [u.open_target.mem_nhds hb] with q hq
    have he : (u.symm q).val = q := u.right_inv hq
    change (A.R.chart i (q,A.m x)).2 = (A.R.chart i ((u.symm q).val,A.m x)).2
    rw [he]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison.UnifiedDiskPatch

end
