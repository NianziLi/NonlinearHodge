import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiStripComparison

noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

namespace ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    {K : KahlerReference n Y} {u v w U V W : ℝ → Y → ℝ}

lemma smooth_slice (h : Joint n u) (t : Seg) : Smooth n (u t.val) := by
  refine ⟨(joint_continuous h).comp (continuous_const.prodMk continuous_id),?_⟩
  intro p
  have hm : ContDiff ℝ ∞ (fun z : Coord n => (t.val,z)) := by fun_prop
  exact (h p).comp hm.contDiffOn (fun _ hz => ⟨t.property,hz⟩)

/- As for the endpoint adjustment in GeodesicPotentialLift, a locally
constant spatial term has no effect on the form or the velocity gradient. -/
private lemma joint_add_local {u : ℝ → Y → ℝ} (hu : Joint n u)
    (g : Y → ℝ → ℝ) (hl : LocallyScalar g) (hs : ∀ y, ContDiff ℝ ∞ (g y)) :
    Joint n (fun t y => u t y + g y t) := by
  intro p
  apply (hu p).add
  intro z hz
  have hc : ContDiffAt ℝ ∞
      (fun x : ℝ × Coord n => g ((chrt n p).symm z.2) x.1) z :=
    ((hs _).comp contDiff_fst).contDiffAt
  have ht : Tendsto (fun x : ℝ × Coord n => (chrt n p).symm x.2)
      (𝓝 z) (𝓝 ((chrt n p).symm z.2)) :=
    ((chrt n p).symm.continuousAt hz.2).tendsto.comp continuous_snd.continuousAt.tendsto
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [ht.eventually (hl _)] with x hx
  simp only [hx]

private lemma differential_add_local {u g : Y → ℝ} (hu : Smooth n u)
    (hg : LocallyScalar g) (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
    fderiv ℝ ((fun y => u y+g y) ∘ (chrt n p).symm) z =
      fderiv ℝ (u ∘ (chrt n p).symm) z := by
  have hd : DifferentiableAt ℝ (u ∘ (chrt n p).symm) z :=
    ((hu.2 p).contDiffAt ((chrt n p).open_target.mem_nhds hz)).differentiableAt
      (by simp)
  have ht := ((chrt n p).symm.continuousAt hz).tendsto
  apply HasFDerivAt.fderiv
  apply (hd.hasFDerivAt.add_const (g ((chrt n p).symm z))).congr_of_eventuallyEq
  filter_upwards [ht.eventually (hg _)] with x hx
  simp only [Function.comp_apply,hx]

private lemma form_add_local (K : KahlerReference n Y) {u g : Y → ℝ}
    (hu : Smooth n u) (hg : LocallyScalar g)
    (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
    kahlerAt K (fun y => u y+g y) p z = kahlerAt K u p z := by
  have he : fderiv ℝ ((fun y => u y+g y) ∘ (chrt n p).symm) =ᶠ[𝓝 z]
      fderiv ℝ (u ∘ (chrt n p).symm) := by
    filter_upwards [(chrt n p).open_target.mem_nhds hz] with x hx
    exact differential_add_local hu hg p x hx
  unfold kahlerAt
  rw [he.fderiv_eq]

variable [CompactSpace Y]

/-- No normalization or endpoint choice is imposed on a lift. If the
forms agree at both endpoints, an affine change on each connected
component aligns the potential values and preserves the equation. -/
theorem SegmentSolution.equal_forms (h : SegmentSolution K u v w) (hv : Joint n v)
    (H : SegmentSolution K U V W)
    (he0 : ∀ p z, z ∈ (chrt n p).target → kahlerAt K (U 0) p z = kahlerAt K (u 0) p z)
    (he1 : ∀ p z, z ∈ (chrt n p).target → kahlerAt K (U 1) p z = kahlerAt K (u 1) p z)
    (t : Seg) (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
    kahlerAt K (u t.val) p z = kahlerAt K (U t.val) p z := by
  let d0 := fun y => U 0 y - u 0 y
  let d1 := fun y => U 1 y - u 1 y
  have h0 : LocallyScalar d0 := same_form_local K
    (smooth_slice H.smooth t0) (smooth_slice h.smooth t0) he0
  have h1 : LocallyScalar d1 := same_form_local K
    (smooth_slice H.smooth t1) (smooth_slice h.smooth t1) he1
  let slope : Y → ℝ := fun y => d1 y-d0 y
  have hsl : LocallyScalar slope := by
    intro y
    filter_upwards [h0 y,h1 y] with x hx0 hx1
    dsimp only [slope]
    rw [hx0,hx1]
  let G : Y → ℝ → ℝ := fun y t => t * slope y + d0 y
  have hGl : LocallyScalar G := by
    intro y
    filter_upwards [h0 y,hsl y] with x hx0 hxs
    funext t
    dsimp only [G]
    rw [hx0,hxs]
  have hGs : ∀ y, ContDiff ℝ ∞ (G y) := by
    intro y
    change ContDiff ℝ ∞ (fun t : ℝ => t * slope y + d0 y)
    fun_prop
  have hGd : ∀ y t, HasDerivAt (G y) (slope y) t := by
    intro y t
    have hd := (hasDerivAt_id' t).mul_const (slope y)
    rw [one_mul] at hd
    exact hd.add_const (d0 y)
  let f := fun s y => u s y + G y s
  let g := fun s y => v s y + slope y
  have hloc (s : ℝ) : LocallyScalar (fun y => G y s) := by
    intro y
    filter_upwards [hGl y] with x hx
    exact congrFun hx s
  have hform (s : Seg) (q : Y) (r : Coord n) (hr : r ∈ (chrt n q).target) :
      kahlerAt K (f s.val) q r = kahlerAt K (u s.val) q r :=
    form_add_local K (smooth_slice h.smooth s) (hloc s.val) q r hr
  have hsol : SegmentSolution K f g w := by
    refine ⟨joint_add_local h.smooth G hGl hGs,?_,?_,?_⟩
    · intro s y
      exact ⟨(h.time s y).1.add (hGd y s.val).hasDerivWithinAt,
        (h.time s y).2.add_const (slope y)⟩
    · intro s q r hr
      rw [hform s q r hr]
      exact h.positive s q r hr
    · intro s y
      have hy := (chrt n y).map_source (mem_chart_source (Coord n) y)
      have hd : spatialD n (g s.val) y = spatialD n (v s.val) y :=
        differential_add_local (smooth_slice hv s) hsl y _ hy
      rw [hform s y _ hy,hd]
      exact h.equation s y
  have hzero : f 0 = U 0 := by
    funext y
    dsimp only [f,G,d0]
    ring
  have hone : f 1 = U 1 := by
    funext y
    dsimp only [f,G,slope,d0,d1]
    ring
  rw [← hform t p z hz,segment_solution_unique hsol H hzero hone t]

end ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
end
