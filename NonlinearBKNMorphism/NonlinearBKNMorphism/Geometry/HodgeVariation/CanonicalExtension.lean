import NonlinearBKNMorphism.Geometry.HodgeVariation.CurvePotential

noncomputable section
open Filter Topology Set Metric Complex
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem smooth00_mem (h : ComplexAtlas X) (f : X → ℂ)
    (hf : ∀ x, ContDiffAt ℝ ∞ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) :
    f ∈ forms X 0 0 := by
  intro i x hx
  let e := chartAt ℂ i
  let t := chartAt ℂ x
  have ht := mem_chart_source ℂ x
  have hu : t.source ∈ 𝓝 (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact t.open_source.mem_nhds ht
  have hv : ContDiffAt ℝ ∞ (f ∘ t.symm) ((t ∘ e.symm) (e x)) := by
    rw [Function.comp_apply,e.left_inv hx]
    exact hf x
  rw [coeff00]
  apply (hv.comp (e x) ((h i x x hx ht).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds hu] with w hw
  exact congrArg f (t.left_inv hw).symm

theorem continuous00 (f : ↥(forms X 0 0)) : Continuous f.val := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  apply ((smooth00_germ f x).self_of_nhds.continuousAt.comp (e.continuousAt hx)).congr
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg f.val (e.left_inv hy)

theorem extend_germ [T2Space X] (h : ComplexAtlas X) (x : X)
    {F : ℂ → ℂ} (hf : ContDiff ℝ ∞ F) :
    ∃ f : ↥(forms X 0 0), (f.val ∘ (chartAt ℂ x).symm) =ᶠ[𝓝 (chartAt ℂ x x)] F := by
  classical
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let χ : ContDiffBump (e x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let K := e.symm '' closedBall (e x) r
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hs)
  have hu : K ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hs hz)
  let f := fun y => if y ∈ e.source then χ (e y) • F (e y) else 0
  have hoff (y : X) (hy : y ∉ K) : f y = 0 := by
    by_cases he : y ∈ e.source
    · have hl : r ≤ dist (e y) (e x) :=
        le_of_not_gt fun ht => hy ⟨e y,mem_closedBall.mpr ht.le,e.left_inv he⟩
      simp [f,he,χ.zero_of_le_dist hl]
    simp [f,he]
  have hf' : f ∈ forms X 0 0 := by
    apply smooth00_mem h
    intro y
    let t := chartAt ℂ y
    have hy := mem_chart_source ℂ y
    have ha : Tendsto t.symm (𝓝 (t y)) (𝓝 y) := by
      simpa only [t.left_inv hy] using (t.continuousAt_symm (t.map_source hy)).tendsto
    by_cases he : y ∈ e.source
    · have he' : ContDiffAt ℝ ∞ (e ∘ t.symm) (t y) :=
        (h y x y hy he).contDiffAt.restrict_scalars ℝ
      apply ((χ.contDiff.smul hf).contDiffAt.comp (t y) he').congr_of_eventuallyEq
      filter_upwards [ha (e.open_source.mem_nhds he)] with z hz
      exact ite_eq_left hz
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [ha (hk.isClosed.isOpen_compl.mem_nhds (mt (@hu y) he))] with z hz
    exact hoff _ hz
  refine ⟨⟨f,hf'⟩,?_⟩
  filter_upwards [closedBall_mem_nhds (e x) χ.rIn_pos,
    e.open_target.mem_nhds (e.map_source hx)] with z hz hz'
  change f (e.symm z) = F z
  simp [f,e.map_target hz',e.right_inv hz',χ.one_of_mem_closedBall hz]

theorem local_potential [T2Space X] (h : ComplexAtlas X) (α : ↥(forms X 1 1)) (x : X) :
    ∃ f : ↥(forms X 0 0), (dd h f).val =ᶠ[𝓝 x] α.val := by
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  have hs : ContDiffOn ℝ ∞ (coeff 1 1 α.val x) e.target := by
    intro z hz
    have ht := smooth 1 1 α x (e.symm z) (e.map_target hz)
    change ContDiffAt ℝ ∞ _ (e (e.symm z)) at ht
    rw [e.right_inv hz] at ht
    exact ht.contDiffWithinAt
  obtain ⟨F,hF,hF'⟩ := local_ddbar e.open_target hs (e.map_source hx)
  obtain ⟨f,he⟩ := extend_germ h x hF
  have he' : dz (f.val ∘ e.symm) =ᶠ[𝓝 (e x)] dz F :=
    (eventually_eventually_nhds.mpr he).mono fun _ h' => dz_congr h'
  refine ⟨f,?_⟩
  filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx).eventually hF',
    (e.continuousAt hx).eventually (eventually_eventually_nhds.mpr he')] with y hy hy' hy''
  have ha := dd_at h f x y hy
  rw [dbar_congr_germ hy'',hy',coeff_at _ _ _ hy,coeff_at _ _ _ hy] at ha
  exact mul_left_cancel₀ (by simp [change_ne h hy]) ha.symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end


noncomputable section
open Filter Topology Set Metric Complex
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

def stokesAtlas (h : ComplexAtlas X) : CurveAtlas X X where
  e := chartAt ℂ
  cover x := ⟨x,mem_chart_source ℂ x⟩
  compatible i k x hi hk := (h i k x hi hk).differentiableAt

open scoped Classical in
def stokesCoeff (a : ↥(forms X 1 0)) (i : X) (z : ℂ) : ℂ :=
  if z ∈ (chartAt ℂ i).target then coeff 1 0 a.val i z else 0

theorem stokesCoeff_germ (a : ↥(forms X 1 0)) (i : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ i).target) :
    stokesCoeff a i =ᶠ[𝓝 z] coeff 1 0 a.val i := by
  filter_upwards [(chartAt ℂ i).open_target.mem_nhds hz] with w hw
  exact ite_eq_left hw

def stokesForm (h : ComplexAtlas X) (a : ↥(forms X 1 0)) :
    CurveStokes.ScalarOneForm (stokesAtlas h) where
  coeff := stokesCoeff a
  off i z hz := ite_eq_right hz
  smooth i z hz := by
    let e := chartAt ℂ i
    have ht := smooth 1 0 a i (e.symm z) (e.map_target hz)
    change ContDiffAt ℝ ∞ _ (e (e.symm z)) at ht
    rw [e.right_inv hz] at ht
    exact (ht.of_le (by simp)).congr_of_eventuallyEq (stokesCoeff_germ a i hz)
  glue i k x hi hk := by
    let e := chartAt ℂ i
    let t := chartAt ℂ k
    have hs := (coeff_transfer h 1 a.val hi hk).self_of_nhds
    change coeff 1 0 a.val i (e x) =
      deriv (t ∘ e.symm) (e x) ^ (1:ℤ) * coeff 1 0 a.val k ((t ∘ e.symm) (e x)) at hs
    rw [zpow_one,Function.comp_apply,e.left_inv hi] at hs
    change stokesCoeff a i (e x) = deriv (t ∘ e.symm) (e x) * stokesCoeff a k (t x)
    rw [(stokesCoeff_germ a i (e.map_source hi)).self_of_nhds,
      (stokesCoeff_germ a k (t.map_source hk)).self_of_nhds,hs]

theorem divergence_at (h : ComplexAtlas X) (a : ↥(forms X 1 0)) (i x : X)
    (hx : x ∈ (chartAt ℂ i).source) :
    (stokesForm h a).divergence i (chartAt ℂ i x) =
      (coeff 1 1 (delta h 1 a).val i (chartAt ℂ i x)).re := by
  change (PlanarDolbeault.dbar (stokesCoeff a i) (chartAt ℂ i x)).re = _
  rw [PlanarDolbeault.dbar_congr (stokesCoeff_germ a i ((chartAt ℂ i).map_source hx)),
    ← delta_at h 1 a i x hx]
  simp only [PlanarDolbeault.dbar,dbar,antiPart_apply,smul_eq_mul,mul_one]

def normForm (a : ↥(forms X 1 0)) : ↥(forms X 1 1) :=
  ⟨fun x => a.val x * star (a.val x),by
    intro i x hx
    have hs := smooth 1 0 a i x hx
    have he : coeff 1 1 (fun y => a.val y * star (a.val y)) i =
        fun z => coeff 1 0 a.val i z * star (coeff 1 0 a.val i z) := by
      funext z
      simp only [coeff,zpow_one,zpow_zero,mul_one,star_mul]
      ring
    rw [he]
    exact hs.mul (conjCLE.contDiff.contDiffAt.comp _ hs)⟩

theorem normForm_at (a : ↥(forms X 1 0)) (i : X) (z : ℂ) :
    (coeff 1 1 (normForm a).val i z).re = ‖coeff 1 0 a.val i z‖ ^ 2 := by
  have he : coeff 1 1 (normForm a).val i z =
      coeff 1 0 a.val i z * star (coeff 1 0 a.val i z) := by
    simp only [normForm,coeff,zpow_one,zpow_zero,mul_one,star_mul]
    ring
  rw [he,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- A compactly supported positive density of rank one is never ∂̄-exact
unless its generating one-form vanishes. -/
theorem nonexact [T2Space X] [CompactSpace X] [Nonempty X] (h : ComplexAtlas X) :
    ∃ α : ↥(forms X 1 1), α ∉ LinearMap.range (delta h 1) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f,hf⟩ := extend_germ h x (F := id) contDiff_id
  let b := gradient h f
  have hb : b.val x = 1 := by
    have ht := gradient_at h f x x (mem_chart_source ℂ x)
    rw [coeff_center,dz_congr hf,dz_hol differentiableAt_id,deriv_id] at ht
    exact ht.symm
  refine ⟨normForm b,?_⟩
  rintro ⟨a,ha⟩
  have hn (i : X) (z : ℂ) (hz : z ∈ (chartAt ℂ i).target) :
      0 ≤ (stokesForm h a).divergence i z := by
    let e := chartAt ℂ i
    have hv := divergence_at h a i (e.symm z) (e.map_target hz)
    rw [ha,normForm_at] at hv
    change (stokesForm h a).divergence i (e (e.symm z)) = ‖_‖ ^ 2 at hv
    rw [e.right_inv hz] at hv
    rw [hv]
    exact sq_nonneg _
  have hz := (stokesForm h a).divergence_eq_zero hn x (chartAt ℂ x x)
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
  rw [divergence_at h a x x (mem_chart_source ℂ x),ha,normForm_at,coeff_center,hb] at hz
  simp at hz

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
