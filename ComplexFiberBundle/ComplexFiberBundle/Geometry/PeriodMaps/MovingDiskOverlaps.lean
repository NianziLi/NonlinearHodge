import ComplexFiberBundle.Geometry.PeriodMaps.MovingProjectionDisks

noncomputable section
open Filter Topology Set
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.MovingDisk
open CechEstimate
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    {f : X → S} {s : S}

local instance productModel : ChartedSpace (E × ℂ) (E × ℂ) := chartedSpaceSelf _

variable (i j : MovingDisk D E f s)

def K : Set ℂ := {z | ‖z‖ ≤ 1 ∧ i.param (chartAt E s s) z ∈ j.source ∧
    ‖j.read (i.param (chartAt E s s) z)‖ ≤ 3/4}

private theorem central_base {z : ℂ} (hz : ‖z‖ ≤ 1) : f (i.param (chartAt E s s) z) = s :=
  ((i.regular z hz).self_of_nhds.2.2.1).trans
    ((chartAt E s).left_inv (mem_chart_source E s))

private theorem central_continuous {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt (i.param (chartAt E s s)) z := by
  have h : ContinuousAt (fun w : ℂ => (chartAt E s s,w)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact ((i.regular z hz).self_of_nhds.1.continuousAt.comp h)

private theorem disk_continuous {r : ℝ} (hr : r ≤ 1) :
    ContinuousOn (i.param (chartAt E s s)) (Metric.closedBall (0 : ℂ) r) := by
  intro z hz
  have hz' : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  exact (i.central_continuous (hz'.trans hr)).continuousWithinAt

theorem compact_K [T2Space X] : IsCompact (i.K j) := by
  have he : i.K j = Disk ∩ (i.param (chartAt E s s)) ⁻¹'
      (j.param (chartAt E s s) '' Metric.closedBall (0 : ℂ) (3/4)) := by
    ext z
    constructor
    · rintro ⟨hz,hm,hn⟩
      have h := j.param_read _ hm
      rw [i.central_base hz] at h
      exact ⟨by simpa [Disk] using hz,_,by simpa using hn,h⟩
    · rintro ⟨hz,w,hw,he⟩
      have hw' : ‖w‖ ≤ 3/4 := by simpa using hw
      have hr := (j.regular w (by linarith)).self_of_nhds
      refine ⟨by simpa [Disk] using hz,?_⟩
      rw [← he]
      exact ⟨hr.2.1,hr.2.2.2.symm ▸ hw'⟩
  rw [he]
  have hc := (isCompact_closedBall (0 : ℂ) (3/4)).image_of_continuousOn
    (j.disk_continuous (by norm_num))
  exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((i.disk_continuous le_rfl).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      hc.isClosed) inter_subset_left

theorem K_near {z : ℂ} (hz : z ∈ i.K j) :
    ∀ᶠ p in 𝓝 (chartAt E s s,z), i.param p.1 p.2 ∈ j.mid := by
  apply (i.regular z hz.1).self_of_nhds.1.continuousAt.eventually
  exact j.mid_open.eventually_mem ⟨hz.2.1,hz.2.2.trans_lt (by norm_num)⟩

variable {A : Finset (MovingDisk D E f s)}

theorem K_cover (hA : ∀ x : CurveFiber f s, ∃ d : A, x.val ∈ d.val.inner)
    (a : A) (z : ℂ) (hz : ‖z‖ ≤ 1) : ∃ b : A, z ∈ a.val.K b.val := by
  obtain ⟨b,hb⟩ := hA ⟨_,a.val.central_base hz⟩
  exact ⟨b,hz,hb.1,hb.2.le.trans (by norm_num)⟩

theorem inner_cover (family : SmoothProjectiveCurves f)
    (hA : ∀ x : CurveFiber f s, ∃ d : A, x.val ∈ d.val.inner) :
    ∀ᶠ t in 𝓝 (chartAt E s s), ∀ x : CurveFiber f ((chartAt E s).symm t),
      ∃ d : A, x.val ∈ d.val.inner := by
  obtain ⟨hc,_,b,_⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
  let t₀ : ↥b.U := ⟨s,b.center⟩
  have hs : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set (CurveFiber f s)),
      ∃ d : A, (b.chart.symm (t,x)).val ∈ d.val.inner := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨d,hd⟩ := hA ⟨_,b.symm_over (t₀,x)⟩
    have h : Continuous (fun y => (b.chart.symm y).val) :=
      continuous_subtype_val.comp b.chart.symm.continuous
    filter_upwards [h.continuousAt.eventually (d.val.inner_open.eventually_mem hd)] with y hy
    exact ⟨d,hy⟩
  have ho : IsOpenMap (Subtype.val : ↥b.U → S) := b.openSet.isOpenEmbedding_subtypeVal.isOpenMap
  have hU := ho.image_mem_nhds hs
  have ht : Tendsto (chartAt E s).symm (𝓝 (chartAt E s s)) (𝓝 s) := by
    simpa only [(chartAt E s).left_inv (mem_chart_source E s)] using
      ((chartAt E s).continuousAt_symm ((chartAt E s).map_source (mem_chart_source E s))).tendsto
  filter_upwards [ht hU] with t ht'
  intro x
  obtain ⟨u,hu,he⟩ := ht'
  let y : ↥(f ⁻¹' b.U) := ⟨x.val,show f x.val ∈ b.U by rw [x.property,← he]; exact u.property⟩
  have h₁ : (b.chart y).1 = u := by
    apply Subtype.ext
    rw [b.over]
    exact x.property.trans he.symm
  have h₂ : (u,(b.chart y).2) = b.chart y := Prod.ext h₁.symm rfl
  obtain ⟨e,he'⟩ := hu (b.chart y).2 (mem_univ _)
  rw [h₂,b.chart.symm_apply_apply] at he'
  exact ⟨e,he'⟩

/-- Overlap with a moving half disk can occur only over the fixed compact
piece with radius 3/4. Both parameters are kept in compact disks when
one passes to the central fiber. -/
private theorem stable_pair [T2Space X] :
    ∀ᶠ t in 𝓝 (chartAt E s s), ∀ z ∈ Disk, i.param t z ∈ j.inner → z ∈ i.K j := by
  let c := chartAt E s s
  let B := Metric.closedBall (0 : ℂ) (1/2)
  have H : ∀ᶠ t in 𝓝 c, ∀ p ∈ Disk ×ˢ B, ‖p.1‖ ≤ 1 →
      i.param t p.1 = j.param t p.2 → p.1 ∈ i.K j := by
    apply ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_closedBall (0 : ℂ) (1/2))).eventually_forall_of_forall_eventually
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hz' : ‖z‖ ≤ 1 := by simpa [Disk] using hz
    have hw' : ‖w‖ ≤ 1/2 := by simpa [B] using hw
    have hi := (i.regular z hz').self_of_nhds.1.continuousAt
    have hj := (j.regular w (by linarith)).self_of_nhds
    by_cases he : i.param c z = j.param c w
    · have hm : i.param c z ∈ j.source := he.symm ▸ hj.2.1
      have hr : ‖j.read (i.param c z)‖ < 3/4 := by
        rw [he]
        change ‖j.read (j.param (chartAt E s s) w)‖ < 3/4
        rw [show j.read (j.param (chartAt E s s) w) = w from hj.2.2.2]
        linarith
      have h : ContinuousAt (fun p : E × ℂ × ℂ => i.param c p.2.1) (c,z,w) :=
        (i.central_continuous hz').comp (continuousAt_snd.fst)
      have hr' : ContinuousAt (fun p : E × ℂ × ℂ => ‖j.read (i.param c p.2.1)‖) (c,z,w) :=
        ((j.read_hol _ hm).continuousAt.comp
          (f := fun p : E × ℂ × ℂ => i.param c p.2.1) (x := (c,z,w)) h).norm
      filter_upwards [h.eventually (j.open_source.eventually_mem hm),
        hr'.eventually (gt_mem_nhds hr)] with p hp hq
      exact fun h _ => ⟨h,hp,le_of_lt hq⟩
    · have hi' : ContinuousAt (fun p : E × ℂ × ℂ => i.param p.1 p.2.1) (c,z,w) :=
        hi.comp (f := fun p : E × ℂ × ℂ => (p.1,p.2.1)) (x := (c,z,w))
          (continuousAt_fst.prodMk continuousAt_snd.fst)
      have hj' : ContinuousAt (fun p : E × ℂ × ℂ => j.param p.1 p.2.2) (c,z,w) :=
        hj.1.continuousAt.comp (f := fun p : E × ℂ × ℂ => (p.1,p.2.2)) (x := (c,z,w))
          (continuousAt_fst.prodMk continuousAt_snd.snd)
      have h : ∀ᶠ p in 𝓝 (c,z,w), i.param p.1 p.2.1 ≠ j.param p.1 p.2.2 :=
        (hi'.prodMk hj').eventually (isClosed_diagonal.isOpen_compl.eventually_mem he)
      exact h.mono fun _ hp _ heq => (hp heq).elim
  have H' : ∀ᶠ t in 𝓝 c, ∀ z ∈ Disk, f (i.param t z) = (chartAt E s).symm t := by
    apply (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
    intro z hz
    exact (i.regular z (by simpa using hz)).mono fun _ h => h.2.2.1
  filter_upwards [H,H',(chartAt E s).open_target.eventually_mem
    ((chartAt E s).map_source (mem_chart_source E s))] with t ht ht' ht''
  intro z hz hmem
  have he := j.param_read _ hmem.1
  rw [ht' z hz,(chartAt E s).right_inv ht''] at he
  have hB : j.read (i.param t z) ∈ B := by simpa [B] using hmem.2.le
  exact ht (z,j.read (i.param t z)) ⟨hz,hB⟩ (by simpa [Disk] using hz) he.symm

theorem K_stable [T2Space X] (A : Finset (MovingDisk D E f s)) :
    ∀ᶠ t in 𝓝 (chartAt E s s), ∀ a b : A, ∀ z ∈ Disk,
      a.val.param t z ∈ b.val.inner → z ∈ a.val.K b.val := by
  exact eventually_all.mpr fun a => eventually_all.mpr fun b => a.val.stable_pair b.val

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.MovingDisk
