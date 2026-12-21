import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernArcShift
import NonlinearBKNMorphism.Geometry.KahlerFibrations.LinePrimitiveRegularity
noncomputable section
open Filter Set MeasureTheory
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle


set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {om : Forms n Y} {H : LineAtlas n Y ι}
  {F : HolFlow n Y} {f : ι → Y → ℝ}

/-- A smooth path reconstructed from a short straight segment in one
chart. The frame is arbitrary subject to containing the segment. -/
theorem arc_primitive_local (F : HolFlow n Y) {h : Y → ℝ}
    (hp : ∀ p : Arc H, h (p.point 1) - h (p.point 0) = p.period om F)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    ∀ᶠ y in 𝓝 x, (h ∘ c.param) y - (h ∘ c.param) x =
      ∫ s in (0:ℝ)..1, om c (x+s • (y-x)) (F.W c (x+s • (y-x))) (y-x) := by
  obtain ⟨i,hi⟩ := H.cover (c.param x)
  have hu := inter_mem (c.openDom.mem_nhds hx)
    ((c.hol _ hx).continuousAt ((H.isOpen i).mem_nhds hi))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  let z := fun s : ℝ => x+s • (y-x)
  have hz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      z s ∈ c.dom ∧ c.param (z s) ∈ H.U i := by
    apply hsub
    rw [Metric.mem_ball,dist_eq_norm]
    unfold z
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
      (by rw [← dist_eq_norm];exact hy)
  let p : Arc H := ⟨c,i,z,fun s _ => by unfold z;fun_prop,
    fun s hs => (hz s hs).1,fun s hs => (hz s hs).2⟩
  have ha := hp p
  have h₁ : p.point 1 = c.param y := by
    change c.param (x+(1:ℝ) • (y-x)) = _
    rw [one_smul,add_sub_cancel]
  have h₀ : p.point 0 = c.param x := by
    change c.param (x+(0:ℝ) • (y-x)) = _
    rw [zero_smul,add_zero]
  rw [h₁,h₀] at ha
  refine ha.trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  have hd : HasDerivAt p.z (y-x) s := by
    have hc := ((hasDerivAt_id' s).smul_const (y-x)).const_add x
    rw [one_smul] at hc
    exact hc
  exact congrArg (om p.c (p.z s) (F.W p.c (p.z s))) hd.deriv

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

theorem arc_primitive_smooth (F : HolFlow n Y) {h : Y → ℝ} (ho : Kahler om)
    (hp : ∀ p : Arc H, h (p.point 1) - h (p.point 0) = p.period om F) :
    SmoothPotential (n := n) h ∧ ∀ c : Patch n Y, ∀ x ∈ c.dom,
      fderiv ℝ (h ∘ c.param) x = om c x (F.W c x) := by
  have hf (c : Patch n Y) : ContDiffOn ℝ ∞ (h ∘ c.param) c.dom ∧
      ∀ x ∈ c.dom, fderiv ℝ (h ∘ c.param) x = om c x (F.W c x) := by
    apply line_primitive_regular (β := fun x => om c x (F.W c x)) c.openDom
    · exact (ho.1 c).1.clm_apply ((F.hol c).restrict_scalars ℝ)
    · exact arc_primitive_local F hp c
  refine ⟨⟨continuous_iff_continuousAt.mpr ?_,fun c => (hf c).1⟩,fun c => (hf c).2⟩
  intro y
  obtain ⟨c,_,hy⟩ := smoothPatchCover (n := n) y
  have hc := (hf c).1.continuousOn.continuousAt (c.openDom.mem_nhds (readSpec c hy).1)
  apply (hc.comp (readSpec c hy).2.2.continuousAt).congr
  filter_upwards [c.openImage.mem_nhds hy] with z hz
  exact congrArg h (readSpec c hz).2.1

variable [CompactSpace Y] [T2Space Y]

theorem stabilizer_primitive (ho : Kahler om) (hH : InChernClass H om)
    (hs : ∀ t, Stabilizes H om (F.φ t)) :
    ∃ h : Y → ℝ, SmoothPotential (n := n) h ∧ ∀ c : Patch n Y, ∀ x ∈ c.dom,
      fderiv ℝ (h ∘ c.param) x = om c x (F.W c x) := by
  obtain ⟨f,hf,hω⟩ := chern_metric ho hH
  choose L hL using fun t => isometric_lift ho hf hω (hs t)
  obtain ⟨h,hh⟩ := shift_primitive _ (corrected_ne hL)
  exact ⟨h,arc_primitive_smooth F ho (H := H)
    (fun p => hh _ _ _ (p.phase_velocity hf hω hL))⟩
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
