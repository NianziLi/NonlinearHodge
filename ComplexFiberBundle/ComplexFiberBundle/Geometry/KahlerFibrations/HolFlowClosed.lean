import ComplexFiberBundle.Geometry.KahlerFibrations.HolFlowCoordinates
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

private lemma differentiate_motion {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {z : ℝ × U → U} {W : U → U} {x : U}
    (hs : ContDiffAt ℝ ∞ z (0,x))
    (hw : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => z (t,y)) (W y) 0) (v : U) :
    HasDerivAt (fun t => fderiv ℝ (fun y => z (t,y)) x v) (fderiv ℝ W x v) 0 := by
  let D := fderiv ℝ z
  have hp : ∀ᶠ p in 𝓝 ((0:ℝ),x), DifferentiableAt ℝ z p :=
    ((hs.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt (by simp))
  have hh : ContDiffAt ℝ ∞ D (0,x) := hs.fderiv_right (by simp)
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt
  have h₁ : (fun t => D (t,x) (0,v)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => fderiv ℝ (fun y => z (t,y)) x v) := by
    have hc : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
    filter_upwards [(hc.tendsto 0).eventually hp] with t ht
    exact (DFunLike.congr_fun (ht.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv v).symm
  have h₂ : (fun y => D (0,y) (1,0)) =ᶠ[𝓝 x] W := by
    have hc : Continuous (fun y : U => ((0:ℝ),y)) := continuous_const.prodMk continuous_id
    filter_upwards [hw,(hc.tendsto x).eventually hp] with y hy h
    have hv := (h.hasFDerivAt.comp (0:ℝ) (hasFDerivAt_prodMk_left (0:ℝ) y)).hasDerivAt
    exact hv.unique hy
  have hr := ((hd.comp x (hasFDerivAt_prodMk_right (0:ℝ) x)).clm_apply
    (hasFDerivAt_const ((1:ℝ),(0:U)) x (𝕜 := ℝ))).fderiv
  have h₃ : fderiv ℝ W x v = fderiv ℝ D (0,x) (0,v) (1,0) := by
    rw [← h₂.fderiv_eq]
    refine (DFunLike.congr_fun hr v).trans ?_
    simp
  rw [h₃,hs.isSymmSndFDerivAt (by simp) (0,v) (1,0)]
  apply HasDerivAt.congr_of_eventuallyEq _ h₁.symm
  have h := ((hd.comp (0:ℝ) (hasFDerivAt_prodMk_left (0:ℝ) x)).hasDerivAt.clm_apply
    (hasDerivAt_const (0:ℝ) ((0:ℝ),v)))
  simpa only [D,Function.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,add_zero,map_zero] using h

theorem motion_mixed (F : HolFlow n Y) (c : Patch n Y) {x} (hx : x ∈ c.dom)
    (v : Coord n) :
    HasDerivAt (fun t => fderiv ℝ (motion F c t) x v) (fderiv ℝ (F.W c) x v) 0 := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => motion F c p.1 p.2) (0,x) :=
    F.smooth c c 0 x hx (by rw [F.zero]; exact ⟨x,hx,rfl⟩)
  exact differentiate_motion hs ((c.openDom.eventually_mem hx).mono
    (fun _ hy => motion_derivative F c hy)) v

private lemma infinitesimal_on_chart {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] (B : U → U →L[ℝ] U →L[ℝ] ℝ) (m : ℝ → U → U)
    (W : U → U) (x v w : U)
    (hB : DifferentiableAt ℝ B x)
    (hm : m 0 =ᶠ[𝓝 x] id) (hd : HasDerivAt (fun t => m t x) (W x) 0)
    (hmix : ∀ a, HasDerivAt (fun t => fderiv ℝ (m t) x a) (fderiv ℝ W x a) 0)
    (he : (fun t => B (m t x) (fderiv ℝ (m t) x v) (fderiv ℝ (m t) x w)) =ᶠ[𝓝 (0:ℝ)]
      fun _ => B x v w) :
    fderiv ℝ B x (W x) v w + B x (fderiv ℝ W x v) w + B x v (fderiv ℝ W x w) = 0 := by
  have hz : m 0 x = x := hm.self_of_nhds
  have hmB : HasFDerivAt B (fderiv ℝ B x) (m 0 x) := by rw [hz]; exact hB.hasFDerivAt
  have h₀ := (hmB.comp (0:ℝ) hd.hasFDerivAt).hasDerivAt
  have h₁ := (h₀.clm_apply (hmix v)).clm_apply (hmix w)
  have hh := (h₁.congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const (0:ℝ) (B x v w))
  simpa only [Function.comp_apply, hz, hm.fderiv_eq, fderiv_id,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hh

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Differentiating the isometry equation in moving coordinates. -/
theorem infinitesimal_isometry (ho : Kahler om) (hp : ∀ t, pull (F.φ t) om = om)
    (c : Patch n Y) (x) (hx : x ∈ c.dom) (v w : Coord n) :
    fderiv ℝ (om c) x (F.W c x) v w + om c x (fderiv ℝ (F.W c) x v) w +
      om c x v (fderiv ℝ (F.W c) x w) = 0 := by
  have he : (fun t => om c (motion F c t x) (fderiv ℝ (motion F c t) x v)
      (fderiv ℝ (motion F c t) x w)) =ᶠ[𝓝 (0:ℝ)] fun _ => om c x v w := by
    filter_upwards [motion_near F c hx] with t ht
    obtain ⟨hy,hg,hp'⟩ := transition_data (move (F.φ t) c) c hx ht
    have hh : om (move (F.φ t) c) x v w = om c x v w :=
      congrArg (fun a : Forms n Y => a c x v w) (hp t)
    have ht' : changeParam (move (F.φ t) c) c = motion F c t := rfl
    have h := (ho.2 (move (F.φ t) c) c x _ hx hy hg hp' v w).symm.trans hh
    rw [ht'] at h
    exact h
  have hz : motion F c 0 =ᶠ[𝓝 x] id :=
    (c.openDom.eventually_mem hx).mono fun _ hy => motion_zero F c hy
  exact infinitesimal_on_chart (om c) (motion F c) (F.W c) x v w
    (((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp))
    hz (motion_derivative F c hx) (motion_mixed F c hx) he

theorem contraction_closed [CompactSpace Y] [T2Space Y] (ho : Kahler om) (hp : ∀ t, pull (F.φ t) om = om)
    (c : Patch n Y) (x) (hx : x ∈ c.dom) (v w : Coord n) :
    exteriorOne (fun z => om c z (F.W c z)) x v w = 0 := by
  obtain ⟨V,hV⟩ := flowField F
  have he : V.val c =ᶠ[𝓝 x] F.W c := (c.openDom.eventually_mem hx).mono (hV c)
  have hh := lie_coefficients ho V c x hx v w
  change exteriorOne (fun z => om c z (V.val c z)) x v w = _ at hh
  have hi : (fun z => om c z (V.val c z)) =ᶠ[𝓝 x] fun z => om c z (F.W c z) :=
    he.mono fun z hz => congrArg (om c z) hz
  unfold exteriorOne at hh
  rw [hi.fderiv_eq,he.fderiv_eq,he.self_of_nhds] at hh
  exact hh.trans (infinitesimal_isometry ho hp c x hx v w)
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
