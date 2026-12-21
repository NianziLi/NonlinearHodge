import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerIntegralTransport
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeOrientation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi

open IntegralTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, Harmonic maps to (ℋ₀,g_{L²}),
   near Proposition 5.27, line 2212. This is the kernel step for the
   normalized velocity potentials of the Mabuchi connection.

   NormalizedMabuchiPullback.ddc includes a factor of one half.
   Thus the convention dᶜh = -dh ∘ J gives the coefficient 2 * ddc h.
   The transport identity is applied to a fixed form, with the globally
   centered velocity potential and the original function as test family.
   All conclusions about constants and their means are componentwise. -/

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Every point has a parametrized ball neighborhood contained in its
    connected component. The inverse chart supplies the neighborhood. -/
private lemma componentBall (y : Y) :
    ∃ (c : Patch n Y) (z : Coord n) (r : ℝ), 0 < r ∧ ball z r ⊆ c.dom ∧
      c.param z = y ∧ (c.param '' ball z r) ∈ 𝓝 y ∧
      c.param '' ball z r ⊆ connectedComponent y := by
  obtain ⟨c,hy⟩ := patchCover (n := n) y
  obtain ⟨hz,he,hd⟩ := readSpec c hy
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (c.openDom.mem_nhds hz)
  refine ⟨c,reader c y,r,hr,hsub,he,?_,?_⟩
  · filter_upwards [c.openImage.mem_nhds hy,
      hd.continuousAt.tendsto (ball_mem_nhds (reader c y) hr)] with w hw hw'
    exact ⟨_,hw',(readSpec c hw).2.1⟩
  · have hc : ContinuousOn c.param (ball (reader c y) r) :=
      fun z h => (c.hol z (hsub h)).continuousAt.continuousWithinAt
    have hconn := (convex_ball (reader c y) r).isPreconnected.image c.param hc
    exact hconn.subset_connectedComponent ⟨_,Metric.mem_ball_self hr,he⟩

/-- Strictly positive Kähler volume on every measurable neighborhood.
    Restricting to one real coordinate ball suffices for a lower bound. -/
private lemma volumePos {om : Forms n Y} (hk : Kahler om)
    {s : Set Y} (hs : MeasurableSet s) {y : Y} (hy : s ∈ 𝓝 y) :
    0 < dV om s := by
  obtain ⟨c,hc⟩ := patchCover (n := n) y
  let x := invR c y
  have hx : x ∈ realDom c := inv_mem c hc
  have hloc := (hk.1 c).2.2 (realAxes n x) hx
  have hp : 0 < rho om c x := by
    apply ENNReal.ofReal_pos.mp
    change 0 < ENNReal.ofReal (density (om c (realAxes n x)))
    rw [densityENN (good_in_chart hk c hx)]
    exact ENNReal.ofReal_pos.mpr
      (KahlerVolumeOrientation.positiveVolumeCoefficient _ hloc.1 hloc.2.1 hloc.2.2.1)
  have hsy : s ∈ 𝓝 (paramR c x) := by
    change s ∈ 𝓝 (paramR c (invR c y))
    rw [param_inv c hc]
    exact hy
  have hpre : paramR c ⁻¹' s ∈ 𝓝 x := (param_cont c hx).tendsto hsy
  have hlower : {w | rho om c x / 2 < rho om c w} ∈ 𝓝 x :=
    (rhoSmooth hk c hx).continuousAt.tendsto (Ioi_mem_nhds (half_lt_self hp))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hpre ((domOpen c).mem_nhds hx)) hlower)
  have hball : MeasurableSet (ball x r) := Metric.isOpen_ball.measurableSet
  have hvol : 0 < (volume : Measure (RealCoord n)) (ball x r) :=
    Metric.isOpen_ball.measure_pos volume ⟨x,Metric.mem_ball_self hr⟩
  have hle : chartVolume om c ≤ dV om := by
    unfold dV
    exact le_sSup ⟨c,rfl⟩
  apply lt_of_lt_of_le _ (hle s)
  rw [chartVolume,Measure.map_apply c.meas hs,coordinateVolume,
    withDensity_apply _ (c.meas hs)]
  change 0 < ∫⁻ w in paramR c ⁻¹' s,
    ENNReal.ofReal (volumeCoefficient (om c (realAxes n w))) ∂(volume.restrict (realDom c))
  rw [Measure.restrict_restrict (param_meas c hs)]
  let F := fun w : RealCoord n => ENNReal.ofReal (volumeCoefficient (om c (realAxes n w)))
  calc
    0 < ∫⁻ _w in ball x r, ENNReal.ofReal (rho om c x / 2) := by
      rw [setLIntegral_const]
      exact pos_iff_ne_zero.mpr (mul_ne_zero
        (ENNReal.ofReal_pos.mpr (half_pos hp)).ne' hvol.ne')
    _ ≤ ∫⁻ w in ball x r, F w := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hball] with w hw
      have he : ENNReal.ofReal (rho om c w) = F w :=
        densityENN (good_in_chart hk c (hsub hw).1.2)
      exact (ENNReal.ofReal_le_ofReal (le_of_lt (hsub hw).2)).trans he.le
    _ ≤ ∫⁻ w in paramR c ⁻¹' s ∩ realDom c, F w :=
      lintegral_mono_set (fun _ hw => (hsub hw).1)

private lemma realVolumePos {om : Forms n Y} (hk : Kahler om)
    {s : Set Y} (hs : MeasurableSet s) {y : Y} (hy : s ∈ 𝓝 y) :
    0 < (dV om s).toReal := by
  letI := dv_locallyFinite hk
  have ht : dV om univ < ⊤ := isCompact_univ.measure_lt_top
  have hfin : dV om s < ⊤ := (measure_mono (subset_univ s)).trans_lt ht
  exact ENNReal.toReal_pos (volumePos hk hs hy).ne' hfin.ne

/-- The centered potential has the same differential and Hessian.
    Transport along the constant curve then gives zero integral for the
    nonnegative squared gradient of the original potential. -/
private lemma differentialVanishes {omRef om : Forms n Y} (hH : H0 omRef om)
    {h : Y → ℝ} (hh : SmoothPotential (n := n) h)
    (hzero : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
      2 * ddc h c z a b = 0)
    (m : ℝ) (hmean : (∫ y, h y - m ∂dV om) = 0) :
    ∀ (c : Patch n Y) z, z ∈ c.dom → fderiv ℝ (h ∘ c.param) z = 0 := by
  classical
  have hk : Kahler om := hH.2.1
  let u : Y → ℝ := fun y => h y - m
  let γ : ℝ → Forms n Y := fun _ => om
  let f : ℝ → Y → ℝ := fun _ => h
  have hu : SmoothPotential (n := n) u := by
    refine ⟨hh.1.sub continuous_const,fun c => ?_⟩
    have hm : ContDiffOn ℝ ∞ (fun _ : Coord n => m) c.dom := contDiffOn_const
    exact (hh.2 c).sub hm
  have hdiff (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      DifferentiableAt ℝ (h ∘ c.param) z :=
    ((hh.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have du (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      fderiv ℝ (u ∘ c.param) z = fderiv ℝ (h ∘ c.param) z := by
    have hc : HasFDerivAt (fun _ : Coord n => m) (0 : Coord n →L[ℝ] ℝ) z :=
      hasFDerivAt_const _ _
    have hd := ((hdiff c z hz).hasFDerivAt.sub hc).fderiv
    rw [sub_zero] at hd
    exact hd
  have hγ (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => γ p.1 c p.2) ((univ : Set ℝ) ×ˢ c.dom) := by
    intro p hp
    exact (((hk.1 c).1.contDiffAt (c.openDom.mem_nhds hp.2)).comp p
      contDiffAt_snd).contDiffWithinAt
  have hf (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => f p.1 (c.param p.2)) ((univ : Set ℝ) ×ˢ c.dom) := by
    intro p hp
    exact (((hh.2 c).contDiffAt (c.openDom.mem_nhds hp.2)).comp p
      contDiffAt_snd).contDiffWithinAt
  have hv (s : ℝ) (_ : s ∈ (univ : Set ℝ)) (c : Patch n Y)
      (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
      HasDerivAt (fun r => γ r c z a b) (2 * ddc u c z a b) s := by
    have he : fderiv ℝ (u ∘ c.param) =ᶠ[𝓝 z] fderiv ℝ (h ∘ c.param) := by
      filter_upwards [c.openDom.mem_nhds hz] with w hw
      exact du c w hw
    have hd := (dSmooth ((hh.2 c).contDiffAt (c.openDom.mem_nhds hz))).differentiableAt
      (by simp)
    have hess := (hd.hasFDerivAt.congr_of_eventuallyEq he).fderiv
    have hzu : 2 * ddc u c z a b = 0 := by
      simpa only [ddc,hess] using hzero c z hz a b
    rw [hzu]
    change HasDerivAt (fun _ : ℝ => om c z a b) (0 : ℝ) s
    exact hasDerivAt_const _ _
  have hdata := (variationOfKahlerVolume univ omRef γ (fun _ => u)
    (fun _ _ => hH) hγ (fun _ _ => hu) (fun _ _ => hmean) hv).2.2
      (0 : ℝ) (mem_univ _)
  have v : FirstVariation γ u 0 := by
    refine ⟨hk,hu,?_,?_⟩
    · intro c z hz
      exact (hdata c z hz).2.2.1
    · intro c z hz
      exact (hdata c z hz).2.2.2.2.1
  have ht : TestFamily (n := n) univ f := by
    intro s _ c _ z hz
    exact (hf c).contDiffAt (prod_mem_nhds univ_mem (c.openDom.mem_nhds hz))
  have htransport : HasDerivAt (fun _ : ℝ => ∫ y, h y ∂dV om)
      (∫ y, term om u f 0 y ∂dV om) (0 : ℝ) :=
    hasDerivAt_kahlerIntegral univ omRef γ (fun _ => u) f
      (fun _ _ => hH) hγ (fun _ _ => hu) (fun _ _ => hmean) hv hf 0 univ_mem
  have hfixed : (∫ y, term om u f 0 y ∂dV om) = 0 :=
    htransport.unique (hasDerivAt_const _ _)
  let E : Y → ℝ := fun y => -term om u f 0 y
  have hcont : Continuous E := (termContinuous v ht (mem_univ (0 : ℝ))).neg
  have hint : (∫ y, E y ∂dV om) = 0 := by
    dsimp only [E]
    rw [integral_neg,hfixed,neg_zero]
  have hpair (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a : Coord n) :
      om c z (field om u c z) (Complex.I • a) = fderiv ℝ (h ∘ c.param) z a := by
    have hc : om c z (field om u c z) = dcOne (u ∘ c.param) z :=
      v.contraction c z hz
    rw [hc]
    change -(fderiv ℝ (u ∘ c.param) z (Complex.I • (Complex.I • a))) = _
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg,du c z hz]
  have hE (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      E (c.param z) = om c z (field om u c z) (Complex.I • field om u c z) := by
    have ha : gradientAction om u h (c.param z) =
        fderiv ℝ (h ∘ c.param) z (field om u c z) :=
      action_in_chart (f := h) v hdiff c hz
    have hd : HasDerivAt (fun _ : ℝ => h (c.param z)) 0 (0 : ℝ) :=
      hasDerivAt_const _ _
    change -(deriv (fun _ : ℝ => h (c.param z)) 0 - gradientAction om u h (c.param z)) = _
    rw [hd.deriv,zero_sub,neg_neg,ha,hpair c z hz]
  have hnn (y : Y) : 0 ≤ E y := by
    obtain ⟨c,hy⟩ := patchCover (n := n) y
    obtain ⟨z,hz,rfl⟩ := hy
    rw [hE c z hz]
    by_cases hw : field om u c z = 0
    · simp [hw]
    · exact (((hk.1 c).2.2 z hz).2.2.1 _ hw).le
  have hae : ∀ᵐ y ∂dV om, E y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
      (continuous_integrable hk hcont)).mp hint
  have hevery (y : Y) : E y = 0 := by
    by_contra hy
    have hc : IsClosed {w | E w = 0} := isClosed_eq hcont continuous_const
    have ho : IsOpen {w | E w ≠ 0} := hc.isOpen_compl
    exact (volumePos hk ho.measurableSet (y := y) (ho.mem_nhds hy)).ne' (ae_iff.mp hae)
  intro c z hz
  have hw : field om u c z = 0 := by
    by_contra hne
    have hp := ((hk.1 c).2.2 z hz).2.2.1 _ hne
    exact hp.ne' ((hE c z hz).symm.trans (hevery _))
  apply ContinuousLinearMap.ext
  intro a
  rw [← hpair c z hz a,hw]
  simp

private lemma constantOnComponents {h : Y → ℝ} (hh : SmoothPotential (n := n) h)
    (hd : ∀ (c : Patch n Y) z, z ∈ c.dom → fderiv ℝ (h ∘ c.param) z = 0) :
    ∀ x : Y, ∀ y ∈ connectedComponent x, h y = h x := by
  intro x
  let S := {y : Y | h y = h x}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨c,z,r,hr,hsub,he,hn,_⟩ := componentBall (n := n) y
    refine Filter.mem_of_superset hn ?_
    rintro _ ⟨p,hp,rfl⟩
    have hf : ∀ w ∈ ball z r, DifferentiableAt ℝ (h ∘ c.param) w :=
      fun w hw => ((hh.2 c).contDiffAt (c.openDom.mem_nhds (hsub hw))).differentiableAt
        (by simp)
    have hz : ∀ w ∈ ball z r, fderiv ℝ (h ∘ c.param) w = 0 :=
      fun w hw => hd c w (hsub hw)
    have hpz : (h ∘ c.param) p = (h ∘ c.param) z := by
      first
      | exact (convex_ball z r).is_const_of_fderiv_eq_zero hf hz hp (Metric.mem_ball_self hr)
      | have hb : ∀ w ∈ ball z r, ‖fderiv ℝ (h ∘ c.param) w‖ ≤ 0 := by
          intro w hw
          rw [hz w hw,norm_zero]
        have hle := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le hf hb
          (Metric.mem_ball_self hr) hp
        rw [zero_mul] at hle
        have hval := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
        first | exact hval | exact hval.symm
    exact hpz.trans ((congrArg h he).trans hy)
  have hc : IsClosed S := isClosed_eq hh.1 (show Continuous (fun _ : Y => h x) from continuous_const)
  intro y hy
  by_contra hne
  have hconn : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
  have hcover : connectedComponent x ⊆ S ∪ Sᶜ := fun z _ => Classical.em (z ∈ S)
  have bad := hconn S Sᶜ ho hc.isOpen_compl hcover
    ⟨x,mem_connectedComponent,rfl⟩ ⟨y,hy,hne⟩
  simpa [Set.inter_assoc] using bad

private lemma derivativeOfLocalConstant {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → W} {x : V} {a : W} (he : g =ᶠ[𝓝 x] fun _ => a) :
    fderiv ℝ g x = 0 := by
  have hc : HasFDerivAt (fun _ : V => a) (0 : V →L[ℝ] W) x := hasFDerivAt_const _ _
  exact (hc.congr_of_eventuallyEq he).fderiv

private lemma zeroOfComponentConstant {h : Y → ℝ}
    (hc : ∀ x : Y, ∀ y ∈ connectedComponent x, h y = h x)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    2 * ddc h c z a b = 0 := by
  have hd (w : Coord n) (hw : w ∈ c.dom) : fderiv ℝ (h ∘ c.param) w = 0 := by
    obtain ⟨_,_,_,_,_,_,hn,hs⟩ := componentBall (n := n) (c.param w)
    have hm : connectedComponent (c.param w) ∈ 𝓝 (c.param w) :=
      Filter.mem_of_superset hn hs
    have he : (h ∘ c.param) =ᶠ[𝓝 w] fun _ => h (c.param w) := by
      filter_upwards [(c.hol w hw).continuousAt.tendsto hm] with v hv
      exact hc _ _ hv
    exact derivativeOfLocalConstant he
  have he : fderiv ℝ (h ∘ c.param) =ᶠ[𝓝 z] fun _ => (0 : Coord n →L[ℝ] ℝ) := by
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact hd w hw
  have hess := derivativeOfLocalConstant he
  simp [ddc,hess]

/-- The real Kähler potential operator has precisely the componentwise
    constant functions as its kernel. Each such value is the Kähler
    average over the corresponding component, with positive denominator. -/
theorem kahlerPotentialKernel (omRef om : Forms n Y) (hH : H0 omRef om)
    (h : Y → ℝ) (hh : SmoothPotential (n := n) h) :
    ((∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
        2 * ddc h c z a b = 0) ↔
      ∀ x : Y, ∀ y ∈ connectedComponent x, h y = h x) ∧
    ((∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
        2 * ddc h c z a b = 0) →
      ∀ x : Y, 0 < (∫ _y in connectedComponent x, (1 : ℝ) ∂dV om) ∧
        ∀ y ∈ connectedComponent x,
          h y = (∫ z in connectedComponent x, h z ∂dV om) /
            (∫ _z in connectedComponent x, (1 : ℝ) ∂dV om)) := by
  have hk : Kahler om := hH.2.1
  have forward (hz : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
      2 * ddc h c z a b = 0) : ∀ x : Y, ∀ y ∈ connectedComponent x, h y = h x := by
    intro x
    have hV : 0 < (dV om univ).toReal := realVolumePos hk MeasurableSet.univ
      (y := x) univ_mem
    let m := (∫ y, h y ∂dV om) / (dV om univ).toReal
    have hm : (∫ y, h y - m ∂dV om) = 0 := by
      have hi : Integrable (fun _ : Y => m) (dV om) := continuous_integrable hk continuous_const
      rw [integral_sub (continuous_integrable hk hh.1) hi,integral_const,smul_eq_mul]
      change (∫ y, h y ∂dV om) - (dV om univ).toReal * m = 0
      rw [mul_comm (dV om univ).toReal m]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hV.ne').symm
    exact constantOnComponents hh (differentialVanishes hH hh hz m hm) x
  refine ⟨⟨forward,fun hc => zeroOfComponentConstant (n := n) hc⟩,?_⟩
  intro hz x
  have hc := forward hz
  have hclosed : IsClosed (connectedComponent x) := isClosed_connectedComponent
  obtain ⟨_,_,_,_,_,_,hn,hs⟩ := componentBall (n := n) x
  have hneigh : connectedComponent x ∈ 𝓝 x := Filter.mem_of_superset hn hs
  have hden : 0 < (∫ _y in connectedComponent x, (1 : ℝ) ∂dV om) := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact realVolumePos hk hclosed.measurableSet hneigh
  have hi : (∫ z in connectedComponent x, h z ∂dV om) =
      ∫ _z in connectedComponent x, h x ∂dV om := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hclosed.measurableSet] with z hzx
    exact hc x z hzx
  refine ⟨hden,?_⟩
  intro y hy
  rw [hc x y hy,eq_div_iff hden.ne',hi]
  simp only [setIntegral_const,smul_eq_mul,mul_one]
  exact mul_comm _ _

end ComplexFiberBundle.Geometry.Mabuchi
end
