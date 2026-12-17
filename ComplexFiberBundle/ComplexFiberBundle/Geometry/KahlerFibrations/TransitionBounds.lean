import ComplexFiberBundle.Geometry.KahlerFibrations.TransitionLimit

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {g : ℕ → Bihol n Y} {r : ℕ → ℝ} {W : ↥(holFields (Coord n) Y)}
open FiberCalculus
local notation "Z" => Coord n

variable [CompactSpace Y] [T2Space Y]

namespace CompactVelocity

/- The scaled displacement converges uniformly on compact subsets. A small
neighborhood of any fixed center therefore has a common first-order bound. -/
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem shiftBound (hv : CompactVelocity g r W)
    (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m)
    (y : Y) (U : Set Z) (hU : U ∈ 𝓝 (origin Z y)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ V ∈ 𝓝 y, ∀ᶠ m in atTop, ∀ x ∈ V,
      x ∈ (chartAt Z y).source ∧ (g m).e x ∈ (chartAt Z y).source ∧
      chartAt Z y x ∈ U ∧ chartAt Z y ((g m).e x) ∈ U ∧
      dist (chartAt Z y ((g m).e x)) (chartAt Z y x) ≤ A * r m := by
  let e := chartAt Z y
  have hy : y ∈ e.source := mem_chart_source Z y
  obtain ⟨K,hK,hyK,hsub⟩ := exists_compact_subset e.open_source hy
  obtain ⟨hm,hu⟩ := hv y K hK hsub
  have hc : ContinuousAt e y := e.continuousAt hy
  let a := ‖atFrame Z y (origin Z y) W.val‖
  have hw : ∀ᶠ x in 𝓝 y, ‖frame Z y x (W.val x)‖ < a + 1 := by
    have ha := ((W.property y).continuousAt.norm.tendsto.comp hc.tendsto).eventually_lt_const
      (show a < a + 1 by linarith)
    filter_upwards [ha,e.open_source.mem_nhds hy] with x hx hx'
    rw [← atFrame_chart Z y x hx' W.val]
    exact hx
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  have hd : ∀ᶠ x in 𝓝 y, dist (e x) (origin Z y) < ε / 2 :=
    hc.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  let A := a + 1 + 1
  have hA : 0 ≤ A := by unfold A a; positivity
  have hsmall : ∀ᶠ m in atTop, A * r m < ε / 2 := by
    have hz : Tendsto (fun m => A * r m) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul A
    exact hz.eventually_lt_const (half_pos hε)
  refine ⟨A,hA,K ∩ {x | ‖frame Z y x (W.val x)‖ < a + 1 ∧
    dist (e x) (origin Z y) < ε / 2}, inter_mem (mem_interior_iff_mem_nhds.mp hyK) (hw.and hd),?_⟩
  filter_upwards [hm,Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos,hsmall] with m hm' hu' hsm x hx
  obtain ⟨hxK,hb,hx'⟩ := hx
  have hb' := hu' x hxK
  rw [dist_eq_norm] at hb'
  have hdist : dist (e ((g m).e x)) (e x) ≤ A * r m := by
    let v := (r m : ℂ)⁻¹ • (e ((g m).e x) - e x)
    have hv' : ‖v‖ ≤ A :=
      (norm_le_norm_add_norm_sub (frame Z y x (W.val x)) v).trans (add_le_add hb.le hb'.le)
    have hp := pos m
    have hv0 : (r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [dist_eq_norm,← smul_inv_smul₀ hv0 (e ((g m).e x) - e x),norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hv' hp.le
  refine ⟨hsub hxK,hm' hxK,he (Metric.mem_ball.mpr (hx'.trans (half_lt_self hε))),
    he (Metric.mem_ball.mpr ?_),hdist⟩
  exact (dist_triangle (e ((g m).e x)) (e x) (origin Z y)).trans_lt
    (by linarith)

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] in
theorem chart_regular {y : Y} {f : Y → ℂ} (hf : ∀ᶠ x in 𝓝 y,
    MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) f x) :
    ContDiffAt ℂ ∞ (f ∘ (chartAt Z y).symm) (origin Z y) := by
  let e := chartAt Z y
  have hy : y ∈ e.source := mem_chart_source Z y
  have hye : e y ∈ e.target := e.map_source hy
  have hc : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hy] using (e.symm.continuousAt hye).tendsto
  obtain ⟨D,hD,hopen,hyD⟩ := mem_nhds_iff.mp ((hc.eventually hf).and
    (e.open_target.eventually_mem hye))
  have hd : DifferentiableOn ℂ (f ∘ e.symm) D := by
    intro z hz
    have he : ContMDiffOn 𝓘(ℂ,Z) 𝓘(ℂ,Z) ∞ e.symm e.target := contMDiffOn_chart_symm
    have de := (he.contMDiffAt (e.open_target.mem_nhds (hD hz).2)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.mp ((hD hz).1.comp z de)).differentiableWithinAt
  exact (differentiableOn_contDiffOn_complex hopen hd).contDiffAt (hopen.mem_nhds hyD)

theorem relativeLipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {F : E → ℂ} (hd : ContDiffAt ℂ ∞ F z) (hn : F z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ S ∈ 𝓝 z, ∀ a ∈ S, ∀ b ∈ S,
      ‖F a / F b - 1‖ ≤ C * dist a b := by
  have hd' : ContDiffAt ℂ 1 F z := hd.of_le (by simp)
  obtain ⟨C,S,hS,hL⟩ := hd'.exists_lipschitzOnWith
  let A := ‖(F z)⁻¹‖ + 1
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : ∀ᶠ v in 𝓝 z, ‖(F v)⁻¹‖ < A :=
    (hd.continuousAt.inv₀ hn).norm.tendsto.eventually_lt_const
      (lt_add_one _)
  have hN : ∀ᶠ v in 𝓝 z, F v ≠ 0 := hd.continuousAt.eventually_ne hn
  refine ⟨A * C,mul_nonneg hA C.coe_nonneg,S ∩ {v | ‖(F v)⁻¹‖ < A ∧ F v ≠ 0},
    inter_mem hS (hB.and hN),?_⟩
  intro a ha b hb
  have he := hL.dist_le_mul a ha.1 b hb.1
  rw [dist_eq_norm] at he
  rw [show F a / F b - 1 = (F b)⁻¹ * (F a - F b) from by
        rw [mul_sub,inv_mul_cancel₀ hb.2.2,div_eq_inv_mul],
      norm_mul,mul_assoc]
  exact mul_le_mul hb.2.1.le he (norm_nonneg _) hA

omit [BorelSpace Y] [MeasurableSpace Y] in
theorem localRatio (hv : CompactVelocity g r W)
    (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m)
    {y : Y} {f : Y → ℂ} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) f x)
    (hn : ∀ x ∈ U, f x ≠ 0) :
    ∃ M : ℝ, ∃ V ∈ 𝓝 y, ∀ᶠ m in atTop, ∀ x ∈ V, (g m).e x ∈ U ∧
      ‖f ((g m).e x) / f x - 1‖ ≤ M * r m := by
  let e := chartAt Z y
  let F := f ∘ e.symm
  have hy : y ∈ e.source := mem_chart_source Z y
  have hc : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hy] using (e.symm.continuousAt (e.map_source hy)).tendsto
  have hd : ContDiffAt ℂ ∞ F (e y) := chart_regular (y := y) (f := f)
    (eventually_of_mem hU fun x hx => hf x hx)
  have hn' : F (e y) ≠ 0 := by
    rw [show F (e y) = f y from congrArg f (e.left_inv hy)]
    exact hn y (mem_of_mem_nhds hU)
  obtain ⟨C,hC,S,hS,hL⟩ := relativeLipschitz hd hn'
  have hnS : S ∩ e.symm ⁻¹' U ∈ 𝓝 (origin Z y) := inter_mem hS (hc hU)
  obtain ⟨A,_,V,hV,hv'⟩ := hv.shiftBound ht pos y _ hnS
  refine ⟨C * A,V,hV,?_⟩
  filter_upwards [hv'] with m hm x hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm x hx
  have hy₂ : (g m).e x ∈ U := by
    have h : e.symm (e ((g m).e x)) ∈ U := h₄.2
    rwa [e.left_inv h₂] at h
  have he := hL (e ((g m).e x)) h₄.1 (e x) h₃.1
  change ‖f (e.symm (e ((g m).e x))) / f (e.symm (e x)) - 1‖ ≤ _ at he
  rw [e.left_inv h₁,e.left_inv h₂] at he
  refine ⟨hy₂,he.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₅ hC

omit [BorelSpace Y] [MeasurableSpace Y] in
theorem compactRatio (hv : CompactVelocity g r W)
    (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m)
    {K U : Set Y} {f : Y → ℂ} (hc : IsCompact K) (ho : IsOpen U) (hk : K ⊆ U)
    (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,ℂ) f x)
    (hn : ∀ x ∈ U, f x ≠ 0) :
    ∃ M : ℝ, ∀ᶠ m in atTop, ∀ x ∈ K, (g m).e x ∈ U ∧
      ‖f ((g m).e x) / f x - 1‖ ≤ M * r m := by
  apply hc.induction_on (p := fun D => ∃ M : ℝ, ∀ᶠ m in atTop, ∀ x ∈ D,
    (g m).e x ∈ U ∧ ‖f ((g m).e x) / f x - 1‖ ≤ M * r m)
  · exact ⟨0,Eventually.of_forall (fun _ _ h => False.elim h)⟩
  · rintro _ _ hsub ⟨C,hC⟩
    exact ⟨C,hC.mono fun _ h x hx => h x (hsub hx)⟩
  · rintro _ _ ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨max C D,?_⟩
    filter_upwards [hC,hD] with m hm hm'
    rintro x (hx|hx)
    · exact ⟨(hm x hx).1,(hm x hx).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pos m).le)⟩
    · exact ⟨(hm' x hx).1,(hm' x hx).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos m).le)⟩
  · intro y hy
    obtain ⟨C,V,hV,hC⟩ := hv.localRatio ht pos (ho.mem_nhds (hk hy)) hf hn
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,C,hC⟩

end CompactVelocity

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
