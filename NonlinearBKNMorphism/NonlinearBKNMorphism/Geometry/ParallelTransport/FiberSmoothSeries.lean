import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberSeriesBounds

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace NzLean.HolomorphicConnections.FiberSmoothing
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Series

private theorem telescoping {A : Type*} [NormedAddCommGroup A] (u v : ℕ → A)
    (he : ∀ i, u (i+1) = u i - v i) (hs : Summable v) :
    Tendsto u atTop (𝓝 (u 0 - ∑' i, v i)) := by
  have eq (n : ℕ) : u n = u 0 - ∑ i ∈ Finset.range n, v i := by
    induction n with
    | zero => simp
    | succ i ih => rw [he,ih,Finset.sum_range_succ,sub_add_eq_sub_sub]
  exact (tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat).congr
    (fun n => (eq n).symm)

theorem smooth_limit [CompleteSpace E] {Φ v : ℕ → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (Φ i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (he : ∀ i, Φ (i+1) = Φ i - v i)
    (hb : ∀ k, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ i x, ‖iteratedFDeriv ℝ k (v i) x‖ ≤ u i) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ ∀ x : E, Tendsto (fun i => Φ i x) atTop (𝓝 (F x)) ∧
      Tendsto (fun i => fderiv ℝ (Φ i) x) atTop (𝓝 (fderiv ℝ F x)) := by
  choose u hu hb' using hb
  let G : E → E := fun x => ∑' i, v i x
  have hs : ContDiff ℝ ∞ G :=
    contDiff_tsum (N := ⊤) hv (fun k _ => hu k) (fun k i x _ => hb' k i x)
  have hval (x : E) : Summable fun i => v i x := by
    apply Summable.of_norm_bounded (hu 0)
    intro i
    simpa only [norm_iteratedFDeriv_zero] using hb' 0 i x
  have hd (i : ℕ) (x : E) : ‖fderiv ℝ (v i) x‖ ≤ u 1 i := by
    simpa only [norm_iteratedFDeriv_one] using hb' 1 i x
  have hvs (i : ℕ) : Differentiable ℝ (v i) := (hv i).differentiable (by simp)
  have hfs (i : ℕ) : Differentiable ℝ (Φ i) := (hf i).differentiable (by simp)
  refine ⟨Φ 0 - G,(hf 0).sub hs,fun x => ⟨?_,?_⟩⟩
  · exact telescoping (fun i => Φ i x) (fun i => v i x)
      (fun i => congrFun (he i) x) (hval x)
  · have hG : fderiv ℝ G x = ∑' i, fderiv ℝ (v i) x :=
      fderiv_tsum_apply (hu 1) hvs hd (hval x) x
    rw [fderiv_sub (hfs 0 x) (hs.differentiable (by simp) x),hG]
    apply telescoping _ (fun i => fderiv ℝ (v i) x) _
      (Summable.of_norm_bounded (hu 1) (fun i => hd i x))
    intro i
    rw [he,fderiv_sub (hfs i x) (hvs i x)]

end Series

/-- The smooth limit is extended to all of E, while the convergence of the
original iterates and their differentials is asserted on the smaller ball. -/
theorem fiberSmoothSeries [FiniteDimensional ℝ E]
    (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (hs : Summable h)
    (g Φ : ℕ → E → E) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hz : Φ 0 = id)
    (he : ∀ i x, Φ (i+1) x = Φ i x - g i (Φ i x))
    (hb : ∀ i x, ‖x‖ ≤ 1/8 → ‖Φ i x‖ ≤ 3/8)
    (hj : ∀ k : ℕ, ∀ᶠ i in atTop, ∀ y : E, ‖y‖ ≤ 3/8 → Jet (g i) y k (h i)) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ ∀ x : E, ‖x‖ < 1/16 →
      Tendsto (fun i => Φ i x) atTop (𝓝 (F x)) ∧
      Tendsto (fun i => fderiv ℝ (Φ i) x) atTop (𝓝 (fderiv ℝ F x)) := by
  obtain ⟨ρ,hρ,hc,hr,hid⟩ := Series.localize E
  let f := fun i => Φ i ∘ ρ
  let v := fun i => g i ∘ f i
  have f0 : f 0 = ρ := by simp [f,hz]
  have fe (i) : f (i+1) = f i - v i := funext fun x => he i (ρ x)
  have fs (i : ℕ) : ContDiff ℝ ∞ (f i) := by
    induction i with
    | zero => rw [f0]; exact hρ
    | succ i ih =>
      rw [fe]
      exact ih.sub ((hg i).comp ih)
  have vs (i) : ContDiff ℝ ∞ (v i) := (hg i).comp (fs i)
  have bound (k : ℕ) : ∃ u : ℕ → ℝ, Summable u ∧
      ∀ i x, ‖iteratedFDeriv ℝ k (v i) x‖ ≤ u i := by
    obtain ⟨C,hC,hj'⟩ := Series.extend_bound hp hg k (hj k)
    have hc' : HasCompactSupport (f 0) := f0.symm ▸ hc
    obtain ⟨A,ha⟩ := Series.uniform_compositions hp hs hg fs fe hc' k hC
      (fun i x => hj' i _ (hb i (ρ x) (hr x)))
    exact ⟨fun i => A * h i,hs.mul_left A,ha⟩
  obtain ⟨F,hF,hlim⟩ := Series.smooth_limit fs vs fe bound
  refine ⟨F,hF,fun x hx => ?_⟩
  have eq (i : ℕ) : f i =ᶠ[𝓝 x] Φ i := (hid x hx).mono fun y hy => congrArg (Φ i) hy
  refine ⟨(hlim x).1.congr (fun i => (eq i).eq_of_nhds),
    (hlim x).2.congr (fun i => (eq i).fderiv_eq)⟩

end NzLean.HolomorphicConnections.FiberSmoothing
