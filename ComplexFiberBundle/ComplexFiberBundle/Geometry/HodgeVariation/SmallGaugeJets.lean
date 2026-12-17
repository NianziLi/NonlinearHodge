import ComplexFiberBundle.Geometry.HodgeVariation.JetRows

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open CompactJet

private theorem lp_from_uniform {ι : Type*} {l : Filter ι}
    {K : Set ℂ} {μ : Measure K} [IsFiniteMeasure μ]
    {r : ι → Lp ℂ 2 μ} {u : ι → ℂ → ℂ}
    (hr : ∀ᶠ m in l, ∀ᵐ z : K ∂μ, r m z = u m z.val)
    (hu : TendstoUniformlyOn u (fun _ => 0) l K) :
    Tendsto r l (𝓝 0) := by
  let C : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹
  have hn : 0 ≤ C := by unfold C; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (C+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have he : C * δ < ε := by
    rw [show δ = ε / (C+1) from rfl,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hr,Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with m hm hm'
  rw [dist_zero_right]
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound hδ.le ?_) he
  filter_upwards [hm] with z hz
  rw [hz]
  simpa only [dist_zero_left] using (hm' z.val z.property).le

private theorem pilp_limit {ι α : Type*} [Fintype α] {A : α → Type*}
    [∀ a, NormedAddCommGroup (A a)] {l : Filter ι} {u : ι → PiLp 2 A}
    (h : ∀ a, Tendsto (fun m => u m a) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  have hu : Tendsto (fun m a => u m a) l (𝓝 (0 : ∀ a, A a)) :=
    tendsto_pi_nhds.mpr h
  exact ((PiLp.homeomorph 2 A).symm.continuous.tendsto 0).comp hu

variable {α ι : Type*} [Fintype α] {W : α → Set ℂ}
    {μ : ∀ a, Measure (W a)} [∀ a, IsFiniteMeasure (μ a)] {n : ℕ}
    {l : Filter ι}

/-- Uniformly small spatial derivatives of the chart coordinates on a finite
family of compact pieces give convergence of their Sobolev arrays. -/
theorem jet_limit {R : ι → JetSpace μ n} {u : ι → α → ℂ → ℂ}
    (he : ∀ a (r : Index n), ∀ᶠ m in l, ∀ᵐ z : W a ∂μ a,
      R m a r z = spatial (dirs r) (u m a) z.val)
    (hu : ∀ a (r : Index n),
      TendstoUniformlyOn (fun m => spatial (dirs r) (u m a)) (fun _ => 0) l (W a)) :
    Tendsto R l (𝓝 0) := by
  apply pilp_limit
  intro a
  apply pilp_limit
  intro r
  exact lp_from_uniform (he a r) (hu a r)

theorem group_parameter_limit {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (I : B →L[ℂ] JetSpace μ n) (L : JetSpace μ n →L[ℂ] B)
    (hL : Function.LeftInverse L I) {g : ι → B} {u : ι → α → ℂ → ℂ}
    (he : ∀ a (r : Index n), ∀ᶠ m in l, ∀ᵐ z : W a ∂μ a,
      I (g m) a r z = spatial (dirs r) (u m a) z.val)
    (hu : ∀ a (r : Index n),
      TendstoUniformlyOn (fun m => spatial (dirs r) (u m a)) (fun _ => 0) l (W a)) :
    Tendsto g l (𝓝 0) := by
  have ht := jet_limit (R := I ∘ g) (u := u) he hu
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  exact (hl.comp ht).congr' (Eventually.of_forall fun i => hL (g i))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
