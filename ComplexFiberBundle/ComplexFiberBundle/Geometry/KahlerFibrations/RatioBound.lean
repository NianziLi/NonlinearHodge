import ComplexFiberBundle.Geometry.KahlerFibrations.RatioPatches

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    {I : Type*} [Finite I] {V K : I → Set Y}
local notation "J" => 𝓘(ℂ,Coord n)
local notation "C" => 𝓘(ℂ,ℂ)

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]
    {i₀ : I} {y₀ : Y} {u : ℕ → I → Y → ℂ} {t : ℕ → ℝ} {M : ℝ}

namespace Ratio

/-- A sequence of local holomorphic functions with uniformly controlled
mismatches. The term proportional to the size of a function tends to zero. -/
def Controlled (V : I → Set Y)
    (u : I → Y → ℂ) (t M : ℝ) : Prop :=
  (∀ i, ∀ y ∈ V i, MDifferentiableAt J C (u i) y) ∧
  (∀ i j, ∀ y ∈ V i ∩ V j, ‖u i y - u j y‖ ≤ M * (1 + t * ‖u j y‖))

/-- Compactness estimate for the normalized difference quotients. If the
maxima on the compact sets diverged, dividing by these maxima would give
holomorphic functions whose mismatch tends to zero while the maximum
remains one. -/
theorem bounded (hK : ∀ i, IsCompact (K i)) (sub : ∀ i, K i ⊆ V i)
    (cov : ∀ y, ∃ i, y ∈ interior (K i))
    (ht : Tendsto t atTop (𝓝 0)) (pos : ∀ m, 0 < t m) (hM : 0 ≤ M)
    (hnorm : ∀ y, ∃ z ∈ connectedComponent y, ∃ i, z ∈ V i ∧ ∀ᶠ m in atTop, u m i z = 0)
    (h : ∀ᶠ m in atTop, Controlled (n := n) V (u m) (t m) M)
    (extract : ∀ (f : ℕ → I → Y → ℂ) (R : ℝ),
      (∀ᶠ m in atTop, ∀ i, ∀ y ∈ V i, MDifferentiableAt J C (f m i) y ∧ ‖f m i y‖ ≤ R) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : I → Y → ℂ, ∀ i,
        TendstoUniformlyOn (fun m => f (φ m) i) (b i) atTop (K i) ∧
          ∀ y ∈ interior (K i), MDifferentiableAt J C (b i) y) :
    ∃ R : ℝ, ∀ᶠ m in atTop, ∀ i, ∀ y ∈ V i, ‖u m i y‖ ≤ R := by
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    obtain ⟨i₀,hy⟩ := cov y₀
    have compact : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ m in atTop, ∀ i, ∀ y ∈ K i, ‖u m i y‖ ≤ R := by
      by_contra hn
      have peak (a : ℕ) : ∃ m : ℕ, a ≤ m ∧ Controlled (n := n) V (u m) (t m) M ∧
          ∃ r : ℝ, (a : ℝ) < r ∧ (∃ i, ∃ y ∈ K i, ‖u m i y‖ = r) ∧
            ∀ i, ∀ y ∈ K i, ‖u m i y‖ ≤ r := by
        by_contra hbad
        refine hn ⟨a,Nat.cast_nonneg _,?_⟩
        filter_upwards [eventually_ge_atTop a,h] with m hm ha
        have hc : ∀ i, ContinuousOn (u m i) (K i) := fun i y hy =>
          (ha.1 i y (sub i hy)).continuousAt.continuousWithinAt
        obtain ⟨r,hr,hu⟩ := exists_peak hK hc (interior_subset hy)
        have hb : r ≤ (a : ℝ) := le_of_not_gt (fun hlt => hbad ⟨m,hm,ha,r,hlt,hr,hu⟩)
        exact fun i y hy => (hu i y hy).trans hb
      choose z hz hc r hr hm hu using peak
      have hz' : Tendsto z atTop atTop := tendsto_atTop_mono hz tendsto_id
      have hr' : Tendsto r atTop atTop :=
        tendsto_atTop_mono (fun a => (hr a).le) tendsto_natCast_atTop_atTop
      have hp (a) : 0 < r a := (Nat.cast_nonneg a).trans_lt (hr a)
      let f := fun a => scale (r a) (u (z a))
      let d := fun a => M * ((r a)⁻¹ + t (z a))
      have hd : Tendsto d atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp hr').add (ht.comp hz')).const_mul M
      have cmp (a : ℕ) (i j : I) (y : Y) (hi : y ∈ V i) (hj : y ∈ K j) :
          ‖f a i y - f a j y‖ ≤ d a :=
        change_bound (hp a) (pos (z a)).le hM
          ((hc a).2 i j y ⟨hi,sub j hj⟩) (hu a j y hj)
      have bound : ∀ᶠ a in atTop, ∀ i, ∀ y ∈ V i, MDifferentiableAt J C (f a i) y ∧
          ‖f a i y‖ ≤ 2 := by
        filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one)] with a ha
        intro i y hi
        refine ⟨mdifferentiableAt_const.mul ((hc a).1 i y hi),?_⟩
        obtain ⟨j,hj⟩ := cov y
        have hj' := interior_subset hj
        have h₀ : ‖f a j y‖ ≤ 1 := by
          rw [show f a j y = scale (r a) (u (z a)) j y from rfl,scale_norm (hp a)]
          exact div_le_one_of_le₀ (hu a j y hj') (hp a).le
        have h₁ : ‖f a i y - f a j y‖ ≤ 1 := (cmp a i j y hi hj').trans (le_of_lt ha)
        exact (norm_le_norm_sub_add _ (f a j y)).trans ((add_le_add h₁ h₀).trans (by norm_num))
      obtain ⟨φ,hφ,b,hb⟩ := extract f 2 bound
      have hn : ∀ y, ∃ z ∈ connectedComponent y, ∃ i, z ∈ K i ∧
          ∀ᶠ m in atTop, ‖f (φ m) i z‖ ≤ d (φ m) := by
        intro y
        obtain ⟨w,hw,i,hi,he⟩ := hnorm y
        obtain ⟨j,hj⟩ := cov w
        refine ⟨w,hw,j,interior_subset hj,?_⟩
        filter_upwards [(hz'.comp hφ.tendsto_atTop).eventually he] with m hm'
        have h0 : f (φ m) i w = 0 := by
          change u (z (φ m)) i w = 0 at hm'
          simp only [f,scale,hm',mul_zero]
        have cm := cmp (φ m) i j w hi (interior_subset hj)
        rwa [h0,zero_sub,norm_neg] at cm
      have small := vanishing cov (u := fun m => f (φ m)) (hd.comp hφ.tendsto_atTop)
        (Eventually.of_forall fun m i j y hy => cmp (φ m) i j y (sub i hy.1) hy.2) hn hb
      obtain ⟨m,hs⟩ := small.exists
      obtain ⟨i,y,hy',he⟩ := hm (φ m)
      have bad := hs i y hy'
      change ‖scale (r (φ m)) (u (z (φ m))) i y‖ < 1 at bad
      rw [scale_norm (hp _),he,div_self (hp _).ne'] at bad
      exact lt_irrefl _ bad
    obtain ⟨R,hR,hb⟩ := compact
    refine ⟨M * (1 + R) + R,?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),hb,h] with m hm hb' h'
    intro i y hy
    apply (cover_bound (pos m).le hM sub cov h'.2 hb' i y hy).trans
    have h₁ : t m * R ≤ R := mul_le_of_le_one_left hR (le_of_lt hm)
    gcongr
  · exact ⟨0,Eventually.of_forall fun _ _ y _ => (hY ⟨y⟩).elim⟩

end Ratio
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
