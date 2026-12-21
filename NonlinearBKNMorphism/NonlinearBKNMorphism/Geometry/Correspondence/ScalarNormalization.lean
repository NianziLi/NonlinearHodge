import Mathlib

/-!
# Normalization for the scalar Dolbeault equation

Subtract the mean and rescale the unknown and its differential by the same
positive number. A constant limit in the degenerate case is ruled out by
the two integral identities preserved by this normalization.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy
open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem scalar_normalization [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : X → ℂ} (hf : Continuous f) :
    ∃ (t : ℝ) (c : ℂ), t ∈ Ioc (0 : ℝ) 1 ∧
      (∫ x, t • (f x - c) ∂μ) = 0 ∧ (∫ x, ‖t • (f x - c)‖ ∂μ) = 1 - t := by
  have hm : μ.real univ ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(isOpen_univ.measure_pos μ univ_nonempty).ne',measure_ne_top _ _⟩
  let c := (μ.real univ)⁻¹ • (∫ x, f x ∂μ)
  let A := ∫ x, ‖f x - c‖ ∂μ
  have ha : 0 ≤ A := integral_nonneg fun x => norm_nonneg _
  let t := (1 + A)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  refine ⟨t,c,⟨ht,inv_le_one_of_one_le₀ (by linarith)⟩,?_,?_⟩
  · rw [integral_smul,integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const c),integral_const,smul_inv_smul₀ hm,sub_self,smul_zero]
  · simp_rw [norm_smul,Real.norm_eq_abs, abs_of_pos ht]
    rw [integral_const_mul]
    change t * A = 1 - t
    dsimp [t]
    field_simp
    ring

theorem nondegenerate_limit {l : Filter ℕ} [l.NeBot]
    {t : ℕ → ℝ} {a : ℝ} (ht : Tendsto t l (𝓝 a))
    {g : ℕ → X → ℂ} {f : X → ℂ} (hg : ∀ n, Continuous (g n)) (hf : Continuous f)
    (hm : ∀ n, (∫ x, g n x ∂μ) = 0)
    (hn : ∀ n, (∫ x, ‖g n x‖ ∂μ) = 1 - t n)
    (hd : Tendsto (fun n => ∫ x, ‖g n x - f x‖ ∂μ) l (𝓝 0))
    (hc : a = 0 → ∃ c, ∀ x, f x = c) : a ≠ 0 := by
  intro ha
  obtain ⟨c,he⟩ := hc ha
  have h₁ (n) : Integrable (g n) μ :=
    (hg n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (n : ℕ) : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖g n x - f x‖ ∂μ := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x => g n x - f x)
    rwa [integral_sub (h₁ n) h₂,hm n,zero_sub,norm_neg] at h
  have h0 := ge_of_tendsto hd (Eventually.of_forall hb)
  have h3 : (∫ x, ‖f x‖ ∂μ) = 0 := by
    simp_rw [he] at h0 ⊢
    rw [integral_const,norm_smul,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] at h0
    rw [integral_const,smul_eq_mul]
    exact le_antisymm h0 (by positivity)
  have h4 (n) : 1 - t n ≤ ∫ x, ‖g n x - f x‖ ∂μ := by
    have hi := integral_mono (h₁ n).norm (((h₁ n).sub h₂).norm.add h₂.norm)
      (show (fun x => ‖g n x‖) ≤ (fun x => ‖g n x - f x‖) + fun x => ‖f x‖ from
        fun x => norm_le_norm_sub_add (g n x) (f x))
    simp only [Pi.add_apply] at hi
    rw [hn n,integral_add ((h₁ n).sub h₂).norm h₂.norm,h3,add_zero] at hi
    exact hi
  have heq := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ht) hd (Eventually.of_forall h4)
  linarith

theorem limit_of_scales (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1) :
    ∃ (l : Ultrafilter ℕ) (a : ℝ), (l : Filter ℕ) ≤ atTop ∧
      Tendsto t (l : Filter ℕ) (𝓝 a) := by
  let l := Ultrafilter.of atTop (α := ℕ)
  have he : ∀ᶠ n in (l : Filter ℕ), t n ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n => ⟨(ht n).1.le,(ht n).2⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map t) he
  exact ⟨l,a,Ultrafilter.of_le _,ha⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
