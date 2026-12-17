import ComplexFiberBundle.Geometry.HodgeVariation.CompleteMeasurement

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
set_option maxHeartbeats 2400000

variable {V W E N : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup N] [NormedSpace ℂ N]

private theorem scale_unit (T : V →ₗ[ℂ] E) (f : V →ₗ[ℂ] N) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖T x‖ ≤ 1 → ‖f x‖ ≤ C) (x : V) : ‖f x‖ ≤ C * ‖T x‖ := by
  have scaled (c : ℝ) (hc : 0 ≤ c) (hb : c * ‖T x‖ ≤ 1) : c * ‖f x‖ ≤ C := by
    have hn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    have ha := h ((c : ℂ) • x) (by rw [map_smul,norm_smul,hn]; exact hb)
    rwa [map_smul,norm_smul,hn] at ha
  rcases (norm_nonneg (T x)).eq_or_lt with he|hp
  · rw [← he,mul_zero]
    by_contra! hf
    have ht := scaled ((C+1)/‖f x‖) (by positivity) (by rw [← he,mul_zero]; norm_num)
    rw [div_mul_cancel₀ _ hf.ne'] at ht
    linarith
  · have ht := scaled ‖T x‖⁻¹ (by positivity) (inv_mul_cancel₀ hp.ne').le
    rw [inv_mul_eq_div] at ht
    exact (div_le_iff₀ hp).mp ht

/-- A bounded-sequence estimate tested in the measured unit balls gives
a single product estimate, even when the measurements have kernels. -/
theorem norm_bound_bilinear (T : V →ₗ[ℂ] E) (t : W →ₗ[ℂ] N)
    (B : V →ₗ[ℂ] V →ₗ[ℂ] W)
    (hb : ∀ x y : ℕ → V, (∀ n, ‖T (x n)‖ ≤ 1) → (∀ n, ‖T (y n)‖ ≤ 1) →
      ∃ C : ℝ, ∀ n, ‖t (B (x n) (y n))‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖t (B x y)‖ ≤ C * ‖T x‖ * ‖T y‖ := by
  have hu : ∃ C : ℝ, ∀ x y, ‖T x‖ ≤ 1 → ‖T y‖ ≤ 1 → ‖t (B x y)‖ ≤ C := by
    by_contra! hn
    choose x y hx hy hxy using fun n : ℕ => hn n
    obtain ⟨C,hC⟩ := hb x y hx hy
    obtain ⟨n,hn⟩ := exists_nat_gt C
    exact hn.not_ge ((hxy n).le.trans (hC n))
  obtain ⟨C,hC⟩ := hu
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 (by simp) (by simp))
  refine ⟨C,hc,fun x y => ?_⟩
  refine scale_unit T (t.comp (B x)) (mul_nonneg hc (norm_nonneg _)) ?_ y
  intro z hz
  exact scale_unit T (t.comp (B.flip z)) hc (fun v hv => hC v z hv hz) x

private theorem extend_linear [CompleteSpace N] (T : V →ₗ[ℂ] E) (R : V →ₗ[ℂ] N) (C : ℝ)
    (hr : ∀ x, ‖R x‖ ≤ C * ‖measureIn T x‖) :
    ∃ S : Measured T →L[ℂ] N, ∀ x, S (measureIn T x) = R x :=
  ⟨R.extendOfNorm (measureIn T),LinearMap.extendOfNorm_eq (f := R) (e := measureIn T)
    (dense_measureIn T) ⟨C,hr⟩⟩

/-- Extension on both inputs by density. The first extension yields
bounded operators, whose operator norms obey the estimate needed for
the second extension. -/
theorem lift_bilinear [CompleteSpace N]
    (T : V →ₗ[ℂ] E) (t : W →ₗ[ℂ] N) (B : V →ₗ[ℂ] V →ₗ[ℂ] W)
    (hb : ∀ x y : ℕ → V, (∀ n, ‖T (x n)‖ ≤ 1) → (∀ n, ‖T (y n)‖ ≤ 1) →
      ∃ C : ℝ, ∀ n, ‖t (B (x n) (y n))‖ ≤ C) :
    ∃ S : Measured T →L[ℂ] Measured T →L[ℂ] Measured t,
      ∀ x y, S (measureIn T x) (measureIn T y) = measureIn t (B x y) := by
  let : CompleteSpace (Measured t) :=
    (LinearMap.range t).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨C,hC,he⟩ := norm_bound_bilinear T t B hb
  let F (x : V) := (measureIn t).comp (B x)
  let G (x : V) := (F x).extendOfNorm (measureIn T)
  have hn (x y : V) : ‖F x y‖ ≤ C * ‖T x‖ * ‖measureIn T y‖ := he x y
  have hG (x y : V) : G x (measureIn T y) = measureIn t (B x y) :=
    LinearMap.extendOfNorm_eq (f := F x) (e := measureIn T) (dense_measureIn T)
      ⟨_, hn x⟩ y
  have ext (A D : Measured T →L[ℂ] Measured t)
      (h : ∀ y, A (measureIn T y) = D (measureIn T y)) : A = D := by
    apply ContinuousLinearMap.ext
    exact isClosed_property (p := fun z => A z = D z) (dense_measureIn T)
      (isClosed_eq A.continuous D.continuous) h
  let R : V →ₗ[ℂ] Measured T →L[ℂ] Measured t :=
    { toFun := G
      map_add' := by
        intro x y
        apply ext
        intro z
        simp only [add_apply,hG,map_add,LinearMap.add_apply]
      map_smul' := by
        intro c x
        apply ext
        intro z
        simp only [smul_apply,hG,map_smul,LinearMap.smul_apply,
          RingHom.id_apply] }
  have hr (x : V) : ‖R x‖ ≤ C * ‖measureIn T x‖ :=
    LinearMap.opNorm_extendOfNorm_le (f := F x) (e := measureIn T)
      (dense_measureIn T) (mul_nonneg hC (norm_nonneg _)) (hn x)
  obtain ⟨S,he⟩ := extend_linear (N := Measured T →L[ℂ] Measured t) T R C hr
  refine ⟨S, fun x y => ?_⟩
  rw [he]
  exact hG x y

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
