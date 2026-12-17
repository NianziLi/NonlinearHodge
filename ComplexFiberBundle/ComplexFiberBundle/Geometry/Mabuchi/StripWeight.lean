import Mathlib

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000

variable {K h : ℝ}

private theorem penalty_strict (hK : 0 < K) (hh : 0 ≤ h) :
    StrictMono (fun g : ℝ => g + h * Real.exp (K*g)) := by
  intro x y hxy
  exact add_lt_add_of_lt_of_le hxy (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le hK.le)) hh)

theorem exists_weightRoot (hK : 0 < K) (hh : 0 ≤ h) (a : ℝ) :
    ∃! g : ℝ, g + h * Real.exp (K*g) = a := by
  let b := a - h * Real.exp (K*a)
  let f := fun g : ℝ => g + h * Real.exp (K*g)
  have hb : b ≤ a := sub_le_self _ (mul_nonneg hh (Real.exp_pos _).le)
  have hl : f b ≤ a := by
    have h₁ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hK.le)) hh
    change b + h * Real.exp (K*b) ≤ a
    exact (add_le_add_right h₁ b).trans_eq (sub_add_cancel _ _)
  have hu : a ≤ f a := le_add_of_nonneg_right (mul_nonneg hh (Real.exp_pos _).le)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨g,_,he⟩ := intermediate_value_Icc hb hc.continuousOn (show a ∈ Icc (f b) (f a) from ⟨hl,hu⟩)
  exact ⟨g,he,fun y hy => (penalty_strict hK hh).injective (hy.trans he.symm)⟩

/-- The inverse of the strictly increasing exponential penalty.
The default branch outside the parameter domain is the identity. -/
def weightRoot (K h a : ℝ) : ℝ :=
  if H : 0 < K ∧ 0 ≤ h then (exists_weightRoot H.1 H.2 a).choose else a

theorem weightRoot_eq (hK : 0 < K) (hh : 0 ≤ h) (a : ℝ) :
    weightRoot K h a + h * Real.exp (K * weightRoot K h a) = a := by
  rw [weightRoot,dite_eq_left (show 0 < K ∧ 0 ≤ h from ⟨hK,hh⟩)]
  exact (exists_weightRoot hK hh a).choose_spec.1

theorem weightRoot_unique (hK : 0 < K) (hh : 0 ≤ h) {a g : ℝ}
    (hg : g + h * Real.exp (K*g) = a) : weightRoot K h a = g :=
  (penalty_strict hK hh).injective ((weightRoot_eq hK hh a).trans hg.symm)

theorem weightRoot_le_iff (hK : 0 < K) (hh : 0 ≤ h) (a b : ℝ) :
    weightRoot K h a ≤ b ↔ a ≤ b + h * Real.exp (K*b) := by
  have he := (penalty_strict hK hh).le_iff_le (a := weightRoot K h a) (b := b)
  simpa only [weightRoot_eq hK hh] using he.symm

theorem weightRoot_le (hK : 0 < K) (hh : 0 ≤ h) (a : ℝ) : weightRoot K h a ≤ a :=
  (weightRoot_le_iff hK hh _ _).mpr
    (le_add_of_nonneg_right (mul_nonneg hh (Real.exp_pos _).le))

theorem weightRoot_zero (hK : 0 < K) (a : ℝ) : weightRoot K 0 a = a :=
  weightRoot_unique hK le_rfl (by simp)

theorem weightRoot_mono (hK : 0 < K) (hh : 0 ≤ h) : StrictMono (weightRoot K h) := by
  intro a b hab
  apply (penalty_strict hK hh).lt_iff_lt.mp
  simpa only [weightRoot_eq hK hh] using hab

theorem weightRoot_antitone (hK : 0 < K) (a : ℝ) :
    AntitoneOn (fun h => weightRoot K h a) (Ici 0) := by
  intro p hp q hq hpq
  apply (weightRoot_le_iff hK hq a _).mpr
  exact (weightRoot_eq hK hp a).symm.le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hpq (Real.exp_pos _).le) _)

/-- A local smooth extension also exists at parameter zero. Its values
are identified with the root only on the nonnegative parameter side. -/
theorem weightRoot_extension (hK : 0 < K) (hh : 0 ≤ h) (a : ℝ) :
    ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ G (h,a) ∧
      ∀ᶠ p in 𝓝 (h,a), 0 ≤ p.1 → weightRoot K p.1 p.2 = G p := by
  let g := weightRoot K h a
  let F := fun p : (ℝ × ℝ) × ℝ => p.2 + p.1.1 * Real.exp (K*p.2) - p.1.2
  have hF : ContDiffAt ℝ ∞ F ((h,a),g) := by unfold F; fun_prop
  have he : F ((h,a),g) = 0 := sub_eq_zero.mpr (weightRoot_eq hK hh a)
  let D := fderiv ℝ F ((h,a),g) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  let d := 1 + h * (Real.exp (K*g) * K)
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : HasDerivAt (fun x => F ((h,a),x)) d g := by
    simpa [F,d] using ((hasDerivAt_id' g).add
      (((hasDerivAt_id' g).const_mul K).exp.const_mul h)).sub_const a
  have hp : HasDerivAt (fun x : ℝ => ((h,a),x)) (0,1) g :=
    (hasDerivAt_const g (h,a)).prodMk (hasDerivAt_id' g)
  have hd₂ : HasDerivAt (fun x => F ((h,a),x)) (D 1) g :=
    (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt g hp
  have hD (x : ℝ) : D x = d * x := by
    have hh' := map_smul D x (1 : ℝ)
    simpa only [smul_eq_mul,mul_one,hd₂.unique hd₁,mul_comm] using hh'
  have hi : D.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp only [ContinuousLinearMap.comp_apply,hD,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul]
      field_simp
    · ext
      simp only [ContinuousLinearMap.comp_apply,hD,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul]
      field_simp
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨_,hF.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hF.eventually_apply_implicitFunction hn hi] with p hp'
  intro h₁
  exact weightRoot_unique hK h₁ (sub_eq_zero.mp (hp'.trans he))

theorem continuousOn_weightRoot (hK : 0 < K) :
    ContinuousOn (fun p : ℝ × ℝ => weightRoot K p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨h,a⟩ ⟨hh,_⟩
  obtain ⟨G,hG,he⟩ := weightRoot_extension hK hh a
  apply hG.continuousAt.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p hp hp'
    exact hp hp'.1
  · exact he.self_of_nhds hh

theorem contDiffAt_weightRoot (hK : 0 < K) (hh : 0 < h) (a : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => weightRoot K p.1 p.2) (h,a) := by
  obtain ⟨G,hG,he⟩ := weightRoot_extension hK hh.le a
  apply hG.congr_of_eventuallyEq
  have hp : ∀ᶠ p in 𝓝 (h,a), 0 < p.1 := continuousAt_fst.eventually (lt_mem_nhds hh)
  filter_upwards [he,hp] with p hp' hp''
  exact hp' hp''.le

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
