import Mathlib
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A local eventual estimate with a monotone constant is uniform on a
neighborhood of a compact core after increasing the constant. -/
theorem compact_tail_bound {K : Set ℂ} (hk : IsCompact K)
    (Q : ℕ → ℂ → ℝ → Prop) (hmono : ∀ n z a b, a ≤ b → Q n z a → Q n z b)
    (h : ∀ z ∈ K, ∃ M, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, Q p.1 p.2 M) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z ∈ V, Q n z M := by
  classical
  have loc (z : K) : ∃ (V : Set ℂ) (M : ℝ), IsOpen V ∧ z.val ∈ V ∧
      ∀ᶠ n in atTop, ∀ y ∈ V, Q n y M := by
    obtain ⟨M,hM⟩ := h z z.property
    obtain ⟨a,ha,b,hb,hq⟩ := eventually_prod_iff.mp hM
    obtain ⟨V,hV,ho,hz⟩ := _root_.eventually_nhds_iff.mp hb
    exact ⟨V,M,ho,hz,ha.mono fun _ hn y hy => hq hn (hV y hy)⟩
  choose V M ho hz hq using loc
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover V ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hz ⟨x,hx⟩⟩)
  obtain ⟨B,hB⟩ := (s.finite_toSet.image M).bddAbove
  refine ⟨_,isOpen_biUnion (fun i _ => ho i),hs,B,?_⟩
  have h' : ∀ᶠ n in atTop, ∀ i ∈ (s : Set K), ∀ z ∈ V i, Q n z (M i) :=
    (eventually_all_finite s.finite_toSet).mpr (fun i _ => hq i)
  filter_upwards [h'] with n hn
  intro z hz'
  obtain ⟨i,hi,hz''⟩ := mem_iUnion₂.mp hz'
  exact hmono n z _ _ (hB ⟨i,hi,rfl⟩) (hn i hi z hz'')

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Finite I]

private def normValues (K : I → Set ℂ) (f : I → ℂ → E) : Set ℝ :=
  insert 0 (⋃ i, (fun z => ‖f i z‖) '' K i)

/-- Normalization on finitely many compact cores. The bounded alternative
uses the original sequence. In the escaping alternative the supremum is
attained and normalized to one. -/
theorem normalize_cores {K : I → Set ℂ} (hK : ∀ i, IsCompact (K i))
    {f : ℕ → I → ℂ → E} (hc : ∀ᶠ n in atTop, ∀ i, ContinuousOn (f n i) (K i)) :
    ∃ (m : ℕ → ℕ) (r : ℕ → ℝ) (M : ℝ), StrictMono m ∧ (∀ n, 0 < r n) ∧
      (∀ᶠ n in atTop, ∀ i z, z ∈ K i → ‖(r n : ℂ) • f (m n) i z‖ ≤ M) ∧
      ((∀ n, r n = 1) ∨ (Tendsto r atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∃ i z, z ∈ K i ∧ ‖(r n : ℂ) • f (m n) i z‖ = 1)) := by
  classical
  let b (n : ℕ) := sSup (normValues K (f n))
  have h : ∀ᶠ n in atTop, (∀ i z, z ∈ K i → ‖f n i z‖ ≤ b n) ∧
      (0 < b n → ∃ i z, z ∈ K i ∧ ‖f n i z‖ = b n) := by
    filter_upwards [hc] with n hn
    have hk : IsCompact (normValues K (f n)) :=
      (isCompact_iUnion (fun i => (hK i).image_of_continuousOn (hn i).norm)).insert 0
    refine ⟨fun i z hz => le_csSup hk.bddAbove
      (mem_insert_of_mem 0 (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)),?_⟩
    intro hp
    have hm : b n ∈ normValues K (f n) := hk.sSup_mem ⟨0,mem_insert _ _⟩
    rcases mem_insert_iff.mp hm with e | hm'
    · exact (hp.ne' e).elim
    obtain ⟨i,z,hz,he⟩ := mem_iUnion.mp hm'
    exact ⟨i,z,hz,he⟩
  by_cases ht : Tendsto b atTop atTop
  · let r (n : ℕ) := (max 1 (b n))⁻¹
    have hr (n : ℕ) : 0 < r n := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have he : ∀ᶠ n in atTop, 0 < b n ∧ r n * b n = 1 := by
      filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
      have hp : 0 < b n := lt_of_lt_of_le zero_lt_one hn
      exact ⟨hp,by unfold r; rw [max_eq_right hn,inv_mul_cancel₀ hp.ne']⟩
    refine ⟨id,r,1,strictMono_id,hr,?_,Or.inr ⟨?_,?_⟩⟩
    · filter_upwards [h,he] with n hn hn'
      intro i z hz
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr n)]
      exact (mul_le_mul_of_nonneg_left (hn.1 i z hz) (hr n).le).trans_eq hn'.2
    · exact (tendsto_atTop_mono (fun n => le_max_right 1 (b n)) ht).inv_tendsto_atTop
    · filter_upwards [h,he] with n hn hn'
      obtain ⟨i,z,hz,he'⟩ := hn.2 hn'.1
      refine ⟨i,z,hz,?_⟩
      simp only [id_eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr n),he',hn'.2]
  · rw [Filter.tendsto_atTop] at ht
    obtain ⟨M,hM⟩ := not_forall.mp ht
    have hfreq : ∃ᶠ n in atTop, ¬ M ≤ b n := fun hn =>
      hM (hn.mono fun _ hx => not_not.mp hx)
    obtain ⟨m,hm,hb⟩ := extraction_of_frequently_atTop hfreq
    refine ⟨m,fun _ => 1,M,hm,fun _ => zero_lt_one,?_,Or.inl (fun _ => rfl)⟩
    filter_upwards [hm.tendsto_atTop.eventually h] with n hn
    intro i z hz
    simpa using (hn.1 i z hz).trans (le_of_not_ge (hb n))

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
