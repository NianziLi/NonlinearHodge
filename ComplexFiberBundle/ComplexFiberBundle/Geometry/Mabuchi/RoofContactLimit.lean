import ComplexFiberBundle.Geometry.Mabuchi.RoofForm
import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofHessianData

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open MeasureTheory Metric
open scoped Classical
open ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

variable {n : ℕ} {A B C : Coord n → Bilinear n}
  {H u v f χ : Coord n → ℝ} {x z : Coord n} {r : ℝ} {P Q : Set (Coord n)}


theorem roof_contact_point (hz : z ∈ ball x r)
    (hlaw : HessianLaw A H x r u v z)
    (hmin : envelope A H x r z ≤ min (u z) (v z))
    (ha : RoofSemi (A z)) (hb : RoofSemi (B z)) (hc : RoofSemi (C z))
    (hB : ∀ a b, B z a b = A z a b + (fderiv ℝ (fderiv ℝ u) z b (Complex.I • a) -
      fderiv ℝ (fderiv ℝ u) z a (Complex.I • b)) / 2)
    (hC : ∀ a b, C z a b = A z a b + (fderiv ℝ (fderiv ℝ v) z b (Complex.I • a) -
      fderiv ℝ (fderiv ℝ v) z a (Complex.I • b)) / 2)
    (hp : envelope A H x r z = u z → z ∈ P) (hq : envelope A H x r z = v z → z ∈ Q) :
    volumeCoefficient (roofForm (A z) (fderiv ℝ (fderiv ℝ (envelope A H x r)) z)) ≤
      (if z ∈ P then volumeCoefficient (B z) else 0) +
      (if z ∈ Q then volumeCoefficient (C z) else 0) := by
  have hs := roofForm_semi ha hlaw.symm hlaw.nonneg
  have h₁ : 0 ≤ if z ∈ P then volumeCoefficient (B z) else 0 :=
    by split; exacts [hb.volume_nonneg,le_rfl]
  have h₂ : 0 ≤ if z ∈ Q then volumeCoefficient (C z) else 0 :=
    by split; exacts [hc.volume_nonneg,le_rfl]
  by_cases hu : envelope A H x r z = u z
  · apply le_add_of_le_of_nonneg _ h₂
    simp only [hp hu, ↓reduceIte]
    exact hs.mono hb (roofForm_compare (hlaw.left hz hu) hB)
  by_cases hv : envelope A H x r z = v z
  · apply le_add_of_nonneg_of_le h₁
    simp only [hq hv, ↓reduceIte]
    exact hs.mono hc (roofForm_compare (hlaw.right hz hv) hC)
  have hlt := lt_min (lt_of_le_of_ne (le_min_iff.mp hmin).1 hu)
    (lt_of_le_of_ne (le_min_iff.mp hmin).2 hv)
  have hzero := hs.zero_of_not_pos (by
    intro hpos
    apply hlaw.degenerate hz hlt
    intro a hne
    rw [← roofForm_pair]
    exact mul_pos (by norm_num) (hpos a hne))
  rw [hzero]
  exact add_nonneg h₁ h₂

section
variable {D : Set (Coord n)} {μ : Measure (Coord n)} [IsLocallyFiniteMeasure μ]

theorem roof_integrable_indicator (hD : MeasurableSet D)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D)
    (hB : ContinuousOn B D) (hp : MeasurableSet P) :
    Integrable (fun z => χ z * (if z ∈ P then volumeCoefficient (B z) else 0))
      (μ.restrict D) := by
  let F := fun z => volumeCoefficient (B z)
  have hF : ContinuousOn F D := volumeCoefficient_continuous.comp_continuousOn hB
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn (hF.mono hs)
  have hχ' := (hχ.integrable_of_hasCompactSupport (μ := μ) hc).norm.mul_const K
  have hI : Integrable (fun z => χ z * F z) (μ.restrict D) := by
    refine hχ'.restrict.mono' ((hχ.continuousOn.mul hF).aestronglyMeasurable hD) ?_
    filter_upwards with z
    rw [norm_mul]
    by_cases h : χ z = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hK z (subset_tsupport χ h)) (norm_nonneg _)
  convert hI.indicator hp using 1
  ext z
  simp [F,Set.indicator,mul_ite]

private theorem compact_norm_sublevel (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (r : ℝ) : IsCompact {x : V | ‖x‖ ≤ r} := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  simpa only [Metric.closedBall,dist_eq_norm,sub_zero] using isCompact_closedBall (0 : V) r

private theorem local_weighted_limit {V : Type} [TopologicalSpace V]
    {A B : Coord n → V} (L : V × V → ℝ) (hL : Continuous L) (hD : MeasurableSet D)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D)
    {J : ℕ → Coord n → V} (ha : ContinuousOn A D)
    (hJ : ∀ j, ContinuousOn (J j) D)
    {W : Set V} (hW : IsCompact W) (hb : ∀ j z, z ∈ tsupport χ → J j z ∈ W)
    (ht : ∀ᵐ z ∂μ.restrict D, Tendsto (fun j => J j z) atTop (𝓝 (B z))) :
    Tendsto (fun j => ∫ z in D, χ z * L (A z,J j z) ∂μ)
      atTop (𝓝 (∫ z in D, χ z * L (A z,B z) ∂μ)) ∧
    Integrable (fun z => χ z * L (A z,B z)) (μ.restrict D) := by
  let F := fun (j : ℕ) z => χ z * L (A z,J j z)
  have hm (j) : AEStronglyMeasurable (F j) (μ.restrict D) :=
    (hχ.continuousOn.mul
      (hL.comp_continuousOn (ha.prodMk (hJ j)))).aestronglyMeasurable hD
  have hcp := (hc.image_of_continuousOn (ha.mono hs)).prod hW
  obtain ⟨K,hK⟩ := hcp.exists_bound_of_continuousOn hL.continuousOn
  let g := fun z => ‖χ z‖ * K
  have hg : Integrable g (μ.restrict D) :=
    ((hχ.integrable_of_hasCompactSupport hc).norm.mul_const K).restrict
  have hd (j) : ∀ᵐ z ∂μ.restrict D, ‖F j z‖ ≤ g z := by
    filter_upwards with z
    dsimp only [F,g]
    rw [norm_mul]
    by_cases h : χ z = 0
    · simp [h]
    · have hz := subset_tsupport χ h
      exact mul_le_mul_of_nonneg_left (hK (A z, J j z) ⟨⟨z,hz,rfl⟩,hb j z hz⟩) (norm_nonneg _)
  have hl : ∀ᵐ z ∂μ.restrict D,
      Tendsto (fun j => F j z) atTop (𝓝 (χ z * L (A z,B z))) := by
    filter_upwards [ht] with z h
    have hpair : Tendsto (fun j => (A z,J j z)) atTop (𝓝 (A z,B z)) :=
      tendsto_const_nhds.prodMk_nhds h
    exact tendsto_const_nhds.mul ((hL.tendsto (A z,B z)).comp hpair)
  refine ⟨tendsto_integral_of_dominated_convergence g hm hg hd hl,
    hg.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_⟩
  filter_upwards [hl, ae_all_iff.mpr hd] with z hhz hz
  exact le_of_tendsto' hhz.norm hz

theorem roof_mass_tendsto (hD : MeasurableSet D)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D)
    {J : ℕ → Coord n → Bilinear n} (ha : ContinuousOn A D)
    (hJ : ∀ j, ContinuousOn (J j) D)
    {b : ℝ} (hb : ∀ j z, z ∈ tsupport χ → ‖J j z‖ ≤ b)
    (ht : ∀ᵐ z ∂μ.restrict D, Tendsto (fun j => J j z) atTop (𝓝 (B z))) :
    Tendsto (fun j => ∫ z in D, χ z * volumeCoefficient (roofForm (A z) (J j z)) ∂μ)
      atTop (𝓝 (∫ z in D, χ z * volumeCoefficient (roofForm (A z) (B z)) ∂μ)) ∧
    Integrable (fun z => χ z * volumeCoefficient (roofForm (A z) (B z))) (μ.restrict D) := by
  have hK : IsCompact {L : Bilinear n | ‖L‖ ≤ b} :=
    compact_norm_sublevel (Bilinear n) b
  exact local_weighted_limit (V := Bilinear n) (A := A) (B := B) (J := J) (μ := μ)
    (fun q => volumeCoefficient (roofForm q.1 q.2))
    (roofDensity_continuous (n := n)) hD hχ hc hs ha hJ hK hb ht

end

theorem roof_mass_eventually {μ : Measure (Coord n)} [IsLocallyFiniteMeasure μ]
    (hr : 0 < r) (hf : Candidate A H x r f)
    (hH : ∀ z ∈ ball x r, H z = min (u z) (v z))
    (hlaw : ∀ᵐ z ∂μ, z ∈ ball x (3*r) → HessianLaw A H x r u v z)
    (hχ : Continuous χ) (hw : HasCompactSupport χ) (hs : tsupport χ ⊆ ball x r)
    (hn : ∀ z, 0 ≤ χ z)
    (hA : ContinuousOn A (ball x r)) (hB : ContinuousOn B (ball x r))
    (hC : ContinuousOn C (ball x r))
    (ha : ∀ z ∈ ball x r, RoofSemi (A z)) (hb : ∀ z ∈ ball x r, RoofSemi (B z))
    (hc : ∀ z ∈ ball x r, RoofSemi (C z))
    (heB : ∀ z ∈ ball x r, ∀ a b, B z a b = A z a b +
      (fderiv ℝ (fderiv ℝ u) z b (Complex.I • a) - fderiv ℝ (fderiv ℝ u) z a (Complex.I • b)) / 2)
    (heC : ∀ z ∈ ball x r, ∀ a b, C z a b = A z a b +
      (fderiv ℝ (fderiv ℝ v) z b (Complex.I • a) - fderiv ℝ (fderiv ℝ v) z a (Complex.I • b)) / 2)
    (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hpu : ∀ z ∈ ball x r, envelope A H x r z = u z → z ∈ P)
    (hqv : ∀ z ∈ ball x r, envelope A H x r z = v z → z ∈ Q)
    {p : ℕ → Coord n → ℝ} {b : ℝ}
    (hp : ∀ j, ContDiffOn ℝ ∞ (p j) (ball x r))
    (hbd : ∀ j z, z ∈ tsupport χ → ‖fderiv ℝ (fderiv ℝ (p j)) z‖ ≤ b)
    (ht : ∀ z ∈ ball x r, DifferentiableAt ℝ (fderiv ℝ (envelope A H x r)) z →
      Tendsto (fun j => fderiv ℝ (fderiv ℝ (p j)) z) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (envelope A H x r)) z)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (∫ z in ball x r, χ z *
      volumeCoefficient (roofForm (A z) (fderiv ℝ (fderiv ℝ (p j)) z)) ∂μ) ≤
      (∫ z in ball x r, χ z * (if z ∈ P then volumeCoefficient (B z) else 0) ∂μ) +
      (∫ z in ball x r, χ z * (if z ∈ Q then volumeCoefficient (C z) else 0) ∂μ) + ε := by
  have hz : ∀ᵐ z ∂μ.restrict (ball x r), z ∈ ball x r ∧ HessianLaw A H x r u v z := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hlaw] with z hz hl
    exact ⟨hz,hl (ball_subset_ball (by linarith : r ≤ 3*r) hz)⟩
  have hj (j : ℕ) : ContinuousOn (fderiv ℝ (fderiv ℝ (p j))) (ball x r) :=
    (((hp j).fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)).fderiv_of_isOpen
      (m := ∞) isOpen_ball (by simp)).continuousOn
  obtain ⟨htend,hi⟩ := roof_mass_tendsto (μ := μ)
    (B := fderiv ℝ (fderiv ℝ (envelope A H x r))) measurableSet_ball
    hχ hw hs hA hj hbd (hz.mono fun z h => ht z h.1 h.2.second)
  have hu := roof_integrable_indicator (μ := μ) measurableSet_ball hχ hw hs hB hP
  have hv := roof_integrable_indicator (μ := μ) measurableSet_ball hχ hw hs hC hQ
  have hlim := integral_mono_ae hi (hu.add hv) (by
    filter_upwards [hz] with z hz'
    obtain ⟨hz₁,hl⟩ := hz'
    have hle := envelope_le hf (ball_subset_ball (by linarith : r ≤ 4*r) hz₁)
    rw [hH _ hz₁] at hle
    simp only [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (roof_contact_point hz₁ hl hle
      (ha z hz₁) (hb z hz₁) (hc z hz₁) (heB z hz₁) (heC z hz₁)
      (hpu z hz₁) (hqv z hz₁)) (hn z))
  have hlim' := hlim.trans_eq (integral_add hu hv)
  exact (htend.eventually (gt_mem_nhds (lt_add_of_le_of_pos hlim' hε))).mono
    fun _ h => le_of_lt h

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
