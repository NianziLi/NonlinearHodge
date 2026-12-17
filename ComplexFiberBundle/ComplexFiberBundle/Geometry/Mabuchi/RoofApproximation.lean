import ComplexFiberBundle.Geometry.Mabuchi.StrictMollification
import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofHessianData

noncomputable section
open Filter Set Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {A : E → E →L[ℝ] E →L[ℝ] ℝ} {D K : Set E} {U : E → ℝ}

private theorem compact_quadratic_bound (hK : IsCompact K) (F : E × E → ℝ)
    (hc : ContinuousOn F (K ×ˢ sphere (0:E) 1))
    (hpos : ∀ z ∈ K, ∀ a : E, a ≠ 0 → 0 < F (z,a))
    (hscale : ∀ (z a : E) (t : ℝ), F (z,t • a) = t^2 * F (z,a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ a : E, c*‖a‖^2 ≤ F (z,a) := by
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  let S := K ×ˢ sphere (0:E) 1
  have hs : IsCompact S := hK.prod (isCompact_sphere (0:E) 1)
  have hb : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, c ≤ F p := by
    by_cases h : S.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hs.exists_isMinOn h hc
      have hv : p.2 ≠ 0 := by
        intro he
        have h' : dist p.2 0 = 1 := hp.2
        simp [he] at h'
      exact ⟨F p,hpos p.1 hp.1 p.2 hv,fun _ hy => hmin hy⟩
    · exact ⟨1,zero_lt_one,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨c,hc,hb⟩ := hb
  refine ⟨c,hc,fun z hz a => ?_⟩
  by_cases ha : a = 0
  · have he := hscale z a 0
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    simp [ha,he]
  have hn := norm_pos_iff.mpr ha
  let b := ‖a‖⁻¹
  have he : b • a ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have h := hb (z,b • a) ⟨hz,he⟩
  calc
    c * ‖a‖ ^ 2 ≤ F (z,b • a) * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = F (z,a) := by
      rw [hscale]
      unfold b
      field_simp

/-- Compactness makes the lower bound for the ambient Kähler form uniform on K.
The statement also covers a zero-dimensional fibre. -/
theorem compact_ambient_bound (hK : IsCompact K) (hA : ContinuousOn A K)
    (hpos : ∀ z ∈ K, ∀ a : E, a ≠ 0 → 0 < A z a (Complex.I • a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ a : E, c*‖a‖^2 ≤ 2*A z a (Complex.I • a) := by
  let S := K ×ˢ sphere (0:E) 1
  let F := fun p : E × E => 2 * A p.1 p.2 (Complex.I • p.2)
  have hc : ContinuousOn F S := by
    have h₁ : ContinuousOn (fun p : E × E => A p.1) S :=
      hA.comp continuous_fst.continuousOn (fun _ h => h.1)
    have h₂ : ContinuousOn (fun p : E × E => Complex.I • p.2) S :=
      (continuous_snd.const_smul _).continuousOn
    exact continuousOn_const.mul ((h₁.clm_apply continuous_snd.continuousOn).clm_apply h₂)
  refine compact_quadratic_bound hK F hc (fun z hz a ha =>
    mul_pos (by norm_num) (hpos z hz a ha)) ?_
  intro z a t
  simp only [F,smul_comm Complex.I t,map_smul,smul_apply,smul_eq_mul]
  ring

/-- Strictness of each smooth approximation gives a quantitative lower bound
uniform in the base point and direction. The bound may depend on the approximation. -/
theorem compact_strict_bound (hK : IsCompact K) (hA : ContinuousOn A K)
    (hu : ContDiff ℝ ∞ U) (hs : ∀ z ∈ K, Strict A U z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ a : E, c*‖a‖^2 ≤ 2*A z a (Complex.I • a) +
      fderiv ℝ (fderiv ℝ U) z a a +
        fderiv ℝ (fderiv ℝ U) z (Complex.I • a) (Complex.I • a) := by
  let H := fderiv ℝ (fderiv ℝ U)
  have hH : ContDiff ℝ ∞ H := (hu.fderiv_right (by simp : ∞ + 1 ≤ ∞)).fderiv_right (by simp)
  let S := K ×ˢ sphere (0:E) 1
  let F := fun p : E × E => 2 * A p.1 p.2 (Complex.I • p.2) + H p.1 p.2 p.2 +
    H p.1 (Complex.I • p.2) (Complex.I • p.2)
  have hc : ContinuousOn F S := by
    have h₁ : ContinuousOn (fun p : E × E => A p.1) S :=
      hA.comp continuous_fst.continuousOn (fun _ h => h.1)
    have h₂ : ContinuousOn (fun p : E × E => Complex.I • p.2) S :=
      (continuous_snd.const_smul _).continuousOn
    have h₃ : ContinuousOn (fun p : E × E => H p.1) S :=
      (hH.continuous.comp continuous_fst).continuousOn
    have h₄ : ContinuousOn (fun p : E × E => p.2) S := continuous_snd.continuousOn
    exact ((continuousOn_const.mul ((h₁.clm_apply h₄).clm_apply h₂)).add
      ((h₃.clm_apply h₄).clm_apply h₄)).add ((h₃.clm_apply h₂).clm_apply h₂)
  refine compact_quadratic_bound hK F hc hs ?_
  intro z a t
  simp only [F,smul_comm Complex.I t,map_smul,smul_apply,smul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] in
theorem roof_regular_of_local (hreg : ∀ z ∈ D, ∃ V, ∃ L : ℝ≥0,
    IsOpen V ∧ z ∈ V ∧ V ⊆ D ∧ DifferentiableOn ℝ U V ∧
    LipschitzOnWith L (fderiv ℝ U) V) :
    DifferentiableOn ℝ U D ∧ LocallyLipschitzOn D (fderiv ℝ U) := by
  constructor
  · intro z hz
    obtain ⟨V,L,ho,hv,_,hd,_⟩ := hreg z hz
    exact ((hd z hv).differentiableAt (ho.mem_nhds hv)).differentiableWithinAt
  · intro z hz
    obtain ⟨V,L,ho,hv,_,_,hl⟩ := hreg z hz
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv),hl⟩


variable [MeasurableSpace E] [BorelSpace E] {H u v : E → ℝ} {x : E} {r : ℝ}

/-- A sequence of smooth, strictly admissible approximants on the smaller closed
ball. Its Hessians are bounded uniformly in the whole sequence and converge at
every point of second differentiability of the roof. -/
theorem roof_approximation (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r)
    (hA : ContinuousOn A (ball x (3*r)))
    (hpos : ∀ z ∈ ball x (3*r), ∀ a : E, a ≠ 0 → 0 < A z a (Complex.I • a))
    (hreg : ∀ z ∈ ball x (3*r), ∃ V, ∃ L : ℝ≥0,
      IsOpen V ∧ z ∈ V ∧ V ⊆ ball x (3*r) ∧
      DifferentiableOn ℝ (envelope A H x r) V ∧
      LipschitzOnWith L (fderiv ℝ (envelope A H x r)) V)
    (hlaw : ∀ᵐ z ∂μ, z ∈ ball x (3*r) → HessianLaw A H x r u v z) :
    ∃ p : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (p n)) ∧
      TendstoUniformlyOn p (envelope A H x r) atTop (closedBall x (5/2*r)) ∧
      (∃ C : ℝ, ∀ n, ∀ z ∈ closedBall x (5/2*r), ‖fderiv ℝ (fderiv ℝ (p n)) z‖ ≤ C) ∧
      (∀ z ∈ closedBall x (5/2*r), DifferentiableAt ℝ (fderiv ℝ (envelope A H x r)) z →
        Tendsto (fun n => fderiv ℝ (fderiv ℝ (p n)) z) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (envelope A H x r)) z))) ∧
      ∀ n, ∀ z ∈ closedBall x (5/2*r), Strict A (p n) z := by
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  have hK := isCompact_closedBall x (5/2*r)
  have hKD : closedBall x (5/2*r) ⊆ ball x (3*r) := closedBall_subset_ball (by linarith)
  obtain ⟨hd,hl⟩ := roof_regular_of_local hreg
  have hb := compact_ambient_bound (A := A) hK (hA.mono hKD) (fun z hz => hpos z (hKD hz))
  refine strict_mollification (A := A) (U := envelope A H x r) μ isOpen_ball hK hKD hd hl hA hb ?_
  filter_upwards [hlaw] with z hz hzd
  exact ⟨(hz hzd).second,(hz hzd).nonneg⟩

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
