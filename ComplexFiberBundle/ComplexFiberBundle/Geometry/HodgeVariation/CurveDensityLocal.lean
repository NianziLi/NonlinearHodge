import ComplexFiberBundle.Geometry.HodgeVariation.CurveDensity
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

set_option maxHeartbeats 2400000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {f g : ι → ℂ → ℝ}

open private restrict_integral transfer_integral from
  ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

/-- The absolute determinant for the real plane agrees with the
holomorphic change of area. -/
theorem IsDensity.change (hf : IsDensity j f) (i k : ι) {z : ℂ}
    (hz : z ∈ (overlap j i k).source) :
    f i z = |(fderiv ℝ (overlap j i k) z).det| * f k (overlap j i k z) := by
  let e := overlap j i k
  let x := (j.e i).symm z
  have hi : x ∈ (j.e i).source := (j.e i).map_target hz.1
  have hx : j.e i x = z := (j.e i).right_inv hz.1
  have h := hf.2 i k x hi hz.2
  change f i (j.e i x) = ‖deriv e (j.e i x)‖ ^ 2 * f k (j.e k x) at h
  rw [hx,Complex.sq_norm,Complex.normSq_apply] at h
  rw [hol_abs_det (overlap_diff j i k z hz)]
  exact h

namespace Windows
variable (A : Windows j) {K : Set ℂ}

/-- The compact set in a window chart corresponding to the portion
of K on which the window weight is supported. -/
def portion (a : X) (i : ι) (K : Set ℂ) : Set ℂ :=
  (j.e (A.win a).idx) '' (((j.e i).symm '' K) ∩ (A.win a).K)

theorem portion_compact [T2Space X] (a : X) (i : ι)
    (hc : IsCompact K) (hs : K ⊆ (j.e i).target) :
    IsCompact (A.portion a i K) := by
  have h := hc.image_of_continuousOn ((j.e i).symm.continuousOn.mono hs)
  exact (h.inter_right (A.win a).compact.isClosed).image_of_continuousOn
    ((j.e (A.win a).idx).continuousOn.mono (fun _ hx => (A.win a).inside hx.2))

theorem portion_of_mem (a : X) (i : ι) {z : ℂ} (hz : z ∈ A.portion a i K) :
    let k := (A.win a).idx
    z ∈ (j.e k).target ∧ (j.e k).symm z ∈ (j.e i).symm '' K := by
  rintro k
  obtain ⟨x,⟨hx,hk⟩,rfl⟩ := hz
  have hm : x ∈ (j.e k).source := (A.win a).inside hk
  exact ⟨(j.e k).map_source hm,by rwa [(j.e k).left_inv hm]⟩

theorem piece_away (f : ι → ℂ → ℝ) (a : X) (i : ι)
    {z : ℂ} (hz : z ∈ (j.e (A.win a).idx).target)
    (hm : (j.e (A.win a).idx).symm z ∈ (j.e i).symm '' K)
    (ho : z ∉ A.portion a i K) : A.piece f a (A.win a).idx z = 0 := by
  let k := (A.win a).idx
  have hn : (j.e k).symm z ∉ (A.win a).K :=
    fun h => ho ⟨_,⟨hm,h⟩,(j.e k).right_inv hz⟩
  rw [A.piece_on f a _ hz,A.weight_off a _ hn,zero_mul]

/-- Change from an arbitrary chart on K to the chart of the window.
The determinant is accounted for by the density itself. -/
theorem piece_transfer [T2Space X] (hf : IsDensity j f) (a : X) (i : ι)
    (hc : IsCompact K) (hs : K ⊆ (j.e i).target) :
    (∫ z in K, A.piece f a i z) =
      ∫ z in A.portion a i K, A.piece f a (A.win a).idx z := by
  let k := (A.win a).idx
  let e := overlap j i k
  rw [← integral_indicator hc.measurableSet,
    ← integral_indicator (A.portion_compact a i hc hs).measurableSet]
  refine transfer_integral e (overlap_diff j i k) _ _ ?_ ?_ ?_
  · intro z hz
    by_cases hm : z ∈ K
    · have hn : (j.e i).symm z ∉ (A.win a).K :=
        fun h => hz ⟨hs hm,(A.win a).inside h⟩
      rw [indicator_of_mem hm,A.piece_on f a i (hs hm),A.weight_off a _ hn,zero_mul]
    exact indicator_of_notMem hm _
  · intro z hz
    apply indicator_of_notMem
    intro h
    obtain ⟨ht,w,hw,he⟩ := A.portion_of_mem a i h
    apply hz
    refine ⟨ht,?_⟩
    change (j.e (A.win a).idx).symm z ∈ (j.e i).source
    rw [← he]
    exact (j.e i).map_target (hs hw)
  · intro z hz
    have ht : e z ∈ (j.e k).target := (j.e k).map_source hz.2
    have he : (j.e k).symm (e z) = (j.e i).symm z := (j.e k).left_inv hz.2
    by_cases hm : z ∈ K
    · have h : (A.portion a i K).indicator (A.piece f a k) (e z) = A.piece f a k (e z) := by
        by_cases ha : e z ∈ A.portion a i K
        · exact indicator_of_mem ha _
        rw [indicator_of_notMem ha]
        exact (A.piece_away f a i ht ⟨z,hm,he.symm⟩ ha).symm
      rw [indicator_of_mem hm,h,A.piece_on f a i hz.1,A.piece_on f a k ht,
        he,hf.change i k hz]
      exact mul_left_comm _ _ _
    have hn : e z ∉ A.portion a i K := by
      intro h
      obtain ⟨_,w,hw,hw'⟩ := A.portion_of_mem a i h
      have hz' : w = z := ((j.e i).right_inv (hs hw)).symm.trans
        ((congrArg (j.e i) (hw'.trans he)).trans ((j.e i).right_inv hz.1))
      exact hm (hz' ▸ hw)
    rw [indicator_of_notMem hm,indicator_of_notMem hn,mul_zero]

theorem setIntegral_sum [T2Space X] (hf : IsDensity j f) (i : ι)
    (hc : IsCompact K) (hs : K ⊆ (j.e i).target) :
    (∫ z in K, f i z) =
      ∑ a ∈ A.patches, ∫ z in A.portion a i K, A.piece f a (A.win a).idx z := by
  have hi (a : X) : IntegrableOn (A.piece f a i) K := by
    apply ContinuousOn.integrableOn_compact hc
    exact fun z hz => (A.piece_cont hf a i (hs hz)).continuousWithinAt
  calc
    _ = ∫ z in K, ∑ a ∈ A.patches, A.piece f a i z := by
      apply setIntegral_congr_fun hc.measurableSet
      intro z hz
      simp only [A.piece_on f _ i (hs hz),← Finset.sum_mul,A.weight_sum,one_mul]
    _ = ∑ a ∈ A.patches, ∫ z in K, A.piece f a i z :=
      integral_finsetSum _ (fun a _ => hi a)
    _ = _ := Finset.sum_congr rfl (fun a _ => A.piece_transfer hf a i hc hs)

end Windows
variable [CompactSpace X] [T2Space X] {K : Set ℂ}

theorem setIntegral_le_chartIntegral (hf : IsDensity j f)
    (hn : ∀ i z, z ∈ (j.e i).target → 0 ≤ f i z) (i : ι)
    (hc : IsCompact K) (hs : K ⊆ (j.e i).target) :
    (∫ z in K, f i z) ≤ chartIntegral j f := by
  let A := Classical.choice (windows_exist j)
  rw [A.setIntegral_sum hf i hc hs]
  exact Finset.sum_le_sum fun a _ => setIntegral_le_integral (A.piece_integrable hf a)
    (Eventually.of_forall (A.piece_nonneg hn a _))

theorem chartIntegral_eq_setIntegral (hf : IsDensity j f) (i : ι)
    (hc : IsCompact K) (hs : K ⊆ (j.e i).target)
    (hoff : ∀ k z, z ∈ (j.e k).target → (j.e k).symm z ∉ (j.e i).symm '' K → f k z = 0) :
    chartIntegral j f = ∫ z in K, f i z := by
  let A := Classical.choice (windows_exist j)
  rw [A.setIntegral_sum hf i hc hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  let k := (A.win a).idx
  refine restrict_integral _ _ (A.portion_compact a i hc hs).measurableSet ?_
  intro z hz
  by_cases ht : z ∈ (j.e k).target
  · by_cases hm : (j.e k).symm z ∈ (j.e i).symm '' K
    · exact A.piece_away f a i ht hm hz
    rw [A.piece_on f a k ht,hoff k z ht hm,mul_zero]
  exact A.piece_off f a k ht

/-- With an extension by zero outside the compact support, the local
expression can be integrated over the entire complex plane. -/
theorem chartIntegral_eq_integral (hf : IsDensity j f) (i : ι)
    (hc : IsCompact K) (hs : K ⊆ (j.e i).target)
    (hoff : ∀ k z, z ∈ (j.e k).target → (j.e k).symm z ∉ (j.e i).symm '' K → f k z = 0)
    (hz : ∀ z, z ∉ (j.e i).target → f i z = 0) :
    chartIntegral j f = ∫ z, f i z := by
  rw [chartIntegral_eq_setIntegral hf i hc hs hoff]
  symm
  apply restrict_integral _ _ hc.measurableSet
  intro z hn
  by_cases ht : z ∈ (j.e i).target
  · apply hoff i z ht
    rintro ⟨w,hw,he⟩
    have h : w = z := ((j.e i).right_inv (hs hw)).symm.trans
      ((congrArg (j.e i) he).trans ((j.e i).right_inv ht))
    exact hn (h ▸ hw)
  exact hz z ht

theorem chartIntegral_zero (j : CurveAtlas X ι) : chartIntegral j 0 = 0 := by
  have hz : IsDensity j 0 := by
    refine ⟨fun _ _ _ => continuousAt_const,?_⟩
    simp
  simpa using chartIntegral_smul hz 0

omit [CompactSpace X] [T2Space X] in
theorem isDensity_sum {α : Type*} (s : Finset α) (F : α → ι → ℂ → ℝ)
    (h : ∀ a ∈ s, IsDensity j (F a)) : IsDensity j (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun _ _ _ => continuousAt_const,?_⟩
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem chartIntegral_sum {α : Type*} (s : Finset α) (F : α → ι → ℂ → ℝ)
    (h : ∀ a ∈ s, IsDensity j (F a)) :
    chartIntegral j (∑ a ∈ s, F a) = ∑ a ∈ s, chartIntegral j (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chartIntegral_zero]
  | @insert a s ha ih =>
    have hs : ∀ b ∈ s, IsDensity j (F b) := fun b hb => h b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      chartIntegral_add (h a (Finset.mem_insert_self _ _)) (isDensity_sum s F hs),ih hs]

namespace Windows

variable (A : Windows j)

omit [CompactSpace X] [T2Space X] in
theorem piece_density (hf : IsDensity j f) (a : X) : IsDensity j (A.piece f a) := by
  refine ⟨fun i _ hz => A.piece_cont hf a i hz,?_⟩
  intro i k x hi hk
  rw [A.piece_on f a i ((j.e i).map_source hi),A.piece_on f a k ((j.e k).map_source hk),
    (j.e i).left_inv hi,(j.e k).left_inv hk,hf.2 i k x hi hk]
  exact mul_left_comm _ _ _

theorem chartIntegral_piece (hf : IsDensity j f) (a : X) :
    chartIntegral j (A.piece f a) = ∫ z, A.piece f a (A.win a).idx z := by
  let i := (A.win a).idx
  let S := (j.e i) '' (A.win a).K
  have hc : IsCompact S := (A.win a).compact.image_of_continuousOn
    ((j.e i).continuousOn.mono (A.win a).inside)
  have hs : S ⊆ (j.e i).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (j.e i).map_source ((A.win a).inside hx)
  refine chartIntegral_eq_integral (A.piece_density hf a) i hc hs ?_
    (fun _ hz => A.piece_off f a i hz)
  intro k z hz hn
  have hx : (j.e k).symm z ∉ (A.win a).K := fun h =>
    hn ⟨_,⟨_,h,rfl⟩,(j.e i).left_inv ((A.win a).inside h)⟩
  rw [A.piece_on f a k hz,A.weight_off a _ hx,zero_mul]

/-- Every finite collection of windows gives the same integral. -/
theorem densityIntegral_eq (hf : IsDensity j f) : A.densityIntegral f = chartIntegral j f := by
  rw [densityIntegral]
  simp_rw [← A.chartIntegral_piece hf]
  rw [← chartIntegral_sum A.patches (A.piece f) (fun a _ => A.piece_density hf a)]
  apply chartIntegral_congr
  intro i z hz
  simp only [Finset.sum_apply,A.piece_on f _ i hz,← Finset.sum_mul,A.weight_sum,one_mul]

end Windows

end ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
end
