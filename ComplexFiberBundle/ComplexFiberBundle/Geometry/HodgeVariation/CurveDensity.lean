import ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

set_option maxHeartbeats 2400000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {f g : ι → ℂ → ℝ}

/-- A continuous real density in holomorphic coordinates. Its values outside
the coordinate domains are irrelevant. -/
def IsDensity (j : CurveAtlas X ι) (f : ι → ℂ → ℝ) : Prop :=
  (∀ i z, z ∈ (j.e i).target → ContinuousAt (f i) z) ∧
  ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    f i (j.e i x) = ‖j.jac i k x‖ ^ 2 * f k (j.e k x)

theorem IsDensity.add (hf : IsDensity j f) (hg : IsDensity j g) : IsDensity j (f + g) := by
  refine ⟨fun i z hz => (hf.1 i z hz).add (hg.1 i z hz),?_⟩
  intro i k x hi hk
  simp only [Pi.add_apply,hf.2 i k x hi hk,hg.2 i k x hi hk,mul_add]

theorem IsDensity.sub (hf : IsDensity j f) (hg : IsDensity j g) : IsDensity j (f - g) := by
  refine ⟨fun i z hz => (hf.1 i z hz).sub (hg.1 i z hz),?_⟩
  intro i k x hi hk
  simp only [Pi.sub_apply,hf.2 i k x hi hk,hg.2 i k x hi hk,mul_sub]

theorem IsDensity.smul (hf : IsDensity j f) (r : ℝ) : IsDensity j (r • f) := by
  refine ⟨fun i z hz => continuousAt_const.mul (hf.1 i z hz),?_⟩
  intro i k x hi hk
  simp only [Pi.smul_apply,smul_eq_mul,hf.2 i k x hi hk]
  exact mul_left_comm _ _ _

namespace Windows

def piece (A : Windows j) (f : ι → ℂ → ℝ) (a : X) (i : ι) : ℂ → ℝ :=
  (j.e i).target.indicator (fun z => A.weight a ((j.e i).symm z) * f i z)

variable (A : Windows j)

theorem piece_on (f : ι → ℂ → ℝ) (a : X) (i : ι) {z : ℂ}
    (hz : z ∈ (j.e i).target) :
    A.piece f a i z = A.weight a ((j.e i).symm z) * f i z :=
  indicator_of_mem hz _

theorem piece_off (f : ι → ℂ → ℝ) (a : X) (i : ι) {z : ℂ}
    (hz : z ∉ (j.e i).target) : A.piece f a i z = 0 := indicator_of_notMem hz _

theorem piece_nonneg (hf : ∀ i z, z ∈ (j.e i).target → 0 ≤ f i z)
    (a : X) (i : ι) (z : ℂ) : 0 ≤ A.piece f a i z := by
  by_cases hz : z ∈ (j.e i).target
  · rw [A.piece_on f a i hz]
    exact mul_nonneg (div_nonneg ((A.win a).nn _) (A.mass_pos _).le) (hf i z hz)
  rw [A.piece_off f a i hz]

theorem piece_cont (hf : IsDensity j f) (a : X) (i : ι) {z : ℂ}
    (hz : z ∈ (j.e i).target) : ContinuousAt (A.piece f a i) z := by
  apply ((A.weight_smooth a i z hz).continuousAt.mul (hf.1 i z hz)).congr
  filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
  exact (A.piece_on f a i hw).symm

theorem piece_integrable (hf : IsDensity j f) (a : X) :
    Integrable (A.piece f a (A.win a).idx) volume := by
  let i := (A.win a).idx
  let S := (j.e i) '' (A.win a).K
  have hc : IsCompact S := (A.win a).compact.image_of_continuousOn
    ((j.e i).continuousOn.mono (A.win a).inside)
  have ho (z : ℂ) (hz : z ∉ S) : A.piece f a i z = 0 := by
    by_cases ht : z ∈ (j.e i).target
    · have hn : (j.e i).symm z ∉ (A.win a).K :=
        fun h => hz ⟨_,h,(j.e i).right_inv ht⟩
      rw [A.piece_on f a i ht,A.weight_off a _ hn,zero_mul]
    exact A.piece_off f a i ht
  have h : Continuous (A.piece f a i) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ (j.e i).target
    · exact A.piece_cont hf a i hz
    have hn : z ∈ Sᶜ := by
      rintro ⟨x,hx,rfl⟩
      exact hz ((j.e i).map_source ((A.win a).inside hx))
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with w hw
    exact (ho w hw).symm
  exact h.integrable_of_hasCompactSupport (support_compact hc ho)

def densityIntegral (f : ι → ℂ → ℝ) : ℝ :=
  ∑ a ∈ A.patches, ∫ z, A.piece f a (A.win a).idx z

end Windows

variable [CompactSpace X] [T2Space X]

def chartIntegral (j : CurveAtlas X ι) (f : ι → ℂ → ℝ) : ℝ :=
  (Classical.choice (windows_exist j)).densityIntegral f

theorem chartIntegral_congr (j : CurveAtlas X ι)
    (he : ∀ i z, z ∈ (j.e i).target → f i z = g i z) :
    chartIntegral j f = chartIntegral j g := by
  unfold chartIntegral Windows.densityIntegral
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (A : Windows j) (i : ι) : A.piece f a i = A.piece g a i := by
    funext z
    by_cases hz : z ∈ (j.e i).target
    · rw [A.piece_on f a i hz,A.piece_on g a i hz,he i z hz]
    rw [A.piece_off f a i hz,A.piece_off g a i hz]
  rw [e]

theorem chartIntegral_nonneg (j : CurveAtlas X ι)
    (hn : ∀ i z, z ∈ (j.e i).target → 0 ≤ f i z) : 0 ≤ chartIntegral j f :=
  Finset.sum_nonneg fun a _ => integral_nonneg
    ((Classical.choice (windows_exist j)).piece_nonneg hn a _)

theorem chartIntegral_add (hf : IsDensity j f) (hg : IsDensity j g) :
    chartIntegral j (f + g) = chartIntegral j f + chartIntegral j g := by
  let A := Classical.choice (windows_exist j)
  unfold chartIntegral Windows.densityIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (i : ι) : A.piece (f + g) a i = A.piece f a i + A.piece g a i := by
    funext z
    rw [Pi.add_apply]
    by_cases hz : z ∈ (j.e i).target
    · rw [A.piece_on _ a i hz,A.piece_on _ a i hz,A.piece_on _ a i hz]
      simp only [Pi.add_apply,mul_add]
    rw [A.piece_off _ a i hz,A.piece_off _ a i hz,A.piece_off _ a i hz,add_zero]
  exact (congrArg (fun v : ℂ → ℝ => ∫ z, v z) (e _)).trans
    (integral_add (A.piece_integrable hf a) (A.piece_integrable hg a))

theorem chartIntegral_sub (hf : IsDensity j f) (hg : IsDensity j g) :
    chartIntegral j (f - g) = chartIntegral j f - chartIntegral j g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← chartIntegral_add (hf.sub hg) hg,sub_add_cancel]

theorem chartIntegral_smul (_hf : IsDensity j f) (r : ℝ) :
    chartIntegral j (r • f) = r * chartIntegral j f := by
  let A := Classical.choice (windows_exist j)
  unfold chartIntegral Windows.densityIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (i : ι) : A.piece (r • f) a i = fun z => r * A.piece f a i z := by
    funext z
    by_cases hz : z ∈ (j.e i).target
    · rw [A.piece_on _ a i hz,A.piece_on _ a i hz]
      simp only [Pi.smul_apply,smul_eq_mul]
      exact mul_left_comm _ _ _
    rw [A.piece_off _ a i hz,A.piece_off _ a i hz,mul_zero]
  exact (congrArg (fun v : ℂ → ℝ => ∫ z, v z) (e (A.win a).idx)).trans (integral_const_mul _ _)

end ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
end
