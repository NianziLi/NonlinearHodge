import NonlinearBKNMorphism.Geometry.KahlerFibrations.ExactFormResidual

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Manifold Topology InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation.Exact

open ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
variable {A : Forms n Y}

set_option maxHeartbeats 2400000
variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

lemma exact_smooth (hA : Kahler A) (V : Datum A) (c : Patch n Y)
    (a b : Coord n) : ContDiffOn ℝ ∞ (fun z => exteriorOne (insertion A V c) z a b) c.dom := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (insertion A V c)) z :=
    (smoothInsertion hA V c z hz).fderiv_right (by simp)
  have he (v w : Coord n) : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (insertion A V c) y v w) z :=
    (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun y => exteriorOne (insertion A V c) y a b) z :=
    (he a b).sub (he b a)
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [c.openDom.mem_nhds hz] with y hy
  rfl

lemma exact_integrable (hA : Kahler A) (V : Datum A) (c : Patch n Y)
    {ψ : Coord n → ℝ} (hψ : Test c ψ) (a b : Coord n) :
    Integrable (fun z => ψ z * exteriorOne (insertion A V c) z a b) (chartLebesgue n) := by
  have hc := (exact_smooth hA V c a b).continuousOn.mono hψ.2.2
  have hi : IntegrableOn (fun z => ψ z * exteriorOne (insertion A V c) z a b)
      (tsupport ψ) (chartLebesgue n) :=
    (hψ.1.continuous.continuousOn.mul hc).integrableOn_compact hψ.2.1
  exact hi.integrable_of_forall_notMem_eq_zero
    (fun _ hz => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _)

lemma ddcFlat_test_integrable {c : Patch n Y} {F : Coord n → ℝ}
    (hF : LocallyIntegrableOn F c.dom (chartLebesgue n))
    {ψ : Coord n → ℝ} (hψ : Test c ψ) (a b : Coord n) :
    Integrable (fun z => F z * ddcFlat ψ z a b) (chartLebesgue n) := by
  have hi := hF.integrableOn_compact_subset hψ.2.2 hψ.2.1
  have hg := hi.mul_continuousOn (ddcFlat_smooth hψ.1 a b).continuous.continuousOn hψ.2.1
  apply hg.integrable_of_forall_notMem_eq_zero
  intro z hz
  have hn : z ∉ tsupport (fun w => ddcFlat ψ w a b) :=
    fun h => hz (ddcFlat_support ψ a b h)
  have hz0 : ddcFlat ψ z a b = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun w => ddcFlat ψ w a b) hn
  exact mul_eq_zero_of_right _ hz0

/-- Trace only in the fixed real coordinate frame. The factor two
comes from the convention dᶜψ = −dψ ∘ J / 2. -/
def flatExactTrace (A : Forms n Y) (V : Datum A) (c : Patch n Y)
    (z : Coord n) : ℝ :=
  2 * ∑ j : Fin n, exteriorOne (insertion A V c) z (realFrame n (j,false))
    (Complex.I • realFrame n (j,false))

lemma flatExactTrace_smooth (hA : Kahler A) (V : Datum A) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (flatExactTrace A V c) c.dom := by
  unfold flatExactTrace
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro j _
  exact exact_smooth hA V c _ _

/-- Taking the flat trace passes the distributional i∂∂̄ equation
to the classical scalar Poisson equation in this chart. -/
lemma weak_trace_laplacian (hA : Kahler A) (V : Datum A)
    (c : Patch n Y) (f : Y → ℝ)
    (hF : LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n))
    (hw : ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b,
      (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * exteriorOne (insertion A V c) z a b ∂chartLebesgue n)
    {ψ : Coord n → ℝ} (hψ : Test c ψ) :
    (∫ z, (f ∘ c.param) z * flatLaplace ψ z ∂chartLebesgue n) =
      ∫ z, flatExactTrace A V c z * ψ z ∂chartLebesgue n := by
  let e := fun j : Fin n => realFrame n (j,false)
  let F := fun j z => (f ∘ c.param) z * ddcFlat ψ z (e j) (Complex.I • e j)
  let G := fun j z => ψ z * exteriorOne (insertion A V c) z (e j) (Complex.I • e j)
  have hf (j) : Integrable (F j) (chartLebesgue n) :=
    ddcFlat_test_integrable hF hψ _ _
  have hg (j) : Integrable (G j) (chartLebesgue n) :=
    exact_integrable hA V c hψ _ _
  have hleft (z : Coord n) :
      (f ∘ c.param) z * flatLaplace ψ z = 2 * ∑ j, F j z := by
    rw [← trace_ddcFlat hψ.1, mul_left_comm, Finset.mul_sum]
  have hright (z : Coord n) :
      flatExactTrace A V c z * ψ z = 2 * ∑ j, G j z := by
    rw [flatExactTrace, mul_comm, mul_left_comm, Finset.mul_sum]
  simp only [hleft,hright]
  rw [integral_const_mul,integral_const_mul,
    integral_finsetSum (f := F) Finset.univ (fun j _ => hf j),
    integral_finsetSum (f := G) Finset.univ (fun j _ => hg j)]
  exact congrArg (fun t : ℝ => 2*t) (Finset.sum_congr rfl
    (fun j _ => hw ψ hψ (e j) (Complex.I • e j)))

/-- Each interior point admits a smooth local representative of the
given locally integrable potential. Neither a preassigned smooth
solution nor any compatibility of representatives is assumed. -/
theorem chartTraceRegularity (hA : Kahler A) (V : Datum A)
    (c : Patch n Y) (f : Y → ℝ)
    (hF : LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n))
    (hw : ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b,
      (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * exteriorOne (insertion A V c) z a b ∂chartLebesgue n)
    {p : Coord n} (hp : p ∈ c.dom) :
    ∃ b : ℝ, 0 < b ∧ closedBall p b ⊆ c.dom ∧ ∃ u : Coord n → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᵐ z ∂chartLebesgue n, z ∈ ball p b → (f ∘ c.param) z = u z := by
  exact weakLaplacianRegularity c.openDom hF (flatExactTrace_smooth hA V c)
    (fun ψ hψ hk hs => weak_trace_laplacian hA V c f hF hw (ψ := ψ) ⟨hψ,hk,hs⟩) hp


theorem weakPotentialLimit (hA : Kahler A) (V : Datum A)
    (u : ℕ → Scalar n Y) (hc : CauchySeq (fun i => poissonTestGrad hA (u i)))
    (ht : ∀ (c : Patch n Y) (ψ : Coord n → ℝ), ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ c.dom → ∀ a b : Coord n,
      Tendsto (fun i => ∫ z, ψ z * (2 * (exteriorOne (insertion A V c) z a b -
        ddc (u i).val c z a b)) ∂chartLebesgue n) atTop (𝓝 0)) :
    ∃ f : Y → ℝ, ∀ c : Patch n Y,
      LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n) ∧
      ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b : Coord n,
        (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * exteriorOne (insertion A V c) z a b ∂chartLebesgue n := by
  obtain ⟨v,f,hv,hf,htv⟩ := centeredPotentialLimit hA u hc
  refine ⟨f, ?_⟩
  intro c
  obtain ⟨hi,hl⟩ := scalarLocalLimit hA v f hf htv c
  refine ⟨hi, ?_⟩
  intro ψ hψ a b
  let D := fun z => ddcFlat ψ z a b
  let W := fun z => exteriorOne (insertion A V c) z a b
  let I := ∫ z, ψ z * W z ∂chartLebesgue n
  have hsub : tsupport D ⊆ tsupport ψ := ddcFlat_support ψ a b
  have hK : HasCompactSupport D :=
    IsCompact.of_isClosed_subset hψ.2.1 (isClosed_tsupport _) hsub
  have hlim := hl D (ddcFlat_smooth hψ.1 a b) hK (hsub.trans hψ.2.2)
  have h₁ : Integrable (fun z => ψ z * W z) (chartLebesgue n) :=
    exact_integrable hA V c hψ a b
  have he (i : ℕ) :
      (∫ z, ψ z * (2 * (W z - ddc (u i).val c z a b)) ∂chartLebesgue n) =
        2 * (I - (∫ z, D z * (v i).val (c.param z) ∂chartLebesgue n)) := by
    have hpoint : (fun z => ψ z * (2 * (W z - ddc (u i).val c z a b))) =
        fun z => 2 * (ψ z * W z - ψ z * ddc (v i).val c z a b) := by
      funext z
      by_cases hz : z ∈ tsupport ψ
      · rw [(hv i).2.1 c z (hψ.2.2 hz)]
        ring
      · simp [image_eq_zero_of_notMem_tsupport hz]
    rw [hpoint, integral_const_mul, integral_sub h₁
      (ddc_integrable (v i) c hψ.1 hψ.2.1 hψ.2.2 a b),
      ddc_ibp (v i) c hψ.1 hψ.2.1 hψ.2.2 a b]
    have hswap : (fun z => ((v i).val ∘ c.param) z * ddcFlat ψ z a b) =
        fun z => D z * (v i).val (c.param z) := by
      funext z
      exact mul_comm _ _
    rw [hswap]
  have hzero : Tendsto (fun i => 2 * (I -
      (∫ z, D z * (v i).val (c.param z) ∂chartLebesgue n))) atTop (𝓝 0) :=
    (ht c ψ hψ.1 hψ.2.1 hψ.2.2 a b).congr' (Eventually.of_forall he)
  have heq := tendsto_nhds_unique hzero
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim))
  have hswap : (fun z => (f ∘ c.param) z * ddcFlat ψ z a b) =
      fun z => D z * f (c.param z) := by
    funext z
    exact mul_comm _ _
  rw [hswap]
  change _ = I
  linarith


/-- For a continuous coefficient on a patch, smooth tests with support
in the patch determine all values there. -/
private lemma eqOn_of_patch_tests (c : Patch n Y) {D L : Coord n → ℝ}
    (hD : ContinuousOn D c.dom) (hL : ContinuousOn L c.dom)
    (he : ∀ ψ : Coord n → ℝ, Test c ψ →
      (∫ z, ψ z * D z ∂chartLebesgue n) = ∫ z, ψ z * L z ∂chartLebesgue n) :
    EqOn D L c.dom := by
  have hi : LocallyIntegrableOn (fun z => D z - L z) c.dom (chartLebesgue n) :=
    (hD.sub hL).locallyIntegrableOn c.openDom.measurableSet
  have ha : ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → D z - L z = 0 := by
    apply c.openDom.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    intro ψ hψ hk hs
    have hm (F : Coord n → ℝ) (hF : ContinuousOn F c.dom) :
        Integrable (fun z => ψ z * F z) (chartLebesgue n) := by
      have hc : ContinuousOn (fun z => ψ z * F z) (tsupport ψ) :=
        hψ.continuous.continuousOn.mul (hF.mono hs)
      exact (hc.integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
        (fun z hz => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _)
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hm D hD) (hm L hL), he ψ ⟨hψ,hk,hs⟩, sub_self]
  have hd : D =ᵐ[(chartLebesgue n).restrict c.dom] L := by
    rw [Filter.EventuallyEq, ae_restrict_iff' c.openDom.measurableSet]
    filter_upwards [ha] with z hz
    exact fun h => sub_eq_zero.mp (hz h)
  exact Measure.eqOn_open_of_ae_eq hd c.openDom hD hL

private lemma continuousOn_lie_coeff (hA : Kahler A) (V : Datum A)
    (c : Patch n Y) (a b : Coord n) :
    ContinuousOn (fun z => exteriorOne (insertion A V c) z a b) c.dom := by
  have hc : ContinuousOn (fun z => exteriorOne (insertion A V c) z a b) c.dom := by
    intro z hz
    have hd := (smoothInsertion hA V c z hz).continuousAt_fderiv (by simp)
    have he (u v : Coord n) :
        ContinuousAt (fun w => fderiv ℝ (insertion A V c) w u v) z :=
      (hd.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact ((he a b).sub (he b a)).continuousWithinAt
  exact hc

private lemma continuousOn_ddc_coeff (g : smoothFunctions n Y)
    (c : Patch n Y) (a b : Coord n) :
    ContinuousOn (fun z => ddc g.val c z a b) c.dom := by
  intro z hz
  have h : ContDiffAt ℝ ∞ (g.val ∘ c.param) z :=
    (g.property.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ (g.val ∘ c.param)) z := h.fderiv_right (by simp)
  have h₂ := h₁.continuousAt_fderiv (by simp)
  have he (u v : Coord n) :
      ContinuousAt (fun w => fderiv ℝ (fderiv ℝ (g.val ∘ c.param)) w u v) z :=
    (h₂.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact (((he b (Complex.I • a)).sub (he a (Complex.I • b))).div_const 2).continuousWithinAt

/-- A smooth representative of the weak potential satisfies the original
two-form equation at every point of the coordinate domain. Values of
either representative outside that domain are irrelevant. -/
theorem ddc_of_weak_representative (hA : Kahler A) (V : Datum A)
    (c : Patch n Y) (f : Y → ℝ)
    (_hF : LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n))
    (hw : ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b,
      (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * exteriorOne (insertion A V c) z a b ∂chartLebesgue n)
    (g : smoothFunctions n Y)
    (hg : ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → (f ∘ c.param) z = (g.val ∘ c.param) z) :
    ∀ z ∈ c.dom, ∀ a b, ddc g.val c z a b = exteriorOne (insertion A V c) z a b := by
  intro z hz a b
  refine eqOn_of_patch_tests c (continuousOn_ddc_coeff g c a b)
    (continuousOn_lie_coeff hA V c a b) ?_ hz
  intro ψ hψ
  have hs : ∀ w ∈ tsupport ψ, ContDiffAt ℝ ∞ (g.val ∘ c.param) w :=
    fun w hw => (g.property.2 c).contDiffAt (c.openDom.mem_nhds (hψ.2.2 hw))
  calc
    _ = ∫ w, (g.val ∘ c.param) w * ddcFlat ψ w a b ∂chartLebesgue n :=
      (ddcFlat_ibp hψ.1 hψ.2.1 hs a b).2.2
    _ = ∫ w, (f ∘ c.param) w * ddcFlat ψ w a b ∂chartLebesgue n := by
      apply integral_congr_ae
      filter_upwards [hg] with w he
      by_cases h : w ∈ c.dom
      · rw [he h]
      · have h0 : w ∉ tsupport (fun y => ddcFlat ψ y a b) :=
          fun ht => h (hψ.2.2 (ddcFlat_support ψ a b ht))
        have hv := image_eq_zero_of_notMem_tsupport h0
        change ddcFlat ψ w a b = 0 at hv
        rw [hv,mul_zero,mul_zero]
    _ = _ := hw ψ hψ a b


end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation.Exact
end
