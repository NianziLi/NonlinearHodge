import ComplexFiberBundle.Geometry.HodgeVariation.WeakChartTests
import ComplexFiberBundle.Geometry.HodgeVariation.WeakBarData
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeTestValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)

open private smoothCoordinates scalarTest from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGreen

def LocalFieldAt (f : ℂ → L) (z : ℂ) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun y => l (f y)) z

variable {f g : ℂ → L} {z : ℂ}

theorem LocalFieldAt.bracket (hf : LocalFieldAt f z) (hg : LocalFieldAt g z) :
    LocalFieldAt (fun y => ⁅f y,g y⁆) z := by
  intro l
  let e := Module.finBasis ℂ L
  have h (x y : L) : l ⁅x,y⁆ = ∑ k, e.coord k y * l ⁅x,e k⁆ := by
    calc
      _ = l ⁅x,∑ k, e.coord k y • e k⁆ :=
        (congrArg (fun a : L => l ⁅x,a⁆) (e.sum_repr y)).symm
      _ = _ := by
        change l ((bracketLin L x) _) = _
        simp only [map_sum,map_smul,smul_eq_mul]
        rfl
  rw [show (fun w => l ⁅f w,g w⁆) = (fun w => ∑ k, e.coord k (g w) * l ⁅f w,e k⁆)
    from funext fun _ => h _ _]
  exact ContDiffAt.sum fun k _ => (hg (e.coord k)).mul (hf (l.comp ((bracketLin L).flip (e k))))

theorem LocalFieldAt.adjoint (i : ι) (hz : z ∈ (j.e i).target) (hf : LocalFieldAt f z) :
    LocalFieldAt (fun y => P.dag i y (f y)) z := by
  let R := reductionAtlas P
  have h := smoothCoordinates R.frame f z hf
  have ha : ContDiffAt ℝ ∞ (fun w => R.frame (P.dag i w (f w))) z := by
    have e : (fun w => R.frame (P.dag i w (f w))) =
        fun w => -(R.rho i w (R.frame (f w))) := by
      funext w
      rw [← reductionAtlas_adj]
      simp only [R,RealFormAtlas.adj,RealFormAtlas.sigma,inFiber,map_neg,LinearEquiv.apply_symm_apply]
    rw [e]
    exact ((R.smooth i z hz).clm_apply h).neg
  exact fun l => (scalarTest R _ z ha l).1

omit [FiniteDimensional ℂ L] in
theorem LocalFieldAt.const (x : L) (z : ℂ) : LocalFieldAt (fun _ => x) z :=
  fun _ => contDiffAt_const

def testAdj (i : ι) (w : L) (z : ℂ) : L →ₛₗ[starRingEnd ℂ] ℂ where
  toFun x := P.reduction.pair w (P.dag i z x)
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smulₛₗ,RingHom.id_apply]

def testCommutator (i : ι) (w : L) (z : ℂ) : L →ₛₗ[starRingEnd ℂ] ℂ where
  toFun x := testAdj P i w z ⁅adjointPart P i z,x⁆
  map_add' _ _ := by simp only [lie_add,map_add]
  map_smul' _ _ := by simp only [lie_smul,map_smulₛₗ]

def testDouble (i : ι) (w : L) (z : ℂ) : L →ₛₗ[starRingEnd ℂ] ℂ where
  toFun x := testCommutator P i w z ⁅higgsPart P i z,x⁆
  map_add' _ _ := by simp only [lie_add,map_add]
  map_smul' _ _ := by simp only [lie_smul,map_smulₛₗ]

theorem testAdj_cont (i : ι) (w : L) (hz : z ∈ (j.e i).target) (hf : LocalFieldAt f z) :
    ContinuousAt (fun y => testAdj P i w y (f y)) z :=
  (LocalFieldAt.adjoint P i hz hf (P.reduction.pair w)).continuousAt

theorem testCommutator_cont (i : ι) (w : L) (hz : z ∈ (j.e i).target)
    (hf : LocalFieldAt f z) :
    ContinuousAt (fun y => testCommutator P i w y (f y)) z :=
  testAdj_cont P i w hz ((LocalFieldAt.adjoint P i hz ((q_form P).2.1 i z hz)).bracket hf)

theorem testDouble_cont (i : ι) (w x : L) (hz : z ∈ (j.e i).target) :
    ContinuousAt (fun y => testDouble P i w y x) z :=
  testCommutator_cont P i w hz (LocalFieldAt.bracket ((q_form P).2.1 i z hz)
    (LocalFieldAt.const x z))

open private scalar_dbar_value from ComplexFiberBundle.Geometry.HodgeVariation.GaugeTestValue

variable {φ : ℂ → ℂ}

private lemma direction_integral_zero (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (v : ℂ) :
    Integrable (fun z => fderiv ℝ g z v) (volume : Measure ℂ) ∧
    (∫ z : ℂ, fderiv ℝ g z v) = 0 := by
  have hi : Integrable g (volume : Measure ℂ) := hg.continuous.integrable_of_hasCompactSupport hs
  have hd : Continuous (fun z => fderiv ℝ g z v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk : HasCompactSupport (fun z => fderiv ℝ g z v) := by
    apply hs.mono'
    intro z hz
    by_contra hn
    exact hz (by simp [fderiv_of_notMem_tsupport ℝ hn])
  have hdi : Integrable (fun z => fderiv ℝ g z v) (volume : Measure ℂ) :=
    hd.integrable_of_hasCompactSupport hk
  refine ⟨hdi,?_⟩
  have he : (∫ z : ℂ, (1 : ℂ) * fderiv ℝ g z v) =
      -(∫ z : ℂ, fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z v * g z) := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1 : ℂ)) (g := g) (v := v)
      ?_ ?_ ?_ (fun z _ => differentiableAt_const _) (fun z _ => hg.differentiable (by simp) z)
    · simp
    · simpa only [one_mul] using hdi
    · simpa only [one_mul] using hi
  simpa using he

private lemma integral_bar_zero (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) : (∫ z : ℂ, dbar g z) = 0 := by
  obtain ⟨hr,he⟩ := direction_integral_zero g hg hs 1
  obtain ⟨hi,hf⟩ := direction_integral_zero g hg hs I
  simp only [dbar,smul_eq_mul]
  rw [integral_const_mul,integral_add hr (hi.const_mul _),integral_const_mul,he,hf]
  simp

/-- A smooth function on the test support satisfies the distributional
equation. No extension of its derivatives across the patch is needed. -/
theorem integral_bar_test {u a : ℂ → ℂ} (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hu : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ u z)
    (ha : ∀ z ∈ tsupport φ, dbar u z = a z) :
    (∫ z, u z * dbar φ z + a z * φ z) = 0 := by
  let g := fun z => u z * φ z
  have hzero (z : ℂ) (hz : z ∉ tsupport φ) : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    exact (congrArg (u y * ·) hy).trans (mul_zero _)
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport φ
    · exact ((hu z hz).mul hp.contDiffAt).of_le (by simp)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero z hz)
  have hk : HasCompactSupport g := by
    change HasCompactSupport (u * φ)
    exact hs.mul_left
  have he (z : ℂ) : u z * dbar φ z + a z * φ z = dbar g z := by
    by_cases hz : z ∈ tsupport φ
    · unfold g
      rw [dbar_mul ((hu z hz).differentiableAt (by simp)) (hp.differentiable (by simp) z),
        ha z hz,add_comm]
    · simp [dbar,fderiv_of_notMem_tsupport ℝ hz,
        image_eq_zero_of_notMem_tsupport hz,(hzero z hz).fderiv_eq]
  simp_rw [he]
  exact integral_bar_zero g hg hk

private lemma restrict_bar_test (_hs : HasCompactSupport φ) (u a : ℂ → ℂ) :
    (∫ z in tsupport φ, u z * dbar φ z + a z * φ z) =
    ∫ z, u z * dbar φ z + a z * φ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  simp [dbar,fderiv_of_notMem_tsupport ℝ hz,image_eq_zero_of_notMem_tsupport hz]

theorem weak_test_limit {u a : ℕ → ℂ → ℂ} {U A : ℂ → ℂ}
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hu : CompactTestLimit (tsupport φ) u U)
    (ha : CompactTestLimit (tsupport φ) a A)
    (ht : Tendsto (fun n => ∫ z, u n z * dbar φ z + a n z * φ z) atTop (𝓝 0)) :
    (∫ z, U z * dbar φ z + A z * φ z) = 0 := by
  have hc : Continuous (dbar φ) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_dbar (hp.of_le (by simp)).contDiffAt
  obtain ⟨hu₀,hu₁,hu₂⟩ := hu _ hc.continuousOn
  obtain ⟨ha₀,ha₁,ha₂⟩ := ha _ hp.continuous.continuousOn
  rw [← restrict_bar_test hs,integral_add hu₁ ha₁]
  apply tendsto_nhds_unique (hu₂.add ha₂)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [← restrict_bar_test hs,integral_add (hu₀ n) (ha₀ n)]

variable {U : Set ℂ}

theorem gauge_weak_first (i : ι) (hU : U ⊆ (j.e i).target) (s : ℕ → Sec J) (S A : ℂ → L)
    (hs : ChartL2Limit U (fun n => (s n).val i) S)
    (ha : ChartL2Limit U (fun n => (gaugeD P (s n)).1.val i) A)
    (l : L →ₗ[ℂ] ℂ) : WeakBar U (l ∘ S) (l ∘ A) := by
  intro φ hp hk hsub
  have h (z : ℂ) (hz : z ∈ tsupport φ) := hU (hsub hz)
  have hu (n : ℕ) (z : ℂ) (hz : z ∈ tsupport φ) :=
    (s n).property.2.1 i z (h z hz) l
  have hv (n : ℕ) (z : ℂ) (hz : z ∈ tsupport φ) :=
    (gaugeD P (s n)).1.property.2.1 i z (h z hz) l
  have hu' := (compactTestLimits (f := fun n => l ∘ (s n).val i) hk (fun n z hz => (hu n z hz).continuousAt.continuousWithinAt)
    (hs _ hk hsub l).1 (hs _ hk hsub l).2).1
  have hv' := (compactTestLimits (f := fun n => l ∘ (gaugeD P (s n)).1.val i) hk (fun n z hz => (hv n z hz).continuousAt.continuousWithinAt)
    (ha _ hk hsub l).1 (ha _ hk hsub l).2).1
  apply weak_test_limit hp hk hu' hv'
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  exact (integral_bar_test hp hk (hu n) (fun z hz =>
    scalar_dbar_value (gaugeD_bar P (s n) i z (h z hz) l))).symm

/-- The formal adjoint equation passes to both coordinate limits.
The term involving the Higgs field is tested with a variable
antilinear functional of the section, with no derivative of the limit. -/
theorem gauge_weak_second (i : ι) (hU : U ⊆ (j.e i).target) (s : ℕ → Sec J) (S A : ℂ → L)
    (hs : ChartL2Limit U (fun n => (s n).val i) S)
    (ha : ChartL2Limit U (fun n => (gaugeD P (s n)).1.val i) A)
    (b : Bar J) (p : Hol J)
    (ht : ∀ (w : L) (φ : ℂ → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (j.e i).target →
      Tendsto (fun n => ∫ z, gaugeTestValue P i w φ (b - (gaugeD P (s n)).1)
        (p - (gaugeD P (s n)).2) z) atTop (𝓝 0))
    (w : L) :
    WeakBar U (fun z => P.reduction.pair w (P.dag i z (b.val i z - A z)))
      (fun z => P.reduction.pair w
        (P.dag i z ⁅adjointPart P i z,p.val i z - ⁅higgsPart P i z,S z⁆⁆)) := by
  intro φ hp hk hsub
  have h : tsupport φ ⊆ (j.e i).target := hsub.trans hU
  have hB : ContinuousOn (fun z => testAdj P i w z (b.val i z)) (tsupport φ) :=
    fun z hz => (testAdj_cont P i w (h hz) (f := b.val i)
      (b.property.2.1 i z (h hz))).continuousWithinAt
  have hG : ContinuousOn (fun z => testCommutator P i w z (p.val i z)) (tsupport φ) :=
    fun z hz => (testCommutator_cont P i w (h hz) (f := p.val i)
      (p.property.2.1 i z (h hz))).continuousWithinAt
  have hA := ha.antilinear hk hsub
    (fun n l z hz => ((gaugeD P (s n)).1.property.2.1 i z (h hz) l).continuousAt.continuousWithinAt)
    (testAdj P i w) (fun x z hz =>
      (testAdj_cont P i w (h hz) (LocalFieldAt.const x z)).continuousWithinAt)
  have hS := hs.antilinear hk hsub
    (fun n l z hz => ((s n).property.2.1 i z (h hz) l).continuousAt.continuousWithinAt)
    (testDouble P i w) (fun x z hz => (testDouble_cont P i w x (h hz)).continuousWithinAt)
  simp only [lie_sub,map_sub]
  apply weak_test_limit hp hk ((CompactTestLimit.fixed hk hB).sub hA)
    ((CompactTestLimit.fixed hk hG).sub hS)
  refine (ht w φ hp hk h).congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards with z
  change P.reduction.pair w (P.dag i z (b.val i z - (gaugeD P (s n)).1.val i z)) * dbar φ z +
    P.reduction.pair w (P.dag i z ⁅adjointPart P i z,p.val i z - (gaugeD P (s n)).2.val i z⁆)
      * φ z = _
  rw [gaugeD_bracket,lie_sub,map_sub,map_sub,map_sub,map_sub]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
