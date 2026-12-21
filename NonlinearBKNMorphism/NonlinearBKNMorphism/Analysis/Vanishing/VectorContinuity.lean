import NonlinearBKNMorphism.Analysis.Vanishing.VectorIntegrated

/-!
# Integrability of the three linear energies

The metric and area tensors contract a real bilinear form in a pointwise
unitary frame. Their continuity does not require a choice of smooth
orthonormal basis. The curvature term is recovered from the trace of
the exterior derivative of the section current.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu Bochner Coupling.Global MeasureTheory
open scoped RealInnerProductSpace Manifold ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {n : ℕ} [ChartedSpace E S]

local instance continuityReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

variable (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)

local notation "ctr" => (fun p : S => chartAt E p p)
local notation "N" => (fun p : S => differential (ChernFrame.A (R p))
  (ChernFrame.unitary (R p) u) (ctr p))

private def pair (k : ℂ) (s : S) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ⟪N s x,k • N s y⟫)
    (by intros; simp [inner_add_left])
    (by intros; simp [real_inner_smul_left])
    (by intros; simp [smul_add,inner_add_right])
    (by intros; simp [smul_comm k, real_inner_smul_right])

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] [FiniteDimensional ℂ W]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)
    (hR : HolomorphicFrames R) (hu : SmoothSection R u)

local instance : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S
local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
local instance : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

local notation "fr" => unitaryFrame Ω hΩ
local notation "TS" => TangentBundle 𝓘(ℝ,E) S

include hR hu in
private theorem continuous_pair (k : ℂ) (s : S) (v w : S → E)
    (hv : ContinuousAt (fun y => (⟨y,v y⟩ : TS)) s)
    (hw : ContinuousAt (fun y => (⟨y,w y⟩ : TS)) s) :
    ContinuousAt (fun y => pair R u k y (v y) (w y)) s := by
  let c := chartAt E s
  have h : s ∈ c.source := mem_chart_source E s
  have hs := c.map_source h
  have hc := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := 1) (x := s)).contMDiffAt
    (c.open_source.mem_nhds h)
  let M := differential (R s).A ((R s).unitary u)
  have hf := smooth_unitary hR hu hs
  let ev : W →L[ℝ] (W →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W
  have hev := ((ev.contDiff (n := ∞)).contDiffAt.comp (c s) hf).clm_comp (hR.form s _ hs)
  have hd : ContDiffAt ℝ ∞ M (c s) := (hf.fderiv_right (m := ∞) (by simp)).add hev
  have vel (a : S → E) (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TS)) s) :
      ContinuousAt (fun y => M (c y) (D E E c y (a y))) s := by
    have d := (hc.continuousAt_tangentMap (x₀ := ⟨s,a s⟩) le_rfl).comp
      (f := fun y => (⟨y,a y⟩ : TS)) ha
    have d' : ContinuousAt (fun y => D E E c y (a y)) s := by
      simpa only [trivializationAt_model_space_apply] using!
        ((FiberBundle.continuousAt_totalSpace E _).mp d).2
    exact (hd.continuousAt.comp hc.continuousAt).clm_apply d'
  apply ((vel v hv).inner (𝕜 := ℝ) ((show ContinuousAt (fun _ : S => k) s from continuousAt_const).smul (vel w hw))).congr
  filter_upwards [c.open_source.mem_nhds h] with y hy
  obtain ⟨U,_,hU⟩ := change_frame hR hu y s hy
  change ⟪M (c y) (D E E c y (v y)),k • M (c y) (D E E c y (w y))⟫ = ⟪N y (v y),k • N y (w y)⟫
  unfold M c
  rw [hU,hU,← U.map_smul,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,U.inner_map_map]

omit [FiniteDimensional ℂ W] in
private theorem swap_I (x y : W) : ⟪y,I • x⟫ = -⟪x,I • y⟫ := by
  rw [real_inner_comm (I • x), real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ,
    inner_smul_left, inner_smul_right]
  simp

include hR hu in
theorem energy_continuous :
    Continuous (primeSq R u Ω hΩ) ∧ Continuous (barSq R u Ω hΩ) := by
  have hfr : ContinuousHermitian (fr) :=
    (baseMetric Ω hΩ).hermitian (unitaryFrame_spec Ω hΩ)
  have hm := hfr.metric.contract _ (continuous_pair R u hR hu 1)
  have ha := hfr.area.contract _ (continuous_pair R u hR hu I)
  constructor
  · apply ((hm.sub ha).div_const 4).congr
    intro p
    simp only [Pi.sub_apply,primeSq,Fintype.sum_sum_type,realFrame,Sum.elim_inl,Sum.elim_inr,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pair,LinearMap.mk₂_apply, one_smul,smul_smul,I_mul_I,neg_one_smul,
      map_neg, real_inner_self_eq_norm_sq,prime,norm_smul,
      mul_pow,Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      norm_sub_sq_real,norm_I,one_mul]
    rw [swap_I (N p (fr p i))]
    ring
  · apply ((hm.add ha).div_const 4).congr
    intro p
    simp only [Pi.add_apply,barSq,Fintype.sum_sum_type,realFrame,Sum.elim_inl,Sum.elim_inr,
      ← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pair,LinearMap.mk₂_apply, one_smul,smul_smul,I_mul_I,neg_one_smul,
      map_neg, real_inner_self_eq_norm_sq,bar,norm_smul,
      mul_pow,Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      norm_add_sq_real,norm_I,one_mul]
    rw [swap_I (N p (fr p i))]
    ring

local notation "α" => derivativeOne (sectionCurrent R u)

include hR hu in
theorem continuous_curvaturePair : Continuous (curvaturePair R u Ω hΩ) := by
  have hα : Subfibrations.SmoothTwo (α) := ExactTwo.smooth ⟨_, section_primitive hR hu⟩
  have hc := continuous_two_trace Ω hΩ hα
  obtain ⟨hp,hb⟩ := energy_continuous R u Ω hΩ hR hu
  apply ((hb.sub hp).const_smul (2 : ℝ) |>.add hc).congr
  intro p
  change (2 : ℝ) • (barSq R u Ω hΩ p - primeSq R u Ω hΩ p) +
    contraction (fr p) (fun a b => val (α) p ![a,b]) = curvaturePair R u Ω hΩ p
  rw [smul_eq_mul]
  linarith [trace_section R u Ω hΩ hR hu p]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

local notation "vol" => wedgeVolume Ω hΩ
include hR hu in
/-- The real form of the Bochner–Kodaira–Nakano identity for sections.
Integrability of each energy follows from the local bundle data. -/
theorem linear_bkn (hn : 0 < Module.finrank ℂ E) :
    (∫ p, barSq R u Ω hΩ p ∂vol) =
      (∫ p, primeSq R u Ω hΩ p ∂vol) +
      (1/2 : ℝ) * (∫ p, curvaturePair R u Ω hΩ p ∂vol) +
      (∫ p, torsionPair R u Ω hΩ p ∂vol) ∧
    (∫ p, torsionPair R u Ω hΩ p ∂vol) =
      -((Module.finrank ℂ E : ℝ)/2) * twoDegree Ω hΩ (α) := by
  obtain ⟨ht,he⟩ := integrated R u Ω hΩ hR hu hn
  have hμ : IsLocallyFiniteMeasure (vol) := by
    rw [wedgeVolume_eq_metric hΩ]
    exact (baseMetric Ω hΩ).locallyFinite _ _
  have hi {g : S → ℝ} (hg : Continuous g) : Integrable g (vol) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hp,hb⟩ := energy_continuous R u Ω hΩ hR hu
  have hc := continuous_curvaturePair R u Ω hΩ hR hu
  have hsub : Integrable (fun p => barSq R u Ω hΩ p - primeSq R u Ω hΩ p) (vol) :=
    (hi hb).sub (hi hp)
  rw [integral_sub hsub ((hi hc).const_mul (1/2 : ℝ)),
    integral_sub (hi hb) (hi hp),integral_const_mul] at he
  exact ⟨by linarith,ht⟩

end NonlinearBKNMorphism.Vanishing.Vector
