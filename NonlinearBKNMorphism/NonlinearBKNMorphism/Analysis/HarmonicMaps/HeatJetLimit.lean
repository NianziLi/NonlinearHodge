import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetDecay
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPicardStep
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private theorem uniformLimitExists {X : Type*} [CompleteSpace F]
    {U : ℕ → X → F} (hc : UniformCauchySeqOn U atTop univ) :
    ∃ f, TendstoUniformly U f atTop := by
  have h (x : X) : CauchySeq (fun i => U i x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε hε
    exact ⟨N,fun i hi j hj => hN i hi j hj x (mem_univ x)⟩
  choose f hf using fun x => cauchySeq_tendsto_of_complete (h x)
  exact ⟨f,tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto fun x _ => hf x)⟩

/-- Uniform Cauchy convergence of all differentials, including order
zero, gives a smooth Banach-valued limit and uniform convergence of its
differentials. -/
theorem smoothLimitOfJets [CompleteSpace F] {U : ℕ → E → F}
    (hs : ∀ i, ContDiff ℝ ∞ (U i))
    (hc : ∀ n, UniformCauchySeqOn (fun i => iteratedFDeriv ℝ n (U i)) atTop univ) :
    ∃ f : E → F, ContDiff ℝ ∞ f ∧ TendstoUniformly U f atTop ∧
      ∀ n, TendstoUniformly (fun i => iteratedFDeriv ℝ n (U i))
        (iteratedFDeriv ℝ n f) atTop := by
  have hc₀ : UniformCauchySeqOn U atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hc 0) ε hε
    refine ⟨N,fun i hi j hj x hx => ?_⟩
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,(continuousMultilinearCurryFin0 ℝ E F).symm.isometry.dist_eq]
      using hN i hi j hj x hx
  obtain ⟨f,hf⟩ := uniformLimitExists hc₀
  have hder (n : ℕ) (h : TendstoUniformly (fun i => iteratedFDeriv ℝ n (U i))
      (iteratedFDeriv ℝ n f) atTop) :
      Differentiable ℝ (iteratedFDeriv ℝ n f) ∧
      TendstoUniformly (fun i => iteratedFDeriv ℝ (n+1) (U i))
        (iteratedFDeriv ℝ (n+1) f) atTop := by
    obtain ⟨g,hg⟩ := uniformLimitExists (hc (n+1))
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
    have h₁ : TendstoUniformly (fun i => fderiv ℝ (iteratedFDeriv ℝ n (U i)))
        (L ∘ g) atTop := by
      simp only [fderiv_iteratedFDeriv]
      exact L.isometry.uniformContinuous.comp_tendstoUniformly hg
    have h₂ (i : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (U i)) :=
      (contDiff_iff_continuous_differentiable.mp (hs i)).2 n (WithTop.coe_lt_top _)
    have h₃ := hasFDerivAt_of_tendstoUniformly h₁
      (fun i x => (h₂ i x).hasFDerivAt) h.tendsto_at
    have h₄ : iteratedFDeriv ℝ (n+1) f = g := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      funext x
      rw [Function.comp_apply,(h₃ x).fderiv]
      exact L.symm_apply_apply (g x)
    exact ⟨fun x => (h₃ x).differentiableAt,h₄.symm ▸ hg⟩
  have ht (n : ℕ) : TendstoUniformly (fun i => iteratedFDeriv ℝ n (U i))
      (iteratedFDeriv ℝ n f) atTop := by
    induction n with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.uniformContinuous.comp_tendstoUniformly hf
    | succ n ih => exact (hder n ih).2
  exact ⟨f,contDiff_of_differentiable_iteratedFDeriv fun n _ => (hder n (ht n)).1,hf,ht⟩

/-- Clamping in time is a bounded linear precomposition. -/
private def windowMap (T : ℝ) : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F) := by
  let c : C(ℝ × E,ℝ × E) := ⟨fun p => (max 0 (min T p.1),p.2),
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd⟩
  let B : ((ℝ × E) →ᵇ F) →ₗ[ℝ] ((ℝ × E) →ᵇ F) :=
    { toFun := fun v => v.compContinuous c
      map_add' := fun u v => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun a v => BoundedContinuousFunction.ext fun _ => rfl }
  refine B.mkContinuous 1 ?_
  intro v
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p =>
    v.norm_coe_le_norm (c p)

private theorem translatedDerivativeAt {u : ℝ × E → F} {U : E → (ℝ × E) →ᵇ F}
    (hU : ContDiff ℝ ∞ U) (he : ∀ a p, U a p = u (p.1,p.2+a))
    (n : ℕ) (p : ℝ × E) (z : E) (v : Fin n → E) :
    dX n u (p.1,p.2+z) v = iteratedFDeriv ℝ n U z v p := by
  let L : ((ℝ × E) →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ p
  have h : (fun a => u (p.1,p.2+a)) = L ∘ U := funext fun a => (he a p).symm
  have hd := iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=fun x => u (p.1,x)) n p.2 z
  rw [h,L.iteratedFDeriv_comp_left hU.contDiffAt (by simp)] at hd
  exact congrArg (fun A : E [×n]→L[ℝ] F => A v) hd.symm

/-- Uniform Cauchy convergence on a time strip transfers to the corresponding
derivative of the clipped, bounded-function-valued translation family. -/
theorem windowCauchy_translated {T : ℝ} (hT : 0 < T) {u : ℕ → ℝ × E → F}
    {U : ℕ → E → (ℝ × E) →ᵇ F}
    (hU : ∀ i, ContDiff ℝ ∞ (U i))
    (he : ∀ i a p, U i a p = u i (max 0 (min T p.1),p.2+a))
    {n : ℕ} (hc : WindowCauchy T (fun i => dX n (u i))) :
    UniformCauchySeqOn (fun i => iteratedFDeriv ℝ n (U i)) atTop univ := by
  let w := fun (i : ℕ) (p : ℝ × E) => u i (max 0 (min T p.1),p.2)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε)
  refine ⟨N,fun i hi j hj z _ => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ContinuousMultilinearMap.opNorm_le_bound (half_pos hε).le
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (half_pos hε).le
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro p
  let q := (max 0 (min T p.1),p.2+z)
  have hq : q.1 ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT.le (min_le_left _ _)⟩
  have hd : ‖dX n (u i) q - dX n (u j) q‖ ≤ ε/2 := by
    simpa using hN i j hi hj q hq
  change ‖iteratedFDeriv ℝ n (U i) z v p - iteratedFDeriv ℝ n (U j) z v p‖ ≤ _
  rw [← translatedDerivativeAt (u:=w i) (hU i) (he i),
      ← translatedDerivativeAt (u:=w j) (hU j) (he j)]
  exact ((dX n (u i) q - dX n (u j) q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- The pointwise limit of fields with uniformly Cauchy spatial jets on
a fixed strip has smooth spatial translates in the supremum norm after
constant extension at both ends of the strip. -/
theorem smoothWindowLimit [CompleteSpace F] {T : ℝ} (hT : 0 < T)
    {u : ℕ → ℝ × E → F} {v : ℝ × E → F}
    (hs : ∀ i, SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u i (p.1,p.2+z)))
    (hc : ∀ n, WindowCauchy T (fun i => dX n (u i)))
    (hv : ∀ p : ℝ × E, p.1 ∈ Icc 0 T → Tendsto (fun i => u i p) atTop (𝓝 (v p))) :
    SmoothBoundedFamily (fun z : E => fun p : ℝ × E => v (max 0 (min T p.1),p.2+z)) := by
  unfold SmoothBoundedFamily at hs
  choose V hV hE using hs
  let U := fun i => (windowMap T) ∘ V i
  have hU (i) : ContDiff ℝ ∞ (U i) := (windowMap T).contDiff.comp (hV i)
  have he (i a p) : U i a p = u i (max 0 (min T p.1),p.2+a) :=
    hE i a (max 0 (min T p.1),p.2)
  obtain ⟨f,hf,h₀,_⟩ := smoothLimitOfJets hU
    (fun n => windowCauchy_translated hT hU he (hc n))
  refine ⟨f,hf,?_⟩
  intro z p
  let q := (max 0 (min T p.1),p.2+z)
  have hq : q.1 ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT.le (min_le_left _ _)⟩
  have h₁ : Tendsto (fun i => U i z p) atTop (𝓝 (f z p)) :=
    (BoundedContinuousFunction.evalCLM ℝ p).continuous.continuousAt.tendsto.comp
      (h₀.tendsto_at z)
  have h₂ : Tendsto (fun i => U i z p) atTop (𝓝 (v q)) :=
    (hv q hq).congr' (Eventually.of_forall fun i => (he i z p).symm)
  exact tendsto_nhds_unique h₁ h₂

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
