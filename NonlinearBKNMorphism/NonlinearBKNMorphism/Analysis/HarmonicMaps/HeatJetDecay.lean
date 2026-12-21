import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTranslationOperator
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The n-th spatial differential of a field on time-space. -/
def dX (n : ℕ) (u : ℝ × E → F) (p : ℝ × E) :=
  iteratedFDeriv ℝ n (fun x => u (p.1,x)) p.2

theorem dX_shift {u : ℝ × E → F} {U : E → (ℝ × E) →ᵇ F}
    (hU : ContDiff ℝ ∞ U) (he : ∀ a p, U a p = u (p.1,p.2+a))
    (n : ℕ) (p : ℝ × E) (v : Fin n → E) :
    dX n u p v = iteratedFDeriv ℝ n U 0 v p := by
  let L : ((ℝ × E) →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ p
  have h : (fun a => u (p.1,p.2+a)) = L ∘ U := funext fun a => (he a p).symm
  have hd := iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=fun x => u (p.1,x)) n p.2 0
  rw [add_zero,h,L.iteratedFDeriv_comp_left hU.contDiffAt (by simp)] at hd
  exact congrArg (fun A : E [×n]→L[ℝ] F => A v) hd.symm

/-- Subtract the operator frozen at translation zero. The Leibniz
estimate for the difference has no term of highest source order. -/
theorem operatorJetRemainder (n : ℕ) (P : E → F →L[ℝ] G)
    (hP : ContDiff ℝ ∞ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : E → F), ContDiff ℝ ∞ U → ∀ {D : ℝ},
      (∀ j < n, ‖iteratedFDeriv ℝ j U 0‖ ≤ D) →
      ‖iteratedFDeriv ℝ n (fun x => P x (U x)) 0 -
        (P 0).compContinuousMultilinearMap (iteratedFDeriv ℝ n U 0)‖ ≤ C*D := by
  let Q := fun x => P x - P 0
  let c := fun i => (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i Q 0‖
  have hq : ContDiff ℝ ∞ Q := hP.sub contDiff_const
  have hn : (n : ℕ∞ω) ≤ ∞ := by simp
  refine ⟨∑ i ∈ Finset.range (n+1), c i,Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _),?_⟩
  intro U hU D hD
  have hL := norm_iteratedFDeriv_clm_apply hq hU 0 hn
  have hs : (fun x => Q x (U x)) = (fun x => P x (U x)) - (P 0) ∘ U := rfl
  rw [hs,iteratedFDeriv_sub ((hP.clm_apply hU).of_le hn)
    (((P 0).contDiff.comp hU).of_le hn),Pi.sub_apply,
    (P 0).iteratedFDeriv_comp_left hU.contDiffAt hn] at hL
  rw [Finset.sum_mul]
  refine hL.trans (Finset.sum_le_sum fun i hi => ?_)
  by_cases h : i = 0
  · subst i
    simp [c,norm_iteratedFDeriv_zero,Q]
  exact mul_le_mul_of_nonneg_left (hD _ (by have := Finset.mem_range.mp hi; omega))
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

private def clipTime (T : ℝ) (p : ℝ × E) : ℝ × E := (max 0 (min T p.1),p.2)

private def clipField (T : ℝ) : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F) := by
  let c : C(ℝ × E,ℝ × E) := ⟨clipTime T,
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

private theorem clippedTranslations {T : ℝ} (hT : 0 < T)
    {u : ℝ × E → F}
    (hs : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a))) :
    ∃ U : E → (ℝ × E) →ᵇ F, ContDiff ℝ ∞ U ∧
      (∀ a p, U a p = (u ∘ clipTime T) (p.1,p.2+a)) ∧
      ∀ {D : ℝ}, 0 ≤ D → ∀ j, ExpBound T 0 D (dX j u) →
        ‖iteratedFDeriv ℝ j U 0‖ ≤ D := by
  obtain ⟨V,hV,hv⟩ := hs
  let U := (clipField T) ∘ V
  have hU : ContDiff ℝ ∞ U := (clipField T).contDiff.comp hV
  have he (a p) : U a p = (u ∘ clipTime T) (p.1,p.2+a) := hv a (clipTime T p)
  refine ⟨U,hU,he,?_⟩
  intro D hD j h
  apply ContinuousMultilinearMap.opNorm_le_bound hD
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hD (Finset.prod_nonneg
    (fun _ _ => norm_nonneg _)))).mpr
  intro p
  have hp : (clipTime T p).1 ∈ Icc 0 T :=
    ⟨le_max_left _ _,max_le hT.le (min_le_left _ _)⟩
  have hn : ‖dX j u (clipTime T p)‖ ≤ D := by simpa using h _ hp
  rw [← dX_shift hU he]
  exact ((dX j u (clipTime T p)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hn (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- At fixed order n the highest derivative has arbitrarily small
weighted operator norm. All lower derivatives occur with one constant
independent of the exponential weight. Bounds on the source are required
only on the closed time interval. -/
theorem operatorJetDecay {T : ℝ} (hT : 0 < T) (n : ℕ)
    (K : (ℝ × E → F) → ℝ × E → G)
    (P : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ G)) (hP : ContDiff ℝ ∞ P)
    (he : ∀ a (u : ℝ × E → F) (v : (ℝ × E) →ᵇ F),
      (∀ p, v p = u (p.1,p.2+a)) → ∀ p, P a v p = K u (p.1,p.2+a))
    (hloc : ∀ (u v : ℝ × E → F), EqOn u v (Icc 0 T ×ˢ univ) →
      EqOn (K u) (K v) (Icc 0 T ×ˢ univ))
    (hdecay : ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      ∀ (u : ℝ × E → F) {M : ℝ}, 0 ≤ M → ExpBound T a M u → ExpBound T a (ε*M) (K u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      ∀ (u : ℝ × E → F), SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u (p.1,p.2+z)) →
      ∀ {M D : ℝ}, 0 ≤ M → 0 ≤ D → ExpBound T a M (dX n u) →
      (∀ j < n, ExpBound T 0 D (dX j u)) → ExpBound T a (ε*M+C*D) (dX n (K u)) := by
  obtain ⟨C,hC,hop⟩ := operatorJetRemainder n P hP
  refine ⟨C,hC,?_⟩
  intro ε hε
  filter_upwards [hdecay ε hε,eventually_ge_atTop 0] with a ha ha'
  intro u hs M D hM hD hm hd p hp
  let w := u ∘ clipTime T
  have hsame : EqOn w u (Icc 0 T ×ˢ univ) := by
    intro q hq
    simp only [w,Function.comp_apply,clipTime,min_eq_right hq.1.2,
      max_eq_right hq.1.1,Prod.mk.eta]
  obtain ⟨U,hU,hEq,hclip⟩ := clippedTranslations hT hs
  let W := fun z => P z (U z)
  have hW : ContDiff ℝ ∞ W := hP.clm_apply hU
  have hWE (z q) : W z q = K w (q.1,q.2+z) := he z w (U z) (hEq z) q
  have hKu : dX n (K w) p = dX n (K u) p := by
    have hloc' : (fun x => K w (p.1,x)) = (fun x => K u (p.1,x)) :=
      funext fun x => hloc w u hsame ⟨hp,mem_univ _⟩
    unfold dX
    rw [hloc']
  have hrem := hop U hU (D:=D) (fun j hj => hclip hD j (hd j hj))
  let R := iteratedFDeriv ℝ n W 0 -
    (P 0).compContinuousMultilinearMap (iteratedFDeriv ℝ n U 0)
  let r := Real.exp (-a*p.1)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha') hp.1)
  change r * ‖dX n (K u) p‖ ≤ ε*M+C*D
  rw [← hKu,← Real.norm_of_nonneg hr.le,← norm_smul]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let Z := iteratedFDeriv ℝ n U 0 v
  let c := ∏ i, ‖v i‖
  have hc : 0 ≤ c := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hz : ExpBound T a (M*c) Z := by
    intro q hq
    have heq : dX n w q = dX n u q := by
      have H : (fun x => w (q.1,x)) = (fun x => u (q.1,x)) :=
        funext fun x => hsame ⟨hq,mem_univ _⟩
      unfold dX
      rw [H]
    have hloc' : Z q = dX n u q v := (dX_shift hU hEq n q v).symm.trans
      (congrArg (fun A : E [×n]→L[ℝ] F => A v) heq)
    rw [hloc']
    refine (mul_le_mul_of_nonneg_left ((dX n u q).le_opNorm v)
      (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm q hq) hc
  have hmain : r * ‖P 0 Z p‖ ≤ ε*(M*c) := by
    have hzero : P 0 Z p = K Z p := by
      simpa using he 0 Z Z (fun q => by simp) p
    rw [hzero]
    exact ha Z (mul_nonneg hM hc) hz p hp
  have hlow : r * ‖R v p‖ ≤ C*D*c :=
    (mul_le_of_le_one_left (norm_nonneg _) hr').trans
      (((R v).norm_coe_le_norm p).trans (((R.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hrem hc))))
  change ‖r • (dX n (K w) p v)‖ ≤ (ε*M+C*D)*c
  rw [norm_smul,Real.norm_of_nonneg hr.le,dX_shift hW hWE]
  have hsum : iteratedFDeriv ℝ n W 0 v p = P 0 Z p + R v p := by
    change iteratedFDeriv ℝ n W 0 v p = P 0 Z p + (iteratedFDeriv ℝ n W 0 v p - P 0 Z p)
    abel
  rw [hsum,add_mul,mul_assoc ε M]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le).trans ?_
  rw [mul_add]
  exact add_le_add hmain hlow

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
