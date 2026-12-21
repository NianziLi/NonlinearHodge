import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetDecay
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalPicard
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatReactionSmooth
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


namespace Reaction

/-- A finite list of successive differentials, starting in degree zero. -/
abbrev Jets (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ) :=
  (i : Fin n) → E [×i.val]→L[ℝ] Z

def jets (n : ℕ) (u : E → Z) (x : E) : Jets E Z n :=
  fun i => iteratedFDeriv ℝ i.val u x

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

private theorem finiteD (n : ℕ) : FiniteDimensional ℝ (E [×n]→L[ℝ] Z) := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ E Z
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ n ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) Z
    let _ := ih
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

private theorem finiteJets (n : ℕ) : FiniteDimensional ℝ (Jets E Z n) := by
  let _ : ∀ i : Fin n, FiniteDimensional ℝ (E [×i.val]→L[ℝ] Z) := fun i => finiteD _
  unfold Jets
  infer_instance

/-- Truncation to all orders strictly below n. -/
private def trunc (n : ℕ) : Jets E Z (n+1) →L[ℝ] Jets E Z n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

/-- The derivative of a jet is the list of the next jets, curried once. -/
private def shift (n : ℕ) : Jets E Z (n+1) →L[ℝ] E →L[ℝ] Jets E Z n := by
  let _ : FiniteDimensional ℝ (Jets E Z (n+1)) := finiteJets _
  let c (i : Fin n) := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (i.val+1) => E) Z
  let L : Jets E Z (n+1) →ₗ[ℝ] E →L[ℝ] Jets E Z n :=
    { toFun := fun v => ContinuousLinearMap.pi fun i => c i (v i.succ)
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro x
        funext i
        exact congrArg (fun f => (f : E →L[ℝ] E [×i.val]→L[ℝ] Z) x)
          ((c i).map_add (u i.succ) (v i.succ))
      map_smul' := by
        intro a u
        apply ContinuousLinearMap.ext
        intro x
        funext i
        exact congrArg (fun f => (f : E →L[ℝ] E [×i.val]→L[ℝ] Z) x)
          ((c i).map_smul a (u i.succ)) }
  exact L.toContinuousLinearMap

private theorem jets_deriv {u : E → Z} (hu : ContDiff ℝ ∞ u) (n : ℕ) (x : E) :
    HasFDerivAt (jets n u) (shift (E := E) (Z := Z) n (jets (n+1) u x)) x := by
  have hj : ∀ i : Fin n, HasFDerivAt (iteratedFDeriv ℝ i.val u)
      (fderiv ℝ (iteratedFDeriv ℝ i.val u) x) x :=
    fun i => (hu.differentiable_iteratedFDeriv (m := i.val) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i.val)) x).hasFDerivAt
  exact hasFDerivAt_pi.mpr hj


/-- Linear part of the differential of x ↦ (x, J(x)). -/
private def pointShift (n : ℕ) : Jets E Z (n+1) →L[ℝ] E →L[ℝ] E × Jets E Z n :=
  (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := E) (G := Jets E Z n) ℝ).toContinuousLinearMap.comp
    ((0 : Jets E Z (n+1) →L[ℝ] E →L[ℝ] E).prod (shift n))

private def pointTangent (n : ℕ) (v : Jets E Z (n+1)) : E →L[ℝ] E × Jets E Z n :=
  (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] Jets E Z n) +
    pointShift (E := E) (Z := Z) n v

private theorem point_deriv {u : E → Z} (hu : ContDiff ℝ ∞ u) (n : ℕ) (x : E) :
    HasFDerivAt (fun y => (y,jets n u y)) (pointTangent n (jets (n+1) u x)) x := by
  have he : pointTangent n (jets (n+1) u x) = (ContinuousLinearMap.id ℝ E).prod
      (shift (E := E) (Z := Z) n (jets (n+1) u x)) := by
    apply ContinuousLinearMap.ext
    intro v
    change (v,(0 : Jets E Z n)) + ((0 : E),_) = (v,_)
    simp
  rw [he]
  exact (hasFDerivAt_id x).prodMk (jets_deriv hu n x)

private def prolong (n : ℕ) (H : E × Jets E Z (n+1) → E [×n]→L[ℝ] F)
    (q : E × Jets E Z (n+1)) (v : Jets E Z (n+2)) : E [×(n+1)]→L[ℝ] F :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
    ((fderiv ℝ H q).comp (pointTangent (n+1) v))

private theorem smooth_prolong (n : ℕ) {H : E × Jets E Z (n+1) → E [×n]→L[ℝ] F}
    (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (Function.uncurry (prolong n H)) := by
  have ht : ContDiff ℝ ∞ (pointTangent (E := E) (Z := Z) (n+1)) :=
    contDiff_const.add (pointShift (E := E) (Z := Z) (n+1)).contDiff
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.contDiff.comp
    ((hd.comp contDiff_fst).clm_comp (ht.comp contDiff_snd))

/-- The dependence on the last differential is affine; its coefficient
involves only the differentials of lower order. -/
private theorem prolong_diff (n : ℕ) (H : E × Jets E Z (n+1) → E [×n]→L[ℝ] F)
    (q : E × Jets E Z (n+1)) (v w : Jets E Z (n+2)) :
    ‖prolong n H q v - prolong n H q w‖ ≤
      ‖fderiv ℝ H q‖ * ‖pointShift (E := E) (Z := Z) (n+1)‖ * ‖v-w‖ := by
  let S := pointShift (E := E) (Z := Z) (n+1)
  have he : (fderiv ℝ H q).comp (pointTangent (n+1) v) -
      (fderiv ℝ H q).comp (pointTangent (n+1) w) = (fderiv ℝ H q).comp (S (v-w)) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [sub_apply, ContinuousLinearMap.comp_apply, pointTangent,
      add_apply, map_add, map_sub, add_sub_add_left_eq_sub, S]
  unfold prolong
  rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, he, mul_assoc]
  exact ((fderiv ℝ H q).opNorm_comp_le (S (v-w))).trans
    (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _))


private theorem prolong_eq {N : E → Z → F} (n : ℕ)
    {H : E × Jets E Z (n+1) → E [×n]→L[ℝ] F} (hH : ContDiff ℝ ∞ H)
    {u : E → Z} (hu : ContDiff ℝ ∞ u)
    (he : ∀ x, iteratedFDeriv ℝ n (fun y => N y (u y)) x = H (x, jets (n+1) u x)) (x : E) :
    iteratedFDeriv ℝ (n+1) (fun y => N y (u y)) x =
      prolong n H (x, jets (n+1) u x) (jets (n+2) u x) := by
  have hd := (hH.differentiable (by simp) (x,jets (n+1) u x)).hasFDerivAt.comp x
    (point_deriv hu (n+1) x)
  have h' : iteratedFDeriv ℝ n (fun y => N y (u y)) =
      H ∘ (fun y => (y,jets (n+1) u y)) := funext he
  have e := (congrArg (fun W : E → E [×n]→L[ℝ] F => fderiv ℝ W x) h').trans hd.fderiv
  exact congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm e

private theorem realization {N : E → Z → F} (hN : ContDiff ℝ ∞ (Function.uncurry N))
    (n : ℕ) :
    ∃ H : E × Jets E Z (n+1) → E [×n]→L[ℝ] F, ContDiff ℝ ∞ H ∧
      ∀ u : E → Z, ContDiff ℝ ∞ u → ∀ x,
        iteratedFDeriv ℝ n (fun y => N y (u y)) x = H (x, jets (n+1) u x) := by
  induction n with
  | zero =>
    let P : Jets E Z 1 →L[ℝ] E [×0]→L[ℝ] Z := ContinuousLinearMap.proj (0 : Fin 1)
    let A := continuousMultilinearCurryFin0 ℝ E Z
    let B := (continuousMultilinearCurryFin0 ℝ E F).symm
    let Y : E × Jets E Z 1 → E × Z := fun q => (q.1, A (P q.2))
    have hY : ContDiff ℝ ∞ Y :=
      contDiff_fst.prodMk (A.contDiff.comp (P.contDiff.comp contDiff_snd))
    refine ⟨B ∘ Function.uncurry N ∘ Y, B.contDiff.comp (hN.comp hY), ?_⟩
    intro u _ x
    rfl
  | succ n ih =>
    obtain ⟨H,hH,he⟩ := ih
    let A : Jets E Z (n+2) →L[ℝ] Jets E Z (n+1) := trunc _
    let Y : E × Jets E Z (n+2) → (E × Jets E Z (n+1)) × Jets E Z (n+2) :=
      fun q => ((q.1, A q.2),q.2)
    have hY : ContDiff ℝ ∞ Y :=
      (contDiff_fst.prodMk (A.contDiff.comp contDiff_snd)).prodMk contDiff_snd
    refine ⟨Function.uncurry (prolong n H) ∘ Y, (smooth_prolong n hH).comp hY, ?_⟩
    intro u hu x
    have hA : A (jets (n+2) u x) = jets (n+1) u x := by funext j; rfl
    have hy : Y (x, jets (n+2) u x) = ((x, jets (n+1) u x), jets (n+2) u x) :=
      Prod.ext (Prod.ext rfl hA) rfl
    rw [Function.comp_apply, hy]
    exact prolong_eq (N := N) n hH hu (he u hu) x

private def join (n : ℕ) (w : Jets E Z n) (y : E [×n]→L[ℝ] Z) : Jets E Z (n+1) :=
  Fin.snoc (α := fun i : Fin (n+1) => E [×i.val]→L[ℝ] Z) w y

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
private theorem join_cont (n : ℕ) :
    Continuous (Function.uncurry (join (E := E) (Z := Z) n)) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.uncurry, join, Fin.snoc_last]
    exact continuous_snd
  | cast i =>
    simp only [Function.uncurry, join, Fin.snoc_castSucc]
    exact (continuous_apply i).comp continuous_fst

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
private theorem join_sub (n : ℕ) (w : Jets E Z n) (y z : E [×n]→L[ℝ] Z) :
    ‖join n w y - join n w z‖ ≤ ‖y-z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  induction i using Fin.lastCases with
  | last => simp only [Pi.sub_apply, join, Fin.snoc_last, le_refl]
  | cast i => simp only [Pi.sub_apply, join, Fin.snoc_castSucc, sub_self, norm_zero, norm_nonneg]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
private theorem join_jets (n : ℕ) (u : E → Z) (x : E) :
    join n (jets n u x) (iteratedFDeriv ℝ n u x) = jets (n+1) u x :=
  Fin.snoc_init_self (jets (n+1) u x)

/- Finite products preserve the two lower-order hypotheses with the
same time window and the sup norm over all spatial points. -/
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
private theorem lower_window {n : ℕ} {T : ℝ} {u : ℕ → ℝ × E → Z}
    (hl : ∀ j < n, WindowBounded T (fun i => dX j (u i)) ∧
      WindowCauchy T (fun i => dX j (u i))) :
    let low := fun i (p : ℝ × E) => jets n (fun x => u i (p.1,x)) p.2
    WindowBounded T low ∧ WindowCauchy T low := by
  intro low
  constructor
  · have hb (j : Fin n) := (hl _ j.isLt).1
    unfold WindowBounded at hb
    choose C hC h using hb
    refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j),?_⟩
    intro i p hp
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun j _ => hC j))).mpr
    intro j
    have h' : ‖dX j.val (u i) p‖ ≤ C j := by simpa using h j i p hp
    exact h'.trans (Finset.single_le_sum (f := C) (fun k _ => hC k) (Finset.mem_univ j))
  · intro ε hε
    have he : ∀ᶠ ij : ℕ × ℕ in atTop, ∀ k : Fin n,
        ExpBound T 0 ε (dX k.val (u ij.1) - dX k.val (u ij.2)) := by
      rw [Filter.eventually_all]
      intro k
      exact Filter.eventually_atTop_prod_self.mpr ((hl k.val k.isLt).2 ε hε)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop_prod_self.mp he
    refine ⟨N,?_⟩
    intro i j hi hj p hp
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
    apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro k
    have hk : ‖(dX k.val (u i) - dX k.val (u j)) p‖ ≤ ε := by
      simpa using hN i j hi hj k p hp
    exact hk


/-- The top-order differential enters through one linear term.
The response on a fixed lower jet is globally Lipschitz in that variable. -/
theorem split {N : E → Z → F} (hN : ContDiff ℝ ∞ (Function.uncurry N))
    {n : ℕ} (hn : 0 < n) :
    ∃ (R : E × Jets E Z n × (E [×n]→L[ℝ] Z) → E [×n]→L[ℝ] F) (L : E × Jets E Z n → ℝ),
      Continuous R ∧ Continuous L ∧
      (∀ x w y z, ‖R (x,w,y) - R (x,w,z)‖ ≤ L (x,w) * ‖y-z‖) ∧
      ∀ u : E → Z, ContDiff ℝ ∞ u → ∀ x,
        iteratedFDeriv ℝ n (fun y => N y (u y)) x =
          R (x, jets n u x, iteratedFDeriv ℝ n u x) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    obtain ⟨H,hH,he⟩ := realization hN n
    let S := pointShift (E := E) (Z := Z) (n+1)
    let Y : E × Jets E Z (n+1) × (E [×(n+1)]→L[ℝ] Z) →
        (E × Jets E Z (n+1)) × Jets E Z (n+2) :=
      fun q => ((q.1,q.2.1),join (n+1) q.2.1 q.2.2)
    have hY : Continuous Y :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk
        ((join_cont (E := E) (Z := Z) (n+1)).comp continuous_snd)
    refine ⟨Function.uncurry (prolong n H) ∘ Y,
      fun q => ‖fderiv ℝ H q‖ * ‖S‖, (smooth_prolong n hH).continuous.comp hY,?_,?_,?_⟩
    · have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
      exact hd.continuous.norm.mul continuous_const
    · intro x w y z
      simp only [Function.comp_apply, Function.uncurry, Y]
      exact (prolong_diff n H (x,w) (join (n+1) w y) (join (n+1) w z)).trans
        (mul_le_mul_of_nonneg_left (join_sub (n+1) w y z)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    · intro u hu x
      simp only [Function.comp_apply, Function.uncurry, Y, join_jets]
      exact prolong_eq (N := N) n hH hu (he u hu) x

end Reaction

open Reaction

/-- A smooth reaction with spatially bounded support obeys one Picard
step estimate for every nonnegative exponential weight. -/
theorem reactionJet [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {N : E → Z → F} (hN : ContDiff ℝ ∞ (Function.uncurry N))
    {c : E} {r : ℝ} (hs : ∀ x ∉ ball c r, ∀ z, N x z = 0)
    {u : ℕ → ℝ × E → Z} (hu : ∀ i t, ContDiff ℝ ∞ (fun x => u i (t,x)))
    {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hl : ∀ j < n, WindowBounded T (fun i => dX j (u i)) ∧
      WindowCauchy T (fun i => dX j (u i))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, 0 ≤ a → PicardStep T a K
      (fun i => dX n (u i)) (fun i => dX n (fun p => N p.2 (u i p))) := by
  let _ : FiniteDimensional ℝ (Jets E Z n) := Reaction.finiteJets _
  let _ : FiniteDimensional ℝ (E [×n]→L[ℝ] Z) := Reaction.finiteD _
  obtain ⟨hb,hc⟩ := Reaction.lower_window hl
  obtain ⟨R,L,hR,hL,hLip,he⟩ := Reaction.split hN hn
  refine localPicard (c := c) (r := r) hb hc R hR L hL hLip ?_ ?_
  · exact fun i p => he _ (hu i p.1) p.2
  · intro i p hp
    let g := fun x : E => N x (u i (p.1,x))
    have hg : Function.support g ⊆ closedBall c r := by
      intro x hx
      exact ball_subset_closedBall (by
        by_contra hh
        exact hx (hs x hh _))
    have ht : tsupport g ⊆ closedBall c r := closure_minimal hg isClosed_closedBall
    exact not_not.mp (fun hm => hp (ht (support_iteratedFDeriv_subset
      (𝕜 := ℝ) (f := g) n (show p.2 ∈ Function.support _ from hm))))

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
