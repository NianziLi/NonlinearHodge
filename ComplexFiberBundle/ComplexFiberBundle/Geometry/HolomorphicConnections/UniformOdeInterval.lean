import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Proposition 2.24.
The continuation argument uses a common existence interval for all
initial data near a point of the path pullback. We prove this form of
local existence by contraction on a fixed interval of continuous curves.
-/

open Set Filter Metric MeasureTheory
open scoped Topology NNReal ContDiff

namespace ComplexFiberBundle.Geometry.HolomorphicConnections

set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem mapDistanceBound {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {u v : C(D,E)} {a : ℝ} (ha : 0 ≤ a) :
    dist u v ≤ a ↔ ∀ r, dist (u r) (v r) ≤ a := by
  apply ContinuousMap.dist_le
  exact ha

private theorem evaluationDistance {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (u v : C(D,E)) (r : D) : dist (u r) (v r) ≤ dist u v :=
  (mapDistanceBound (u := u) (v := v) (a := dist u v) dist_nonneg).mp le_rfl r

private theorem solveOnInterval (F : ℝ × E → E) (t : ℝ) (y : E)
    {ε d M : ℝ} {L : ℝ≥0}
    (hε : 0 < ε) (hd : 0 < d) (hεd : ε ≤ d)
    (hM : 0 < M) (hsize : M * (2 * ε) ≤ d / 2)
    (hshrink : (L : ℝ) * (2 * ε) ≤ 1 / 2)
    (hLip : LipschitzOnWith L F (closedBall (t,y) d))
    (hBound : ∀ p ∈ closedBall (t,y) d, ‖F p‖ ≤ M)
    (s : ℝ) (hs : dist s t < ε) (z : E) (hz : dist z y < d / 2) :
    ∃ u : ℝ → E, u s = z ∧ ∀ r : ℝ, dist r t < ε →
      (r,u r) ∈ closedBall (t,y) d ∧ HasDerivAt u (F (r,u r)) r := by
  let D := Icc (t - ε) (t + ε)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let c : C(D,E) := ⟨fun _ => y, continuous_const⟩
  let B := closedBall c d
  letI : CompleteSpace B := (isClosed_closedBall : IsClosed B).completeSpace_coe
  letI : Nonempty B := ⟨⟨c,mem_closedBall_self hd.le⟩⟩
  have hcap0 (r : ℝ) : max (t - ε) (min r (t + ε)) ∈ D :=
    ⟨le_max_left .., max_le (by linarith only [hε]) (min_le_right ..)⟩
  let cap : ℝ → D := fun r => ⟨_,hcap0 r⟩
  have hcap : Continuous cap := by
    have h : Continuous (fun r : ℝ => max (t - ε) (min r (t + ε))) :=
      continuous_const.max (continuous_id.min continuous_const)
    exact h.subtype_mk hcap0
  have hcapEq (r : ℝ) (hr : dist r t < ε) : (cap r).val = r := by
    rw [Real.dist_eq, abs_lt] at hr
    have ha : t - ε ≤ r := by linarith only [hr.1]
    have hb : r ≤ t + ε := by linarith only [hr.2]
    change max (t - ε) (min r (t + ε)) = r
    rw [min_eq_left hb, max_eq_right ha]
  have htime (q : D) : dist q.val t ≤ ε := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [q.property.1], by linarith only [q.property.2]⟩
  have hspan (q : D) : |q.val - s| ≤ 2 * ε := by
    rw [← Real.dist_eq]
    have h := dist_triangle q.val t s
    rw [dist_comm t s] at h
    linarith only [h,htime q,hs]
  have hin (w : B) (q : D) : (q.val,w.val q) ∈ closedBall (t,y) d := by
    change max (dist q.val t) (dist (w.val q) (c q)) ≤ d
    exact max_le ((htime q).trans hεd) ((evaluationDistance w.val c q).trans w.property)
  let H (w : B) (r : ℝ) := F ((cap r).val,w.val (cap r))
  have hH (w : B) : Continuous (H w) := by
    let q : ℝ → ℝ × E := fun r => ((cap r).val,w.val (cap r))
    have hq : Continuous q := (continuous_subtype_val.comp hcap).prodMk
      (w.val.continuous.comp hcap)
    exact continuousOn_univ.mp (hLip.continuousOn.comp hq.continuousOn
      (fun r _ => hin w (cap r)))
  let P (w : B) (r : ℝ) := z + ∫ q in s..r, H w q
  have hDP (w : B) (r : ℝ) : HasDerivAt (P w) (H w r) r := by
    have hi : HasDerivAt (fun a : ℝ => ∫ q in s..a, H w q) (H w r) r :=
      intervalIntegral.integral_hasDerivAt_right ((hH w).intervalIntegrable s r)
        (hH w).aestronglyMeasurable.stronglyMeasurableAtFilter (hH w).continuousAt
    exact hi.const_add z
  have hCP (w : B) : Continuous (P w) :=
    continuous_iff_continuousAt.mpr fun r => (hDP w r).continuousAt
  let T : B → C(D,E) := fun w =>
    ⟨fun r => P w r.val,(hCP w).comp continuous_subtype_val⟩
  have hT (w : B) : T w ∈ B := by
    change dist (T w) c ≤ d
    refine (mapDistanceBound hd.le).mpr ?_
    intro r
    change dist (z + ∫ q in s..r.val, H w q) y ≤ d
    have hi : ‖∫ q in s..r.val, H w q‖ ≤ M * |r.val - s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro q _
      exact hBound _ (hin w (cap q))
    have hu : ‖∫ q in s..r.val, H w q‖ ≤ d / 2 :=
      hi.trans ((mul_le_mul_of_nonneg_left (hspan r) hM.le).trans hsize)
    refine (dist_triangle _ z _).trans ?_
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith only [hu,hz]
  let T' : B → B := fun w => ⟨T w,hT w⟩
  have hT' : ContractingWith (1 / 2) T' := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro w v
    change dist (T w) (T v) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w.val v.val
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    refine (mapDistanceBound (by positivity : 0 ≤ (1 : ℝ) / 2 * dist w.val v.val)).mpr ?_
    intro r
    change dist (z + ∫ q in s..r.val, H w q) (z + ∫ q in s..r.val, H v q) ≤ _
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
      ((hH w).intervalIntegrable s r.val) ((hH v).intervalIntegrable s r.val)]
    have hu (q : ℝ) : ‖H w q - H v q‖ ≤ (L : ℝ) * dist w.val v.val := by
      have hv : dist (H w q) (H v q) ≤ (L : ℝ) *
          dist ((cap q).val,w.val (cap q)) ((cap q).val,v.val (cap q)) := by
        apply hLip.dist_le_mul
        · exact hin w (cap q)
        · exact hin v (cap q)
      change dist (H w q) (H v q) ≤ (L : ℝ) *
        max (dist (cap q).val (cap q).val) (dist (w.val (cap q)) (v.val (cap q))) at hv
      rw [dist_self,max_eq_right dist_nonneg] at hv
      rw [← dist_eq_norm]
      exact hv.trans (mul_le_mul_of_nonneg_left
        (evaluationDistance w.val v.val (cap q)) (by positivity))
    calc
      ‖∫ q in s..r.val, H w q - H v q‖
          ≤ ((L : ℝ) * dist w.val v.val) * |r.val - s| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro q _
            exact hu q
      _ ≤ ((L : ℝ) * dist w.val v.val) * (2 * ε) :=
        mul_le_mul_of_nonneg_left (hspan r) (by positivity)
      _ = ((L : ℝ) * (2 * ε)) * dist w.val v.val := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hshrink dist_nonneg
  obtain ⟨w,hw⟩ : ∃ w : B, T' w = w := ⟨_,hT'.fixedPoint_isFixedPt⟩
  refine ⟨P w,?_,?_⟩
  · simp [P]
  intro r hr
  have he := congrArg (fun v : B => v.val (cap r)) hw
  change P w (cap r).val = w.val (cap r) at he
  have e : ((cap r).val,w.val (cap r)) = (r,P w r) :=
    Prod.ext (hcapEq r hr) (he.symm.trans (congrArg (P w) (hcapEq r hr)))
  constructor
  · rw [← e]
    exact hin w (cap r)
  · rw [← e]
    exact hDP w r

/-- A continuously differentiable field near a spacetime point admits
solutions on one common time interval with arbitrary nearby initial time
and initial state. The solutions stay in the prescribed neighborhood. -/
theorem uniformOdeInterval (F : ℝ × E → E) (t : ℝ) (y : E)
    {U : Set (ℝ × E)} (hU : U ∈ 𝓝 (t,y)) (hF : ContDiffAt ℝ 1 F (t,y)) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ s : ℝ, dist s t < ε →
      ∀ z : E, dist z y < ρ → ∃ u : ℝ → E, u s = z ∧
        ∀ r : ℝ, dist r t < ε → (r,u r) ∈ U ∧ HasDerivAt u (F (r,u r)) r := by
  have hlocal : ∃ L : ℝ≥0, ∃ V ∈ 𝓝 (t,y), LipschitzOnWith L F V := by
    apply hF.exists_lipschitzOnWith <;> exact le_rfl
  obtain ⟨L,V,hV,hLip⟩ := hlocal
  let M := ‖F (t,y)‖ + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hb : {p : ℝ × E | ‖F p‖ < M} ∈ 𝓝 (t,y) :=
    hF.continuousAt.norm.preimage_mem_nhds
      (gt_mem_nhds (show ‖F (t,y)‖ < M by dsimp [M]; linarith))
  obtain ⟨d,hd,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hU hV) hb)
  let ε := min d (min (d / (4 * M)) (1 / (4 * ((L : ℝ) + 1))))
  have hε : 0 < ε := lt_min hd (lt_min (by positivity) (by positivity))
  have hsize : M * (2 * ε) ≤ d / 2 := by
    have h : ε ≤ d / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp h
    linarith only [h']
  have hshrink : (L : ℝ) * (2 * ε) ≤ 1 / 2 := by
    have h : ε ≤ 1 / (4 * ((L : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : 0 < 4 * ((L : ℝ) + 1))).mp h
    linarith only [h',hε]
  have hl : LipschitzOnWith L F (closedBall (t,y) d) :=
    hLip.mono (fun _ hp => (hsub hp).1.2)
  have hbound : ∀ p ∈ closedBall (t,y) d, ‖F p‖ ≤ M :=
    fun _ hp => le_of_lt (hsub hp).2
  refine ⟨ε,hε,d / 2,by positivity,?_⟩
  intro s hs z hz
  obtain ⟨u,hu,hw⟩ := solveOnInterval F t y hε hd (min_le_left _ _) hM hsize
    hshrink hl hbound s hs z hz
  exact ⟨u,hu,fun r hr => ⟨(hsub (hw r hr).1).1.1,(hw r hr).2⟩⟩

end ComplexFiberBundle.Geometry.HolomorphicConnections
