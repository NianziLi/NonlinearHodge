import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalBeltramiIteration

/-! # Composition of the vertical changes on a fixed ball -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {C P h a H : ℕ → ℝ} {D : ℝ} {U : Set (TotalModel n m)}
    {J : ℕ → Field n m} {u : ℕ → TotalModel n m → Coord m}
    {e : ℕ → OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)}
    {x : TotalModel n m}

def moves (u : ℕ → TotalModel n m → Coord m) (i : ℕ) : TotalModel n m → TotalModel n m :=
  (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)) ∘ u i

def orbit (u : ℕ → TotalModel n m → Coord m) : ℕ → TotalModel n m → TotalModel n m
  | 0 => id
  | i+1 => over (corrected (u i)) ∘ orbit u i

theorem orbit_succ (u : ℕ → TotalModel n m → Coord m) (i : ℕ) (x : TotalModel n m) :
    orbit u (i+1) x = orbit u i x - moves u i (orbit u i x) := by
  rw [orbit,forward_eq]; rfl

theorem orbit_base (u : ℕ → TotalModel n m → Coord m) (i : ℕ) (x : TotalModel n m) :
    (orbit u i x).1 = x.1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem Iteration.orbit_smooth (v : Iteration C D P h a H J u e) (i : ℕ) :
    ContDiff ℝ ∞ (orbit u i) := by
  induction i with
  | zero => exact contDiff_id
  | succ i ih => exact (forward_smooth (v.step i).smooth).comp ih

private theorem half_radius (i : ℕ) : 1/2 < radius i := by
  unfold radius
  exact lt_add_of_pos_right _ (by positivity)

private theorem fixed_margin (i : ℕ) : 3/8 < innerRadius i :=
  (by norm_num : (3:ℝ)/8 < 1/2).trans ((radius_bounds i).1.trans (radius_bounds i).2.1)

theorem Iteration.orbit_bound (v : Iteration C D P h a H J u e)
    (hx : ‖x‖ ≤ 1/8) (i : ℕ) : ‖orbit u i x‖ ≤ 1/8 + (1-radius i)/3 := by
  induction i with
  | zero =>
    rw [orbit,id_eq]
    norm_num [radius]
    exact hx
  | succ i ih =>
    have b : ‖orbit u i x‖ ≤ 3/8 := by linarith [half_radius i]
    have h₀ := (v.correction i (b.trans (fixed_margin i).le)) 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at h₀
    have h₁ : ‖moves u i (orbit u i x)‖ ≤ stepD C m D i (h i) (a i) := by
      change ‖((0:Coord n),u i (orbit u i x))‖ ≤ _
      rwa [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    have hs := v.schedule.margin i
    unfold innerRadius at hs
    rw [orbit_succ]
    exact (norm_sub_le _ _).trans (by linarith)

theorem Iteration.orbit_inner (v : Iteration C D P h a H J u e)
    (i : ℕ) (x : TotalModel n m) (hx : ‖x‖ ≤ 1/8) :
    ‖orbit u i x‖ ≤ 3/8 := (v.orbit_bound hx i).trans (by linarith [half_radius i])

theorem Iteration.orbit_derivative (v : Iteration C D P h a H J u e)
    (hx : ‖x‖ ≤ 1/8) (i : ℕ) :
    ‖fderiv ℝ (orbit u i) x - ContinuousLinearMap.id ℝ (TotalModel n m)‖ ≤
      2 * ((1-radius i)/3) := by
  induction i with
  | zero => simp [orbit,fderiv_id]; norm_num [radius]
  | succ i ih =>
    let L := ContinuousLinearMap.inr ℝ (Coord n) (Coord m)
    have ha : ‖fderiv ℝ (orbit u i) x‖ ≤ 2 := by
      have h := norm_le_norm_sub_add (fderiv ℝ (orbit u i) x)
        (ContinuousLinearMap.id ℝ (TotalModel n m))
      exact h.trans (by linarith [half_radius i,
        ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := TotalModel n m)])
    have hu := v.correction i ((v.orbit_inner i x hx).trans (fixed_margin i).le)
    have hl := hu 1 (by decide)
    rw [norm_iteratedFDeriv_one] at hl
    have H := (v.orbit_smooth i).differentiable (by simp) x
    have du := ((v.step i).smooth.differentiable (by simp) (orbit u i x)).hasFDerivAt.comp x
      H.hasFDerivAt
    have hs := v.schedule.margin i
    unfold innerRadius at hs
    have eq : orbit u (i+1) = orbit u i - L ∘ u i ∘ orbit u i := funext (orbit_succ _ i)
    rw [eq,(H.hasFDerivAt.sub (L.hasFDerivAt.comp x du)).fderiv,sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    have aux := (L.opNorm_comp_le
      ((fderiv ℝ (u i) (orbit u i x)).comp (fderiv ℝ (orbit u i) x))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_inr (Coord n) (Coord m)))
    have h₀ := aux.trans (((fderiv ℝ (u i) (orbit u i x)).opNorm_comp_le _).trans
      (mul_le_mul hl ha (norm_nonneg _) ((norm_nonneg _).trans hl)))
    exact (add_le_add ih h₀).trans (by linarith)

theorem Iteration.orbit_change (v : Iteration C D P h a H J u e) (hx : ‖x‖ ≤ 1/8)
    (i : ℕ) (w : Coord m) :
    fderiv ℝ (orbit u i) x (0,J 0 x w) =
      (0,J i (orbit u i x) ((fderiv ℝ (orbit u i) x (0,w)).2)) := by
  induction i with
  | zero => rw [orbit,fderiv_id]; rfl
  | succ i ih =>
    have hf := (v.orbit_smooth i).differentiable (by simp) x
    have dg := ((v.step i).smooth.differentiable (by simp) (orbit u i x))
    have hy : orbit u i x ∈ (e i).source := by
      rw [(v.step i).image.source,mem_ball,dist_zero_right]
      exact (v.orbit_inner i x hx).trans_lt (fixed_margin i)
    have hi := (v.step i).image.change (orbit u i x) hy
    rw [← (v.step i).change,(v.step i).image.forward] at hi
    have h₀ : (fderiv ℝ (orbit u i) x (0,w)).1 = 0 := by
      have eq : Prod.fst ∘ orbit u i = Prod.fst := funext (orbit_base u i)
      have ht := (hasFDerivAt_fst.comp x hf.hasFDerivAt).fderiv
      rw [eq,hasFDerivAt_fst.fderiv] at ht
      exact congrArg (fun L : TotalModel n m →L[ℝ] Coord n => L (0,w)) ht.symm
    let w' := (fderiv ℝ (orbit u i) x (0,w)).2
    have hw : fderiv ℝ (orbit u i) x (0,w) = (0,w') := Prod.ext h₀ rfl
    have dh := (hasFDerivAt_fst.prodMk
      (hasFDerivAt_snd.sub dg.hasFDerivAt)).comp x hf.hasFDerivAt
    rw [orbit]
    erw [dh.fderiv]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ih,hw]
    have d₀ := hi w'
    rw [verticalD_apply,verticalD_apply,show corrected (u i) = Prod.snd - u i from rfl,
      (hasFDerivAt_snd.sub dg.hasFDerivAt).fderiv] at d₀
    exact Prod.ext rfl d₀.symm

theorem graph_small {B : EndR m} {δ : ℝ} (hi : (frame (standard m) B).IsInvertible)
    (hb : ‖graph (standard m) B‖ ≤ δ) (hd : δ ≤ 1/2) :
    ‖B - standard m‖ ≤ 4*δ := by
  let A := graph (standard m) B
  have hp := (norm_nonneg _).trans hb
  obtain ⟨i,h⟩ := shift_inverse (hb.trans hd)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
  let w := (shift A).inverse z
  have hw : w + A w = z := i.self_apply_inverse z
  have hs (x : Coord m) : ‖standard m x‖ ≤ ‖x‖ :=
    ((standard m).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (standard_norm _))
  have e := graph_identity standard_square hi w
  change B (w + A w) + standard m (A w) = standard m w at e
  rw [hw] at e
  have h₀ : (B - standard m) z = -(standard m (A w) + standard m (A w)) := by
    have h₁ : standard m w + standard m (A w) = standard m z := by rw [← map_add,hw]
    rw [sub_apply,← h₁,← e]
    abel
  rw [h₀,norm_neg]
  have h₂ : ‖w‖ ≤ 2 * ‖z‖ := ((shift A).inverse.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h₃ := (hs (A w)).trans ((A.le_opNorm w).trans
    (mul_le_mul hb h₂ (norm_nonneg _) hp))
  exact (norm_add_le _ _).trans ((add_le_add h₃ h₃).trans (le_of_eq (by ring)))

theorem Iteration.orbit_tensors (v : Iteration C D P h a H J u e)
    (hx : ‖x‖ ≤ 1/8) :
    Tendsto (fun i => J i (orbit u i x)) atTop (𝓝 (standard m)) := by
  have hl : Tendsto a atTop (𝓝 0) := by
    rw [funext v.schedule.low]
    simpa using v.schedule.sum.tendsto_atTop_zero.pow 6
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₀ : Tendsto (fun i => 4*a i) atTop (𝓝 0) := by simpa using hl.const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h₀
  filter_upwards [hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  obtain ⟨V,_,hk,hJ⟩ := (v.ready i).localField
  have hy : orbit u i x ∈ closedBall (0:TotalModel n m) (radius i) := by
    rw [mem_closedBall,dist_zero_right]
    exact (v.orbit_inner i x hx).trans ((by norm_num : (3:ℝ)/8 ≤ 1/2).trans (half_radius i).le)
  exact graph_small (hJ _ (hk hy)).2.2.2 (jet_one.mp ((v.ready i).low _ hy)).1 hi

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
