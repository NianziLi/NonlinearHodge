import Mathlib

noncomputable section

open Set Filter Metric Topology

namespace ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


abbrev Disk := closedBall (0 : ℂ) 1

open Classical in
/-- Evaluation on the closed disk. Values outside it are irrelevant. -/
private def readDisk (z : ℂ) : C(↥Disk, ℂ) →L[ℂ] ℂ :=
  if h : z ∈ Disk then ContinuousMap.evalCLM ℂ ⟨z,h⟩ else 0

private lemma readDisk_mem {z : ℂ} (hz : z ∈ Disk) (f : C(↥Disk, ℂ)) :
    readDisk z f = f ⟨z,hz⟩ := by
  rw [readDisk,dite_eq_left hz]
  rfl

def diskSpace : Submodule ℂ C(↥Disk, ℂ) where
  carrier := {f | DifferentiableOn ℂ (fun z => readDisk z f) (ball 0 1)}
  zero_mem' := by simp only [mem_ofPred_eq,map_zero]; exact differentiableOn_const _
  add_mem' := by
    intro f g hf hg
    simp only [mem_ofPred_eq,map_add] at *
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    simp only [mem_ofPred_eq,map_smul] at *
    exact hf.const_smul c

abbrev DiskAlgebra : Type := ↥diskSpace

private theorem diskSpace_closed : IsClosed (diskSpace : Set C(↥Disk, ℂ)) := by
  apply isClosed_iff_frequently.mpr
  intro f hf
  let S : Set C(↥Disk, ℂ) := diskSpace
  have : (𝓝[S] f).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr hf)
  have hu : TendstoUniformlyOn (fun g z => readDisk z g) (fun z => readDisk z f)
      (𝓝[S] f) (ball 0 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds f hε)] with g hg z hz
    have h := ball_subset_closedBall hz
    rw [readDisk_mem h,readDisk_mem h]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt (by rw [dist_comm]; exact hg)
  exact hu.tendstoLocallyUniformlyOn.differentiableOn
    (eventually_mem_nhdsWithin.mono (fun _ h => h)) isOpen_ball

instance : CompleteSpace DiskAlgebra :=
  @IsClosed.completeSpace_coe _ _ _ _ diskSpace_closed

def eval (z : ℂ) : DiskAlgebra →L[ℂ] ℂ := (readDisk z).comp diskSpace.subtypeL

theorem eval_mem {z : ℂ} (hz : z ∈ Disk) (u : DiskAlgebra) :
    eval z u = u.val ⟨z,hz⟩ := readDisk_mem hz u.val

theorem eval_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (u : DiskAlgebra) :
    ‖eval z u‖ ≤ ‖u‖ := by
  rw [eval_mem (mem_closedBall_zero_iff.mpr hz)]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem norm_le {u : DiskAlgebra} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖eval z u‖ ≤ r) : ‖u‖ ≤ r := by
  apply (u.val.norm_le hr).mpr
  intro z
  have hz := h z.val (mem_closedBall_zero_iff.mp z.property)
  rw [eval_mem z.property] at hz
  exact hz

theorem eval_continuous (u : DiskAlgebra) :
    ContinuousOn (fun z => eval z u) (closedBall (0:ℂ) 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact u.val.continuous.congr (fun z => (eval_mem z.property u).symm)

theorem disk_hol (u : DiskAlgebra) :
    DifferentiableOn ℂ (fun z => eval z u) (ball 0 1) := u.property

theorem disk_of_hol {f : ℂ → ℂ} (hf : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z) :
    ∃ u : DiskAlgebra, ∀ z, ‖z‖ ≤ 1 → eval z u = f z := by
  have hc : ContinuousOn f Disk := fun z hz =>
    (hf z (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt
  let g : C(↥Disk, ℂ) := ⟨fun z => f z.val,continuousOn_iff_continuous_domRestrict.mp hc⟩
  have he (z : ℂ) (hz : z ∈ Disk) : readDisk z g = f z := readDisk_mem hz g
  have hg : g ∈ diskSpace := by
    have h : DifferentiableOn ℂ f (ball 0 1) :=
      fun z hz => (hf z (mem_ball_zero_iff.mp hz).le).differentiableWithinAt
    exact h.congr (fun z hz => he z (ball_subset_closedBall hz))
  exact ⟨⟨g,hg⟩, fun z hz => he z (mem_closedBall_zero_iff.mpr hz)⟩

private theorem local_bound (u : DiskAlgebra) {z : ℂ} {r : ℝ}
    (h : ball z r ⊆ ball (0 : ℂ) 1) (hr : 0 < r) :
    ∀ w ∈ ball z r, ‖dslope (fun t => eval t u) z w‖ ≤ 2 * ‖u‖ / r := by
  intro w hw
  refine Complex.norm_dslope_le_div_of_mapsTo_ball ((disk_hol u).mono h) ?_ hw
  intro y hy
  exact mem_closedBall.mpr (by
    calc
      _ ≤ ‖eval y u‖ + ‖eval z u‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add (eval_bound (mem_ball_zero_iff.mp (h hy)).le _)
        (eval_bound (mem_ball_zero_iff.mp (h (mem_ball_self hr))).le _)
      _ = _ := (two_mul _).symm)

private theorem slope_variation (u : DiskAlgebra) {z w : ℂ} {r : ℝ}
    (h : ball z r ⊆ ball (0 : ℂ) 1) (hr : 0 < r) (hw : w ∈ ball z r) :
    dist (dslope (fun t => eval t u) z w) (deriv (fun t => eval t u) z)
      ≤ (2 * (2 * ‖u‖ / r) / r) * dist w z := by
  let F := dslope (fun t => eval t u) z
  have hd : DifferentiableOn ℂ F (ball z r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds z hr)).mpr ((disk_hol u).mono h)
  have hb : MapsTo F (ball z r) (closedBall (F z) (2 * (2 * ‖u‖ / r))) := by
    intro y hy
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add
      (local_bound u h hr y hy) (local_bound u h hr z (mem_ball_self hr)))
  simpa only [F,dslope_same] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hb hw

private theorem slope_implies_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℂ → F} {z : ℂ} (d : F) (h : Tendsto (slope g z) (𝓝[≠] z) (𝓝 d)) :
    DifferentiableAt ℂ g z := (hasDerivAt_iff_tendsto_slope.mpr h).differentiableAt

/-- First differences satisfy a uniform Schwarz estimate on smaller disks.
Applying it again to the extended slope gives convergence in operator norm. -/
theorem eval_hol {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ eval z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds
    (show z ∈ ball (0:ℂ) 1 from mem_ball_zero_iff.mpr hz))
  have hd (u : DiskAlgebra) : DifferentiableAt ℂ (fun t => eval t u) z :=
    (disk_hol u).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  let d : DiskAlgebra →ₗ[ℂ] ℂ :=
    { toFun := fun u => deriv (fun t => eval t u) z
      map_add' := by
        intro u v
        simp only [map_add]
        exact (hd u).hasDerivAt.add (hd v).hasDerivAt |>.deriv
      map_smul' := by
        intro c u
        simp only [map_smul, RingHom.id_apply]
        exact ((hd u).hasDerivAt.const_smul c).deriv }
  have db (u : DiskAlgebra) : ‖d u‖ ≤ 2 / r * ‖u‖ := by
    rw [div_mul_eq_mul_div]
    simpa only [d,LinearMap.coe_mk,AddHom.coe_mk,dslope_same] using
      local_bound u h hr z (mem_ball_self hr)
  let D := d.mkContinuous (2/r) db
  refine slope_implies_diff (F := DiskAlgebra →L[ℂ] ℂ) (g := eval) D ?_
  have ht : Tendsto (fun w => (2 * (2 / r) / r) * dist w z) (𝓝[≠] z) (𝓝 0) := by
    have hc : Continuous (fun w => (2 * (2 / r) / r) * dist w z) := by fun_prop
    simpa using (hc.continuousWithinAt (s := {z}ᶜ) (x := z)).tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr), self_mem_nhdsWithin,
      ht.eventually (gt_mem_nhds hε)] with w hw hw' hε'
  apply lt_of_le_of_lt _ hε'
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  have he := slope_variation u h hr hw
  rw [dslope_of_ne _ (show w ≠ z from hw'),dist_eq_norm,slope_def_module] at he
  rw [slope_def_module]
  exact he.trans_eq (by ring)

/-- Montel compactness on an arbitrary compact set mapped continuously
into the open disk. Operator norm continuity of the evaluation on this
set gives equicontinuity on the closed unit ball of the disk algebra. -/
theorem compact_eval {K : Type*} [TopologicalSpace K] [CompactSpace K] (w : C(K, ℂ))
    (hw : ∀ k, ‖w k‖ < 1) (L : DiskAlgebra →L[ℂ] C(K,ℂ))
    (hL : ∀ u k, L u k = eval (w k) u) : IsCompactOperator L := by
  let U := closedBall (0 : DiskAlgebra) 1
  let S := L '' U
  have hc : Continuous (fun k => eval (w k)) := continuous_iff_continuousAt.mpr
    (fun k => (eval_hol (hw k)).continuousAt.comp w.continuous.continuousAt)
  have he : Equicontinuous (fun a : S => (a.val : K → ℂ)) := by
    intro k
    apply Metric.equicontinuousAt_iff_pair.mpr
    intro ε hε
    let V := {y | dist (eval (w y)) (eval (w k)) < ε/2}
    have hv : V ∈ 𝓝 k :=
      hc.tendsto k (ball_mem_nhds (eval (w k)) (half_pos hε))
    refine ⟨V,hv,?_⟩
    rintro x hx y hy ⟨_,a,ha,rfl⟩
    have h := (dist_triangle_right (eval (w x)) (eval (w y)) (eval (w k))).trans_lt
      ((add_lt_add (show dist (eval (w x)) (eval (w k)) < ε/2 from hx)
        (show dist (eval (w y)) (eval (w k)) < ε/2 from hy)).trans_eq (add_halves ε))
    rw [hL,hL,dist_eq_norm]
    have hh : ‖eval (w x) - eval (w y)‖ < ε :=
      lt_of_eq_of_lt (dist_eq_norm (eval (w x)) (eval (w y))).symm h
    exact ((ContinuousLinearMap.le_opNorm (eval (w x) - eval (w y)) a).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp ha))).trans_lt hh
  have ht : T2Space (UniformOnFun K ℂ {A | IsCompact A}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr
      (fun k => mem_sUnion_of_mem (mem_singleton k) isCompact_singleton))
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image L).mpr
  refine ⟨U,closedBall_mem_nhds _ one_pos,?_⟩
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {A : Set K | IsCompact A}) (F := fun u : C(K, ℂ) => (u : K → ℂ))
    (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun A _ => he.equicontinuousOn A) ?_
  intro A _ k _
  refine ⟨closedBall 0 1,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [hL]
  exact mem_closedBall_zero_iff.mpr
    ((eval_bound (hw k).le u).trans (mem_closedBall_zero_iff.mp hu))

end ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
end
