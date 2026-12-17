import ComplexFiberBundle.Geometry.HodgeVariation.FramedDisks

noncomputable section
open Filter Topology Set Metric
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

namespace HolLine.Framed
variable {B : HolLine X ι} {n : ℕ}

/-- Simple poles placed on the central disk, away from every other closed disk. -/
abbrev Pole := ↥(ball (0 : ℂ) (1/8))

def part (q : Pole) (i : Index n) (z : ℂ) : ℂ :=
  if i = none then (z - q.val)⁻¹ else 0

variable (A : Framed B n) [T2Space X]

def diff (q : Pole) (i j : Index n) (z : ℂ) :=
  if i = j then 0 else part q i z - A.atlas.g i j z * part q j (A.atlas.w i j z)

theorem diff_at (q : Pole) (i j : Index n) {z : ℂ} (hz : z ∈ A.atlas.K i j) :
    A.diff q i j z = part q i z - A.atlas.g i j z * part q j (A.atlas.w i j z) := by
  by_cases he : i = j
  · subst j
    have hw : A.atlas.w i i z = z := (A.D.e i).right_inv (A.D.domain i hz.1)
    have hg : A.atlas.g i i z = 1 := B.g_self _ (A.inside i (A.left_mem hz.1))
    simp [diff,hw,hg]
  · exact ite_eq_right he

omit [T2Space X] in
theorem part_hol (q : Pole) (i j : Index n) (hne : i ≠ j) {z : ℂ} (hz : z ∈ Disk)
    (hm : (A.D.e i).symm z ∈ (A.D.d j).core 1) :
    AnalyticAt ℂ (part q i) z := by
  cases i with
  | some i =>
    unfold part
    simp only [reduceCtorEq,ite_false]
    exact analyticAt_const
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some j =>
      have hu : z ≠ q.val := by
        intro he
        apply A.away j _ hm
        refine ⟨(A.left_mem (i := none) hz).1,?_⟩
        change A.D.e none ((A.D.e none).symm z) ∈ closedBall 0 (1/8)
        rw [(A.D.e none).right_inv (A.D.domain none hz),he]
        exact ball_subset_closedBall q.property
      unfold part
      simp only [ite_true]
      exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hu)

theorem diff_hol (q : Pole) (i j : Index n) {z : ℂ} (hz : z ∈ A.atlas.K i j) :
    AnalyticAt ℂ (A.diff q i j) z := by
  by_cases h : i = j
  · unfold diff
    simp only [h,ite_true]
    exact analyticAt_const
  have hi := A.part_hol q i j h hz.1 (A.right_mem hz)
  have hj : AnalyticAt ℂ (part q j) (A.atlas.w i j z) := by
    apply A.part_hol q j i (Ne.symm h) (mem_closedBall_zero_iff.mpr (A.atlas.inner i j z hz).le)
    have he : (A.D.e j).symm (A.atlas.w i j z) = (A.D.e i).symm z :=
      (A.D.e j).left_inv hz.2.1
    rw [he]
    exact A.left_mem hz.1
  unfold diff
  simp only [ite_eq_right h]
  exact hi.sub ((A.atlas.hg i j z hz).mul (hj.comp (A.atlas.hw i j z hz)))

def cochain (q : Pole) : A.atlas.Cochains :=
  fun p => ⟨fun z => A.diff q p.1 p.2 z,
    continuous_iff_continuousAt.mpr (fun z =>
      (A.diff_hol q p.1 p.2 z.property).continuousAt.comp continuous_subtype_val.continuousAt)⟩

theorem cochain_at (q : Pole) (i j : Index n) {z : ℂ} (hz : z ∈ A.atlas.K i j) :
    A.atlas.get i j z (A.cochain q) =
      part q i z - A.atlas.g i j z * part q j (A.atlas.w i j z) := by
  rw [A.atlas.get_mem i j hz]
  exact A.diff_at q i j hz

def obstruction (q : Pole) : ↥A.atlas.cocycles := by
  refine ⟨A.cochain q,fun i j => ?_,fun i j k z hj hk => ?_⟩
  · have h : DifferentiableOn ℂ (A.diff q i j) (interior (A.atlas.K i j)) :=
      fun _ hz => (A.diff_hol _ _ _ (interior_subset hz)).differentiableAt.differentiableWithinAt
    apply h.congr
    intro z hz
    rw [A.atlas.get_mem _ _ (interior_subset hz)]
    rfl
  · obtain ⟨hjk,hw,hg⟩ := A.atlas.triple i j k z hj hk
    simp only [TrimmedAtlas.jumpMap,add_apply,sub_apply,smul_apply,smul_eq_mul,
      A.cochain_at q _ _ hj,A.cochain_at q _ _ hk,A.cochain_at q _ _ hjk,hw,← hg]
    ring

theorem obstruction_at (q : Pole) (i j : Index n) {z : ℂ} (hz : z ∈ A.atlas.K i j) :
    A.atlas.get i j z (A.obstruction q).val =
      part q i z - A.atlas.g i j z * part q j (A.atlas.w i j z) :=
  A.cochain_at q i j hz

/-- Finite-dimensionality of the first Čech cohomology gives a nontrivial
linear combination of distinct principal parts which is a coboundary. -/
theorem relation :
    ∃ (s : Finset Pole) (c : Pole → ℂ) (u : Index n → DiskAlgebra),
      (∃ q ∈ s, c q ≠ 0) ∧ A.atlas.delta u = ∑ q ∈ s, c q • A.obstruction q := by
  let R := LinearMap.range A.atlas.delta.toLinearMap
  let v := fun q => R.mkQ (A.obstruction q)
  let : Infinite Pole := (infinite_of_mem_nhds (0:ℂ)
    (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/8))).to_subtype
  let : FiniteDimensional ℂ A.atlas.H1 := A.atlas.finite_cohomology
  have hi : ¬LinearIndependent ℂ v := Module.Finite.not_linearIndependent_of_infinite v
  rw [linearIndependent_iff'] at hi
  push Not at hi
  obtain ⟨s,c,hc,q,hq,hn⟩ := hi
  have he : (∑ q ∈ s, c q • A.obstruction q) ∈ R := by
    rw [← Submodule.ker_mkQ R,LinearMap.mem_ker,map_sum]
    simp only [map_smul]
    exact hc
  obtain ⟨u,hu⟩ := he
  exact ⟨s,c,u,⟨q,hq,hn⟩,hu⟩

end HolLine.Framed
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
