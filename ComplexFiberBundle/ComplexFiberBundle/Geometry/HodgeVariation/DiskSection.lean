import ComplexFiberBundle.Geometry.HodgeVariation.PoleObstruction

noncomputable section
open Filter Topology Set Metric
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

namespace HolLine.Framed
variable {B : HolLine X ι} {n : ℕ}

variable [T2Space X] {A : Framed B n}

structure Data (A : Framed B n) where
  s : Finset Pole
  c : Pole → ℂ
  u : Index n → DiskAlgebra
  active : ∃ q ∈ s, c q ≠ 0
  correction : A.atlas.delta u = ∑ q ∈ s, c q • A.obstruction q

namespace Data
variable (M : Data A)

def value (i : Index n) (z : ℂ) : ℂ :=
  (∑ q ∈ M.s, M.c q * part q i z) - eval z (M.u i)

theorem glue (i j : Index n) {z : ℂ} (hz : z ∈ A.atlas.K i j) :
    M.value i z = A.atlas.g i j z * M.value j (A.atlas.w i j z) := by
  have he := congrArg (fun a : ↥A.atlas.cocycles => A.atlas.get i j z a.val) M.correction
  change A.atlas.get i j z (A.atlas.coboundary M.u) =
    A.atlas.get i j z (∑ q ∈ M.s, M.c q • A.obstruction q).val at he
  rw [A.atlas.formula M.u i j hz] at he
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,smul_eq_mul,
    A.obstruction_at _ _ _ hz,mul_sub,Finset.sum_sub_distrib] at he
  have hq : (∑ q ∈ M.s, M.c q * (A.atlas.g i j z * part q j (A.atlas.w i j z))) =
      A.atlas.g i j z * ∑ q ∈ M.s, M.c q * part q j (A.atlas.w i j z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
  rw [hq] at he
  unfold value
  rw [mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp he.symm

def patch (x : X) := (A.D.cover x).choose

def frameno (A : Framed B n) (x : X) := A.b (patch (A := A) x)

def f (i : ι) (x : X) :=
  B.g i (frameno A x) x * M.value (patch (A := A) x) (A.D.e (patch (A := A) x) x)

omit [T2Space X] in
theorem patch_mem (A : Framed B n) (x : X) :
    x ∈ (A.D.d (patch (A := A) x)).inner (1/4) := (A.D.cover x).choose_spec

omit [T2Space X] in
theorem in_triv (A : Framed B n) {x : X} {j : Index n}
    (hx : x ∈ (A.D.d j).inner (1/4)) : x ∈ B.U (A.b j) :=
  A.inside j ⟨hx.1,ball_subset_closedBall
    (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hx.2)⟩

theorem law (i j : ι) (x : X) (hi : x ∈ B.U i) (hj : x ∈ B.U j) :
    M.f i x = B.g i j x * M.f j x := by
  have hk : x ∈ B.U (frameno A x) := in_triv A (patch_mem A x)
  rw [f,f,← mul_assoc,B.cocycle i j _ x hi hj hk]

theorem local_value (i : ι) {j : Index n} {x : X} (hi : x ∈ B.U i)
    (hj : x ∈ (A.D.d j).inner (1/4)) :
    M.f i x = B.g i (A.b j) x * M.value j (A.D.e j x) := by
  let k := patch (A := A) x
  have hk : x ∈ (A.D.d k).inner (1/4) := patch_mem A x
  have hm : A.D.e k x ∈ A.D.overlap k j := by
    refine ⟨ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hk.2),?_⟩
    change (A.D.e k).symm (A.D.e k x) ∈ (A.D.d j).core (3/4)
    rw [(A.D.e k).left_inv hk.1]
    exact ⟨hj.1,ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 3/4) hj.2)⟩
  have he := M.glue k j hm
  change M.value k (A.D.e k x) =
    B.g (A.b k) (A.b j) ((A.D.e k).symm (A.D.e k x)) *
      M.value j (A.D.e j ((A.D.e k).symm (A.D.e k x))) at he
  rw [(A.D.e k).left_inv hk.1] at he
  change B.g i (A.b k) x * M.value k (A.D.e k x) = _
  rw [he,← mul_assoc,B.cocycle i _ _ x hi (in_triv A hk) (in_triv A hj)]

theorem regular_sum (s : Finset Pole) {z : ℂ} (hz : ∀ q ∈ s, z ≠ q.val) :
    AnalyticAt ℂ (fun t => ∑ q ∈ s, M.c q * (t - q.val)⁻¹) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (hz a (Finset.mem_insert_self _ _))))).add
      (ih (fun q hq => hz q (Finset.mem_insert_of_mem hq)))

theorem split_at {q : Pole} (hq : q ∈ M.s) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a q.val ∧
      ∀ w, M.value none w = M.c q * (w - q.val)⁻¹ + a w := by
  classical
  have he : ∀ j ∈ M.s.erase q, q.val ≠ j.val :=
    fun j hj h => (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
  have hd : q.val ∈ ball (0 : ℂ) 1 :=
    ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1) q.property
  refine ⟨_, (M.regular_sum _ he).sub ((disk_hol (M.u none)).analyticAt
    (isOpen_ball.mem_nhds hd)), ?_⟩
  intro w
  simp only [value,part,ite_true]
  rw [← M.s.add_sum_erase (fun j => M.c j * (w-j.val)⁻¹) hq]
  simp only [Pi.sub_apply,add_sub_assoc]

theorem analytic_or_pole (i : Index n) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    AnalyticAt ℂ (M.value i) z ∨
      (i = none ∧ ∃ q ∈ M.s, z = q.val ∧ M.c q ≠ 0) := by
  have hd := (disk_hol (M.u i)).analyticAt (isOpen_ball.mem_nhds hz)
  cases i with
  | some i =>
    left
    unfold value
    simp only [part,reduceCtorEq,ite_false,mul_zero,Finset.sum_const_zero,zero_sub]
    exact hd.neg
  | none =>
    by_cases h : ∀ q ∈ M.s, z ≠ q.val
    · left
      unfold value
      simp only [part,ite_true]
      exact (M.regular_sum M.s h).sub hd
    push Not at h
    obtain ⟨q,hq,rfl⟩ := h
    by_cases hc : M.c q = 0
    · left
      obtain ⟨a,ha,he⟩ := M.split_at hq
      rw [show M.value none = a from funext fun t => by rw [he,hc,zero_mul,zero_add]]
      exact ha
    exact Or.inr ⟨rfl,q,hq,rfl,hc⟩

end Data
end HolLine.Framed
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
