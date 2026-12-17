import Mathlib
import ComplexFiberBundle.Geometry.Energy.GlobalBeltramiPairing

/-! Finite sampling for holomorphic quadratic differentials on the
actual compact curve of Lemma 6.24. No finite-dimensionality or choice
of a norm on the space of sections is assumed. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}


structure Disc (j : CurveAtlas X ι) where
  i : ι
  a : ℂ
  r : ℝ
  pos : 0 < r
  inside : closedBall a (2*r) ⊆ (j.e i).target

namespace Disc
variable (d : Disc j)

def small : Set ℂ := closedBall d.a d.r
def big : Set ℂ := closedBall d.a (2*d.r)
def inner : Set X := (j.e d.i).source ∩ j.e d.i ⁻¹' ball d.a d.r

lemma inc : d.small ⊆ d.big := closedBall_subset_closedBall (by linarith [d.pos])

lemma cover [CompactSpace X] (j : CurveAtlas X ι) :
    ∃ s : Finset (Disc j), ∀ x : X, ∃ d : s, x ∈ d.val.inner := by
  have hall : (Set.univ : Set X) ⊆ ⋃ d : Disc j, d.inner := by
    intro x _
    obtain ⟨i,hi⟩ := j.cover x
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((j.e i).open_target.mem_nhds ((j.e i).map_source hi))
    let d : Disc j := ⟨i,j.e i x,r/2,half_pos hr,by rwa [show 2 * (r/2) = r by ring]⟩
    exact mem_iUnion.mpr ⟨d,hi,show j.e i x ∈ ball (j.e i x) (r/2) from mem_ball_self (half_pos hr)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover Disc.inner
    (fun d => (j.e d.i).isOpen_inter_preimage isOpen_ball) hall
  refine ⟨s,fun x => ?_⟩
  obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨d,hd⟩,hx⟩

private lemma cont_jac (i k : ι) :
    ContinuousOn (j.jac i k) ((j.e i).source ∩ (j.e k).source) := by
  let D := (j.e i).target ∩ (j.e i).symm ⁻¹' (j.e k).source
  have hD : IsOpen D := (j.e i).symm.isOpen_inter_preimage (j.e k).open_source
  have hd : DifferentiableOn ℂ (fun z => j.e k ((j.e i).symm z)) D := by
    intro z hz
    have h := j.compatible i k _ ((j.e i).map_target hz.1) hz.2
    rw [(j.e i).right_inv hz.1] at h
    exact h.differentiableWithinAt
  apply (hd.deriv hD).continuousOn.comp ((j.e i).continuousOn.mono inter_subset_left)
  intro x hx
  exact ⟨(j.e i).map_source hx.1,by
    change (j.e i).symm (j.e i x) ∈ (j.e k).source
    rw [(j.e i).left_inv hx.1]
    exact hx.2⟩

private lemma overlap_bound [T2Space X] (b : Disc j) :
    ∃ C : ℝ, ∀ x ∈ d.inner, x ∈ (j.e b.i).source → j.e b.i x ∈ b.big →
      ‖(j.jac b.i d.i x)^2‖ ≤ C := by
  let S := (j.e b.i).symm '' b.big ∩ (j.e d.i).symm '' d.small
  have hc : IsCompact S :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((j.e b.i).symm.continuousOn.mono b.inside)).inter
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((j.e d.i).symm.continuousOn.mono (d.inc.trans d.inside)))
  have hs : S ⊆ (j.e b.i).source ∩ (j.e d.i).source := by
    rintro x ⟨⟨z,hz,rfl⟩,⟨w,hw,he⟩⟩
    exact ⟨(j.e b.i).map_target (b.inside hz),he ▸ (j.e d.i).map_target (d.inside (d.inc hw))⟩
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (((cont_jac (j:=j) b.i d.i).mono hs).pow 2)
  exact ⟨C,fun x hx hg hb => hC x ⟨⟨_,hb,(j.e b.i).left_inv hg⟩,
    ⟨_,ball_subset_closedBall hx.2,(j.e d.i).left_inv hx.1⟩⟩⟩

variable {s : Finset (Disc j)}

def Bound (s : Finset (Disc j)) (Q : quadratic j) (M : ℝ) :=
  ∀ b : s, ∀ z ∈ b.val.small, ‖Q.val b.val.i z‖ ≤ M

lemma larger_bound [T2Space X] (hs : ∀ x : X, ∃ b : s, x ∈ b.val.inner) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : quadratic j) (M : ℝ), 0 ≤ M → Bound s Q M →
      ∀ z ∈ d.big, ‖Q.val d.i z‖ ≤ C * M := by
  choose c hc using fun b : s => b.val.overlap_bound d
  obtain ⟨B,hB⟩ := Finite.exists_le c
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro Q M hM hq z hz
  let x := (j.e d.i).symm z
  have hx : x ∈ (j.e d.i).source := (j.e d.i).map_target (d.inside hz)
  have he : j.e d.i x = z := (j.e d.i).right_inv (d.inside hz)
  obtain ⟨b,hb⟩ := hs x
  rw [← he,Q.property.2.2 d.i b.val.i x hx hb.1,norm_mul]
  exact mul_le_mul ((hc b x hb hx (he.symm ▸ hz)).trans
    ((hB b).trans (le_max_left _ _))) (hq b _ (ball_subset_closedBall hb.2))
    (norm_nonneg _) ((le_max_right B 1).trans' zero_le_one)

lemma sample [T2Space X] (hs : ∀ x : X, ∃ b : s, x ∈ b.val.inner) :
    ∃ t : Finset ℂ, ∀ (Q : quadratic j) (M : ℝ), 0 ≤ M → Bound s Q M →
      (∀ z ∈ t, Q.val d.i z = 0) → ∀ z ∈ d.small, ‖Q.val d.i z‖ ≤ M / 2 := by
  obtain ⟨C,hC,hb⟩ := d.larger_bound hs
  obtain ⟨t,ht,hfin,ht'⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall d.a d.r).totallyBounded (d.r / (2*C))
    (by have := d.pos; positivity)
  refine ⟨hfin.toFinset,?_⟩
  intro Q M hM hq hz z hzs
  obtain ⟨y,hy,hdist⟩ := mem_iUnion₂.mp (ht' hzs)
  have hdiff : DifferentiableOn ℂ (Q.val d.i) d.big :=
    fun w hw => (Q.property.2.1 _ _ (d.inside hw)).differentiableWithinAt
  have hbound (w : ℂ) (hw : w ∈ d.small) :
      ‖deriv (Q.val d.i) w‖ ≤ C * M / d.r := by
    have hw' : closedBall w d.r ⊆ d.big :=
      closedBall_subset_closedBall' (by linarith [Metric.mem_closedBall.mp hw])
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le d.pos
      (hdiff.diffContOnCl_ball hw')
    exact fun u hu => hb Q M hM hq u (hw' (sphere_subset_closedBall hu))
  have hin := (convex_closedBall d.a d.r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => Q.property.2.1 d.i w (d.inside (d.inc hw))) hbound (ht hy) hzs
  rw [hz y (hfin.mem_toFinset.mpr hy),sub_zero] at hin
  rw [Metric.mem_ball,dist_eq_norm] at hdist
  have hr := d.pos
  refine hin.trans ((mul_le_mul_of_nonneg_left hdist.le (by positivity)).trans_eq ?_)
  field_simp


lemma max_bound (s : Finset (Disc j)) (Q : quadratic j) :
    ∃ M : ℝ, 0 ≤ M ∧ Bound s Q M ∧
      (M = 0 ∨ ∃ d : s, ∃ z ∈ d.val.small, ‖Q.val d.val.i z‖ = M) := by
  let K := ⋃ d : s, (fun z => ‖Q.val d.val.i z‖) '' d.val.small
  have hc : IsCompact K := by
    apply isCompact_iUnion
    intro d
    apply (isCompact_closedBall _ _).image_of_continuousOn
    apply ContinuousOn.norm
    exact fun z hz => (Q.property.2.1 _ _
      (d.val.inside (d.val.inc hz))).continuousAt.continuousWithinAt
  obtain ⟨M,hM,hm⟩ := (hc.insert 0).exists_isMaxOn
    (Set.insert_nonempty _ _) (continuousOn_id (α:=ℝ))
  refine ⟨M,hm (mem_insert _ _),fun d z hz => hm
    (mem_insert_of_mem _ (mem_iUnion.mpr ⟨d,_,hz,rfl⟩)),?_⟩
  exact (mem_insert_iff.mp hM).imp_right mem_iUnion.mp

/-- Sample finitely many values on each of a finite system of coordinate
discs. Cauchy's estimate makes the sampling map injective. -/
theorem quadratic_finite [CompactSpace X] [T2Space X] (j : CurveAtlas X ι) :
    FiniteDimensional ℂ ↥(quadratic j) := by
  classical
  obtain ⟨s,hs⟩ := cover j
  choose t ht using fun d : s => d.val.sample hs
  let S := Σ d : s, ↥(t d)
  let E : (quadratic j) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun Q p => Q.val p.1.val.i p.2.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective E
  intro Q R he
  apply sub_eq_zero.mp
  let T := Q - R
  have hT : E T = 0 := by rw [show T = Q-R from rfl,map_sub,he,sub_self]
  obtain ⟨M,hM,hb,hm⟩ := max_bound s T
  have hzero : M = 0 := by
    rcases hm with h | ⟨d,z,hz,heq⟩
    · exact h
    have hp := ht d T M hM hb (fun x hx => congrFun hT ⟨d,x,hx⟩) z hz
    linarith
  apply Subtype.ext
  funext i z
  change T.val i z = 0
  by_cases hz : z ∈ (j.e i).target
  · let x := (j.e i).symm z
    obtain ⟨d,hd⟩ := hs x
    have hv := hb d _ (ball_subset_closedBall hd.2)
    rw [hzero,norm_le_zero_iff] at hv
    have he' := T.property.2.2 i d.val.i x ((j.e i).map_target hz) hd.1
    rw [show j.e i x = z from (j.e i).right_inv hz,hv,mul_zero] at he'
    exact he'
  · exact T.property.1 _ _ hz

end Disc

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
