import ComplexFiberBundle.Geometry.HodgeVariation.DiskRefinement
import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticDiskTrialData

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {Λ : Type*} {D : CurveDisks X ι}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {Y : Type*} [TopologicalSpace Y]

/-- Relative coordinates near the middle fiber. On each disk the middle
coordinate agrees with the given coordinate on the radius-two open disk. -/
structure DiskFamily (D : CurveDisks X ι) (A : Type*) [NormedAddCommGroup A]
    [NormedSpace ℂ A] (Y : Type*) [TopologicalSpace Y] where
  p : Y → A
  m : X → Y
  E : ι → OpenPartialHomeomorph Y (A × ℂ)
  mem : ∀ i x, x ∈ (D.d i).inner 2 → m x ∈ (E i).source
  center : ∀ i x, x ∈ (D.d i).inner 2 → E i (m x) = (0,D.e i x)
  fst : ∀ i y, y ∈ (E i).source → (E i y).1 = p y
  hol : ∀ i j x, x ∈ (D.d i).inner 2 → x ∈ (D.d j).inner 2 →
    AnalyticAt ℂ (E j ∘ (E i).symm) (0,D.e i x)

namespace DiskFamily

variable (L : DiskFamily D A Y)

def trans (i j : ι) : A × ℂ → ℂ := Prod.snd ∘ L.E j ∘ (L.E i).symm

theorem trans_analytic (i j : ι) {x : X}
    (hi : x ∈ (D.d i).inner 2) (hj : x ∈ (D.d j).inner 2) :
    AnalyticAt ℂ (L.trans i j) (0,D.e i x) :=
  analyticAt_snd.comp (L.hol i j x hi hj)

theorem trans_zero (i j : ι) {x : X}
    (hi : x ∈ (D.d i).inner 2) (hj : x ∈ (D.d j).inner 2) :
    L.trans i j (0,D.e i x) = D.e j x := by
  unfold trans
  rw [← L.center i x hi,Function.comp_apply,Function.comp_apply,
    (L.E i).left_inv (L.mem i x hi),L.center j x hj]

theorem trans_triple (i j k : ι) {x : X}
    (hi : x ∈ (D.d i).inner 2) (hj : x ∈ (D.d j).inner 2) :
    ∀ᶠ p in 𝓝 ((0:A),D.e i x), L.trans j k (p.1,L.trans i j p) = L.trans i k p := by
  rw [← L.center i x hi]
  have hs := L.mem i x hi
  have hm : (L.E j).source ∈ 𝓝 ((L.E i).symm (L.E i (L.m x))) := by
    rw [(L.E i).left_inv hs]
    exact (L.E j).open_source.mem_nhds (L.mem j x hj)
  filter_upwards [(L.E i).open_target.mem_nhds ((L.E i).map_source hs),
    ((L.E i).continuousAt_symm ((L.E i).map_source hs)).preimage_mem_nhds hm] with p hp hq
  have he : (p.1,L.trans i j p) = L.E j ((L.E i).symm p) := by
    refine Prod.ext ?_ rfl
    change p.1 = (L.E j ((L.E i).symm p)).1
    rw [L.fst j _ hq,← L.fst i _ ((L.E i).map_target hp),(L.E i).right_inv hp]
  rw [he]
  change (L.E k ((L.E j).symm (L.E j ((L.E i).symm p)))).2 = _
  rw [(L.E j).left_inv hq]
  rfl

theorem trans_vertical (i j : ι) {x : X}
    (hi : x ∈ (D.d i).inner 2) (hj : x ∈ (D.d j).inner 2) :
    fderiv ℂ (L.trans i j) (0,D.e i x) (0,1) = D.frame j i x := by
  have hm : (D.d i).inner 2 ∩ (D.d j).inner 2 ∈ 𝓝 ((D.e i).symm (D.e i x)) := by
    rw [(D.e i).left_inv hi.1]
    exact (((D.d i).open_inner _).inter ((D.d j).open_inner _)).mem_nhds ⟨hi,hj⟩
  have he : (fun z => L.trans i j (0,z)) =ᶠ[𝓝 (D.e i x)] D.w i j := by
    have ht := (D.e i).map_source hi.1
    filter_upwards [(D.e i).open_target.mem_nhds ht,
      ((D.e i).continuousAt_symm ht).preimage_mem_nhds hm] with z hz h
    have h' := L.trans_zero i j h.1 h.2
    rwa [(D.e i).right_inv hz] at h'
  let a : ℂ →L[ℂ] A × ℂ := ContinuousLinearMap.inr ℂ A ℂ
  have hd := (L.trans_analytic i j hi hj).differentiableAt.hasFDerivAt
  have hc := hd.comp (D.e i x) a.hasFDerivAt
  exact hc.hasDerivAt.deriv.symm.trans he.deriv_eq

theorem inner_pair (D : CurveDisks X ι) (i j : ι) {z : ℂ} (h : z ∈ D.overlap i j) :
    (D.e i).symm z ∈ (D.d i).inner 2 ∧ (D.e i).symm z ∈ (D.d j).inner 2 := by
  have ht := D.domain i h.1
  refine ⟨⟨(D.e i).map_target ht,?_⟩,h.2.1,
    closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 2) h.2.2⟩
  change D.e i ((D.e i).symm z) ∈ ball 0 2
  rw [(D.e i).right_inv ht]
  exact closedBall_subset_ball (by norm_num : (1:ℝ) < 2) h.1

variable [Fintype ι] [T2Space X]

theorem trial : D.tangentAtlas.Trial L.trans := by
  constructor
  · intro i j z hz
    obtain ⟨hi,hj⟩ := inner_pair D i j hz
    have h := And.intro (L.trans_analytic i j hi hj) (L.trans_zero i j hi hj)
    rwa [(D.e i).right_inv (D.domain i hz.1)] at h
  · intro i j k z hz _
    obtain ⟨hi,hj⟩ := inner_pair D i j hz
    have h := L.trans_triple i j k hi hj
    rw [(D.e i).right_inv (D.domain i hz.1)] at h
    exact ((continuous_id.prodMk (continuous_const (y := z))).continuousAt
      (x := (0:A))).eventually h

theorem model {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (N : DiskFamily D B Y) : D.tangentAtlas.Model (fun i j => N.trans j i) := by
  constructor
  · intro i j z hz
    obtain ⟨hi,hj⟩ := inner_pair D i j hz
    exact ⟨N.trans_analytic j i hj hi,
      (N.trans_zero j i hj hi).trans ((D.e i).right_inv (D.domain i hz.1)),
      N.trans_vertical j i hj hi⟩
  · intro i j k z hj hk
    exact N.trans_triple k j i (inner_pair D i k hk).2 (inner_pair D i j hj).2

end DiskFamily
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
