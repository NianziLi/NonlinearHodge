import ComplexFiberBundle.Geometry.HodgeVariation.MovingTangentCharts
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix



namespace DiskMotion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {κ : Type} {D : CurveDisks X ι} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

namespace Cover
variable (M : Cover D B κ)

def velocity (i : κ) (x : X) (u : B) := M.l i u * M.p i (D.e (M.index i) x)

def transfer (i j : κ) (q : B × ℂ) :=
  (q.1,D.w (M.index i) (M.index j) q.2)

theorem transfer_deriv (i j : κ) {x : X} (hi : x ∈ M.U i) (hj : x ∈ M.U j) :
    ∃ A : (B × ℂ) →L[ℂ] (B × ℂ),
      HasFDerivAt (M.transfer i j) A (0,D.e (M.index i) x) ∧
      ∀ u z, A (u,z) = (u,D.frame (M.index j) (M.index i) x * z) := by
  let y : B × ℂ := (0,D.e (M.index i) x)
  let a := ContinuousLinearMap.fst ℂ B ℂ
  let c := ContinuousLinearMap.snd ℂ B ℂ
  have ha := (D.analytic (M.index i) (M.index j) (M.incl i hi).1 (M.incl j hj).1).differentiableAt
  have ht := a.hasFDerivAt.prodMk (ha.hasFDerivAt.comp y c.hasFDerivAt)
  refine ⟨_,ht,fun u z => ?_⟩
  apply Prod.ext
  · rfl
  change fderiv ℂ (D.w (M.index i) (M.index j)) (D.e (M.index i) x) z =
    deriv (D.w (M.index i) (M.index j)) (D.e (M.index i) x) * z
  rw [← mul_one z,← smul_eq_mul,map_smul,smul_eq_mul,mul_comm,smul_eq_mul z (1:ℂ),mul_one]
  rfl

namespace Embeddings
variable {M} (T : M.Embeddings)

def changeMap (i j : κ) := T.chart j ∘ (T.chart i).symm

theorem commute (i j : κ) {x : X} (hi : x ∈ M.U i) :
    T.changeMap i j ∘ M.F i =ᶠ[𝓝 ((0:B),D.e (M.index i) x)] M.F j ∘ M.transfer i j := by
  have hm := T.point_mem i T.zero hi
  have hv : (0,D.e (M.index i) x) ∈ (T.e i).source := hm
  filter_upwards [(T.e i).open_source.mem_nhds hv] with y hy
  change T.e j ((M.coordinates j) ((M.coordinates i).symm ((T.e i).symm (M.F i y)))) =
    M.F j (M.transfer i j y)
  rw [← T.eq i,(T.e i).left_inv hy,T.eq j]
  rfl

variable [CompleteSpace B]

theorem variation (i j : κ) {x : X} (hi : x ∈ M.U i) (hj : x ∈ M.U j)
    (u : B) (z : ℂ) :
    fderiv ℂ (T.changeMap i j) (0,D.e (M.index i) x) (u,z) =
      (u,M.velocity j x u + D.frame (M.index j) (M.index i) x * (z - M.velocity i x u)) := by
  let y : B × ℂ := (0,D.e (M.index i) x)
  have hs (k : κ) (hk : x ∈ M.U k) :
      HasFDerivAt (M.F k)
        (shear (M.l k) (M.p k (D.e (M.index k) x)) : B × ℂ →L[ℝ] B × ℂ)
        (0,D.e (M.index k) x) :=
    central_derivative (M.l k) (M.smooth k _ (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)
      (show D.e (M.index k) x ∈ ball (0:ℂ) (1/4) from (M.incl k hk).2)))
  have ha : DifferentiableAt ℂ (T.changeMap i j) y := by
    have h := (T.analytic_transition i j T.zero hi hj).differentiableAt
    rw [T.formula,map_zero,zero_mul,add_zero] at h
    exact h
  have he : M.F i y = y := by simp [y,F,move]
  have hl := ha.hasFDerivAt.restrictScalars ℝ
  have hl' : HasFDerivAt (T.changeMap i j)
      ((fderiv ℂ (T.changeMap i j) y).restrictScalars ℝ) (M.F i y) := by rw [he];exact hl
  obtain ⟨A,hA,hA'⟩ := M.transfer_deriv i j hi hj
  have ht : M.transfer i j y = (0,D.e (M.index j) x) :=
    Prod.ext rfl (congrArg (D.e (M.index j)) ((D.e (M.index i)).left_inv (M.incl i hi).1))
  have hr := hs j hj
  rw [← ht] at hr
  have hq := ((hl'.comp y (hs i hi)).congr_of_eventuallyEq (T.commute i j hi).symm).unique
    (hr.comp y (hA.restrictScalars ℝ))
  have hc := congrArg (fun L : B × ℂ →L[ℝ] B × ℂ => L (u,z-M.velocity i x u)) hq
  change fderiv ℂ (T.changeMap i j) y
      (u,z-M.velocity i x u + M.velocity i x u) =
    shear (M.l j) (M.p j (D.e (M.index j) x)) (A (u,z-M.velocity i x u)) at hc
  rw [sub_add_cancel,hA'] at hc
  exact hc.trans (Prod.ext rfl (add_comm _ _))

end Embeddings
end Cover

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end


noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix



namespace DiskMotion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {κ : Type} {D : CurveDisks X ι} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

variable {J : Type} [Fintype J]
namespace LocalDirections
variable (P : LocalDirections D J)

def center (r : ι ⊕ J) := P.cover.index r

/-- The coefficients of an infinitesimal equivalence with the constant
family. The linear equation uses the actual change of coordinates. -/
structure Trivial (T : P.cover.Embeddings) (u : J → ℂ) (v : ι ⊕ J → X → ℂ) : Prop where
  hol : ∀ r x, x ∈ P.domain r →
    AnalyticAt ℂ (v r ∘ (D.e (P.center r)).symm) (D.e (P.center r) x)
  change : ∀ r s x, x ∈ P.domain r → x ∈ P.domain s →
    fderiv ℂ (T.changeMap r s) (0,D.e (P.center r) x) (u,v r x) = (u,v s x)

def discrepancy (u : J → ℂ) (v : ι ⊕ J → X → ℂ) (r : ι ⊕ J) (x : X) :=
  P.cover.velocity r x u - v r x

def select (x : X) := (P.cover.all x).choose

def field (u : J → ℂ) (v : ι ⊕ J → X → ℂ) (i : ι) (x : X) :=
  D.frame i (P.center (P.select x)) x * P.discrepancy u v (P.select x) x

variable {P} {T : P.cover.Embeddings} {u : J → ℂ} {v : ι ⊕ J → X → ℂ}

theorem center_source (r : ι ⊕ J) {x : X} (hx : x ∈ P.domain r) :
    x ∈ (D.e (P.center r)).source := (P.cover.incl r hx).1

theorem Trivial.relation (h : P.Trivial T u v) (r s : ι ⊕ J) {x : X}
    (hr : x ∈ P.domain r) (hs : x ∈ P.domain s) :
    P.discrepancy u v s x =
      D.frame (P.center s) (P.center r) x * P.discrepancy u v r x := by
  have hb := (T.variation r s hr hs u (v r x)).symm.trans (h.change r s x hr hs)
  have he : P.cover.velocity s x u +
      D.frame (P.center s) (P.center r) x * (v r x - P.cover.velocity r x u) = v s x :=
    congrArg Prod.snd hb
  unfold discrepancy
  linear_combination he

theorem Trivial.local_field (h : P.Trivial T u v) {i : ι} {r : ι ⊕ J} {x : X}
    (hi : x ∈ (D.e i).source) (hr : x ∈ P.domain r) :
    P.field u v i x = D.frame i (P.center r) x * P.discrepancy u v r x := by
  have hs : x ∈ P.domain (P.select x) := (P.cover.all x).choose_spec
  unfold field
  rw [h.relation r (P.select x) hr hs,← mul_assoc,
    D.frame_comp _ _ _ hi (center_source _ hs) (center_source _ hr)]

theorem Trivial.field_transform (h : P.Trivial T u v) {i j : ι} {x : X}
    (hi : x ∈ (D.e i).source) (hj : x ∈ (D.e j).source) :
    P.field u v i x = D.frame i j x * P.field u v j x := by
  have hs : x ∈ P.domain (P.select x) := (P.cover.all x).choose_spec
  rw [h.local_field hi hs,h.local_field hj hs,← mul_assoc,
    D.frame_comp _ _ _ hi hj (center_source _ hs)]

theorem Trivial.continuous_field (h : P.Trivial T u v) (i : ι) (x : X)
    (hi : x ∈ (D.e i).source) : ContinuousAt (P.field u v i) x := by
  obtain ⟨r,(hr : x ∈ P.domain r)⟩ := P.cover.all x
  let j := P.center r
  have hj : x ∈ (D.e j).source := center_source r hr
  have hc : ContinuousAt (D.frame i j) x :=
    (D.analytic j i hj hi).deriv.continuousAt.comp (f := D.e j) ((D.e j).continuousAt hj)
  have hp : ContinuousAt (v r) x := by
    have he := (h.hol r x hr).continuousAt.comp (f := D.e j) ((D.e j).continuousAt hj)
    apply he.congr_of_eventuallyEq
    filter_upwards [(D.e j).open_source.mem_nhds hj] with y hy
    exact congrArg (v r) ((D.e j).left_inv hy).symm
  have hz : D.e j x ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)
    (show D.e j x ∈ ball (0:ℂ) (1/4) from (P.cover.incl r hr).2)
  have hd : ContinuousAt (P.discrepancy u v r) x :=
    (continuousAt_const.mul ((P.cover.smooth r _ hz).continuousAt.comp
      (f := D.e j) ((D.e j).continuousAt hj))).sub hp
  apply (hc.mul hd).congr_of_eventuallyEq
  filter_upwards [(D.e i).open_source.mem_nhds hi,(P.cover.op r).mem_nhds hr] with y hy hy'
  exact h.local_field hy hy'

end LocalDirections

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
