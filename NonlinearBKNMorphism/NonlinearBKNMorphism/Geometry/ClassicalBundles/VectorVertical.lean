import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorTotal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The vertical identification in the total space of a smooth vector bundle

Compute the derivative of the actual projection in preferred charts.
A straight complex line in one fiber gives the intrinsic vertical
identification. Its derivative in every linear frame is computed below.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Atlas

set_option maxHeartbeats 450000

variable {B S V ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : Atlas B S V ι) {s : S} {i j : ι}

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

local notation "IB" => 𝓘(ℝ,B)
local notation "IX" => 𝓘(ℝ,B × V)

theorem proj_smooth : ContMDiff IX IB ∞ A.proj := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_proj A.realBundle.Fiber

/-- Differential of the actual projection, in the real tangent models. -/
def dProj (s : S) (v : V) : (B × V) →L[ℝ] B :=
  mfderiv IX IB A.proj (A.point s v)

theorem dProj_eq (s : S) (v : V) : A.dProj s v = ContinuousLinearMap.fst ℝ B V := by
  let e := chartAt (B × V) (A.point s v)
  let d := chartAt B s
  have hx : A.point s v ∈ e.source := mem_chart_source _ _
  have hs : s ∈ d.source := mem_chart_source _ _
  have ht : (chartAt B s s,v) ∈ e.target := by
    simpa only [e,A.chart_center] using e.map_source hx
  have h : d ∘ A.proj ∘ e.symm =ᶠ[𝓝 (chartAt B s s,v)]
      (ContinuousLinearMap.fst ℝ B V : (B × V) → B) := by
    have hd : (chartAt B s s,v).1 ∈ d.target := d.map_source hs
    filter_upwards [e.open_target.eventually_mem ht,
      continuous_fst.continuousAt.eventually (d.open_target.eventually_mem hd)] with y hy dy
    change chartAt B s (A.proj (e.symm y)) = y.1
    rw [A.chart_proj s v y hy]
    exact d.right_inv dy
  unfold dProj mfderiv
  rw [ite_eq_left ((A.proj_smooth _).mdifferentiableAt (by simp))]
  change fderivWithin ℝ (d ∘ A.proj ∘ e.symm) (Set.range (id : B × V → B × V))
    (chartAt (B × V) (A.point s v) (A.point s v)) = _
  rw [Set.range_id,fderivWithin_univ,A.chart_center,h.fderiv_eq,
    (ContinuousLinearMap.fst ℝ B V).hasFDerivAt.fderiv]

variable [NormedSpace ℂ B]

/-- The real kernel viewed as a complex vector space via the fiber
coordinates of the preferred frame. -/
def Vertical (s : S) (v : V) : Submodule ℂ (B × V) where
  carrier := {r | A.dProj s v r = 0}
  zero_mem' := map_zero _
  add_mem' := by
    intro r t hr ht
    exact (map_add (A.dProj s v) r t).trans (by rw [hr,ht,add_zero])
  smul_mem' := by
    intro c r hr
    change A.dProj s v r = 0 at hr
    change A.dProj s v (c • r) = 0
    rw [A.dProj_eq] at hr ⊢
    exact (congrArg (c • ·) hr).trans (smul_zero c)

/-- The canonical complex identification of the fiber with its vertical tangent. -/
def iota (s : S) (v : V) : V ≃ₗ[ℂ] A.Vertical s v where
  toFun w := ⟨(0,w),by
    change A.dProj s v (0,w) = 0
    rw [A.dProj_eq]
    rfl⟩
  invFun r := r.val.2
  left_inv _ := rfl
  right_inv r := by
    apply Subtype.ext
    apply Prod.ext
    · have h : A.dProj s v r.val = 0 := r.property
      rw [A.dProj_eq] at h
      exact h.symm
    · rfl
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

theorem iota_apply (s : S) (v w : V) : (A.iota s v w).val = (0,w) := rfl

/-- The intrinsic straight line in a fiber differentiates to the
vertical identification in the actual preferred chart. -/
theorem iota_line (s : S) (v w : V) :
    HasDerivAt (fun t : ℂ => chartAt (B × V) (A.point s v) (A.point s (v + t • w)))
      (A.iota s v w).val 0 := by
  simp only [A.chart_center,A.iota_apply]
  have h : HasDerivAt (fun t : ℂ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const w).const_add v
  exact (hasDerivAt_const (0 : ℂ) (chartAt B s s)).prodMk h

omit [NormedSpace ℂ B] in
/-- The fiber components of the same curve in any frame. -/
theorem line_in_frame (hi : s ∈ A.baseSet i) (v w : V) :
    HasDerivAt (fun t : ℂ =>
      (A.realBundle.localTriv i (A.point s (v + t • A.unframe i s w))).2) w 0 := by
  change HasDerivAt (fun t : ℂ => A.frame i s (v + t • A.unframe i s w)) w 0
  simp only [map_add,map_smul,A.frame_unframe hi]
  simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const w).const_add (A.frame i s v)

end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
