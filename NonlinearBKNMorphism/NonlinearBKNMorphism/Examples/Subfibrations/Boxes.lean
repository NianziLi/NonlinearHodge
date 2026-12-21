import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import NonlinearBKNMorphism.Examples.Subfibrations.SignLocal

/-!
# Rectangles in the sheared coordinates

Membership in an axis-aligned box is tested by four affine graphs.
Their horizontal arguments are those of the chosen shear.
-/

open Set Filter Topology
noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

structure OpenRect where
  center : Plane
  radius : ℝ
  pos : 0 < radius

namespace OpenRect

variable (W : OpenRect)

def area : Set Plane := Metric.ball W.center W.radius

theorem center_mem : W.center ∈ W.area := Metric.mem_ball_self W.pos

theorem open_area : IsOpen W.area := Metric.isOpen_ball

/-- Bottom, top, left and right edges in sheared coordinates. -/
def lines (r : ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  ![W.center.2 - W.radius, W.center.2 + W.radius,
    (W.center.1 - W.radius - x) / r, (W.center.1 + W.radius - x) / r] i

theorem lines_analytic (r : ℝ) (i : Fin 4) (x : ℝ) : AnalyticAt ℝ (W.lines r i) x := by
  have h (b : ℝ) : AnalyticAt ℝ (fun t : ℝ => (b - t) / r) x := by
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.sub analyticAt_id).mul analyticAt_const
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact h _
  · exact h _

theorem mem_iff {r : ℝ} (hr : 0 < r) (p : Plane) :
    turn r p ∈ W.area ↔ W.lines r 0 p.1 < p.2 ∧ p.2 < W.lines r 1 p.1 ∧
      W.lines r 2 p.1 < p.2 ∧ p.2 < W.lines r 3 p.1 := by
  rw [area,Metric.mem_ball,turn_eval,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
  change ((-W.radius < p.1 + r * p.2 - W.center.1 ∧ p.1 + r * p.2 - W.center.1 < W.radius) ∧
      -W.radius < p.2 - W.center.2 ∧ p.2 - W.center.2 < W.radius) ↔
    W.center.2 - W.radius < p.2 ∧ p.2 < W.center.2 + W.radius ∧
      (W.center.1 - W.radius - p.1) / r < p.2 ∧ p.2 < (W.center.1 + W.radius - p.1) / r
  rw [div_lt_iff₀ hr, lt_div_iff₀ hr,mul_comm p.2 r]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end OpenRect

def SameSide {ι : Type*} (g : ι → ℝ → ℝ) (p q : Plane) : Prop :=
  (∀ i, p.2 < g i p.1 ↔ q.2 < g i q.1) ∧ (∀ i, g i p.1 < p.2 ↔ g i q.1 < q.2)

theorem OpenRect.same {r : ℝ} (hr : 0 < r) {p q : Plane} {W : OpenRect}
    (h : SameSide (W.lines r) p q) : turn r p ∈ W.area ↔ turn r q ∈ W.area := by
  rw [W.mem_iff hr,W.mem_iff hr,h.2 0,h.1 1,h.2 2,h.1 3]

end NonlinearBKNMorphism.Subexamples.MultiSection
