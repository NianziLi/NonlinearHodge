import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGlobal

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


private theorem extend_at {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : U} {s : Set U} {f : U → V}
    (hf : DifferentiableWithinAt ℝ f s x) :
    ∃ g : U → V, DifferentiableAt ℝ g x ∧ EqOn g f s := by
  classical
  let d := fderivWithin ℝ f s x
  let a := fun z => d z + (f x - d x)
  let g := s.piecewise f a
  have hg : EqOn g f s := fun z hz => by simp [g,hz]
  have ha : a x = f x := by simp [a]
  have hx : g x = f x := by
    by_cases hm : x ∈ s
    · exact hg hm
    · simp [g,hm,ha]
  have hs : HasFDerivWithinAt g d s x := hf.hasFDerivWithinAt.congr hg hx
  have ht : HasFDerivWithinAt g d sᶜ x := by
    have h : HasFDerivAt a d x := d.hasFDerivAt.add_const _
    apply h.hasFDerivWithinAt.congr _ (hx.trans ha.symm)
    intro z hz
    simp [g,show z ∉ s from hz]
  have h := hs.union ht
  rw [union_compl_self,hasFDerivWithinAt_univ] at h
  exact ⟨g,h.differentiableAt,hg⟩

/-- Fixed-fiber coordinate domain in the exact quotient chart. -/
def slice (B : QuotientChart L (curveCoordinates A)) (s : S) : Set (Coord B.D.dim) :=
  {z | ∃ t : B.D.Pts, t.val = z ∧ (B.c t).1 = s}

def WithinFiber (H : D ≃ SmoothPart L (curveCoordinates A)) (plots : Plots D) : Prop :=
  ∀ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts), H (C.c x) = chartPoint B y →
      ∃ r : Coord B.D.dim → Coord C.D.dim,
        DifferentiableWithinAt ℝ r (slice B (B.c y).1) y.val ∧
        InverseOnFiber H C B (B.c y).1 y r

theorem fixed_of_within (H : D ≃ SmoothPart L (curveCoordinates A))
    (h : WithinFiber H plots) : Fixed H plots := by
  intro C B x y hxy
  obtain ⟨r,hr,he⟩ := h C B x y hxy
  obtain ⟨g,hg,eq⟩ := extend_at hr
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with t ht
  intro hπ
  rw [eq (show t.val ∈ slice B (B.c y).1 from ⟨t,rfl,hπ⟩)]
  exact ht hπ


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
