import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonMarkedGerm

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


variable {s t : S} (N : MarkedNeighborhood A s)

/-- Actual flat class of a smooth point in the fixed de Rham fiber. -/
def flatValue (x : FiberSpace L (curveCoordinates A) s) :
    FlatClass (LieCharts.ofComplex e L) (CurveFiber f s) :=
  x.property ▸ transportClass x.val.val.2

theorem reads_value (x : FiberSpace L (curveCoordinates A) s) : Reads x (flatValue x) := by
  rcases x with ⟨⟨⟨u,q⟩,h⟩,hu⟩
  change u = s at hu
  subst s
  rfl

theorem flatValue_injective :
    Function.Injective (flatValue (f := f) (L := L) (A := A) (s := s)) := by
  intro x y h
  have hx := reads_value x
  rw [h] at hx
  exact hx.unique (reads_value y)

theorem flatProduct_value (u : ↥N.domain)
    (x : FiberSpace L (curveCoordinates A) u.val) :
    flatValue ((flatProduct N L).τ
      ⟨x.val,show x.val.val.1 ∈ N.domain by rw [x.property];exact u.property⟩).2 =
      pullClass (LieCharts.ofComplex e L) (N.marking.between ⟨s,N.mem⟩ u) (flatValue x) := by
  rcases u with ⟨t,ht⟩
  rcases x with ⟨⟨⟨v,q⟩,hv⟩,he⟩
  change v = t at he
  subst t
  let z : Part L A N.domain := ⟨⟨⟨v,q⟩,hv⟩,ht⟩
  have h := reads_value ((flatProduct N L).τ z).2
  have h' := flatProduct_reads N z
  exact eq_of_heq (Sigma.mk.inj (h.symm.trans h')).2

/-- Sending the universal character back to the curve by the actual
marked curve isomorphism agrees with the de Rham product from the
radial marking, even when the two surface maps only agree up to isotopy. -/
theorem marked_naturality [LocallyPathConnectedSpace (CurveFiber f s)] (u : ↥N.domain)
    (a : CurveFiber f s ≃ₜ CurveFiber f u.val)
    (ha : (⟨N.marking.between ⟨s,N.mem⟩ u,(N.marking.between ⟨s,N.mem⟩ u).continuous⟩ :
        C(CurveFiber f s,CurveFiber f u.val)).Homotopic ⟨a,a.continuous⟩)
    (x : FiberSpace L (curveCoordinates A) u.val)
    (y : FiberSpace L (curveCoordinates A) s) :
    ((flatProduct N L).τ
      ⟨x.val,show x.val.val.1 ∈ N.domain by rw [x.property];exact u.property⟩).2 = y ↔
    flatValue x = pullClass (LieCharts.ofComplex e L) a.symm (flatValue y) := by
  obtain ⟨H⟩ := ha
  constructor
  · rintro rfl
    rw [flatProduct_value N u x,GermContinuation.homotopic_pull H]
    exact (pullClass_cancel _ a a.symm a.apply_symm_apply _).symm
  · intro h
    apply flatValue_injective
    rw [flatProduct_value N u x,h,GermContinuation.recover_marked H]


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
