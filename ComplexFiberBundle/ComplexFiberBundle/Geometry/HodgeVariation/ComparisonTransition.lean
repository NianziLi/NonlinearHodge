import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonNaturality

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



variable {s t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (L : ComplexLieChart e)

/-- The fiber coordinate of the normalized de Rham marking. -/
def fiberCoordinate (u : ↥N.domain) :
    FiberSpace L (curveCoordinates A) u.val ≃ FiberSpace L (curveCoordinates A) s := by
  let T := flatProduct N L
  let i : FiberSpace L (curveCoordinates A) u.val → Part L A N.domain :=
    fun y => ⟨y.val,by rw [y.property];exact u.property⟩
  refine ⟨fun y => (T.τ (i y)).2,fun z => ⟨(T.τ.symm (u,z)).val,?_⟩,?_,?_⟩
  · exact (T.base_eq (T.τ.symm (u,z))).symm.trans
      (congrArg (fun p => p.1.val) (T.τ.apply_symm_apply (u,z)))
  · intro y
    have h : u = (T.τ (i y)).1 := Subtype.ext (y.property.symm.trans (T.base_eq (i y)).symm)
    apply Subtype.ext
    change (T.τ.symm (u,(T.τ (i y)).2)).val = (i y).val
    exact congrArg Subtype.val
      ((congrArg (fun z => T.τ.symm (z,(T.τ (i y)).2)) h).trans (T.τ.symm_apply_apply _))
  · intro z
    exact congrArg Prod.snd (T.τ.apply_symm_apply (u,z))

theorem fiberCoordinate_hol (u : ↥N.domain) (P : Parameter)
    (q : P.Pts → FiberSpace L (curveCoordinates A) u.val)
    (hq : ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val)) :
    ChartPlot (Classifying L (curveCoordinates A)) P
      (fun z => (fiberCoordinate N L u (q z)).val.val) :=
  ((flatProduct N L).forward P
    (fun z => ⟨(q z).val,show (q z).val.val.1 ∈ N.domain by
      rw [(q z).property];exact u.property⟩) hq).2

theorem fiberCoordinate_inv_hol (u : ↥N.domain) (P : Parameter)
    (q : P.Pts → FiberSpace L (curveCoordinates A) s)
    (hq : ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val)) :
    ChartPlot (Classifying L (curveCoordinates A)) P
      (fun z => ((fiberCoordinate N L u).symm (q z)).val.val) :=
  (flatProduct N L).inverse P (fun _ => u) q (BasePlot.const A P u.val) hq

def fiberChange (a : ↥(N.domain ∩ M.domain)) :
    FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t :=
  (fiberCoordinate N L ⟨a.val,a.property.1⟩).symm.trans
    (fiberCoordinate M L ⟨a.val,a.property.2⟩)

theorem fiberChange_hol (a : ↥(N.domain ∩ M.domain)) (P : Parameter)
    (q : P.Pts → FiberSpace L (curveCoordinates A) s)
    (hq : ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val)) :
    ChartPlot (Classifying L (curveCoordinates A)) P
      (fun z => (fiberChange N M L a (q z)).val.val) :=
  fiberCoordinate_hol M L ⟨a.val,a.property.2⟩ P
    (fun z => (fiberCoordinate N L ⟨a.val,a.property.1⟩).symm (q z))
    (fiberCoordinate_inv_hol N L ⟨a.val,a.property.1⟩ P q hq)

theorem fiberChange_inv_hol (a : ↥(N.domain ∩ M.domain)) (P : Parameter)
    (q : P.Pts → FiberSpace L (curveCoordinates A) t)
    (hq : ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val)) :
    ChartPlot (Classifying L (curveCoordinates A)) P
      (fun z => ((fiberChange N M L a).symm (q z)).val.val) :=
  fiberCoordinate_hol N L ⟨a.val,a.property.1⟩ P
    (fun z => (fiberCoordinate M L ⟨a.val,a.property.2⟩).symm (q z))
    (fiberCoordinate_inv_hol M L ⟨a.val,a.property.2⟩ P q hq)

def surfaceChange (a : ↥(N.domain ∩ M.domain)) :
    CurveFiber f t ≃ₜ CurveFiber f s :=
  (M.marking.between ⟨t,M.mem⟩ ⟨a.val,a.property.2⟩).trans
    (N.marking.between ⟨s,N.mem⟩ ⟨a.val,a.property.1⟩).symm

theorem fiberChange_class (a : ↥(N.domain ∩ M.domain))
    (y : FiberSpace L (curveCoordinates A) s) :
    flatValue (fiberChange N M L a y) =
      pullClass (LieCharts.ofComplex e L) (surfaceChange N M a) (flatValue y) := by
  let u : ↥N.domain := ⟨a.val,a.property.1⟩
  let v : ↥M.domain := ⟨a.val,a.property.2⟩
  let x := (fiberCoordinate N L u).symm y
  let d := N.marking.between ⟨s,N.mem⟩ u
  let c := M.marking.between ⟨t,M.mem⟩ v
  let K := LieCharts.ofComplex e L
  have h : flatValue y = pullClass K d (flatValue x) :=
    (congrArg flatValue ((fiberCoordinate N L u).apply_symm_apply y).symm).trans
      (flatProduct_value N u x)
  refine (flatProduct_value M v x).trans ?_
  have hx : flatValue x = pullClass K d.symm (flatValue y) := by
    rw [h]
    exact (pullClass_cancel K d d.symm d.apply_symm_apply _).symm
  rw [hx]
  suffices ∀ q : FlatClass K (CurveFiber f s),
      pullClass K c (pullClass K d.symm q) = pullClass K (surfaceChange N M a) q
      from this _
  exact fun q => Quot.inductionOn q (fun _ => rfl)

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
