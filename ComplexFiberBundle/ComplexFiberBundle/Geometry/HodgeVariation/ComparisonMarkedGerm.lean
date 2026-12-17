import ComplexFiberBundle.Geometry.HodgeVariation.HomotopicGerm
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeComparisonReadout

/-! The normalized de Rham chart with the *specified* marking of the
curve family. Retain the formula on horizontal germ classes in order
to change the marking by an isotopy. -/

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


variable {s : S} (N : MarkedNeighborhood A s)

private def shifted (M : LieCharts G) (z : DeRham M A)
    (hz : deRhamProjection M A z ∈ N.domain) (u : ↥N.domain) : DeRham M A :=
  ⟨move M N.marking z.val hz u,
    move_regular M A N.marking N.isOpen N.source z.val hz u z.property⟩

private def inFrames (M : LieCharts G) :
    LocalPart M A N.domain ≃ (↥N.domain × ActualFiber M A s) where
  toFun z := (⟨deRhamProjection M A z.val,z.property⟩,
    ⟨shifted N M z.val z.property ⟨s,N.mem⟩,rfl⟩)
  invFun t := ⟨shifted N M t.2.val (fiberIn M A N.mem t.2).property t.1,t.1.property⟩
  left_inv z := Subtype.ext (Subtype.ext (move_back M N.marking z.val.val z.property ⟨s,N.mem⟩))
  right_inv := by
    rintro ⟨u,y⟩
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext (Subtype.ext ?_))
    let h := (fiberIn M A N.mem y).property
    have he : (⟨s,N.mem⟩ : ↥N.domain) = ⟨y.val.val.1,h⟩ := Subtype.ext y.property.symm
    change move M N.marking (move M N.marking y.val.val h u) u.property ⟨s,N.mem⟩ =
      y.val.val
    rw [he]
    exact move_back M N.marking y.val.val h u

private theorem inFrames_hol (M : LieCharts G) :
    Biholomorphic M A N.domain s (inFrames N M) := by
  constructor
  · intro P q hq
    exact ⟨hq.1,move_analytic M A N.marking N.isOpen P (fun t => (q t).val.val) hq
      (fun t => (q t).property) (fun _ => ⟨s,N.mem⟩) (BasePlot.const A P s)⟩
  · intro P b q hb hq
    exact move_analytic M A N.marking N.isOpen P (fun t => (q t).val.val) hq
      (fun t => (fiberIn M A N.mem (q t)).property) b hb

private theorem inFrames_fixed (M : LieCharts G) (y : ActualFiber M A s) :
    inFrames N M (fiberIn M A N.mem y) = (⟨s,N.mem⟩,y) := by
  refine Prod.ext (Subtype.ext y.property) (Subtype.ext (Subtype.ext ?_))
  let h := (fiberIn M A N.mem y).property
  have he : (⟨s,N.mem⟩ : ↥N.domain) = ⟨y.val.val.1,h⟩ := Subtype.ext y.property.symm
  change move M N.marking y.val.val h ⟨s,N.mem⟩ = y.val.val
  rw [he]
  exact move_fixed M N.marking y.val.val h

def fiberFrames (L : ComplexLieChart e) :
    FiberSpace L (curveCoordinates A) s ≃ ActualFiber (LieCharts.ofComplex e L) A s :=
  (smoothEquiv L (curveCoordinates A)).subtypeEquiv (fun _ => Iff.rfl)

def flatProduct (L : ComplexLieChart e) : Marking L A s := by
  let M := LieCharts.ofComplex e L
  let C := curveCoordinates A
  let r : Part L A N.domain ≃ LocalPart M A N.domain :=
    (smoothEquiv L C).subtypeEquiv (fun _ => Iff.rfl)
  let j := fiberFrames (s := s) (A := A) L
  let B := inFrames N M
  let T := (r.trans B).trans (Equiv.prodCongr (Equiv.refl ↥N.domain) j.symm)
  have hB := inFrames_hol N M
  refine ⟨N.domain,N.isOpen,N.mem,T,?_,?_,fun _ => rfl,?_⟩
  · intro P q hq
    have h := hB.1 P (fun t => r (q t))
      (smoothEquiv_hol L C P (fun t => (q t).val) hq)
    exact ⟨h.1,smoothEquiv_inv_hol L C P (fun t => (B (r (q t))).2.val) h.2⟩
  · intro P b q hb hq
    have h := hB.2 P b (fun t => j (q t)) hb
      (smoothEquiv_hol L C P (fun t => (q t).val) hq)
    exact smoothEquiv_inv_hol L C P (fun t => (B.symm (b t,j (q t))).val) h
  · intro y
    change ((inFrames N M (fiberIn M A N.mem (j y))).1,
      j.symm (inFrames N M (fiberIn M A N.mem (j y))).2) = (⟨s,N.mem⟩,y)
    rw [inFrames_fixed,j.symm_apply_apply]

theorem flatProduct_eq (L : ComplexLieChart e) (x : Part L A N.domain) :
    (fiberFrames L ((flatProduct N L).τ x).2).val.val =
      move (LieCharts.ofComplex e L) N.marking
        (comparison L (curveCoordinates A) x.val.val) x.property ⟨s,N.mem⟩ := by
  let j := fiberFrames (s := s) (A := A) L
  let r : Part L A N.domain ≃ LocalPart (LieCharts.ofComplex e L) A N.domain :=
    (smoothEquiv L (curveCoordinates A)).subtypeEquiv (fun _ => Iff.rfl)
  let z := (inFrames N (LieCharts.ofComplex e L) (r x)).2
  change (j (j.symm z)).val.val = z.val.val
  rw [j.apply_symm_apply]

/-- The character carried by a smooth de Rham point is its actual
flat class in the curve's horizontal frames. -/
def Reads (x : FiberSpace L (curveCoordinates A) s)
    (q : FlatClass (LieCharts.ofComplex e L) (CurveFiber f s)) : Prop :=
  (fiberFrames L x).val.val = ⟨s,q⟩

theorem Reads.unique {x y : FiberSpace L (curveCoordinates A) s}
    {q : FlatClass (LieCharts.ofComplex e L) (CurveFiber f s)}
    (hx : Reads x q) (hy : Reads y q) : x = y :=
  (fiberFrames L).injective (Subtype.ext (Subtype.ext (hx.trans hy.symm)))

theorem flatProduct_reads (x : Part L A N.domain) :
    Reads ((flatProduct N L).τ x).2
      (pullClass (LieCharts.ofComplex e L)
        (N.marking.between ⟨s,N.mem⟩ ⟨x.val.val.1,x.property⟩)
        (transportClass x.val.val.2)) := flatProduct_eq N L x


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
