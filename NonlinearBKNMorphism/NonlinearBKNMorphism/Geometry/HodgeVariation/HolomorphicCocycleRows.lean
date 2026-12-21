import NonlinearBKNMorphism.Geometry.HodgeVariation.InteriorOverlapEvaluation
import NonlinearBKNMorphism.Geometry.HodgeVariation.SolveHolomorphicOverlapEquations
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {ι : Type} [Fintype ι]

/-- A compact overlap piece with arbitrary source point on the
closed disk but strict interior target. The transition multiplier g
is expressed in the source frame. -/
structure Row (ι : Type) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  i : ι
  j : ι
  K : Set ℂ
  [compact : CompactSpace ↥K]
  sub : K ⊆ Disk
  w : C(↥K,ℂ)
  inner : ∀ z, ‖w z‖ < 1
  g : C(↥K,ℂ)
  read : E →L[ℂ] C(↥K,ℂ)
  hol : InteriorHol read

instance (r : Row ι E) : CompactSpace ↥r.K := r.compact

namespace Row
variable (r : Row ι E)

def Equation (D : (ι → DiskAlgebra) →L[ℂ] E) : Prop :=
  ∀ u z, r.read (D u) z = eval z.val (u r.i) - r.g z * eval (r.w z) (u r.j)

/-- At any point on the support of the chosen cutoff, the two
outgoing discrepancies differ by a transformed observation in the
strict interior of a third overlap. -/
def Compatible (P : Piece E) : Prop :=
  ∀ z : ↥r.K, z.val ∈ tsupport P.χ →
    ∃ s : Row ι E, r.w z ∈ interior s.K ∧
      ∀ᶠ y in 𝓝 z, ∀ u, r.read u y - P.data y.val u =
        r.g y * lookup s.read (r.w y) u

def jump (P : Piece E) (z : ↥r.K) : E →L[ℂ] ℂ :=
  P.χ z.val • (evaluation r.read z - P.data z.val)

omit [Fintype ι] in
theorem jump_continuous (P : Piece E) (h : r.Compatible P) :
    Continuous (r.jump P) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.val ∈ tsupport P.χ
  · obtain ⟨s,hs,he⟩ := h z hz
    have hc := (continuous_lookup s.hol hs).comp (f := r.w) r.w.continuous.continuousAt
    have ht : ContinuousAt (fun y : ↥r.K => P.χ y.val • (r.g y • lookup s.read (r.w y))) z :=
      (P.smooth.continuous.comp continuous_subtype_val).continuousAt.smul
        (r.g.continuous.continuousAt.smul hc)
    apply ht.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    have hy' : evaluation r.read y - P.data y.val = r.g y • lookup s.read (r.w y) := by
      ext u
      exact hy u
    rw [jump,hy']
  apply (continuousAt_const (y := (0:E →L[ℂ] ℂ))).congr_of_eventuallyEq
  filter_upwards [(continuous_subtype_val.tendsto z).eventually
    (notMem_tsupport_iff_eventuallyEq.mp hz)] with y hy
  change P.χ y.val = 0 at hy
  rw [jump,hy]
  ext u
  change (0:ℂ) * (r.read u y - P.data y.val u) = 0
  exact zero_mul _

def restrictDisk : C(↥Disk,ℂ) →L[ℂ] C(↥r.K,ℂ) :=
  ContinuousMap.compCLM ℂ ℂ
    (⟨fun z => ⟨z.val,r.sub z.property⟩,continuous_subtype_val.subtype_mk _⟩ : C(↥r.K,↥Disk))

def correction (P : Patching E) :=
  r.restrictDisk.comp (solver.comp P.B)

omit [Fintype ι] in
theorem compact_correction (P : Patching E) : IsCompactOperator (r.correction P) :=
  (compact_solver.comp_clm P.B).clm_comp r.restrictDisk

end Row

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
