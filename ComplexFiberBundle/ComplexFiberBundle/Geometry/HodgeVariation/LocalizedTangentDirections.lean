import ComplexFiberBundle.Geometry.HodgeVariation.ExactTangentGerms
import ComplexFiberBundle.Geometry.HodgeVariation.CurveDolbeaultClasses
import ComplexFiberBundle.Geometry.HodgeVariation.DisjointClassRepresentatives
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion
import ComplexFiberBundle.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open LocalDolbeault
set_option maxHeartbeats 2400000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

namespace CurveDisks
variable (D : CurveDisks X ι)

variable [CompactSpace X] [T2Space X]

theorem localized_tangent_basis :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (b : Module.Basis I ℂ D.tangentAtlas.H1) (a : I → ↥D.forms)
        (V : I → Set X) (j : I → ι),
      (∀ i, D.classMap (a i) = b i ∧ tsupport (a i).val ⊆ V i ∧
        IsOpen (V i) ∧ V i ⊆ (D.d (j i)).inner (1/4)) ∧
      Pairwise fun i k => Disjoint (V i) (V k) := by
  let _ := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let _ : FiniteDimensional ℂ D.tangentAtlas.H1 := D.finite_tangent_cohomology
  have hc : HasCutoffs D.forms := by
    intro x U hU
    obtain ⟨θ,hθ,hs,hx⟩ := D.cutoff_exists x hU
    exact ⟨θ,hx,hs,hθ.multiply⟩
  exact localized_basis hc D.classMap_surjective D.kernel_germ
    (fun j => (D.d j).inner (1/4)) (fun j => (D.d j).open_inner _)
    (fun x _ => mem_iUnion.mpr (D.cover x))

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open SurfaceMarking

/-- Localized smooth representatives in disjoint chart regions,
whose Cauchy cocycles give a Banach isomorphism. -/
theorem localized_directions (h : ComplexAtlas X) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (b : Module.Basis I ℂ D.tangentAtlas.H1) (a : I → ↥D.forms)
        (V : I → Set X) (j : I → ι),
      (∀ i, D.classMap (a i) = b i ∧ tsupport (a i).val ⊆ V i ∧
        IsOpen (V i) ∧ V i ⊆ (D.d (j i)).inner (1/4)) ∧
      (Pairwise fun i k => Disjoint (V i) (V k)) ∧
      ∃ L : ((ι → DiskAlgebra) × (I → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
        ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ i, x.2 i • D.cocycle (D.potential_is_primitive (a i)) := by
  obtain ⟨b,a,V,j,ha,hp⟩ := D.localized_tangent_basis
  refine ⟨b,a,V,j,ha,hp,?_⟩
  exact (D.tangent_parameters h hg h2).2.2 _ b
    (fun i => D.cocycle (D.potential_is_primitive (a i))) (fun i => (ha i).1)

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
