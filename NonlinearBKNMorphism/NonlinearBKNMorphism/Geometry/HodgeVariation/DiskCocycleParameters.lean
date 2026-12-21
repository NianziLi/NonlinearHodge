import NonlinearBKNMorphism.Geometry.HodgeVariation.FiniteDiskCohomology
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



variable {ι : Type} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
  {κ : Type*} [Fintype κ] [CompleteSpace E]

/-- Augment the coboundary by a finite dimensional space of linear
deformation directions. For an injective coboundary the augmented
map is an isomorphism of Banach spaces. -/
theorem disk_parameters (D : (ι → DiskAlgebra) →L[ℂ] E)
    (R : κ → Row ι E) (P : ∀ i, J i → Piece E)
    (hu : ∀ i z, z ∈ Disk → ∑ j, (P i j).χ z = 1)
    (hd : ∀ k, (R k).Equation D)
    (hj : ∀ k j, (R k).Compatible (P (R k).i j))
    (hb : ∀ u, ‖u‖ ≤ ‖fun k => (R k).read u‖) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧
      IsCompl (LinearMap.range D.toLinearMap) V ∧
      Function.Surjective (fun z : (ι → DiskAlgebra) × V => D z.1 + z.2.val) ∧
      (Function.Injective D → ∃ L : ((ι → DiskAlgebra) × V) ≃L[ℂ] E,
        ∀ z, L z = D z.1 + z.2.val) := by
  have h := (finite_cocycles D R P hu hd hj hb).2
  obtain ⟨V,hV,hs,h₁,h₂⟩ := choose_parameters D h
  refine ⟨V,hV,hs,h₁,fun hi => ?_⟩
  let _ : FiniteDimensional ℂ V := hV
  let L := D.coprod V.subtypeL
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr (h₂ hi)) (LinearMap.range_eq_top.mpr h₁),fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
