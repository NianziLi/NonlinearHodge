import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveEuler
import NonlinearBKNMorphism.Geometry.HodgeVariation.DifferentialCohomology
import NonlinearBKNMorphism.Geometry.HodgeVariation.CanonicalDimension

noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.CurveDisks

open SurfaceMarking SurfaceMarking.CurveTensor
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
variable (D : CurveDisks X ι) [CompactSpace X] [T2Space X] {g : ℕ}

/-- Every trimmed disk model of the tangent deformation space of a
marked curve of genus at least two has complex dimension 3g - 3. -/
theorem tangent_dimension (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g) :
    Module.finrank ℂ D.tangentAtlas.H1 + 3 = 3 * g := by
  let _ : ConnectedSpace X := hg.1
  obtain ⟨hf,hr⟩ := DifferentialPeriod.coker_zero_rank h hg
  obtain ⟨hk,hs⟩ := canonical_dimension h
  have he := disk_euler D h hg h2
  change Module.finrank ℂ (Coker (delta h 0)) = g at hr
  change Module.finrank ℂ (Coker (delta h 1)) = 1 at hs
  rw [hr,hs] at he
  omega

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.CurveDisks
end
