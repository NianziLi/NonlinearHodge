import NonlinearBKNMorphism.Geometry.Subbundles.DualChern
import NonlinearBKNMorphism.Geometry.Subbundles.DualRegular

/-! The line degree of Lemma 4.25 with the first Chern form on the dual tautological bundle. -/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} {D : ProjectiveData B S E ι m}

local instance hypLineBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance hypLineRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance hypLineT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance hypLineSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

namespace Preserves
variable {j : ℂ →ₗᵢ[ℂ] E} (h : D.Preserves j) (L : D.frames.Connection)


/-- Pull back the actual first Chern form of O(1) by the section of the given
line, with no prior choice of a representative of that class. -/
theorem hyperplane_pullback (s : S) (v w : B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    (D.dualConnection L).chernForm (h.sectionOfLine.map s)
      (du h.sectionOfLine s v) (du h.sectionOfLine s w) = -(h.connection L).chernForm s v w := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact (D.dual_chernForm L _ _ _).trans (h.section_pullback L s v w)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)


/-- The Chern number of the pulled dual tautological line is the negative
of the degree of the original smooth subline. -/
theorem hyperplane_degree (hn : 0 < Module.finrank ℂ B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    SmoothTwo (D.dualForm L) ∧ ClosedTwo (D.dualForm L) ∧
    wedgeDegree Ω hΩ (fun s v w => (D.dualConnection L).chernForm (h.sectionOfLine.map s)
      (du h.sectionOfLine s v) (du h.sectionOfLine s w)) =
      -wedgeDegree Ω hΩ (h.connection L).chernForm := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  refine ⟨D.dual_smooth L,D.dual_closed L,?_⟩
  refine Eq.trans ?_ (h.section_degree L Ω hΩ hn)
  apply congrArg (wedgeDegree Ω hΩ)
  funext s v w
  exact D.dual_chernForm L _ _ _

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
