import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveConnection
import NonlinearBKNMorphism.Geometry.Subbundles.ConstantLineDegree

/-!
# The degree of the tautological section of a line subbundle

In adapted unitary vector bundle frames the invariant complex line
defines a vector subbundle, a projected connection and a smooth section
of the projective bundle. The degree formula uses these constructions
on both sides and needs no local lift of the section as input.
-/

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

local instance lineBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance lineRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance lineT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance lineSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

def dualForm (D : ProjectiveData B S E ι m) (L : D.frames.Connection) :
    Subfibrations.TwoForm (B × Model m) D.Space := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  exact D.affine.dual L.gaugeAt

namespace Preserves
variable {j : ℂ →ₗᵢ[ℂ] E} (h : D.Preserves j) (L : D.frames.Connection)

def sectionOfLine : SmoothSection B (Model m) D.proj := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  exact D.coordinates.linearSection j (D.adapted j h)

theorem section_value (s : S) :
    h.sectionOfLine.map s = D.pack s (ProjectiveCharts.constantLine j s) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  rw [← D.pack_proj (h.sectionOfLine.map s)]
  apply congrArg₂ D.pack (h.sectionOfLine.right s)
  have hp := D.coordinates.local_eq (D.coordinates.compatible_line j (D.adapted j h))
    (D.coordinates.center s)
  have hr := D.prod_center (h.sectionOfLine.map s)
  change D.product (D.frames.indexAt (D.proj (h.sectionOfLine.map s))) (h.sectionOfLine.map s) =
    (D.proj (h.sectionOfLine.map s),D.ray (h.sectionOfLine.map s)) at hr
  rw [h.sectionOfLine.right s] at hr
  exact (congrArg Prod.snd hr).symm.trans hp

local notation "W" => (fun x => bilinear (Global.val (D.dualForm L) x))

theorem section_pullback (s : S) (a b : B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    sectionForm (P := D.bundle) h.sectionOfLine W s a b = -(h.connection L).chernForm s a b := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact D.coordinates.linear_pullback j (D.adapted j h) L.gaugeAt L.diff s a b

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- Lemma 4.25 for an arbitrary adapted unitary bundle atlas. -/
theorem section_degree (hn : 0 < Module.finrank ℂ B) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    wedgeDegree Ω hΩ (sectionForm (P := D.bundle) h.sectionOfLine W) =
      -wedgeDegree Ω hΩ (h.connection L).chernForm := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact D.coordinates.linear_degree j (D.adapted j h) L.gaugeAt L.diff Ω hΩ hn

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
