import NonlinearBKNMorphism.Geometry.Graphs.AdaptedComplex
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# Adapted coordinates for holomorphic fibrations

When the original charts of the total space are complex charts, the
tangent action of multiplication by `I` is canonical. We construct the
adapted atlas starting either from the holomorphic projection and the
vertical action or from the realization of the quotient Dolbeault
operator of §2 in these coordinates.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs
open ComplexCoordinates

set_option maxHeartbeats 800000

universe u v v' w z z'
variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}
  {I : TotalJ P} {K : TotalJ Q}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


open Subfibrations Sections
open ComplexFiberBundle.Geometry.DolbeaultOperators
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

variable [IsManifold 𝓘(ℂ,B × V) 1 X]

/-- An atlas realizing the total complex structure in the original charts.
In particular this needs no special choice of projection coordinates. -/
def preferredCover (I : TotalJ P)
    (hI : ∀ x v, I.endomorphism x v = Complex.I • v) :
    Cover I.endomorphism (B × V) where
  atPoint x :=
    { e := chartAt (B × V) x
      forward := fun z hz => contMDiffOn_chart.contMDiffAt
        ((chartAt (B × V) x).open_source.mem_nhds hz)
      inverse := fun z hz => contMDiffOn_chart_symm.contMDiffAt
        ((chartAt (B × V) x).open_target.mem_nhds hz)
      cr := by
        intro z hz v
        rw [hI]
        exact complexJ_mfderiv
          ((mdifferentiable_chart (I := 𝓘(ℂ,B × V)) x).mdifferentiableAt hz)
          ((mdifferentiable_chart (I := IX) x).mdifferentiableAt hz) v }
  mem := mem_chart_source _

theorem preferredCover_smooth (I : TotalJ P)
    (hI : ∀ x v, I.endomorphism x v = Complex.I • v) :
    (preferredCover I hI).Smooth := fun _ => contMDiffOn_chart

omit [IsManifold 𝓘(ℂ,B × V) 1 X] in
/-- A holomorphic projection whose prescribed relative complex structure
is the restriction of the ordinary one. -/
def holomorphicJ (P : ComplexFiberBundleOver B V X S Y)
    (hf : MDifferentiable 𝓘(ℂ,B × V) IC P.f)
    (hv : ∀ x (v : verticalSpace B V P.f x),
      (P.J x v).val = Complex.I • (show B × V from v.val)) : TotalJ P where
  J := (complexJ (B × V) X).J
  square := (complexJ (B × V) X).sq
  vertical := fun x v => (hv x v).symm
  base := fun x v => complexJ_mfderiv (hf x) (P.smooth.mdifferentiable (by simp) x) v

/-- The adapted coordinates needed for §4 and the Fano specialization
from the usual complex-manifold hypotheses on the fibration. -/
theorem adapted_of_holomorphic (P : ComplexFiberBundleOver B V X S Y)
    (hf : MDifferentiable 𝓘(ℂ,B × V) IC P.f)
    (hv : ∀ x (v : verticalSpace B V P.f x),
      (P.J x v).val = Complex.I • (show B × V from v.val)) (x : X) :
    ∃ c : Adapted (B := B) (V := V) P.f P.J, x ∈ c.total.source := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  exact adapted_of_cover _ (preferredCover_smooth (holomorphicJ P hf hv) (fun _ _ => rfl)) x

/-- Alternatively the quotient operator itself determines the total
complex structure. Its realization already implies the required
properties of the projection and its vertical tangent. -/
theorem adapted_of_dbar (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P)
    (hD : RealizesDbar P D) (x : X) :
    ∃ c : Adapted (B := B) (V := V) P.f P.J, x ∈ c.total.source := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  exact adapted_of_cover _ (preferredCover_smooth (dolbeaultJ P D) hD) x

end NonlinearBKNMorphism.Graphs
