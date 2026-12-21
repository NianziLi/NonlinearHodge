import NonlinearBKNMorphism.Geometry.Sections.FirstOrderOperators

/-!
# The local formulas for quotient splittings

Li–Sheng, §2.2, Definitions 2.5 and 2.7. A differentiable coordinate z
whose differential is complex linear on the vertical subspace annihilates
the kernel of the quotient. Its derivative therefore computes the component
of the answer independently of the chosen representative of the lift.
-/

noncomputable section

namespace NonlinearBKNMorphism.Sections

open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

set_option maxHeartbeats 900000

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)

open ComplexFiberBundle.Geometry.DolbeaultOperators

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]

def VerticalCR (g : X → W) (x : X) : Prop :=
  ∀ v : verticalSpace B V P.f x,
    fiberComponentD B V g x (P.J x v).val = Complex.I • fiberComponentD B V g x v.val

theorem read_section_difference (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, W) g (u.map s))
    (a : CVec B) (z : ComplexTangent B V (u.map s)) :
    readCoord (fiberComponentD B V g (u.map s)) (cMap (du u s) a - z) =
      readCoord (baseComponentD P u g s) a - readCoord (fiberComponentD B V g (u.map s)) z := by
  rw [fiberCoordinate_chain P u g s hg]
  exact congrArg Prod.fst (coordPair_sub (fiberComponentD B V g (u.map s)) (cMap (du u s) a) z)

/-- Formula for the dbar derivative in an adapted coordinate, evaluated
on the antiholomorphic tangent vector corresponding to b. -/
theorem dbar_local (D : QuotientDbar P) (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, W) g (u.map s))
    (hcr : VerticalCR P g (u.map s)) (b : B) (z : ComplexTangent B V (u.map s))
    (hz : (P.T01 (u.map s)).mkQ z = dbarLift P D (u.map s) ⟨incl01 b, b, rfl⟩) :
    readCoord (fiberComponentD B V g (u.map s)) (dbar P u D s ⟨incl01 b, b, rfl⟩).val =
      readCoord (baseComponentD P u g s) (incl01 b) -
        readCoord (fiberComponentD B V g (u.map s)) z := by
  rw [← read_section_difference P u g s hg]
  exact read_same _ (P.J (u.map s)) (P.square (u.map s)) _ hcr _ _
    (dbar_of_representative P u D s ⟨incl01 b, b, rfl⟩ z hz)

/-- Formula for the partial derivative in the same coordinate. -/
theorem partialOp_local (A : AlmostConnection P) (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, W) g (u.map s))
    (hcr : VerticalCR P g (u.map s)) (b : B) (z : ComplexTangent B V (u.map s))
    (hz : (P.T01 (u.map s)).mkQ z = A.sectionMap (u.map s) b) :
    readCoord (fiberComponentD B V g (u.map s)) (partialOp P u A s b).val =
      readCoord (baseComponentD P u g s) (incl10 b) -
        readCoord (fiberComponentD B V g (u.map s)) z := by
  rw [← read_section_difference P u g s hg]
  exact read_same _ (P.J (u.map s)) (P.square (u.map s)) _ hcr _ _
    (partialOp_of_representative P u A s b z hz)

end NonlinearBKNMorphism.Sections
