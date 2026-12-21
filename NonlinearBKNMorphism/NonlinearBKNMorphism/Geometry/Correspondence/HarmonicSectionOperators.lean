import NonlinearBKNMorphism.Geometry.Correspondence.SectionCorrespondence
import NonlinearBKNMorphism.Geometry.Correspondence.ComomentSymmetry
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-!
# The harmonic section theorem from the relative operators

No compactness, Hamiltonian potential, or global primitive is required.
The generator sections determine a smooth conjugate field.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open Graphs.Hamiltonian.GeometricData Graphs.SmoothMorphism
open Bochner VectorField

local instance pullbackHarmonicBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance pullbackHarmonicDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local instance pullbackComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H K : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {u : SmoothSection B E P.f}

/-- The harmonic bundle and both signs of its flat connection on the
actual pullback of the relative tangent bundle. -/
theorem harmonic_of_symplectic
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D)
    (hp : PreservesFiberForm g H) (hgen : GeneratorSections P θ θbar)
    (hk : SymplecticGenerators g θ θbar)
    (hK : IsTotalConnection P A D θ θbar K) (flat : Graphs.FlatConnection (P := P) K)
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hu : IsHiggsSection P u D θ) (hf : IsFlat u K) :
    SectionSimpson g A D θ θbar K C hC hθ u hu := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  obtain ⟨F,h,hs,hm,_,hc⟩ := harmonic_from_integrable g H A D θ θbar u C.toCover hC
    hθ ha hd hA hD hp hgen.smooth
    (fun U _ _ ht => U.killing_of_symplectic g A D H hp hk hgen ht)
    hK flat hu hf
  exact SectionSimpson.of_centered hθ hu hA hD F h hs hm fun i s hi => (hc i s hi).2

/-- The local coordinate construction only needs a domain on which
the real generators are admissible. Take all vertical fields. No
comoment identities are used in the integrability calculation. -/
private def verticalDomain (P : ComplexFiberBundleOver B E X S Y) :
    FiberComoment B E P.f where
  space s :=
    { carrier := {Z | ∀ y : {x : X // P.f x = s}, Global.D (B × E) B P.f y.val (Z y) = 0}
      add_mem' := by
        intro a b ha hb y
        rw [Pi.add_apply,map_add,ha y,hb y,add_zero]
      zero_mem' := by intro y; rw [Pi.zero_apply,map_zero]
      smul_mem' := by
        intro a b hb y
        rw [Pi.smul_apply,map_smul,hb y,smul_zero] }
  vertical _ _ h := h
  μ _ := 0

attribute [local instance 100] LieRing.ofAssociativeRing

theorem harmonic_integrable [PreconnectedSpace Y]
    (r : RelativePair H θ θbar) (hd : InducesDbar P H D)
    (hf : RealChart.Flat (totalConnection P H θ θbar r.conjugate)) (hg : PseudoFlat H θ)
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth) :
    (Graphs.realHiggs P θ).Integrable C.toCover := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have hdom : FiberDomain θ θbar (verticalDomain P) := by
    intro s b y
    exact (Graphs.realVertical P y.val (Graphs.Hamiltonian.intrinsic θ θbar y.val b)).property
  let a := (r.axes hdom).2.2
  exact axes_higgs hd a (fun x => (a x).harmonic_iff.mpr ((a x).harmonic_of_curvatures hf hg))
    C.toCover hC

end NonlinearBKNMorphism.HarmonicMetric
