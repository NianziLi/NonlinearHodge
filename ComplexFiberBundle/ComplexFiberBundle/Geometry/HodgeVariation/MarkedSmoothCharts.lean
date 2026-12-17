import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSliceChart
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbifoldHamiltonian
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart Exponential Exponential.UnitSection CompactJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]

variable [TopologicalSpace B] {U : Type*} [TopologicalSpace U]
    {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
    {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}

open Marked.FamilyParam

section

variable {V : U → Type*} [∀ u, TopologicalSpace (V u)]

/-- The stable family quotient is locally presented by smooth
geometric charts and by families with a finite group action at the
indicated fiberwise smooth points. No lifting on the coarse chart is
part of this condition. -/
def QuotientCover (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A₀ : ∀ u, Atlas (V u) E (Y u) G ι)
    (c₀ : ∀ u, α → OpenPartialHomeomorph (Y u) ℂ)
    (H : Charts G Z η) (e : η) (M : ComplexBase U) : Prop :=
  let p := families (X := Y) (V := V) F A₀ c₀ H e M
  ∀ y : SmoothPart (X := Y) (V := V) F A₀ c₀ H e,
    let z := inclusion F A₀ c₀ H e y
    (∃ C : GeometricChart p, z ∈ range C.c) ∧
    ∃ (n : ℕ) (O : OrbitChart p n), z ∈ range O.w

end

/-- The smooth quotient coordinates are ordinary holomorphic functions
on the given slices. This condition only involves the target. -/
def SliceAtlas.Covered {h : Principal A D H} {hg : ComplexSemisimple H e}
    (slices : SliceAtlas (c := c) (F := F) h hg) (r : Plots (Joint F A c H e)) : Prop :=
  ∀ y : SmoothPart (X := fun _ => S) (V := fun _ => P) F (fun _ => A) c H e,
    ∃ C : GeometricChart r,
      inclusion F (fun _ => A) c H e y ∈ range C.c ∧
      ∀ l : Coord C.D.dim →L[ℂ] ℂ, slices.Hol (fun z => (C.coordinates z).map l)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
