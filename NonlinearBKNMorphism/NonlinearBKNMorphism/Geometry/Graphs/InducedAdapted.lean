import NonlinearBKNMorphism.Geometry.Graphs.AdaptedComplex
import NonlinearBKNMorphism.Geometry.Graphs.HiggsChange

/-!
# The induced Higgs atlas in adapted coordinates

For Proposition 6.8(i) the two tangency conditions on the immersion
determine both source tensors. The same coordinates realize the induced
complex structure, exhibit the base projection, and carry the two Higgs
identities. Smooth compatibility with the original real manifold descends
from the ambient atlas when needed for linearization.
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


namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (η : HiggsTensor Q)
  (T : Cover K.endomorphism G)

/-- The first component of every chart is the given base coordinate.
The atlas realizes the induced complex structure, including in the
holomorphicity assertions about both maps. -/
theorem induced_baseCover {θ : HiggsTensor P} (hη : η.Integrable T)
    (hi : F.FiberImmersion) (h : F.IsHiggs I K θ η) :
    ∃ C : BaseCover I, θ.Integrable C.toCover ∧ (T.Smooth → C.toCover.Smooth) ∧
      (let f := F.map
       let π := P.f
       letI := C.toCover.charts
       letI := T.charts
       IsManifold 𝓘(ℂ,B × V) 1 X ∧ MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,G) f ∧
         MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) π) := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨A⟩ := F.induced_atlas I K T hi h.1
  have hA := F.induced_integrable I K θ η A h hη
  obtain ⟨C,hC⟩ := baseCover_exists A.toCover
  refine ⟨C,hA.changeCover C.toCover,fun hT => hC (A.smooth hT F.smooth),
    C.toCover.manifold,?_,?_⟩
  · exact C.toCover.holomorphic T (F.smooth.mdifferentiable (by decide)) h.1
  · exact C.toCover.holomorphic_base (P.smooth.mdifferentiable (by decide)) I.base

/-- The hypotheses here only involve the ambient tensors and the image of
the immersion. In particular the source needs neither a total almost
complex structure nor an adapted atlas as additional input. -/
theorem tangent_iff_induced_adapted (hη : η.Integrable T)
    (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic) :
    ((∀ x a, K.J (F.map x) (F.d x a) ∈ LinearMap.range (F.d x)) ∧
      (∀ x b, η.theta (F.map x) b ∈ LinearMap.range (F.dv x))) ↔
    ∃! data : TotalJ P × HiggsTensor P,
      F.IsHiggs data.1 K data.2 η ∧
      ∃ C : BaseCover data.1, data.2.Integrable C.toCover ∧ (T.Smooth → C.toCover.Smooth) ∧
        (let f := F.map
         let π := P.f
         letI := C.toCover.charts
         letI := T.charts
         IsManifold 𝓘(ℂ,B × V) 1 X ∧ MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,G) f ∧
           MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) π) := by
  constructor
  · rintro ⟨hj,ht⟩
    let I' := F.inducedJ K hi hf hj
    have h : F.HiggsTangent I' K η := by
      rw [F.higgsTangent_split I' K η hf,F.dbarTangent_iff]
      exact ⟨hj,fun x _ => ht x _⟩
    obtain ⟨d,hd,hu⟩ := (F.higgsTangent_iff_induced I' K η hi hf).mp h
    exact ⟨d,⟨hd,F.induced_baseCover η T hη hi hd⟩,fun a ha => hu a ha.1⟩
  · rintro ⟨⟨I',θ⟩,⟨⟨hj,ht⟩,_⟩,_⟩
    exact ⟨fun x a => ⟨I'.J x a,hj x a⟩,fun x b => ⟨θ.theta x b,ht x b⟩⟩

/-- The normal D'' condition in the original formulation uses the natural
structure of the source. For smooth ambient coordinates its solution has
a smooth adapted atlas, with the same Higgs equations. -/
theorem higgsTangent_iff_adapted (I : TotalJ P) (hT : T.Smooth) (hη : η.Integrable T)
    (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic) :
    F.HiggsTangent I K η ↔
    ∃! data : TotalJ P × HiggsTensor P,
      F.IsHiggs data.1 K data.2 η ∧
      ∃ C : BaseCover data.1, data.2.Integrable C.toCover ∧ C.toCover.Smooth ∧
        ∀ x, ∃ c : Adapted (B := B) (V := V) P.f P.J,
          x ∈ c.total.source ∧ c.total = (C.atPoint x).e ∧ c.base = chartAt B (P.f x) := by
  constructor
  · intro h
    obtain ⟨d,hd,hu⟩ := (F.higgsTangent_iff_induced I K η hi hf).mp h
    obtain ⟨C,hC,hs,_⟩ := F.induced_baseCover η T hη hi hd
    exact ⟨d,⟨hd,C,hC,hs hT,fun x => ⟨C.adapted (hs hT) x,C.mem x,rfl,rfl⟩⟩,
      fun a ha => hu a ha.1⟩
  · rintro ⟨⟨I',θ⟩,⟨⟨hj,ht⟩,_⟩,_⟩
    rw [F.higgsTangent_split I K η hf,F.dbarTangent_iff]
    exact ⟨fun x a => ⟨I'.J x a,hj x a⟩,fun x _ => ⟨θ.theta x _,ht x _⟩⟩

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
