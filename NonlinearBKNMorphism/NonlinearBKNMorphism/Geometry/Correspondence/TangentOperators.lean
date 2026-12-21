import NonlinearBKNMorphism.Geometry.Correspondence.ImmersionOperators
import NonlinearBKNMorphism.Geometry.Correspondence.OperatorOfTotalJ
import NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift

/-!
# Tangency and the induced smooth operators in Proposition 6.8

Both the quotient splitting and the Higgs field descend along a fiberwise
immersion before the target is required to be integrable.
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

open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.Curved Sections

namespace SmoothMorphism

variable (F : SmoothMorphism P Q)

theorem smooth_higgs_of_related (hi : F.FiberImmersion)
    {η : HiggsTensor P} {φ : AlmostHiggsField Q}
    (h : F.IsHiggs I K η (realHiggs Q φ)) : η.Smooth := by
  intro x s hs b
  apply F.smooth_related hi _ _ (F.contraction_related I K η _ h s b) x
  exact realHiggs_smooth Q φ (F.map x) s (by rwa [F.over_apply]) b

theorem higgsTangent_iff_operators (I : TotalJ P) (D : QuotientDbar Q)
    (φ : AlmostHiggsField Q) (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic) :
    F.HiggsTangent I (dolbeaultJ Q D) (realHiggs Q φ) ↔
      ∃! data : QuotientDbar P × AlmostHiggsField P,
        F.IsHiggs (dolbeaultJ P data.1) (dolbeaultJ Q D)
          (realHiggs P data.2) (realHiggs Q φ) := by
  constructor
  · intro h
    obtain ⟨⟨J,η⟩,hm,hu⟩ :=
      (F.higgsTangent_iff_induced I (dolbeaultJ Q D) (realHiggs Q φ) hi hf).mp h
    change F.IsHiggs J (dolbeaultJ Q D) η (realHiggs Q φ) at hm
    obtain ⟨d,hd,ud⟩ :=
      DolbeaultModel.existsUnique_operator_of_smooth J (F.smooth_structure hi hm.1)
    obtain ⟨θ,hθ,uθ⟩ := (F.smooth_higgs_of_related hi hm).existsUnique_almostHiggs
    refine ⟨(d,θ),?_,?_⟩
    · change F.IsHiggs (dolbeaultJ P d) (dolbeaultJ Q D) (realHiggs P θ) (realHiggs Q φ)
      rwa [hd,hθ]
    · rintro ⟨d',θ'⟩ hm'
      have e := hu (dolbeaultJ P d',realHiggs P θ') hm'
      exact Prod.ext (ud _ (congrArg Prod.fst e)) (uθ _ (congrArg Prod.snd e))
  · rintro ⟨⟨d,θ⟩,⟨hj,ht⟩,_⟩
    rw [F.higgsTangent_split I _ _ hf,F.dbarTangent_iff]
    exact ⟨fun x a => ⟨(dolbeaultJ P d).J x a,hj x a⟩,
      fun x _ => ⟨(realHiggs P θ).theta x _,ht x _⟩⟩

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
