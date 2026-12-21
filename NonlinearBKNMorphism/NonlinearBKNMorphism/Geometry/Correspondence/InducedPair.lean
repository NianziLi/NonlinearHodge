import NonlinearBKNMorphism.Geometry.Correspondence.RelativeHiggsField
import NonlinearBKNMorphism.Geometry.Correspondence.OperatorCorrection
import NonlinearBKNMorphism.Geometry.Correspondence.InducedOperators

/-!
# The induced pair of Proposition 6.8(i)

The formula for the difference of the two quotient operators holds for
every real lift of the prescribed antiholomorphic vector. In particular
no choice of a horizontal distribution appears in the result.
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
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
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
open Linearization Linearization.Curved Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (d₀ : QuotientDbar P) (D : QuotientDbar Q)
    (φ : AlmostHiggsField Q)

def InducedPair (d : QuotientDbar P) (θ : AlmostHiggsField P) : Prop :=
  F.IsHiggs (dolbeaultJ P d) (dolbeaultJ Q D) (realHiggs P θ) (realHiggs Q φ) ∧
  (realHiggs P θ).Relative ∧
  (∀ (x : X) (a : antiSpace B) (r : RealT B V x),
    bundleD (B := B) (V := V) P.f x r = vr a.val →
      ∃! b : verticalSpace B V P.f x,
        F.dv x b = F.dbar (dolbeaultJ P d₀) (dolbeaultJ Q D) x r ∧
        dbarLift P d x a = dbarLift P d₀ x a - includeVertical P x (graph10 P x b)) ∧
  ∀ (x : X) (v : B), ∃! b : verticalSpace B V P.f x,
    F.dv x b = (realHiggs Q φ).theta (F.map x) v ∧ (realHiggs P θ).theta x v = b

theorem higgsTangent_iff_pair (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic)
    (hφ : (realHiggs Q φ).Relative) :
    F.HiggsTangent (dolbeaultJ P d₀) (dolbeaultJ Q D) (realHiggs Q φ) ↔
    ∃! data : QuotientDbar P × AlmostHiggsField P, F.InducedPair d₀ D φ data.1 data.2 := by
  let I := dolbeaultJ P d₀
  let K := dolbeaultJ Q D
  let η := realHiggs Q φ
  constructor
  · intro ht
    obtain ⟨d,hm,hu⟩ := (F.higgsTangent_iff_operators I D φ hi hf).mp ht
    refine ⟨d,⟨hm,F.relative_higgs_of_immersion hi hf hm hφ,?_,?_⟩,fun b hb => hu b hb.1⟩
    · intro x a r hr
      obtain ⟨b,hb⟩ := ((F.higgsTangent_split I K η hf).mp ht).1 x r
      exact ⟨b,⟨hb,F.induced_operator_correction d₀ d.1 D hi hm.1 x a r hr b hb⟩,
        fun c hc => hi x (hc.1.trans hb.symm)⟩
    · intro x v
      exact ⟨_,⟨hm.2 x v,rfl⟩,fun _ h => h.2.symm⟩
  · rintro ⟨⟨d,θ⟩,⟨⟨hj,ht⟩,_⟩,_⟩
    rw [F.higgsTangent_split I K η hf,F.dbarTangent_iff]
    exact ⟨fun x a => ⟨(dolbeaultJ P d).J x a,hj x a⟩,
      fun x _ => ⟨(realHiggs P θ).theta x _,ht x _⟩⟩

theorem InducedPair.integrable {F : SmoothMorphism P Q} {d₀ : QuotientDbar P}
    {D : QuotientDbar Q} {φ : AlmostHiggsField Q}
    {d : QuotientDbar P} {θ : AlmostHiggsField P}
    (h : F.InducedPair d₀ D φ d θ) (hi : F.FiberImmersion)
    (hd : BracketClosed B W (antiPlane Q D))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    {T : Cover (dolbeaultJ Q D).endomorphism G}
    (hφ : (realHiggs Q φ).Integrable T) :
    BracketClosed B V (antiPlane P d) ∧
      ∀ C : Cover (dolbeaultJ P d).endomorphism (Model (B × V)),
        (realHiggs P θ).Integrable C := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  exact F.operators_integrable D φ hi hd (fun R => hφ.changeCover R) h.1

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
