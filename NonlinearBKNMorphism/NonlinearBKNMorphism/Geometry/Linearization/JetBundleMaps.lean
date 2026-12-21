import NonlinearBKNMorphism.Geometry.Linearization.SmoothJet

/-!
# Holomorphic bundle maps in the jet sequence

The two maps of the short exact sequence on a fiber are holomorphic
on total spaces. A smooth connection gives a smooth left inverse to
the first map. No holomorphicity of this splitting is required.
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


namespace NonlinearBKNMorphism.Subfibrations.ComplexFrames

variable {D K L T : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [TopologicalSpace T] [ChartedSpace D T]
    {E F : T → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    (C : ComplexFrames D E K) (Q : ComplexFrames D F L)

def totalMap (φ : ∀ x, E x →ₗ[ℂ] F x) (p : Bundle.TotalSpace K C.core.Fiber) :
    Bundle.TotalSpace L Q.core.Fiber :=
  ⟨p.proj,Q.identify p.proj (φ p.proj ((C.identify p.proj).symm p.snd))⟩

theorem totalMap_left (φ : ∀ x, E x →ₗ[ℂ] F x) (ψ : ∀ x, F x →ₗ[ℂ] E x)
    (h : ∀ x, Function.LeftInverse (ψ x) (φ x)) :
    Function.LeftInverse (Q.totalMap C ψ) (C.totalMap Q φ) := by
  rintro ⟨x,z⟩
  change Bundle.TotalSpace.mk' K x
    (C.identify x (ψ x ((Q.identify x).symm
      (Q.identify x (φ x ((C.identify x).symm z)))))) = Bundle.TotalSpace.mk' K x z
  rw [LinearEquiv.symm_apply_apply,h x _,LinearEquiv.apply_symm_apply]

theorem totalMap_holomorphic (φ : ∀ x, E x →ₗ[ℂ] F x) (A : K →L[ℂ] L)
    (h : ∀ (i x : T) (hc : x ∈ C.source i) (hq : x ∈ Q.source i) (z : E x),
      Q.frame i x hq (φ x z) = A (C.frame i x hc z)) :
    ContMDiff (𝓘(ℂ,D).prod 𝓘(ℂ,K)) (𝓘(ℂ,D).prod 𝓘(ℂ,L)) ∞ (C.totalMap Q φ) := by
  intro p
  have h₀ : ContMDiffAt (𝓘(ℂ,D).prod 𝓘(ℂ,K)) (𝓘(ℂ,D).prod 𝓘(ℂ,K)) ∞ id p :=
    contMDiffAt_id
  have hd := Bundle.contMDiffAt_totalSpace_iff.mp h₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hd.1,?_⟩
  let i := p.proj
  apply (A.contDiff.contDiffAt.comp_contMDiffAt hd.2).congr_of_eventuallyEq
  filter_upwards [hd.1.continuousAt.eventually ((C.isOpen i).eventually_mem (C.mem i)),
    hd.1.continuousAt.eventually ((Q.isOpen i).eventually_mem (Q.mem i))] with q hc hq
  let z := (C.identify q.proj).symm q.snd
  have ez : (C.core.localTriv i q).2 = C.frame i q.proj hc z := by
    have eq := (C.identify q.proj).apply_symm_apply q.snd
    have d := congrArg (fun b => (C.core.localTriv i ⟨q.proj,b⟩).2) eq.symm
    exact d.trans (congrArg Prod.snd (C.identify_local i q.proj hc z))
  have e := congrArg Prod.snd (Q.identify_local i q.proj hq (φ q.proj z))
  exact e.trans ((h i q.proj hc hq z).trans (congrArg A ez.symm))

end NonlinearBKNMorphism.Subfibrations.ComplexFrames

namespace NonlinearBKNMorphism.Linearization.Curved.VerticalJet

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local notation "J" => V × (V →L[ℂ] V)
local notation "End" => Module.End ℂ

open Subfibrations
local instance bundleMapDim : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V
attribute [local instance] sliceAtlas fiber_manifold
local notation "IV" => 𝓘(ℂ,V)

variable (N : FiberConnection P) (s : S)

def inclusion :=
  (endFrames P s).totalMap (frames N s) (fun y => includeEnd P y.val)

def projection :=
  (frames N s).totalMap (tangentFrames P s) (fun y => project P y.val)

theorem inclusion_holomorphic :
    ContMDiff ((IV).prod 𝓘(ℂ,V →L[ℂ] V)) ((IV).prod 𝓘(ℂ,J)) ∞ (inclusion N s) := by
  apply ComplexFrames.totalMap_holomorphic _ _ _ (ContinuousLinearMap.inr ℂ V (V →L[ℂ] V))
  intro i y hc _ z
  exact (local_exact N i (y := y) hc).1 z

theorem projection_holomorphic :
    ContMDiff ((IV).prod 𝓘(ℂ,J)) ((IV).prod IV) ∞ (projection N s) := by
  apply ComplexFrames.totalMap_holomorphic _ _ _ (ContinuousLinearMap.fst ℂ V (V →L[ℂ] V))
  intro i y hc _ z
  exact (local_exact N i (y := y) hc).2 z

theorem retraction_left : Function.LeftInverse (retraction N s) (inclusion N s) :=
  (endFrames P s).totalMap_left (frames N s) (fun y => includeEnd P y.val)
    (fun y => split P y.val) (fun y => (exact_sequence P y.val).2.2.2)

theorem split_exact_sequence (hN : N.Regular) :
    ContMDiff ((IV).prod 𝓘(ℂ,V →L[ℂ] V)) ((IV).prod 𝓘(ℂ,J)) ∞ (inclusion N s) ∧
    ContMDiff ((IV).prod 𝓘(ℂ,J)) ((IV).prod IV) ∞ (projection N s) ∧
    ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,J)) (𝓘(ℝ,V).prod 𝓘(ℝ,V →L[ℂ] V)) ∞ (retraction N s) ∧
    Function.LeftInverse (retraction N s) (inclusion N s) ∧
    ∀ y : {x : X // P.f x = s}, Function.Injective (includeEnd P y.val) ∧
      LinearMap.range (includeEnd P y.val) = LinearMap.ker (project P y.val) ∧
      Function.Surjective (project P y.val) :=
  ⟨inclusion_holomorphic N s,projection_holomorphic N s,smooth_retraction N hN s,
    retraction_left N s,(holomorphic_exact N s).2.2.2⟩

end NonlinearBKNMorphism.Linearization.Curved.VerticalJet
