import NonlinearBKNMorphism.Examples.ProjectiveTangent
import NonlinearBKNMorphism.Examples.ProjectiveMean

/-!
# Recognizing a projectivized subbundle by its image

In adapted ambient frames the subbundle is the fixed linear subspace.
The induced projective coordinates are determined by their ambient image.
No choice of a measurable or smooth fibre equivalence is needed.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor


open Subbundles Filter
open scoped LinearAlgebra.Projectivization InnerProductSpace Topology

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T}
    {Ω : Subfibrations.TwoForm (B × V) X}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "X₀" => B × V
local notation "π₀" => P.f ∘ F.u
local notation "J₀" => F.fiberInclusion


def projectiveMap (j : G →ₗᵢ[ℂ] E) : ℙ ℂ G → ℙ ℂ E :=
  Projectivization.map j.toLinearMap j.injective

structure ImageOfLines (F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T)
    (p : S → X → ℙ ℂ E) (j : S → G →ₗᵢ[ℂ] E) : Prop where
  dim : Module.finrank ℂ G = k+1
  injective : ∀ s, Function.Injective (p s ∘ F.u ∘ F.fiberInclusion s)
  covers : ∀ s, Set.range (projectiveMap (j s)) ⊆ Set.range (p s ∘ F.u ∘ F.fiberInclusion s)
  inside : ∀ s x, (P.f ∘ F.u) x = s → ∀ᶠ y in 𝓝 x,
    p s (F.u y) ∈ Set.range (projectiveMap (j s))

variable (A : AmbientLines P K Ω)

def ImageOfLines.subbundle (h : ImageOfLines F A.point j) : SubbundleLines F A j := by
  have : Nontrivial G := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [h.dim];simp)
  let r := fun s => Function.invFun (projectiveMap (j s))
  have he (s : S) (x : T) (hx : (P.f ∘ F.u) x = s) :
      ∀ᶠ y in 𝓝 x, A.point s (F.u y) = projectiveMap (j s) (r s (A.point s (F.u y))) :=
    (h.inside s x hx).mono fun _ hy => (Function.invFun_eq hy).symm
  have hb (s : S) (y : F.Fiber s) :
      A.point s (F.u (F.fiberInclusion s y)) =
        projectiveMap (j s) (r s (A.point s (F.u (F.fiberInclusion s y)))) :=
    (he s _ (show {x // (P.f ∘ F.u) x = s} from y).property).self_of_nhds
  refine ⟨h.dim,fun s => r s ∘ A.point s ∘ F.u,?_,he⟩
  intro s
  constructor
  · intro x y hxy
    exact h.injective s ((hb s x).trans
      ((congrArg (projectiveMap (j s)) hxy).trans (hb s y).symm))
  · intro q
    obtain ⟨y,hy⟩ := h.covers s (Set.mem_range_self q)
    exact ⟨y,Projectivization.map_injective (j s).toLinearMap (j s).injective
      ((hb s y).symm.trans hy)⟩

omit [IsManifold 𝓘(ℂ,B × Affine.Model k) 1 T] [FiniteDimensional ℂ E] in
theorem ImageOfLines.full (p : S → X → ℙ ℂ E) (hd : Module.finrank ℂ E = k+1)
    (hp : ∀ s, Function.Bijective (p s ∘ F.u ∘ F.fiberInclusion s)) :
    ImageOfLines F p (fun _ => (LinearIsometry.id : E →ₗᵢ[ℂ] E)) := by
  have he (q : ℙ ℂ E) : projectiveMap (LinearIsometry.id : E →ₗᵢ[ℂ] E) q = q := by
    induction q using Projectivization.ind with
    | h v hv => rfl
  exact ⟨hd,fun s => (hp s).1,fun s q _ => (hp s).2 q,
    fun _ _ _ => Eventually.of_forall fun _ => ⟨_,he _⟩⟩

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
