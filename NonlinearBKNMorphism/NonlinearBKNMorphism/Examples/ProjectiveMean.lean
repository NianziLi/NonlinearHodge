import NonlinearBKNMorphism.Examples.ProjectiveAtlas

/-!
# Proposition 5.37 with the correction given by an actual fiber integral

Take the full projective family and its projectivized subbundle in
the same ambient frames. The mean of the full family is the normalized
negative first Chern form, by integrating its horizontal block. The
corrected degree is the difference of slopes.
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

namespace SubbundleLines



local instance projectiveMeanSource : IsManifold 𝓘(ℝ,B × (Affine.Model k)) ∞ T := Graphs.realBaseSmooth (B × (Affine.Model k)) T
local instance projectiveMeanBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveMeanBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open GeometricData

omit [FiniteDimensional ℂ B] in
theorem induced_id (D : Gauge B E) : induced D (LinearIsometry.id : E →ₗᵢ[ℂ] E) = D := by
  funext x
  ext a w
  exact ext_inner_left ℂ fun v => induced_inner D (LinearIsometry.id : E →ₗᵢ[ℂ] E) x a v w

variable {A : AmbientLines P K Ω} (C : SubbundleLines F A j)
    (ind : Induces g R (fun x => bilinear (val Ω x))) (hΩ : SmoothTwo Ω)
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace S] [CompactSpace T] [T2Space T]

local notation "n₀" => Module.finrank ℂ B
local notation "A₁" s => induced (K s) (j s)
local notation "Z₀" => F.slice_of_induces ind hΩ

omit [SecondCountableTopology T] [MeasurableSpace S] [BorelSpace S] in
/-- The uncorrected transgression is smooth without a choice of
smooth frames or fiberwise identifications with a fixed model. -/
theorem mean_smooth : SmoothTwo (intrinsicTransgression hΩ (Z₀) 0) := by
  have hz : SmoothTwo (0 : Subfibrations.TwoForm B S) := by
    intro n p U ho hp
    exact contDiffOn_const (c := 0)
  have hf := P.smooth.comp F.smooth
  have hd := FiberAtlas.vertical_power_ne hf F.projection_surjective (Z₀)
  obtain ⟨D⟩ := FiberAtlas.exists_atlas hf F.projection_surjective (hΩ.pull F.smooth) hd
    (realReference W₀)
  unfold intrinsicTransgression
  rw [FiberAtlas.geometricCorrection_eq _ hf F.projection_surjective (hΩ.pull F.smooth)
    hd (hΩ.pull F.smooth) 0 D]
  intro n p U ho hp
  exact D.corrected_smooth hf (hΩ.pull F.smooth) hz p U ho hp

variable [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)]
    (U : SubbundleLines F A (fun _ => (LinearIsometry.id : E →ₗᵢ[ℂ] E)))

include U hη in
/-- The normalized integral over the full projective family. -/
theorem mean_formula (s : S) (a b : B) :
    val (intrinsicTransgression hΩ (Z₀) 0) s ![a,b] =
      -firstChern (K s) 0 a b / Module.finrank ℂ E := by
  rw [(U.atlas ind).pushforward ind hΩ hη,induced_id,U.dim,Nat.cast_add,Nat.cast_one]
  exact sub_zero _

universe u

variable {d : ℕ}
    {X' : Type u} [TopologicalSpace X'] [ChartedSpace (B × (Affine.Model d)) X']
    [IsManifold 𝓘(ℂ,B × (Affine.Model d)) 1 X']
    [MeasurableSpace X'] [BorelSpace X'] [SecondCountableTopology X']
    [CompactSpace X'] [T2Space X']
    {Q : ImmersedFamily (inducedJ P R) (B × Affine.Model d) X'}
    (D : SubbundleLines Q A (fun _ => (LinearIsometry.id : E →ₗᵢ[ℂ] E)))

include C D in
/-- The degree of the projectivized subbundle with the full ambient
fiber mean as its correction. -/
theorem projective_degree (hn : 0 < n₀) :
    F.canonicalDegree ind hΩ hη (intrinsicTransgression hΩ (Q.slice_of_induces ind hΩ) 0) =
      Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (K s) 0) / Module.finrank ℂ E -
      Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (A₁ s) 0) / ((k : ℝ) + 1) :=
  (C.atlas ind).projective_degree ind hΩ hη (mean_smooth (F := Q) ind hΩ)
    (mean_formula ind hΩ hη D) hn

end SubbundleLines
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
