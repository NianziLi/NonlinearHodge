import NonlinearBKNMorphism.Geometry.Subbundles.AffineLines
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveImage

/-!
# The projective slope and adiabatic formulas in affine coordinates

The projective points determine their own normalized lifts, and the
incidence of the subbundle determines its coordinates. The ambient mean
is integrated over the full family. The action is specified only by the
projective velocities of lines.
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


namespace AffineLines

open GeometricData

variable {m : ℕ} (C : AffineLines P m E)
    (hd : ∀ s, DifferentiableAt ℝ (K s) 0)
    (hu : ∀ s, unitaryAt (K s) 0)
    (hF : ImageOfLines F C.point j)
    (ind : Induces g R (fun x => bilinear (val (C.dual K) x)))
    (hΩ : SmoothTwo (C.dual K))
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace T] [T2Space T]

local notation "n₀" => Module.finrank ℂ B
local notation "A₁" s => induced (K s) (j s)

section Mean
universe u
variable [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)] [CompactSpace S]
    {X' : Type u} [TopologicalSpace X'] [ChartedSpace (B × (Affine.Model m)) X']
    [IsManifold 𝓘(ℂ,B × (Affine.Model m)) 1 X']
    [MeasurableSpace X'] [BorelSpace X'] [SecondCountableTopology X']
    [CompactSpace X'] [T2Space X']
    {Q : ImmersedFamily (inducedJ P R) (B × Affine.Model m) X'}
    (hQ : ∀ s, Function.Bijective (C.point s ∘ Q.u ∘ Q.fiberInclusion s))

include hd hu hF hQ in
theorem projective_degree (hn : 0 < n₀) :
    F.canonicalDegree ind hΩ hη (intrinsicTransgression hΩ (Q.slice_of_induces ind hΩ) 0) =
      Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (K s) 0) / Module.finrank ℂ E -
      Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (A₁ s) 0) / ((k : ℝ) + 1) := by
  let A := C.ambient K hd hu
  let L := ImageOfLines.subbundle A hF
  let U := ImageOfLines.subbundle A (ImageOfLines.full (F := Q) C.point C.rank hQ)
  exact L.projective_degree ind hΩ hη U hn

end Mean

variable {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (hs : SmoothConjugateField P θbar) (H : F.PureLift) {l : ℝ}

local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

def acts (M : S → B → E →L[ℂ] E) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) : Prop :=
  ∀ s x, P.f x = s → ∀ b,
    LineVelocity (C.point s) x (M s b) (realVertical P x (θ.field x b)).val ∧
    LineVelocity (C.point s) x (M s b).adjoint (realVertical P x (θbar x (baseBar b))).val

include hd hu hF in
theorem split_adiabatic {M : S → B → E →L[ℂ] E} (h : C.acts M θ θbar)
    (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) (C.dual K) 0 (H.splitForm (C.dual K) η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (A₁ s) 0) := by
  let L := ImageOfLines.subbundle (C.ambient K hd hu) hF
  exact L.split_adiabatic hs ind hΩ H hη (M := M) h hn hl

end AffineLines

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
