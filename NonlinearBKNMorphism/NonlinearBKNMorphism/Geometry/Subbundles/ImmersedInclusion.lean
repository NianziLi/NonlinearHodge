import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveImmersion
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveFamily

/-!
# The canonical immersion in each presentation

The space of lines of the subbundle carries a canonical immersed
family over the given base. An immersed presentation of the subbundle
itself can be composed with this immersion.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles Subbundles.Projective537 Subbundles.Projective537.Affine
open Subfibrations
open Graphs Graphs.SmoothMorphism Transgression
open Subfibrations.ImmersedFamily.Projective
open Graphs.Hamiltonian.GeometricData
open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} {D : ProjectiveData B S E ι m}

local instance inclusionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance inclusionRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance inclusionT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance inclusionSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {T : Type*} [TopologicalSpace T] [ChartedSpace (B × Model k) T]
    (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

local instance inclusionT2' : T2Space (ℙ ℂ G) := Subbundles.Projective537.projective_t2
local instance inclusionSC' : SecondCountableTopology (ℙ ℂ G) := ProjectiveModel.secondCountable

namespace Preserves
open Graphs.ComplexCoordinates
local notation "H" => h.data hk
local notation "A₀" => B × Model k
local notation "X₀" => B × Model m

def immersed :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ I : TotalJ D.bundle, ImmersedFamily I A₀ (H).Space := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  intro I
  have ht : Nontrivial G := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [hk];simp)
  refine
    { u := h.inclusion hk
      smooth := h.smooth_inclusion hk
      surj := fun s => ⟨(H).pack s (Classical.arbitrary _),rfl⟩
      π := fun _ => LinearMap.fst ℂ B (Model k)
      projection := fun x v => ((H).base_deriv x v).symm
      onto := fun _ a => ⟨(a,0),rfl⟩
      hol := ?_
      immersion := fun x _ _ hv => h.inclusion_injective_derivative hk x hv }
  intro x v hv
  let t := h.inclusion hk x
  let w := realD A₀ X₀ (h.inclusion hk) x v
  have hw : w.1 = 0 := by rw [show w = _ from h.inclusion_derivative hk x v]; exact hv
  let u : verticalSpace B (Model m) D.proj t := ⟨w,(D.base_deriv t w).trans hw⟩
  exact (h.inclusion_complex hk x v).trans ((show Complex.I • w =
    (D.verticalJ t u).val from Prod.ext ((congrArg (Complex.I • ·) hw).trans
      (smul_zero Complex.I)) rfl).trans (I.vertical t u).symm)

theorem immersed_presents :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ I : TotalJ D.bundle, h.Presents hk (h.immersed hk I).u := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro I
  exact ⟨Equiv.refl _,rfl⟩


def through :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    letI := ProjectiveModel.charts (H).rank
    letI := ProjectiveModel.manifold (H).rank
    ∀ (I : TotalJ D.bundle) {J : TotalJ (H).bundle},
      ImmersedFamily J A₀ T → ImmersedFamily I A₀ T := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  letI := ProjectiveModel.charts (H).rank
  letI := ProjectiveModel.manifold (H).rank
  intro I J F
  have he (x : T) (v : A₀) :
      realD A₀ X₀ (h.inclusion hk ∘ F.u) x v =
        realD A₀ X₀ (h.inclusion hk) (F.u x) (realD A₀ A₀ F.u x v) :=
    DFunLike.congr_fun (realD_comp x ((h.smooth_inclusion hk (F.u x)).mdifferentiableAt
      (by simp)) ((F.smooth x).mdifferentiableAt (by simp))) v
  refine
    { u := h.inclusion hk ∘ F.u
      smooth := (h.smooth_inclusion hk).comp F.smooth
      surj := F.surj
      π := F.π
      projection := F.projection
      onto := F.onto
      hol := ?_
      immersion := fun x v hv hz => F.immersion x v hv
        (h.inclusion_injective_derivative hk _ ((he x v).symm.trans hz)) }
  intro x v hv
  let w := realD A₀ A₀ F.u x v
  have hw : realD A₀ B (H).proj (F.u x) w = 0 := (F.project x v).trans hv
  have hf : w.1 = 0 := ((H).base_deriv (F.u x) w).symm.trans hw
  let u : verticalSpace B (Model k) (H).proj (F.u x) := ⟨w,hw⟩
  have hi : realD A₀ A₀ F.u x (Complex.I • v) = Complex.I • w := by
    refine (F.hol x v hv).trans ((J.vertical (F.u x) u).trans ?_)
    change ((0 : B),Complex.I • w.2) = Complex.I • w
    exact Prod.ext ((smul_zero Complex.I).symm.trans (congrArg (Complex.I • ·) hf.symm)) rfl
  change realD A₀ X₀ (h.inclusion hk ∘ F.u) x (Complex.I • v) =
    I.J (h.inclusion hk (F.u x)) (realD A₀ X₀ (h.inclusion hk ∘ F.u) x v)
  rw [he,he,hi]
  exact (h.immersed hk I).hol (F.u x) w hf

theorem through_presents :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    letI := ProjectiveModel.charts (H).rank
    letI := ProjectiveModel.manifold (H).rank
    ∀ (I : TotalJ D.bundle) {J : TotalJ (H).bundle}
      (F : ImmersedFamily J A₀ T), Function.Bijective F.u → h.Presents hk (h.through hk I F).u := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  let := ProjectiveModel.charts (H).rank
  let := ProjectiveModel.manifold (H).rank
  intro I J F hf
  exact ⟨Equiv.ofBijective F.u hf,rfl⟩

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
