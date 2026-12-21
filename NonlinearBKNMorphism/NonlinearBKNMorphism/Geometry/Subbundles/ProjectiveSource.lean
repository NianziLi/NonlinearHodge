import NonlinearBKNMorphism.Geometry.Subbundles.ImmersedInclusion
import NonlinearBKNMorphism.Geometry.Products.GraphFrame
import NonlinearBKNMorphism.Geometry.Subfibrations.PureConnection

/-!
# The immersed family supplied by a complex cover

The source is a copy of the projectivization with its holomorphic
coordinates. Its real differential in the original atlas is exactly
the inverse coordinate derivative. Composition with the canonical
linear inclusion gives the subbundle family.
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
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance presentationBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance presentationRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance presentationT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance presentationSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable



open Graphs.ComplexCoordinates
local notation "X₀" => B × Subbundles.Projective537.Affine.Model m
set_option maxHeartbeats 750000


variable {J : D.Space → (B × Subbundles.Projective537.Affine.Model m) →ₗ[ℝ] (B × Subbundles.Projective537.Affine.Model m)} (C : Cover J (B × Subbundles.Projective537.Affine.Model m))

/-- The same projective bundle with the compatible complex charts. -/
def Source (_C : Cover J X₀) := D.Space

instance sourceTopology : TopologicalSpace (D.Source C) :=
  inferInstanceAs (TopologicalSpace D.Space)

instance sourceT2 : T2Space (D.Source C) := inferInstanceAs (T2Space D.Space)
instance sourceSC : SecondCountableTopology (D.Source C) :=
  inferInstanceAs (SecondCountableTopology D.Space)

instance sourceCompact [CompactSpace D.Space] : CompactSpace (D.Source C) :=
  inferInstanceAs (CompactSpace D.Space)

instance sourceCharts : ChartedSpace X₀ (D.Source C) := C.charts

instance sourceManifold : IsManifold 𝓘(ℂ,X₀) 1 (D.Source C) := C.manifold

instance sourceMeasurable : MeasurableSpace (D.Source C) := borel _
instance sourceBorel : BorelSpace (D.Source C) := ⟨rfl⟩

def toOriginal : D.Source C ≃ D.Space := Equiv.refl _

variable (hc : C.Smooth)

include hc

omit [T2Space S] [SecondCountableTopology S]
    [IsManifold 𝓘(ℂ,B) 1 S] in
theorem original_smooth :
    ContMDiff 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ (D.toOriginal C) :=
  C.rechart_smooth hc (f := id) contMDiff_id

omit [T2Space S] [SecondCountableTopology S] in
theorem original_deriv (x : D.Source C) (u : X₀) :
    realD X₀ X₀ (D.toOriginal C) x u = C.realFrame (D.toOriginal C x) u := by
  have e := C.rechart_realD hc (A := X₀) (f := id) contMDiff_id (D.toOriginal C x) u
  exact e.trans (DFunLike.congr_fun (realD_id (D := X₀) (D.toOriginal C x)) _)

omit hc

def frameProjection (hJ : ∀ x w, (J x w).1 = Complex.I • w.1)
    (x : D.Source C) : X₀ →ₗ[ℂ] B := by
  let T := (LinearMap.fst ℝ B (Subbundles.Projective537.Affine.Model m)).comp
    (C.realFrame (D.toOriginal C x)).toLinearMap
  have h (v : X₀) : T (Complex.I • v) = Complex.I • T v := by
    change (C.realFrame _ (Complex.I • v)).1 = Complex.I • (C.realFrame _ v).1
    rw [C.realFrame_I,hJ]
  exact
    { toFun := T
      map_add' := map_add T
      map_smul' := fun a b => by
        change T (a • b) = a • T b
        rw [← Complex.re_add_im a]
        simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,h] }

def familyOfCover (hc : C.Smooth) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ (I : TotalJ D.bundle), J = I.endomorphism → ImmersedFamily I X₀ (D.Source C) := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  intro I hI
  have hj (x) (v : X₀) : (J x v).1 = Complex.I • v.1 := by
    rw [hI]
    exact ((D.base_deriv x _).symm.trans (I.base x v)).trans
      (congrArg (Complex.I • ·) (D.base_deriv x v))
  refine
    { u := D.toOriginal C
      smooth := D.original_smooth C hc
      surj := D.bundle.surjective.comp (D.toOriginal C).surjective
      π := D.frameProjection C hj
      projection := ?_
      onto := ?_
      hol := ?_
      immersion := ?_ }
  · intro x v
    have hv := realD_comp x ((D.smooth_proj _).mdifferentiableAt (by simp))
      ((D.original_smooth C hc x).mdifferentiableAt (by simp))
    change _ = realD X₀ B (D.proj ∘ D.toOriginal C) x v
    rw [hv,ContinuousLinearMap.comp_apply,D.original_deriv C hc,D.base_deriv]
    rfl
  · intro x w
    let T := C.realFrame (D.toOriginal C x)
    exact ⟨T.symm (w,0),congrArg Prod.fst (T.apply_symm_apply (w,0))⟩
  · intro x v _
    change realD X₀ X₀ (D.toOriginal C) x (Complex.I • v) =
      I.J _ (realD X₀ X₀ (D.toOriginal C) x v)
    rw [D.original_deriv C hc,D.original_deriv C hc,C.realFrame_I]
    exact congrArg (fun N : D.Space → X₀ →ₗ[ℝ] X₀ => N _ _) hI
  · intro x v _ hv
    change realD X₀ X₀ (D.toOriginal C) x v = 0 at hv
    rw [D.original_deriv C hc] at hv
    exact (C.realFrame _).injective (hv.trans (map_zero _).symm)

theorem family_bijective (hc : C.Smooth) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ (I : TotalJ D.bundle) (e : J = I.endomorphism),
      Function.Bijective (D.familyOfCover C hc I e).u := by
  intro I e
  exact (D.toOriginal C).bijective

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
