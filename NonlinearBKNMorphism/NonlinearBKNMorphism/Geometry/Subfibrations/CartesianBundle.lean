import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalIntegrability
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicRelativeAtlas
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComplex
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianTrivialization

/-! # The complex fiber bundle of a smooth base change -/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


open RelativeAtlas
open private product from NonlinearBKNMorphism.Geometry.Correspondence.RelativeAtlasCoordinates

theorem bundle_probes : Vertical.Probes P.J := by
  intro x
  obtain ⟨c,hc⟩ := adapted_at P x
  let a := product (P := P) c
  have hx : x ∈ a.c.source := hc
  refine ⟨a.g,fun _ _ eq => a.fiber_injective hx eq,?_⟩
  filter_upwards [a.c.open_source.eventually_mem hx] with y hy
  exact ⟨a.fiberAt hy,a.cr y hy⟩

namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance baseChangeRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance baseChangeReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

omit [T2Space M] [SecondCountableTopology M] in
theorem probes :
    letI := atlas P p hp
    Vertical.Probes (verticalJ P p hp) := by
  let _ := atlas P p hp
  intro t
  obtain ⟨φ,hφ,hreg⟩ := bundle_probes P t.val.2
  let u := forget p P.f
  have hu := (smooth P p hp).right
  have d := (hu t).continuousAt.eventually hreg
  have eq : ∀ᶠ z in 𝓝 t, ∀ v : verticalSpace D V («over» p P.f) z,
      realD E V (φ ∘ u) z v.val =
        realD (B × V) V φ z.val.2 (fiberEquiv P p hp z v).val := by
    filter_upwards [d] with z hz
    intro v
    rw [realD_comp z (hz.1.mdifferentiableAt (by simp)) ((hu z).mdifferentiableAt (by simp))]
    rfl
  refine ⟨φ ∘ u,?_,?_⟩
  · intro v w hw
    exact (fiberEquiv P p hp t).injective (hφ
      ((eq.self_of_nhds v).symm.trans (hw.trans (eq.self_of_nhds w))))
  · filter_upwards [d,eq] with z hz de
    refine ⟨hz.1.comp z (hu z),?_⟩
    intro v
    rw [de,de,fiberEquiv_complex]
    exact hz.2 _

instance countable {X M S : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [SecondCountableTopology M] [SecondCountableTopology X] (p : M → S) (f : X → S) :
    SecondCountableTopology (Cartesian p f) :=
  TopologicalSpace.secondCountableTopology_induced (Cartesian p f) (M × X) Subtype.val

/-- Smooth base change preserves the entire relative complex bundle.
The base map need not be submersive or even holomorphic. -/
def bundle (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) :
    letI := atlas P p hp
    letI := manifold P p hp
    ComplexFiberBundleOver D V (Cartesian p P.f) M Y := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have hs := (smooth P p hp).left
  have h := (probes P p hp).frame hs
  exact
    { f := «over» p P.f
      surjective := over_surjective P p
      smooth := hs
      locallyTrivial := smooth_trivialization P p hp
      J := verticalJ P p hp
      square := vertical_square P p hp
      smooth_J := Vertical.smooth h
      integrable := Vertical.integrable (vertical_square P p hp) h }

end Cartesian
end NonlinearBKNMorphism.Subfibrations
