import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFlatness
import NonlinearBKNMorphism.Geometry.FlatBundles.TransverseLinearSliceThroughPoint

/-!
# Regular points above a dense set of values

For a surjective holomorphic map of complex manifolds of the same
dimension we use equal-dimensional Sard in countably many domain
charts. Neither finiteness nor properness of the map is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B : Type u} {S : Type w}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)


local instance sardModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance sardModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance sardSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance sardSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S


open MeasureTheory Set ComplexFiberBundle.Geometry.FlatBundles.LinearSlice
open Coupling.Global

set_option maxHeartbeats 1200000

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

omit [SecondCountableTopology S] [T2Space S] [T2Space M] in
include hp hol in
theorem regular_of_equal_dimension (surj : Function.Surjective p)
    (dim : Module.finrank ℂ D = Module.finrank ℂ B) :
    DenseRegular D B p := by
  let _ : MeasurableSpace B := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  let μ : Measure B := Measure.addHaar
  let e : B ≃L[ℂ] D := ContinuousLinearEquiv.ofFinrankEq dim.symm
  obtain ⟨R,hR,hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun r : M => (chartAt D r).source)
    (fun r => (chartAt D r).open_source.mem_nhds (mem_chart_source _ _))
  let _ : Countable R := hR.to_subtype
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨s,hs⟩
  let c := chartAt B s
  let k (r : M) := chartAt D r
  let F (r : M) := ((c ∘ p) ∘ (k r).symm) ∘ e
  let W (r : M) : Set B := {t | e t ∈ (k r).target ∧ p ((k r).symm (e t)) ∈ c.source}
  have hd (r : M) (t : B) (ht : t ∈ W r) : DifferentiableAt ℂ (F r) t := by
    have a := ((mdifferentiable_chart (I := 𝓘(ℂ,B)) s).mdifferentiableAt ht.2).comp
      ((k r).symm (e t)) (hol _)
    have b := (a.comp (e t) ((mdifferentiable_chart (I := 𝓘(ℂ,D)) r).symm.mdifferentiableAt
      ht.1)).differentiableAt
    exact b.comp t e.differentiableAt
  have good : ∀ᵐ z ∂μ, ∀ i : R, ∀ t ∈ W i.val, F i.val t = z →
      Function.Injective (fderiv ℂ (F i.val) t) :=
    ae_all_iff.mpr fun i => ae_regular_value μ _ _ (hd i.val)
  have hn : (c '' (c.source ∩ U)).Nonempty :=
    ⟨c s,s,⟨mem_chart_source _ _,hs⟩,rfl⟩
  obtain ⟨_,⟨q,⟨hq,hu⟩,rfl⟩,hz⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      ((c.isOpen_image_source_inter ho).measure_ne_zero μ hn) (ae_restrict_of_ae good)
  obtain ⟨y,rfl⟩ := surj q
  refine ⟨p y,hu,y,rfl,?_⟩
  have h : y ∈ ⋃ r ∈ R, (k r).source := by rw [show (⋃ r ∈ R, (k r).source) = univ from hcov]; trivial
  obtain ⟨r,hr,hy⟩ := mem_iUnion₂.mp h
  let t := e.symm (k r y)
  have he : e t = k r y := e.apply_symm_apply _
  have ht : t ∈ W r := by
    change e t ∈ (k r).target ∧ p ((k r).symm (e t)) ∈ c.source
    rw [he,(k r).left_inv hy]
    exact ⟨(k r).map_source hy,hq⟩
  have hF : F r t = c (p y) := by
    change c (p ((k r).symm (e t))) = _
    rw [he,(k r).left_inv hy]
  have hinj := hz ⟨r,hr⟩ t ht hF
  have hsurj : Function.Surjective (fderiv ℂ (F r) t) :=
    LinearMap.injective_iff_surjective (f := (fderiv ℂ (F r) t).toLinearMap) |>.mp hinj
  let g := (c ∘ p) ∘ (k r).symm
  have hg : DifferentiableAt ℝ g (e t) := by
    have a := ((mdifferentiable_chart (I := 𝓘(ℝ,B)) s).mdifferentiableAt ht.2).comp
      ((k r).symm (e t)) ((hp _).mdifferentiableAt (by simp))
    exact (a.comp (e t) ((mdifferentiable_chart (I := 𝓘(ℝ,D)) r).symm.mdifferentiableAt
      ht.1)).differentiableAt
  intro b
  obtain ⟨v,hv⟩ := hsurj (realD B B c (p y) b)
  have h₁ : fderiv ℝ (F r) t v = fderiv ℂ (F r) t v :=
    DFunLike.congr_fun ((hd r t ht).hasFDerivAt.restrictScalars ℝ).fderiv v
  have h₂ : fderiv ℝ (F r) t v = fderiv ℝ g (e t) (e v) :=
    DFunLike.congr_fun (hg.hasFDerivAt.comp t (e.hasFDerivAt.restrictScalars ℝ)).fderiv v
  rw [he] at h₂
  have h₃ : movedAxis (B := B) p r s (e v) y = realD B B c (p y) b :=
    (movedAxis_chart p hp hy hq (e v)).trans (h₂.symm.trans (h₁.trans hv))
  refine ⟨baseAxis r (e v) y,?_⟩
  rw [← unmove p hp hq,h₃]
  exact Bochner.MetricTensor.chartInverse_forward c contMDiffOn_chart contMDiffOn_chart_symm _ hq _

end NonlinearBKNMorphism.Subfibrations.Cartesian
