import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity

/-!
# Reading the tangent space in a compatible complex atlas

The chart differential and its inverse identify the original real model
with the tangent model of the complex manifold. This identification
also gives the derivative of any map with the source atlas changed.
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates.Cover

variable {D E X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace D X]
  {J : X → D →ₗ[ℝ] D} (C : Cover J E)

def realFrame (x : X) : E ≃ₗ[ℝ] D where
  toLinearMap := (realD E D (C.atPoint x).e.symm ((C.atPoint x).e x)).toLinearMap
  invFun := realD D E (C.atPoint x).e x
  right_inv := (C.atPoint x).left (C.mem x)
  left_inv := by
    have h := (C.atPoint x).right ((C.atPoint x).e.map_source (C.mem x))
    rw [(C.atPoint x).e.left_inv (C.mem x)] at h
    exact h

theorem realFrame_I (x : X) (v : E) :
    C.realFrame x (Complex.I • v) = J x (C.realFrame x v) := by
  have e := (C.atPoint x).cr_inv ((C.atPoint x).e.map_source (C.mem x)) v
  rw [(C.atPoint x).e.left_inv (C.mem x)] at e
  exact e

variable [FiniteDimensional ℝ D] {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace Z] [ChartedSpace A Z] {f : X → Z}

theorem rechart_smooth (hc : C.Smooth) (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ f) :
    letI := C.charts
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,A) ∞ f := by
  let _ := C.charts
  intro x
  let c := C.atPoint x
  have h := (c.smooth_symm (hc x)).contMDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source (C.mem x)))
  apply contMDiffAt_iff_source.mpr
  exact ((hf _).comp (c.e x) h).contMDiffWithinAt

theorem rechart_realD [IsManifold 𝓘(ℝ,D) ∞ X] (hc : C.Smooth) (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ f)
    (x : X) (v : E) :
    letI := C.charts
    realD E A f x v = realD D A f x (C.realFrame x v) := by
  let _ := C.charts
  let c := C.atPoint x
  let y := c.e x
  have hy : y ∈ c.e.target := c.e.map_source (C.mem x)
  have h := (c.inverse y hy).mdifferentiableAt one_ne_zero
  have h₁ := (hf (c.e.symm y)).mdifferentiableAt (by simp)
  have e := realD_comp y h₁ h
  have eq : c.e.symm y = x := c.e.left_inv (C.mem x)
  rw [eq] at e
  have h₂ := (C.rechart_smooth hc hf x).mdifferentiableAt (by simp)
  have h₃ := h₁.comp y h
  have key : realD E A f x = realD E A (f ∘ c.e.symm) y := by
    unfold realD mfderiv
    rw [ite_eq_left h₂,ite_eq_left h₃]
    change fderivWithin ℝ ((chartAt A (f x)) ∘ f ∘ c.e.symm) (Set.range (id : E → E)) y =
      fderivWithin ℝ ((chartAt A (f (c.e.symm y))) ∘ f ∘ c.e.symm)
        (Set.range (id : E → E)) y
    rw [eq]
  rw [key,e]
  rfl

end NonlinearBKNMorphism.Graphs.ComplexCoordinates.Cover
