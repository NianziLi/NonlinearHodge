import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
Pass from holomorphic frames of a given family of complex vector spaces
to a Mathlib vector bundle. The identifications of the original fibers
with the constructed bundle commute with every local trivialization.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations

variable (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
  {T : Type*} [TopologicalSpace T] [ChartedSpace D T]
  (E : T → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K]

structure ComplexFrames where
  source : T → Set T
  isOpen : ∀ i, IsOpen (source i)
  mem : ∀ i, i ∈ source i
  frame : ∀ i x, x ∈ source i → E x ≃ₗ[ℂ] K
  change : T → T → T → K →L[ℂ] K
  reads : ∀ i j x (hi : x ∈ source i) (hj : x ∈ source j) (a : E x),
    change i j x (frame i x hi a) = frame j x hj a
  regular : ∀ i j x, x ∈ source i → x ∈ source j →
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,K →L[ℂ] K) ∞ (change i j) x

namespace ComplexFrames

variable {D E K} (C : ComplexFrames D E K)

def core : VectorBundleCore ℂ T K T where
  baseSet := C.source
  isOpen_baseSet := C.isOpen
  indexAt := id
  mem_baseSet_at := C.mem
  coordChange := C.change
  coordChange_self i x hx v := by
    obtain ⟨a,rfl⟩ := (C.frame i x hx).surjective v
    exact C.reads i i x hx hx a
  continuousOn_coordChange i j x hx :=
    (C.regular i j x hx.1 hx.2).continuousAt.continuousWithinAt
  coordChange_comp i j k x hx v := by
    obtain ⟨a,rfl⟩ := (C.frame i x hx.1.1).surjective v
    rw [C.reads i j x hx.1.1 hx.1.2,C.reads j k x hx.1.2 hx.2,C.reads i k x hx.1.1 hx.2]

instance holomorphic : C.core.IsContMDiff 𝓘(ℂ,D) ∞ where
  contMDiffOn_coordChange i j x hx := (C.regular i j x hx.1 hx.2).contMDiffWithinAt

theorem holomorphic_bundle : ContMDiffVectorBundle ∞ K C.core.Fiber 𝓘(ℂ,D) :=
  inferInstance

def identify (x : T) : E x ≃ₗ[ℂ] C.core.Fiber x := C.frame x x (C.mem x)

theorem identify_local (i x : T) (hi : x ∈ C.source i) (a : E x) :
    C.core.localTriv i ⟨x,C.identify x a⟩ = (x,C.frame i x hi a) :=
  Prod.ext rfl (C.reads x i x (C.mem x) hi a)

end ComplexFrames
end NonlinearBKNMorphism.Subfibrations
