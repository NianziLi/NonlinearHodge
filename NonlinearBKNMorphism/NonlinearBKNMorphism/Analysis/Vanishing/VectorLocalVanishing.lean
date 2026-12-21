import NonlinearBKNMorphism.Analysis.Vanishing.VectorLocalFrames
import NonlinearBKNMorphism.Analysis.Vanishing.VectorBaseFrame

/-!
# Bochner vanishing in arbitrary local trivializations

The neighborhoods on which the fiber frames exist can be unrelated to
the preferred chart domains. For the maximum principle we restrict each
preferred chart to the corresponding neighborhood, retaining the original
base metric and the original orthonormal tangent basis.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector.LocalFrames

open Bochner
open scoped Manifold RealInnerProductSpace

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S]
    (L : LocalFrames W V) (hs : L.Smooth E) (u : ∀ s, V s)
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

local instance localReal (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
local instance localComplete : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

local notation "axes" => Tangent.orthonormal Ω hΩ

def chern (p : S) : ChernFrame W V (Module.finrank ℂ E) (L.cover.chart E p) :=
  (L.metric hs p).toChern (axes p).basis
    (fun x hx i => ((axes p).regular x hx.1 i).continuousAt)

local notation "R" => chern L hs Ω hΩ

/-- The same local test as in the unrestricted preferred charts. -/
def Semipositive : Prop := ∀ p : S, (R p).Positive

variable [CompactSpace S] [ConnectedSpace S] (hp : L.Semipositive hs Ω hΩ)

include hp in
theorem parallel_kernel (hu : L.Holomorphic u E) (p : S)
    {x : E} (hx : x ∈ (L.cover.chart E p).target) :
    differential (R p).A ((R p).unitary u) x = 0 ∧
    mean (R p).A x ((axes p).basis x) ((R p).unitary u x) = 0 := by
  let K := R
  have h := L.holomorphic u hs hu
  let _ := L.cover.charts E
  exact parallel_and_kernel K u h hp p hx

include hp in
/-- Remark 3.11 with frames given over arbitrary neighborhoods. -/
theorem vanishing (p : S)
    (hpos : ∀ z : W, z ≠ 0 → 0 <
      ⟪mean (R p).A (chartAt E p p) ((axes p).basis (chartAt E p p)) z,z⟫) :
    ∀ a : ∀ s, V s, L.Holomorphic a E → a = 0 := by
  intro a ha
  let K := R
  have h := L.holomorphic a hs ha
  let _ := L.cover.charts E
  exact section_vanishes K a h hp p ((chartAt E p).map_source (mem_chart_source E p)) hpos

end NonlinearBKNMorphism.Vanishing.Vector.LocalFrames
