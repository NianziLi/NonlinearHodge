import NonlinearBKNMorphism.Analysis.Vanishing.VectorBaseFrame
import NonlinearBKNMorphism.Analysis.Vanishing.VectorMetricAtlas

/-!
# Vanishing for holomorphic sections from Hermitian metrics

The base form determines the local orthonormal tangent frames used in
the Laplacian and in −iΛF. The fiber metric determines the unitary gauge
and Chern connection. The maximum principle applies to the global norm,
so only holomorphicity of the given section in every frame is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Complex Bochner ChernLu
open scoped Manifold RealInnerProductSpace

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S]

local instance vanishReal (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
local instance vanishComplete : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

namespace MetricFrame

variable (F : ∀ p : S, MetricFrame W V (chartAt E p)) (u : ∀ s, V s)
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

local notation "axes" => Tangent.orthonormal Ω hΩ

def chernFrame (p : S) : ChernFrame W V (Module.finrank ℂ E) (chartAt E p) :=
  (F p).toChern (axes p).basis (fun x hx i => ((axes p).regular x hx i).continuousAt)

local notation "R" => chernFrame F Ω hΩ

/-- Positivity of −iΛF in the two given Hermitian metrics. -/
def Semipositive : Prop :=
  ∀ p x, x ∈ (chartAt E p).target → ∀ a : W,
    0 ≤ ⟪mean (R p).A x ((axes p).basis x) a,a⟫

variable (hu : Holomorphic F u) (hp : Semipositive F Ω hΩ)

include hu in
/-- The Weitzenböck formula with the exact (1,0) term of Remark 3.11. -/
theorem formula (p : S) {x : E} (hx : x ∈ (chartAt E p).target) :
    laplacian ((fun s => ‖u s‖ ^ 2) ∘ (chartAt E p).symm) x ((axes p).basis x) =
      2 * (∑ i, ‖prime (R p).A ((R p).unitary u) x ((axes p).basis x i)‖ ^ 2) +
      ⟪mean (R p).A x ((axes p).basis x) ((R p).unitary u x),(R p).unitary u x⟫ := by
  have h : (R p).Holomorphic u := hu p
  have hd (v : E) : prime (R p).A ((R p).unitary u) x v =
      differential (R p).A ((R p).unitary u) x v := by
    rw [prime, (R p).covariant_holomorphic u h x hx, smul_smul, I_mul_I, neg_one_smul]
    module
  simp_rw [hd]
  exact (R p).formula u h hx

variable [CompactSpace S] [ConnectedSpace S]

include hu hp in
theorem constant_norm : ∃ r : ℝ, ∀ s, ‖u s‖ ^ 2 = r :=
  section_norm_constant R u hu hp

include hu hp in
theorem parallel_kernel (p : S) {x : E} (hx : x ∈ (chartAt E p).target) :
    differential (R p).A ((R p).unitary u) x = 0 ∧
    mean (R p).A x ((axes p).basis x) ((R p).unitary u x) = 0 :=
  parallel_and_kernel R u hu hp p hx

include hp in
/-- Vanishing at one strictly positive point implies vanishing of the
space of global holomorphic sections. -/
theorem vanishing (p : S)
    (hpos : ∀ z : W, z ≠ 0 → 0 <
      ⟪mean (R p).A (chartAt E p p) ((axes p).basis (chartAt E p p)) z,z⟫) :
    ∀ a : ∀ s, V s, Holomorphic F a → a = 0 :=
  fun a ha => section_vanishes R a ha hp p
    ((chartAt E p).map_source (mem_chart_source E p)) hpos

end MetricFrame

end NonlinearBKNMorphism.Vanishing.Vector
