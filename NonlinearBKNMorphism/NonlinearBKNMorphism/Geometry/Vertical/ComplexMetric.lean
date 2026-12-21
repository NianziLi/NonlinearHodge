import NonlinearBKNMorphism.Geometry.Vertical.ComplexCovariant
import NonlinearBKNMorphism.Geometry.Vertical.ChernValue

/-!
# Metric compatibility for complexified directions

The Hermitian form in this development is conjugate-linear in its
first argument. Consequently, the conjugate tangent vector differentiates
the first slot, on the total space and on any pullback.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.Vertical.Native
open HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IX" => 𝓘(ℝ,B × E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open VectorField Coupling Coupling.Global Graphs.Hamiltonian Graphs.ComplexCoordinates
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner


open Complex Graphs NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault

local instance realBaseComplexified : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

omit [FiniteDimensional ℝ E] in
private theorem complex_pairing
    (h : Hermitian E (ContinuousLinearMap.lsmul ℝ ℂ (E := E) I).toLinearMap)
    (a b c d e f : E) :
    ((h.form e b + h.form a c) + I * (h.form f b + h.form a d)) / 2 =
      h.form ((2:ℂ)⁻¹ • (e+I • (-f))) b + h.form a ((2:ℂ)⁻¹ • (c+I • d)) := by
  have hl (x y : E) : h.form x (I • y) = I * h.form x y := h.linear_I _ _
  have ha : h.form (I • f) b = -I * h.form f b := by
    rw [h.symm (I • f) b,hl,star_mul,show star I = -I from Complex.conj_I,← h.symm f b,mul_comm]
  have hc (w : E) : (2 : ℂ)⁻¹ • w = (2 : ℝ)⁻¹ • w := by
    simpa using IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹) w
  rw [hc,hc,smul_neg,map_smul,LinearMap.smul_apply,map_add,LinearMap.add_apply,map_neg,
    LinearMap.neg_apply,ha,map_smul,map_add,hl,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

namespace FiberConnection

variable (H : RealConnection B E P.f) (g : FiberwiseKahlerMetric P) (A : AlmostConnection P)
    (D : QuotientDbar P) (L : FiberConnection P E)

universe m n
variable {T : Type m} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {M : Type n} [TopologicalSpace M] [ChartedSpace T M]
    (f : M → X) (σ τ : ∀ s, P.T10 (f s)) {s : M}

local notation "IT" => 𝓘(ℝ,T)
local notation "IE" => 𝓘(ℝ,E)

/-- The metric identity of 2.17 and 2.21 in complexified directions. -/
theorem metric_complex (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hp : PreservesFiberForm g H) (hL : L.FiberMetric g)
    (i : X) (hi : f s ∈ (L.chart i).c.source)
    (hf : MDifferentiableAt IT IX f s)
    (hσ : MDifferentiableAt IT IE (components (L.chart i) f σ) s)
    (hτ : MDifferentiableAt IT IE (components (L.chart i) f τ) s) (v : CVec T) :
    let p := fun t => hermitian g (f t) (σ t) (τ t)
    (mder p s (vr v) + I * mder p s (vi v)) / 2 =
      hermitian g (f s) (L.complexCovariant A D f σ s (barV v)) (τ s) +
      hermitian g (f s) (σ s) (L.complexCovariant A D f τ s v) := by
  let C := L.chart i
  have eq := L.metric_along H g A D f σ τ ha hd hp hL i hi hf hσ hτ
  have hn : L.covariant A D f σ s (-(vi v)) = -L.covariant A D f σ s (vi v) := by
    simpa using (L.direction_linear A D f σ s (vi v) 0 (-1)).2
  dsimp only
  rw [eq,eq,complexCovariant_apply,complexCovariant_apply,vr_barV,vi_barV,hn]
  simp only [← form_frame C g hi,map_smul (C.frame hi),map_add (C.frame hi),map_neg (C.frame hi)]
  exact complex_pairing (MetricChart.hermitian C g (C.c.map_source hi)) _ _ _ _ _ _

end FiberConnection
end NonlinearBKNMorphism.Vertical.Native
