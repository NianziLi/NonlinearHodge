import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalRicci
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DetVelocity
import NonlinearBKNMorphism.Geometry.HarmonicMetric.LeviHorizontal

/-!
# The mixed Ricci identity for infinitesimal fiber isometries

A holomorphic lift acting isometrically on the fibers differentiates
the log determinant by the real part of its holomorphic divergence.
The resulting complex directional derivative is holomorphic on each
fiber and the mixed Levi form vanishes.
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

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet


open MetricChart Subfibrations

variable (c : ProductChart P E) (g : FiberwiseKahlerMetric P) {y : B × E}

/-- The derivative formula for a change of vertical frame along a
tangent vector. -/
theorem log_deriv (hy : y ∈ c.c.target) (w : B × E) (K : E →L[ℂ] E)
    (h : ∀ a b : E, fderiv ℝ (fun z => pairing c g z a b) y w =
      -pairing c g y (K a) b - pairing c g y a (K b)) :
    fderiv ℝ (logGram g c) y w = -2 * (DetMetric.detD E K).re := by
  let p : ℝ → B × E := fun t => y + t • w
  have h₀ : p 0 = y := by simp [p]
  have dp : HasDerivAt p w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const w).const_add y)
  have chain {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : B × E → V}
      (hf : ContDiffAt ℝ ∞ f y) : HasDerivAt (fun t => f (p t)) (fderiv ℝ f y w) 0 := by
    rw [← h₀] at hf
    have ht := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dp
    rw [h₀] at ht
    exact ht
  refine (chain (logGram_smooth g c hy)).unique ?_
  apply DetMetric.log_velocity (hermitian c g hy) K (h := fun t => pairing c g (p t))
  · intro a b
    rw [h₀,form_eq]
  · intro a b
    rw [form_eq,form_eq,← h]
    exact chain (pairing_smooth c g hy a b)

/-- The rate endomorphism acts by the infinitesimal pullback formula
on the Hermitian pairing. -/
def ActsIsometrically (F : B → B × E → E) : Prop :=
  ∀ (z : B × E), z ∈ c.c.target → ∀ (v : B) (a b : E),
    let K := fderiv ℂ (fun q => F v (z.1,q)) z.2
    fderiv ℝ (fun p => pairing c g p a b) z (v,F v z) =
      -pairing c g z (K a) b - pairing c g z a (K b)

theorem log_orthogonal (F : B → B × E → E)
    (hc : ∀ z ∈ c.c.target, ∀ v, DifferentiableAt ℂ (fun q => F v (z.1,q)) z.2)
    (hi : ∀ z ∈ c.c.target, ∀ v, F (Complex.I • v) z = Complex.I • F v z)
    (hp : ActsIsometrically c g F) (hy : y ∈ c.c.target) (v : B) (a : E) :
    levi (logGram g c) y ![(v,F v y),(0,a)] = 0 := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let U := {z : E | (y.1,z) ∈ c.c.target}
  have ho : IsOpen U := c.c.open_target.preimage (continuous_const.prodMk continuous_id)
  have hy' : y.2 ∈ U := hy
  let f := fun z => F v (y.1,z)
  let K := fderiv ℂ f
  let q := fun z => (-2 : ℂ) * DetMetric.detD E (K z)
  have hF : DifferentiableOn ℂ f U := fun z hz => (hc (y.1,z) hz v).differentiableWithinAt
  have hK := ((MultiComplexRegularity.differentiableOn_contDiffOn_complex ho hF).contDiffAt
    (ho.mem_nhds hy')).fderiv_right (m := ∞) (by simp)
  have hq : DifferentiableAt ℂ q y.2 := (differentiableAt_const _).mul
    ((DetMetric.detD E).differentiableAt.comp _ (hK.differentiableAt (by simp)))
  have dx : DifferentiableAt ℂ (fun z => (v,f z)) y.2 :=
    (differentiableAt_const _).prodMk (hc y hy v)
  refine mixed_levi_zero (logGram_smooth g c hy) dx hq ?_ ?_ a
  · filter_upwards [ho.mem_nhds hy'] with z hz
    have e := log_deriv c g (y := (y.1,z)) hz _ _ (hp _ hz v)
    exact e.trans (by simp [q,K,f])
  · filter_upwards [ho.mem_nhds hy'] with z hz
    have h₁ : (fun r => F (Complex.I • v) (y.1,r)) =ᶠ[𝓝 z]
        fun r => Complex.I • f r :=
      (ho.eventually_mem hz).mono fun r hr => hi (y.1,r) hr v
    have h₂ := ((hc (y.1,z) hz v).hasFDerivAt.const_smul Complex.I).fderiv
    have e := log_deriv c g (y := (y.1,z)) hz _ _ (hp _ hz (Complex.I • v))
    change fderiv ℝ (logGram g c) (y.1,z) (Complex.I • v, F (Complex.I • v) (y.1,z)) =
      -2 * (DetMetric.detD E (fderiv ℂ (fun r => F (Complex.I • v) (y.1,r)) z)).re at e
    change fderiv ℂ (fun r => Complex.I • f r) z = Complex.I • K z at h₂
    rw [h₁.fderiv_eq,h₂,hi (y.1,z) hz, map_smul (DetMetric.detD E)] at e
    refine e.trans ?_
    simp [q,K,f]

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
