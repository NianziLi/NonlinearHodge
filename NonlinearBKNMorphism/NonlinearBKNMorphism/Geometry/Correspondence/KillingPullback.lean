import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicHarmonicSection

/-!
# The harmonic pullback theorem for a metric-adapted Higgs field

Use the Killing equation for sections of the real form on each fiber.
It is tested in arbitrary fiber coordinates using only the vertical
complex structure and the vertical metric. No choice of a total-space
atlas or any Hamiltonian hypothesis enters the statement.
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

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open Graphs.Hamiltonian.GeometricData Graphs.SmoothMorphism
open Bochner VectorField

local instance sectionKillingBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance sectionKillingDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local instance sectionKillingComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- The Lie derivative of the Riemannian metric on a fiber vanishes.
A test consists of a fiber parametrization with complex-linear
differential, the pullback metric and the representative of the
real field in those coordinates. -/
def FiberKilling (g : FiberwiseKahlerMetric P) (s : S)
    (Z : (x : {y : X // P.f y = s}) → P.T10 x.val) : Prop :=
  ∀ (p : E → X) (z : E) (W : E → E) (k : E → E → E → ℝ),
    (∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × E) ∞ p y ∧
      ∃ (hy : P.f (p y) = s) (e : E ≃ₗ[ℝ] verticalSpace B E P.f (p y)),
        (∀ a, (e a).val = Global.D E (B × E) p y a) ∧
        (∀ a, e (Complex.I • a) = P.J (p y) (e a)) ∧
        e (W y) = realRepresentative _ (Z ⟨p y,hy⟩) ∧
        ∀ a b, k y a b = g.omegaRel.form (p y) (e a) (P.J (p y) (e b))) →
    ∀ a b, metricLie k W z a b = 0

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {u : SmoothSection B E P.f}

theorem Centered.killing_of_real_form (C : Centered P u)
    (H : RealConnection B E P.f) (A : AlmostConnection P) (D : QuotientDbar P)
    (r : RealFormData P θ) (hgen : GeneratorSections P θ r.conjugate)
    (hk : ∀ s, ∀ Z ∈ r.k s, FiberKilling g s Z)
    {t : B} (ht : t ∈ C.base.target) :
    (C.data (kahlerOperators g A D θ r.conjugate)).KillingAt t := by
  have hy : (t,(0:E)) ∈ C.total.target := by
    have h := C.target (C.base.map_target ht)
    rwa [C.base.right_inv ht] at h
  let V := (fun z : E => (t,z)) ⁻¹' C.total.target
  have hV : IsOpen V := C.total.open_target.preimage (continuous_const.prodMk continuous_id)
  have h₀ : (0:E) ∈ V := hy
  intro v
  refine ⟨C.real_part_hol g A D hgen ht v,?_⟩
  apply hk (C.base.symm t) _ (r.intrinsic_mem _ (C.direction t v)) (C.slice t)
  filter_upwards [hV.eventually_mem h₀] with z hz
  have hs : Function.Surjective (MetricChart.back C.product hz) := by
    intro w
    refine ⟨C.product.frame (C.total.map_target hz) (graph10 P _ w),?_⟩
    exact (MetricChart.back_frame C.product hz (graph10 P _ w)).trans (realRepresentative_graph10 _ w)
  let e := LinearEquiv.ofBijective (MetricChart.back C.product hz)
    ⟨MetricChart.back_injective C.product hz,hs⟩
  refine ⟨C.slice_smooth hz,C.product.projection hz,e,fun a => (C.slice_back hz a).symm,
    MetricChart.back_complex C.product hz,?_,?_⟩
  · rw [C.real_part_frame g A D hz]
    exact MetricChart.back_frame C.product hz _
  · intro a b
    have hi := connectionTwo_induces g H
    rw [C.metric_slice A D hi hz,plot_eval,C.slice_back hz,C.slice_back hz,
      MetricChart.back_complex C.product hz]
    exact hi.restricts _ _ _

/-- Theorem 4.28 for an arbitrary Kähler connection and a real form
of holomorphic Killing fields. The result uses the two given quotient
operators and the total flat connection constructed from them. -/
theorem harmonic_bundle_along_section [PreconnectedSpace Y]
    (r : RealFormData P θ) (hk : ∀ s, ∀ Z ∈ r.k s, FiberKilling g s Z)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hp : PreservesFiberForm g H)
    (hf : RealChart.Flat (totalConnection P H θ r.conjugate r.smooth))
    (hg : PseudoFlat H θ) :
    IntrinsicHarmonic g A D θ r.conjugate (totalConnection P H θ r.conjugate r.smooth) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  obtain ⟨C,hC⟩ := Graphs.DolbeaultModel.base_atlas P D (hg.bracketClosed hd hD)
  have hθ := harmonic_integrable (r.relative_of_operators ha hd hA hD) hd hf hg C hC
  have hK := totalConnection_spec P H A D θ r.conjugate r.smooth ha hd
  refine ⟨C,hC,hθ,?_⟩
  intro u hu hflat
  obtain ⟨F,h,hs,hm,_,hc⟩ := harmonic_from_integrable g H A D θ r.conjugate u C.toCover hC
    hθ ha hd hA hD hp r.smooth
    (fun U _ _ ht => U.killing_of_real_form H A D r (r.frame_expansion.sections H) hk ht)
    hK hf hu hflat
  exact (SectionSimpson.of_centered (K := totalConnection P H θ r.conjugate r.smooth)
    hθ hu hA hD F h hs hm fun i s hi => (hc i s hi).2).harmonic

/-- The same conclusion with the original flat connection, specified
by its two quotient splittings, and a fixed simultaneous section. -/
theorem harmonic_pullback [PreconnectedSpace Y] {K : RealConnection B E P.f}
    (r : RealFormData P θ) (hk : ∀ s, ∀ Z ∈ r.k s, FiberKilling g s Z)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hp : PreservesFiberForm g H)
    (hK : IsTotalConnection P A D θ r.conjugate K)
    (hf : RealChart.Flat K) (hg : PseudoFlat H θ)
    (hu : IsHiggsSection P u D θ) (hflat : IsFlat u K) :
    ∃ (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
      (hθ : (Graphs.realHiggs P θ).Integrable C.toCover),
      HarmonicPullback g A D θ r.conjugate K C hC hθ u hu := by
  have e := totalConnection_unique P A D θ r.conjugate hK
    (totalConnection_spec P H A D θ r.conjugate r.smooth ha hd)
  subst K
  obtain ⟨C,hC,hθ,h⟩ := harmonic_bundle_along_section r hk ha hd hA hD hp hf hg
  exact ⟨C,hC,hθ,h u hu hflat⟩

end NonlinearBKNMorphism.HarmonicMetric
