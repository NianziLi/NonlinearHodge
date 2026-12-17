import ComplexFiberBundle.Geometry.HodgeVariation.MeasuredOrbit
import ComplexFiberBundle.Geometry.HodgeVariation.RechartedSobolev
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open FramedJet
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable
    [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)

open TensorJet

variable [CompleteSpace F] [CompactSpace S] [T2Space P]
    (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    {m : ℕ} {Ω : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    (R : Raw.Coordinates A Ω (ℂ × Z) Z)
open Exponential.UnitSection Exponential CompactJet MeasureTheory

/-- At every parameter the real Cauchy–Riemann defect in exponential
coordinates comes from a differentiable path of actual pullbacks. -/
def InvariantVariation (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    (R : Raw.Coordinates A Ω (ℂ × Z) Z) (b : Fin m → ℂ) : Prop :=
  letI := hc.chartRing
  letI := hc.chartAlgebra
  let h := U.compatible pr hc hu hj
  let B := U.frameAtlas pr h
  let C := U.jetCoordinates pr h hc
  ∃ Y : Raw.Coordinates B Ω (ℂ × Z) Z,
    Raw.PrincipalLaw Y H e ∧
    (∀ t ∈ Ω, FrameAtlas.Carries A B (fixedTensorAt R.J R.Φ t) (fixedTensorAt Y.J Y.Φ t)) ∧
    UnitSection.Normal C Y.J Y.Φ b U.φ ∧
      ∀ {α : Type} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
        (i : α → κ), (∀ a, W a ⊆ (j.e (i a)).target) →
        ∀ (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ))
          (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ),
        ∃ y : Base m → JetSpace μ n, y b = 0 ∧ DifferentiableAt ℝ y b ∧
          (∀ᶠ t in 𝓝 b, t ∈ Ω ∧ Rows i l (y t) (fun k x => coord C Y.J Y.Φ b k (t,x))) ∧
          (∀ v, ∃ r ψ χ, ∃ c : ℝ → JetSpace μ n,
            BundleFlow B (orbitField Y.K b v) r ψ χ ∧ SmoothIsotopy D r χ ∧
            c 0 = 0 ∧ DifferentiableAt ℝ c 0 ∧
            (∀ᶠ t in 𝓝 0, Rows i l (c t) (fun k x => pathCoord C Y.J Y.Φ b ψ k (t,x))) ∧
            fderiv ℝ c 0 1 = Complex.I • fderiv ℝ y b v - fderiv ℝ y b (Complex.I • v)) ∧
          ∀ {s : Set (JetSpace μ n)} {f : JetSpace μ n → ℂ},
            DifferentiableWithinAt ℂ f s 0 →
            (∀ᶠ t in 𝓝 b, y t ∈ s) →
            (∀ X r ψ χ, Field B X → BundleFlow B X r ψ χ → SmoothIsotopy D r χ →
              ∀ᶠ t in 𝓝 0, ∀ z : JetSpace μ n,
                Rows i l z (fun k x => pathCoord C Y.J Y.Φ b ψ k (t,x)) → z ∈ s ∧ f z = f 0) →
            DifferentiableAt ℂ (f ∘ y) b

theorem SobolevVariation.invariant (hb : b ∈ Ω) (ha : U.SobolevVariation pr hc hu hj R b) :
    U.InvariantVariation pr hc hu hj R b := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let h := U.compatible pr hc hu hj
  let B := U.frameAtlas pr h
  let C := U.jetCoordinates pr h hc
  obtain ⟨Y,hY,ht,hn,_⟩ := ha
  obtain ⟨hp,_,_⟩ := U.frameAtlas_principal pr h
  obtain ⟨hs,_,_,_⟩ := Raw.principalTensors Y hY hc hp
  refine ⟨Y,hY,ht,hn,?_⟩
  intro α _ W _ i w l μ _ n
  obtain ⟨y,hy,dy,ht',hd⟩ := measured_orbit C hp hs hb hn i w l μ n
  refine ⟨y,hy,dy,ht',hd,?_⟩
  intro s f hf hm ho
  apply invariant_derivative dy hy hm hf.hasFDerivWithinAt
  intro v
  obtain ⟨r,ψ,χ,c,hf',hχ,hc,dc,he,hc'⟩ := hd v
  refine ⟨c,hc,dc,?_,hc'⟩
  filter_upwards [he,ho _ _ _ _ (induced hs hb v) hf' hχ] with t ht' ht''
  exact ht'' _ ht'

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
