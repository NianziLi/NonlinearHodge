import ComplexFiberBundle.Geometry.HodgeVariation.FlowSobolev
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitInvariantDerivative
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
open TensorJet FramedJet CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)

    (hb : b ∈ U) {φ : ι → ℂ → Z}
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)

variable (hn : Normal C R θ b φ)
open MeasureTheory
variable {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hn pr in
/-- The real Cauchy–Riemann defect is the derivative in the very same
Hilbert coordinates of a path in the orbit of the central pair. -/
theorem measured_orbit [T2Space Q] [CompactSpace S]
    (i : α → ι) (w : ∀ a, W a ⊆ (j.e (i a)).target)
    (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ))
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ Y : Base m → JetSpace μ n, Y b = 0 ∧ DifferentiableAt ℝ Y b ∧
      (∀ᶠ t in 𝓝 b, t ∈ U ∧ Rows i l (Y t) (fun k x => coord C R θ b k (t,x))) ∧
      ∀ v, ∃ r ψ χ, ∃ c : ℝ → JetSpace μ n,
        BundleFlow A (orbitField K b v) r ψ χ ∧ SmoothIsotopy M r χ ∧
        c 0 = 0 ∧ DifferentiableAt ℝ c 0 ∧
        (∀ᶠ t in 𝓝 0, Rows i l (c t) (fun k x => pathCoord C R θ b ψ k (t,x))) ∧
        fderiv ℝ c 0 1 = Complex.I • fderiv ℝ Y b v - fderiv ℝ Y b (Complex.I • v) := by
  obtain ⟨Y,hy,ht,_,hd⟩ := sobolev_orbit C h hb hn i w l μ n
  refine ⟨Y,hy,ht.self_of_nhds.2.1,ht.mono fun _ h' => ⟨h'.1,h'.2.2.1⟩,?_⟩
  intro v
  obtain ⟨r,ψ,χ,hf⟩ := bundleFlow (induced h hb v)
  obtain ⟨c,hc,dc,he,hc'⟩ := flow_sobolev C h hb hn v hf i w l μ n
  exact ⟨r,ψ,χ,c,hf,smoothDescent pr hf,hc,dc,he,hc'.unique (hd v)⟩

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hn pr in
/-- Real differentiability of the product family suffices for complex
differentiability of every invariant function complex differentiable on
the solution set. The latter can contain singularities. -/
theorem invariant_holomorphic [T2Space Q] [CompactSpace S]
    (i : α → ι) (w : ∀ a, W a ⊆ (j.e (i a)).target)
    (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ))
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {s : Set (JetSpace μ n)} {f : JetSpace μ n → V}
    (hf : DifferentiableWithinAt ℂ f s 0)
    (hs : ∀ᶠ t in 𝓝 b, ∀ y : JetSpace μ n,
      Rows i l y (fun k x => coord C R θ b k (t,x)) → y ∈ s)
    (hflow : ∀ X r ψ χ, Field A X → BundleFlow A X r ψ χ → SmoothIsotopy M r χ →
      ∀ᶠ t in 𝓝 0, ∀ y : JetSpace μ n,
        Rows i l y (fun k x => pathCoord C R θ b ψ k (t,x)) → y ∈ s ∧ f y = f 0) :
    ∃ Y : Base m → JetSpace μ n, Y b = 0 ∧
      (∀ᶠ t in 𝓝 b, t ∈ U ∧ Rows i l (Y t) (fun k x => coord C R θ b k (t,x))) ∧
      DifferentiableAt ℂ (f ∘ Y) b := by
  obtain ⟨Y,hy,dy,ht,hd⟩ := measured_orbit C pr h hb hn i w l μ n
  refine ⟨Y,hy,ht,invariant_derivative dy hy ?_ hf.hasFDerivWithinAt ?_⟩
  · filter_upwards [hs,ht] with t ht' ht''
    exact ht' _ ht''.2
  · intro v
    obtain ⟨r,ψ,χ,c,hf',hχ,hc,dc,he,hc'⟩ := hd v
    refine ⟨c,hc,dc,?_,hc'⟩
    filter_upwards [he,hflow _ _ _ _ (induced h hb v) hf' hχ] with t ht' ht''
    exact ht'' _ ht'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
