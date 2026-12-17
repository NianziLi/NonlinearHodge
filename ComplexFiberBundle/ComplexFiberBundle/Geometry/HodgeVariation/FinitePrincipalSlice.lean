import ComplexFiberBundle.Geometry.HodgeVariation.MeasuredPrincipalSlice
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteJointLifts
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open TensorJet FramedJet BundleTypes CompactJet SliceChart JointReal
open Exponential.UnitSection
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Marked.FramedAtlas
variable {Q E₀ S G ι κ η Z : Type*}
    [TopologicalSpace Q] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas Q E₀ S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E₀ Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]
    (V : FramedAtlas A j H u) (pr : Principal A D H)
    (h : FrameAtlas.Compatible A (V.chartFamily pr))
    [FiniteDimensional ℂ Z] (hg : ComplexSemisimple H e)
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [CompleteSpace F₀]
    (hu : fixedPair A H e F₀ u)
    {k n : ℕ} {W : Fin k → Set ℂ} {μ : ∀ a, Measure (W a)} (i : Fin k → κ)
    {p : FixedTensor (κ × η × G) (ℂ × Z) Z}
    (hp : FrameAtlas.Carries A (V.frameAtlas pr h) u p)


variable {E B N : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    {I : E →L[ℂ] FullArray Z μ n} {L₀ : FullArray Z μ n →L[ℂ] E}
    {U : B →L[ℂ] E} {D₀ : E →L[ℂ] N}
    {W₁ M₁ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [CompleteSpace M₁]
    {K : W₁ →L[ℂ] M₁} {l : W₁ →L[ℂ] E}
    {Base α : Type*} {c : Base → α → OpenPartialHomeomorph S ℂ}
    {q : Joint F₀ A c H e}

omit [CompleteSpace F₀] in
include hp in
/-- At a marked representative use the differential of a group
action, the low and gauge fixed high equations, and semiharmonic
tangent coordinates. The chart uses the same finite disks and the
same orbit set as the original family comparison. -/
theorem slice_from_representatives [CompactSpace S]
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (hl : Function.LeftInverse L₀ I)
    (hs : Function.Surjective D₀) (hi : Function.Injective U)
    (hK : Function.Surjective K)
    (hk : ∀ x, K x = 0 → D₀ (l x) = 0)
    (h₀ : ∀ x, K x = 0 → l x ∈ range U → x = 0)
    {F : E → N} (hF : F 0 = 0) (sF : ContDiffAt ℂ 1 F 0) (dF : HasFDerivAt F D₀ 0)
    {f : W₁ → M₁} (hf : f 0 = 0) (sf : ContDiffAt ℂ 1 f 0) (df : HasFDerivAt f K 0)
    {a : B × W₁ → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + l x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (π : W₁ → Joint F₀ A c H e) (hπ : π 0 = q) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    let C := V.jetCoordinates pr h hg
    let R := RepresentsArray (W := W) (μ := μ) (n := n) (c := c)
      (F := F₀) (A := A) C p i
    ∀ r : CompactReduction (V.asAdjoint pr hg),
    let P : HiggsData (V.asAdjoint pr hg) := ⟨V.asHiggs pr hg hu,r⟩
    ∀ (M : HitchinConnection P (V.asJet pr hg))
      (lam : κ → ℂ → ℂ),
      (∀ k, ContinuousOn (lam k) (j.e k).target) →
      (∀ y : JointTangent P, ∃ s, base_condition s lam ∧ jointClass P s = y ∧
        ∃ x, K x = 0 ∧ FullRows i (I (l x)) (C.semiRead M s)) →
      range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n) →
      (∀ z, D₀ z = 0 → I z ∈ closure {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)}) →
      (∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L₀ y) = y ∧ F (L₀ y) = 0) →
      (∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) →
      ∃ (d : ℕ) (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P)
        (T : (Fin d → ℂ) →L[ℂ] W₁) (s : (Fin d → ℂ) → W₁),
        Function.Bijective ((jointClass P).comp β) ∧ (∀ h, base_condition (β h) lam) ∧
        (∀ h, K (T h) = 0) ∧ (∀ h, FullRows i (I (l (T h))) (C.semiRead M (β h))) ∧
        s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
        (∀ᶠ y in 𝓝 0, f (s y) = 0) ∧ (∀ᶠ z in 𝓝 0, f z = 0 → z ∈ range s) ∧
        ∃ (A' : SliceModel C V.φ p q)
          (b : (Fin A'.product.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
          ∀ y, A'.product.label y = π (s (b y)) := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro C R r P M lam hlam hsol ht hd hr hq
  obtain ⟨d,β,T,hβ,hbase,hT,hV⟩ := C.finite_lifts M i hw lam hlam (L₀ := I.comp l) hsol
  obtain ⟨s,h⟩ := V.measured_slice pr h hg hu i hp hm hw hc hl hs hi hK hT hk h₀
    hF sF dF hf sf df ha sa da hz π hπ r M β hβ ht hd hV hr hq
  exact ⟨d,β,T,s,hβ,hbase,hT,hV,h⟩

end Marked.FramedAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
