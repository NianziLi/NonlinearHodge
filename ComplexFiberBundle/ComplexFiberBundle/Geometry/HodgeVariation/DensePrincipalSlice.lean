import ComplexFiberBundle.Geometry.HodgeVariation.SmoothJointSpan
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalSemiharmonicSlice
import ComplexFiberBundle.Geometry.HodgeVariation.RealizePrincipalField
import ComplexFiberBundle.Geometry.HodgeVariation.SobolevSliceLift
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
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
/-- Produce the local principal slice from the two original equations.
There is no separate high-level gauge condition. The theorem obtains a
finite-dimensional system of representatives of all smooth joint classes,
then takes a subspace transverse to the closed low orbit. -/
theorem slice_from_smooth_density [CompactSpace S] [T2Space S]
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (hl : Function.LeftInverse L₀ I)
    (hs : Function.Surjective D₀) (hi : Function.Injective U)
    (hK : Function.Surjective K)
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

    ∀ M : HitchinConnection P (V.asJet pr hg),
      range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n) →
      (∀ z, D₀ z = 0 → I z ∈ closure {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)}) →
      (∀ s : semiharmonicTriples P, ∃ x, K x = 0 ∧ FullRows i (I (l x)) (C.semiRead M s)) →
      (∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L₀ y) = y ∧ F (L₀ y) = 0) →
      (∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) →
      ∃ (d : ℕ) (T : (Fin d → ℂ) →L[ℂ] W₁) (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P),
        Function.Bijective ((jointClass P).comp β) ∧
        (∀ h, K (T h) = 0) ∧
        (∀ h, FullRows i (I (l (T h))) (C.semiRead M (β h))) ∧
        ∃ (e' : ℕ) (b : (Fin e' → ℂ) →L[ℂ] (Fin d → ℂ)) (s : (Fin e' → ℂ) → W₁),
          s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s (T.comp b) 0 ∧
          (∀ᶠ y in 𝓝 0, f (s y) = 0) ∧
          (∀ y, l (T (b y)) ∈ range U → y = 0) ∧
          ∃ (A' : SliceModel C V.φ p q)
            (u' : (Fin A'.product.d → ℂ) ≃L[ℂ] (Fin e' → ℂ)),
            ∀ y, A'.product.label y = π (s (u' y)) := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro C R r P M ht hd hsm hr hq
  have hn : C.Normal P p := V.normal pr h hg hu hp r
  obtain ⟨d,T,β,hβ,hT,hV,hspan⟩ := C.spanning_directions hg hn M i hw
    (V.realize_field pr h hg) hl ht hd hsm
  obtain ⟨e',b,s,hso,ss,ds,hsol,htr,hprod⟩ := product_from_density I L₀ hl ht hs hi hspan
    hK hT hF sF dF hf sf df ha sa da hz hr π hπ hq
  rw [V.orbit_rows_eq pr h hg hu i μ n p r] at hprod
  obtain ⟨A',u',hu'⟩ := hprod
  let J : SliceModel C V.φ p q :=
    ⟨k,n,i,W,μ,inferInstance,inferInstance,hm,hw,hc,A'⟩
  exact ⟨d,T,β,hβ,hT,hV,e',b,s,hso,ss,ds,hsol,htr,J,u',hu'⟩

end Marked.FramedAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
