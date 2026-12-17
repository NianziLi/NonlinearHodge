import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicProduct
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

omit [CompleteSpace F₀] in
theorem orbit_rows_eq (μ : ∀ a, Measure (W a)) (n : ℕ) (p : FixedTensor (κ × η × G) (ℂ × Z) Z) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    let C := V.jetCoordinates pr h hg
    ∀ r : CompactReduction (V.asAdjoint pr hg),
    C.smoothVelocities (P := ⟨V.asHiggs pr hg hu,r⟩) p i μ n =
    orbitRows C V.φ p (W := fun p : Fin k × Component Z => W p.1)
      (fun a => i a.1) (fun a => projection Z a.2) (fun a => μ a.1) n := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro C r
  let P : HiggsData (V.asAdjoint pr hg) := ⟨V.asHiggs pr hg hu,r⟩
  have he (w : Values (V.frameAtlas pr h) Z) :
      readValue C (C.coefficient P) w = readValue C V.φ w := by
    funext a z
    by_cases hz : z ∈ (j.e a).target
    · have hφ : C.coefficient P a z = V.φ a z := by
        change (2 * Complex.I) • ((1 / (2 * Complex.I)) • V.table a z) = _
        rw [one_div,smul_inv_smul₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero),V.table_eq hz]
      simp only [readValue,dite_eq_left hz,corrected,hφ]
    · simp [readValue,hz]
  change {y | ∃ X : fields (V.frameAtlas pr h), FullRows i y (readValue C (C.coefficient P) (fixedOrbit (V.frameAtlas pr h) p X))} = _
  simp only [he]
  rfl
variable {E B N : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    {d : ℕ}
    {I : E →L[ℂ] FullArray Z μ n} {L₀ : FullArray Z μ n →L[ℂ] E}
    {U : B →L[ℂ] E} {D₀ : E →L[ℂ] N}
    {W₁ M₁ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [CompleteSpace M₁]
    {K : W₁ →L[ℂ] M₁} {l : W₁ →L[ℂ] E} {T : (Fin d → ℂ) →L[ℂ] W₁}
    {Base α : Type*} {c : Base → α → OpenPartialHomeomorph S ℂ}
    {q : Joint F₀ A c H e}

omit [CompleteSpace F₀] in
include hp in
/-- At a marked representative use the differential of a group
action, the low and gauge fixed high equations, and semiharmonic
tangent coordinates. The chart uses the same finite disks and the
same orbit set as the original family comparison. -/
theorem semiharmonic_slice
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (hl : Function.LeftInverse L₀ I)
    (hs : Function.Surjective D₀) (hi : Function.Injective U)
    (hK : Function.Surjective K)
    (hT : ∀ h, K (T h) = 0)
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
      (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P),
      Function.Bijective ((jointClass P).comp β) →
      C.OrbitRegular M p i μ n →
      range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n) →
      (∀ z, D₀ z = 0 → I z ∈ closure {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)}) →
      (∀ h, FullRows i (I (l (T h))) (C.semiRead M (β h))) →
      (∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L₀ y) = y ∧ F (L₀ y) = 0) →
      (∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) →
      ∃ s : (Fin d → ℂ) → W₁, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
        (∀ᶠ y in 𝓝 0, f (s y) = 0) ∧ (∀ᶠ z in 𝓝 0, f z = 0 → z ∈ range s) ∧
        ∃ (A' : SliceModel C V.φ p q)
          (b : (Fin A'.product.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
          ∀ y, A'.product.label y = π (s (b y)) := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro C R r P M β hβ hreg ht hd hV hr hq
  have hn : C.Normal P p := V.normal pr h hg hu hp r
  have hc' : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a := by
    intro x
    obtain ⟨a,hs,hw⟩ := hc x
    exact ⟨a,hs,interior_subset hw⟩
  obtain ⟨s,hso,ss,ds,hsol,hrange,hprod⟩ := C.semiharmonic_product hg hn M i hw hc'
    (V.realize_field pr h hg) hreg β hβ hl ht hs hi hd hK hT hV hk h₀ hF sF dF
    hf sf df ha sa da hz hr π hπ hq
  rw [V.orbit_rows_eq pr h hg hu i μ n p r] at hprod
  obtain ⟨A',b,hb⟩ := hprod
  let J : SliceModel C V.φ p q :=
    ⟨k,n,i,W,μ,inferInstance,inferInstance,hm,hw,hc,A'⟩
  exact ⟨s,hso,ss,ds,hsol,hrange,J,b,hb⟩

end Marked.FramedAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
