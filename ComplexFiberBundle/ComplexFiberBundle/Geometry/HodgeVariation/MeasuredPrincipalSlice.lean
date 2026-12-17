import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalSemiharmonicSlice
import ComplexFiberBundle.Geometry.HodgeVariation.SolutionLift
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection
open MeasureTheory
variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a)
    (hf : ∀ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
      ∃ X : fields A, ∀ i z, z ∈ (j.e i).target →
        C.field X.val i z = (V.v i z,C.τ.symm (r.val i z)))

open SliceChart
variable {E B N : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    {d : ℕ}
    {I : E →L[ℂ] FullArray Z μ n} {L₀ : FullArray Z μ n →L[ℂ] E}
    {U : B →L[ℂ] E} {V : (Fin d → ℂ) →L[ℂ] E} {D₀ : E →L[ℂ] N}
variable {W₁ M₁ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [CompleteSpace M₁]
    {X : Type*} {q : X} {R : FullArray Z μ n → X → Prop}
    {K : W₁ →L[ℂ] M₁} {l : W₁ →L[ℂ] E} {T : (Fin d → ℂ) →L[ℂ] W₁}

include hg hn hf hw in
omit [CompleteSpace E] [CompleteSpace B] [CompleteSpace W₁] [CompleteSpace M₁] in
/-- A solution to the homogeneous gauge condition in an orbit is
zero. Consequently the smooth joint quotient surjectivity suffices
to produce an actual smooth primitive for a smooth right hand side
in the completed orbit. -/
theorem regular_of_gauge
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    (β : (Fin d → ℂ) →ₗ[ℂ] jointCycles P)
    (hβ : Function.Surjective ((jointGauges P).mkQ.comp β))
    (hi : Function.Injective I)
    (ht : range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n))
    (hT : ∀ h, K (T h) = 0)
    (hV : ∀ h, FullRows i (I (l (T h))) (C.jointRead M (β h)))
    (h₀ : ∀ x, K x = 0 → l x ∈ range U → x = 0) :
    C.OrbitRegular M p i μ n := by
  obtain ⟨σ,hσ⟩ := C.jointReading M i hw μ n
  intro y s hs hy
  have he : σ s = y := (hσ s).congr hs (fun _ _ _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨v,hv⟩ := hβ ((jointGauges P).mkQ s)
  have hv' : (jointGauges P).mkQ s = (jointGauges P).mkQ (β v) := hv.symm
  obtain ⟨X,hX⟩ := C.gauge_realization hg hn M hf s (β v) hv'
  have hc := C.smooth_gauge hg hn M i hw hf σ hσ s (β v) hv'
  have ht' : σ (β v) = I (l (T v)) :=
    (hσ _).congr (hV v) (fun _ _ _ => Eventually.of_forall fun _ => rfl)
  have hh : σ s - σ (β v) ∈ range (I.comp U) := by rw [ht]; exact subset_closure hc
  rw [← ht,← he] at hy
  obtain ⟨g,hg⟩ := hy
  obtain ⟨g',hg'⟩ := hh
  have hz : T v = 0 := by
    apply h₀ _ (hT v)
    refine ⟨g - g',hi ?_⟩
    change (I.comp U) (g - g') = _
    rw [map_sub,hg,hg',sub_sub_cancel,ht']
  refine ⟨X,s - β v,?_,hX⟩
  have hf' : σ (s - β v) = y := by rw [map_sub,ht',hz,map_zero,map_zero,sub_zero,he]
  exact hf' ▸ hσ (s - β v)

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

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
theorem measured_slice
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
  intro C R r P M β hβ ht hd hV hr hq
  have hn : C.Normal P p := V.normal pr h hg hu hp r
  have hreg : C.OrbitRegular M p i μ n :=
    C.regular_of_gauge hg hn M i hw (V.realize_field pr h hg)
      ((fromSemiharmonic P).comp β) hβ.surjective hl.injective ht hT hV h₀
  exact V.semiharmonic_slice pr h hg hu i hp hm hw hc hl hs hi hK hT hk h₀ hF sF dF
    hf sf df ha sa da hz π hπ r M β hβ hreg ht hd hV hr hq

end Marked.FramedAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
