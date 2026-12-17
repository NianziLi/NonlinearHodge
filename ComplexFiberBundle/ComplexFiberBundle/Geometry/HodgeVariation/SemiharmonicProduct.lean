import ComplexFiberBundle.Geometry.HodgeVariation.JointKernel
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
omit [CompleteSpace E] [CompleteSpace B] [CompleteSpace N] [CompleteSpace W₁] [CompleteSpace M₁] [NormedSpace ℂ M₁] in
theorem orbit_linearized {F : E → N} (dF : HasFDerivAt F D₀ 0)
    {f : W₁ → M₁} (hf : f 0 = 0)
    {a : B × W₁ → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + l x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (g : B) : D₀ (U g) = 0 := by
  let t := fun y : B => (y,(0 : W₁))
  have dt : HasFDerivAt t (ContinuousLinearMap.inl ℝ B W₁) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const (0 : W₁) (0 : B))
  have df' : HasFDerivAt F (D₀.restrictScalars ℝ) (a 0) := by rw [ha]; exact dF.restrictScalars ℝ
  have df := df'.comp (f := a ∘ t) 0 ((sa.differentiableAt one_ne_zero).hasFDerivAt.comp (f := t) 0 dt)
  have he : F ∘ (a ∘ t) =ᶠ[𝓝 0] fun _ => 0 := by
    have ht : Tendsto t (𝓝 0) (𝓝 0) := dt.continuousAt
    filter_upwards [ht.eventually hz] with y hy
    exact hy hf
  have he' := df.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : N) (0 : B)).congr_of_eventuallyEq he)
  have h : D₀ (fderiv ℝ a 0 (g,0)) = 0 := DFunLike.congr_fun he' g
  rwa [da,map_zero,add_zero] at h
include hg hn hf hw hc in
/-- Construct the local measured product from the equations and a
finite set of tangent representatives in the smooth joint quotient. -/
theorem joint_product
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (hreg : C.OrbitRegular M p i μ n)
    (β : (Fin d → ℂ) →ₗ[ℂ] jointCycles P)
    (hβ : Function.Bijective ((jointGauges P).mkQ.comp β))
    (hl : Function.LeftInverse L₀ I)
    (ht : range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n))
    (hs : Function.Surjective D₀) (hi : Function.Injective U)
    (hd : ∀ z, D₀ z = 0 → I z ∈ closure
      {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)})
    (hK : Function.Surjective K)
    (hT : ∀ h, K (T h) = 0)
    (hV : ∀ h, FullRows i (I (l (T h))) (C.jointRead M (β h)))
    (hk : ∀ x, K x = 0 → D₀ (l x) = 0)
    (h₀ : ∀ x, K x = 0 → l x ∈ range U → x = 0)
    {F : E → N} (hF : F 0 = 0) (sF : ContDiffAt ℂ 1 F 0) (dF : HasFDerivAt F D₀ 0)
    {f : W₁ → M₁} (hf₁ : f 0 = 0) (sf : ContDiffAt ℂ 1 f 0) (df : HasFDerivAt f K 0)
    {a : B × W₁ → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + l x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L₀ y) = y ∧ F (L₀ y) = 0)
    (π : W₁ → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ s : (Fin d → ℂ) → W₁, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧ (∀ᶠ z in 𝓝 0, f z = 0 → z ∈ range s) ∧
      ∃ (A' : LocalProduct (C.smoothVelocities (P := P) p i μ n) R q)
        (b : (Fin A'.d → ℂ) ≃L[ℂ] (Fin d → ℂ)), ∀ y, A'.label y = π (s (b y)) := by
  obtain ⟨σ,hσ⟩ := C.jointReading M i hw μ n
  have hspan (z : E) (hz : D₀ z = 0) : I z ∈ closure (range σ) := by
    refine closure_mono ?_ (hd z hz)
    rintro y ⟨s,hrow⟩
    exact ⟨s,(hσ s).congr hrow (fun _ _ _ => Eventually.of_forall fun _ => rfl)⟩
  have hT' (v) : I (l (T v)) = σ (β v) :=
    (hV v).congr (hσ _) (fun _ _ _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨b,hb,hD⟩ := C.joint_kernel hg hn M i hw hc hf hreg σ hσ β hβ hl ht hs hi
    (V := l.comp T) (orbit_linearized dF hf₁ ha sa da hz)
    (fun h => hk _ (hT h)) hT' hspan
  exact product_from_kernel I L₀ hl ht hb hD hK hT (fun _ => rfl) hk h₀
    hF sF dF hf₁ sf df ha sa da hz hr π hπ hq

include hg hn hf hw hc in
theorem semiharmonic_product
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (hreg : C.OrbitRegular M p i μ n)
    (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P)
    (hβ : Function.Bijective ((jointClass P).comp β))
    (hl : Function.LeftInverse L₀ I)
    (ht : range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n))
    (hs : Function.Surjective D₀) (hi : Function.Injective U)
    (hd : ∀ z, D₀ z = 0 → I z ∈ closure
      {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)})
    (hK : Function.Surjective K)
    (hT : ∀ h, K (T h) = 0)
    (hV : ∀ h, FullRows i (I (l (T h))) (C.semiRead M (β h)))
    (hk : ∀ x, K x = 0 → D₀ (l x) = 0)
    (h₀ : ∀ x, K x = 0 → l x ∈ range U → x = 0)
    {F : E → N} (hF : F 0 = 0) (sF : ContDiffAt ℂ 1 F 0) (dF : HasFDerivAt F D₀ 0)
    {f : W₁ → M₁} (hf₁ : f 0 = 0) (sf : ContDiffAt ℂ 1 f 0) (df : HasFDerivAt f K 0)
    {a : B × W₁ → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + l x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L₀ y) = y ∧ F (L₀ y) = 0)
    (π : W₁ → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ s : (Fin d → ℂ) → W₁, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧ (∀ᶠ z in 𝓝 0, f z = 0 → z ∈ range s) ∧
      ∃ (A' : LocalProduct (C.smoothVelocities (P := P) p i μ n) R q)
        (b : (Fin A'.d → ℂ) ≃L[ℂ] (Fin d → ℂ)), ∀ y, A'.label y = π (s (b y)) := by
  exact C.joint_product hg hn M i hw hc hf hreg ((fromSemiharmonic P).comp β)
    hβ hl ht hs hi hd hK hT hV hk h₀ hF sF dF hf₁ sf df ha sa da hz hr π hπ hq

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
