import ComplexFiberBundle.Geometry.HodgeVariation.SpanningProduct
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothJointSpan
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointJointBasis
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import ComplexFiberBundle.Geometry.HodgeVariation.TangentGenus
import ComplexFiberBundle.Geometry.HodgeVariation.DensePrincipalSlice

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open TwoLevelSlice

variable {E G N : Type} {d : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
variable {P M : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {D : E →L[ℂ] N} {U : G →L[ℂ] E} 
    {K : P →L[ℂ] M} {j : P →L[ℂ] E} {T : (Fin d → ℂ) →L[ℂ] P}


variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {X : Type*} {q : X} {R : Y → X → Prop} {O : Set Y}

/-- If all chosen directions are transverse, they integrate with the same
derivative and give a product with the orbit. The resulting graph solves
the original equation on the high space. -/
theorem full_product (I : E →L[ℂ] Y) (L : Y →L[ℂ] E)
    (hl : Function.LeftInverse L I) (ht : range (I.comp U) = closure O)
    (hs : Function.Surjective D) (hi : Function.Injective U)
    (hd : ∀ z, D z = 0 → z ∈ closure (range (U.coprod (j.comp T))))
    (htr : ∀ h, j (T h) ∈ range U → h = 0)
    (hK : Function.Surjective K) (hT : ∀ h, K (T h) = 0)
    {F : E → N} (hf : F 0 = 0) (sf : ContDiffAt ℂ 1 F 0) (df : HasFDerivAt F D 0)
    {f : P → M} (hf' : f 0 = 0) (sf' : ContDiffAt ℂ 1 f 0) (df' : HasFDerivAt f K 0)
    {a : G × P → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L y) = y ∧ F (L y) = 0)
    (π : P → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ s : (Fin d → ℂ) → P,
      s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧
      (∃ R' : M →L[ℂ] P, (∀ w, K (R' w) = w) ∧
        ∀ᶠ p : (Fin d → ℂ) × M in 𝓝 0, f (T p.1 + R' p.2) = 0 → T p.1 + R' p.2 = s p.1) ∧
      ∃ (C : LocalProduct O R q) (u : (Fin C.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
        ∀ y, C.label y = π (s (u y)) := by
  let V := j.comp T
  obtain ⟨s,hso,ss,ds,hsol,hgraph⟩ := integrate_subspace (T := T) hK
    hT hf' sf' df'
  let t := fun v : G × (Fin d → ℂ) => (v.1,s v.2)
  have ht' : Tendsto t (𝓝 0) (𝓝 0) := by
    have he : t 0 = 0 := by simp [t,hso]
    have hh : ContinuousAt t 0 := continuousAt_fst.prodMk
      (ss.continuousAt.comp (f := (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ))) continuousAt_snd)
    simpa only [ContinuousAt,he] using hh
  have hu : Tendsto (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ)) (𝓝 0) (𝓝 0) := continuousAt_snd
  obtain ⟨ho,sr,dr⟩ := derive_translate (V := V) ha sa da hso ss ds (fun _ => rfl)
  have heq : ∀ᶠ v in 𝓝 0, F (a (t v)) = 0 := by
    filter_upwards [ht'.eventually hz,hu.eventually hsol] with v h h'
    exact h h'
  have hzero (v : G × (Fin d → ℂ)) : D (U v.1 + V v.2) = 0 := by
    have hd' : HasFDerivAt F (D.restrictScalars ℝ) (a (t 0)) := by
      rw [show a (t 0) = 0 from ho]
      exact df.restrictScalars ℝ
    have de := hd'.comp (f := a ∘ t) 0 dr
    have he : F ∘ (a ∘ t) =ᶠ[𝓝 0] fun _ => 0 := heq
    exact DFunLike.congr_fun (de.unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : N) (0 : G × (Fin d → ℂ))).congr_of_eventuallyEq he)) v
  have hclosed : IsClosed (range U) := by
    have h : range U = I ⁻¹' range (I.comp U) := by
      ext z
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨g,rfl⟩
      · rintro ⟨g,hg⟩
        exact ⟨g,hl.injective hg⟩
    rw [h,ht]
    exact isClosed_closure.preimage I.continuous
  obtain ⟨e,he,hD⟩ := split_kernel D U V hs hi hclosed
    (fun g => by simpa only [map_zero,add_zero] using hzero (g,0))
    (fun h => by simpa only [map_zero,zero_add] using hzero (0,h))
    htr _ hd (by
      rintro _ ⟨⟨g,h⟩,rfl⟩
      exact ⟨g,h,rfl⟩)
  refine ⟨s,hso,ss,ds,hsol,hgraph,?_⟩
  apply product_of_regular_solution I L e hl _ (B := U.coprod V) he hD hf sf df ho sr dr
    heq hr (π ∘ s) (by simp [hso,hπ])
  · filter_upwards [ht'.eventually hq,hu.eventually hsol] with v h h'
    exact h h'
  · change range (fun g : G => I (U g + V 0)) = closure O
    simp only [map_zero,add_zero]
    exact ht

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end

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
open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

include hg hn hf hw hc in
omit [CompleteSpace E] [CompleteSpace B] [CompleteSpace W₁] [CompleteSpace M₁] [CompleteSpace N] in
/-- Lifts representing all tangent classes, normalized for the chosen
splitting on the curve, stay transverse in the completed space. -/
theorem normalized_directions [CompactSpace S] [T2Space S]
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (b : BaseTangent j →ₗ[ℂ] baseForms j) (hb : Function.RightInverse b (baseChanges j).mkQ)
    (hreg : C.OrbitRegular M p i μ n)
    (hl : Function.LeftInverse L₀ I)
    (ht : range (I.comp U) = closure (C.smoothVelocities (P := P) p i μ n))
    (hd : ∀ z, D₀ z = 0 → I z ∈ closure
      {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)})
    (hm : ∀ s : semiharmonicTriples P, ∃ x, K x = 0 ∧ FullRows i (I (l x)) (C.semiRead M s)) :
    ∃ (d : ℕ) (T : (Fin d → ℂ) →L[ℂ] W₁) (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P),
      Function.Bijective ((jointClass P).comp β) ∧
      (∀ y, (β y).val.1 = (b (df P (jointClass P (β y)))).val) ∧
      (∀ h, K (T h) = 0) ∧
      (∀ y, l (T y) ∈ range U → y = 0) ∧
      (∀ h, FullRows i (I (l (T h))) (C.semiRead M (β h))) ∧
      ∀ z, D₀ z = 0 → z ∈ closure (range (U.coprod (l.comp T))) := by
  obtain ⟨d,β,hβ,hb'⟩ := joint_basis_for M b hb
  obtain ⟨σ,hσ⟩ := C.jointReading M i hw μ n
  let γ := (fromSemiharmonic P).comp β
  let R := I.comp l
  have hsel (v : Fin d → ℂ) : ∃ x ∈ K.ker, R x = σ (γ v) := by
    obtain ⟨x,hx,he⟩ := hm (β v)
    have hr : FullRows i (I (l x)) (C.jointRead M (γ v)) := he
    exact ⟨x,hx,hr.congr (hσ _) (fun _ _ _ => Eventually.of_forall fun _ => rfl)⟩
  obtain ⟨t,ht'⟩ := linear_section K.ker R.toLinearMap (σ.comp γ) hsel
  let T := t.toContinuousLinearMap
  have hT (v : Fin d → ℂ) : I (l (T v)) = σ (γ v) := (ht' v).2
  refine ⟨d,T,β,hβ,hb',fun v => (ht' v).1,?_,?_,?_⟩
  · rintro v ⟨g,hg'⟩
    have hx : σ (γ v) - σ (γ 0) ∈ closure (C.smoothVelocities (P := P) p i μ n) := by
      rw [← ht,← hT v,map_zero,map_zero,sub_zero,← hg']
      exact ⟨g,rfl⟩
    exact hβ.injective ((C.closure_iff_gauge hg hn M i hw hc hf hreg σ hσ (γ v) (γ 0)).mp hx)
  · intro h
    rw [hT]
    exact hσ _
  intro z hz
  let B := U.coprod (l.comp T)
  have hc : closure {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)}
      ⊆ L₀ ⁻¹' closure (range B) := by
    apply closure_minimal _ (isClosed_closure.preimage L₀.continuous)
    rintro y ⟨s,hy⟩
    obtain ⟨v,hv⟩ := hβ.surjective ((jointGauges P).mkQ s)
    have hx := C.smooth_gauge hg hn M i hw hf σ hσ s (γ v) hv.symm
    have hx' : σ s - σ (γ v) ∈ range (I.comp U) := by rw [ht]; exact subset_closure hx
    obtain ⟨g,hg⟩ := hx'
    have he : I (B (g,v)) = y := by
      change I (U g) = _ at hg
      change I (U g + l (T v)) = y
      rw [map_add,hg,hT,sub_add_cancel]
      exact (hσ s).congr hy (fun _ _ _ => Eventually.of_forall fun _ => rfl)
    exact subset_closure ⟨(g,v),(hl _).symm.trans (congrArg L₀ he)⟩
  have h : L₀ (I z) ∈ closure (range B) := hc (hd z hz)
  rwa [hl z] at h

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData


variable {D : PrincipalJet J}

theorem tangent_identification (M : HitchinConnection P D) {d : ℕ}
    (β : (Fin d → ℂ) →ₗ[ℂ] semiharmonicTriples P)
    (hβ : Function.Bijective ((jointClass P).comp β)) :
    ∃ e : (Fin d → ℂ) ≃ₗ[ℂ] SemiharmonicTangent M,
      ∀ y, e y = tangentClass M (β y) := by
  have he : Function.Bijective ((tangentClass M).comp β) := by
    constructor
    · intro x y h
      exact hβ.injective (congrArg (sliceCoordinates M) h)
    · intro x
      obtain ⟨y,hy⟩ := hβ.surjective (sliceCoordinates M x)
      exact ⟨y,sliceCoordinates_injective M hy⟩
  exact ⟨LinearEquiv.ofBijective _ he,fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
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
open Exponential.UnitSection SmoothKernel NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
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
/-- The integrated slice retains the whole semiharmonic tangent
space and its curve coordinates. The base splitting can be chosen
before constructing the higher order graph. -/
theorem full_principal_slice [CompactSpace S] [T2Space S]
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    [∀ a, Measure.IsOpenPosMeasure (μ a)]
    {g : ℕ} (hS : HasGenus S g) (h₂ : 2 ≤ g)
    (b : BaseTangent j →ₗ[ℂ] baseForms j) (hb : Function.RightInverse b (baseChanges j).mkQ)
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
        (∀ h, l (T h) ∈ range U → h = 0) ∧
        (∀ h, FullRows i (I (l (T h))) (C.semiRead M (β h))) ∧
        ∃ (e' : (Fin d → ℂ) ≃ₗ[ℂ] SemiharmonicTangent M) (s : (Fin d → ℂ) → W₁),
          (∀ y, e' y = tangentClass M (β y)) ∧
          (∀ y, (β y).val.1 = (b (tangentProjection M (e' y))).val) ∧
          s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
          (∀ᶠ y in 𝓝 0, f (s y) = 0) ∧
          (∃ R' : M₁ →L[ℂ] W₁, (∀ w, K (R' w) = w) ∧
            ∀ᶠ v : (Fin d → ℂ) × M₁ in 𝓝 0,
              f (T v.1 + R' v.2) = 0 → T v.1 + R' v.2 = s v.1) ∧
          ∃ (A' : SliceModel C V.φ p q)
            (u' : (Fin A'.product.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
            ∀ y, A'.product.label y = π (s (u' y)) := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro C R r P M ht hd hsm hr hq
  have hn : C.Normal P p := V.normal pr h hg hu hp r
  have hc' : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a := by
    intro x
    obtain ⟨a,hs',hw'⟩ := hc x
    exact ⟨a,hs',interior_subset hw'⟩
  have hreg : C.OrbitRegular M p i μ n := C.orbit_regular hg hn M i hw
    (V.realize_field pr h hg) (tangent_zero j hS h₂) hc hm
  obtain ⟨d,T,β,hβ,hnorm,hT,htr,hV,hspan⟩ := C.normalized_directions hg hn M i hw hc'
    (V.realize_field pr h hg) b hb hreg hl ht hd hsm
  obtain ⟨e',he'⟩ := tangent_identification M β hβ
  obtain ⟨s,hso,ss,ds,hsol,hgraph,hprod⟩ := full_product I L₀ hl ht hs hi hspan htr
    hK hT hF sF dF hf sf df ha sa da hz hr π hπ hq
  rw [V.orbit_rows_eq pr h hg hu i μ n p r] at hprod
  obtain ⟨A',u',hu'⟩ := hprod
  let J : SliceModel C V.φ p q :=
    ⟨k,n,i,W,μ,inferInstance,inferInstance,hm,hw,hc,A'⟩
  refine ⟨d,T,β,hβ,hT,htr,hV,e',s,he',?_,hso,ss,ds,hsol,hgraph,J,u',hu'⟩
  intro y
  rw [he']
  exact hnorm y

end Marked.FramedAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
