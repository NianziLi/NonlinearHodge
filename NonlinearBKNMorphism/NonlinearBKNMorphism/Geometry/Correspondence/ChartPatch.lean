import NonlinearBKNMorphism.Geometry.Correspondence.ChartSeparation

/-!
# Separation and approximation on compact patches

The norm integral on a patch uses the measure induced by its inclusion.
Any extension to the ambient space gives the same set integral, with no
regularity or integrability assumption on that extension off the patch.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChartSeparation

open Filter Set MeasureTheory
open scoped Topology

variable {E A : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [NormedAddCommGroup A] (μ : Measure E)

section Single

variable (K : Set E)

/-- The L¹ seminorm of a continuous coefficient on a compact patch. -/
def patchNorm (f : C(K,A)) : ℝ :=
  ∫ x : K, ‖f x‖ ∂μ.comap Subtype.val

theorem patchNorm_nonneg (f : C(K,A)) : 0 ≤ patchNorm μ K f :=
  integral_nonneg fun _ => norm_nonneg _

theorem patchMeasure_finite [IsFiniteMeasureOnCompacts μ] (hK : IsCompact K) :
    IsFiniteMeasure (μ.comap (Subtype.val : K → E)) := by
  constructor
  refine lt_of_le_of_lt (Measure.comap_apply_le _ _ nullMeasurableSet_univ) ?_
  exact (measure_mono (show (Subtype.val : K → E) '' univ ⊆ K from
    fun _ ⟨x,_,hx⟩ => hx ▸ x.property)).trans_lt hK.measure_lt_top

variable [T2Space E] [OpensMeasurableSpace E]

theorem patchNorm_eq (hK : IsCompact K) (f : C(K,A)) (F : E → A)
    (h : ∀ x : K, f x = F x) :
    patchNorm μ K f = ∫ x in K, ‖F x‖ ∂μ := by
  rw [← integral_subtype_comap hK.measurableSet (fun x => ‖F x‖)]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg norm (h x))

theorem patchNorm_sub_eq (hK : IsCompact K) (f g : C(K,A)) (F G : E → A)
    (hf : ∀ x : K, f x = F x) (hg : ∀ x : K, g x = G x) :
    patchNorm μ K (f - g) = ∫ x in K, ‖F x - G x‖ ∂μ :=
  patchNorm_eq μ K hK _ (fun x => F x - G x) fun x => congrArg₂ (· - ·) (hf x) (hg x)

/-- Extension by zero is only used inside a set integral. -/
def zeroExtend (f : C(K,A)) (x : E) : A := by
  classical
  exact if h : x ∈ K then f ⟨x,h⟩ else 0

omit [T2Space E] [OpensMeasurableSpace E] [MeasurableSpace E] in
@[simp] theorem zeroExtend_val (f : C(K,A)) (x : K) :
    zeroExtend K f x = f x := by simp [zeroExtend,x.property]

theorem patchNorm_zeroExtend (hK : IsCompact K) (f : C(K,A)) :
    patchNorm μ K f = ∫ x in K, ‖zeroExtend K f x‖ ∂μ :=
  patchNorm_eq μ K hK f _ fun x => (zeroExtend_val K f x).symm

end Single

variable {ι : Type*} [Fintype ι] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ]
    [NormedSpace ℂ A] (K : ι → Set E) [∀ i, CompactSpace (K i)]

/-- One sequence simultaneously approximates the prescribed data on all
compact patches. Overlaps require no disjointness hypothesis. -/
theorem exists_patch_sequence (S : Submodule ℂ (∀ i, C(↥(K i),A))) (g : ∀ i, C(↥(K i),A))
    (h : ∀ ℓ : (∀ i, C(↥(K i),A)) →L[ℂ] ℂ, (∀ f ∈ S, ℓ f = 0) →
      (∀ f, ‖ℓ f‖ ≤ ∑ i, patchNorm μ (K i) (f i)) → ℓ g = 0) :
    ∃ u : ℕ → (∀ i, C(↥(K i),A)), (∀ n, u n ∈ S) ∧
      ∀ i, Tendsto (fun n => patchNorm μ (K i) (u n i - g i)) atTop (𝓝 0) := by
  let ν := fun i => μ.comap (Subtype.val : K i → E)
  have : ∀ i, IsFiniteMeasure (ν i) := fun i =>
    patchMeasure_finite μ (K i) (isCompact_iff_compactSpace.mpr inferInstance)
  exact exists_sequence ν S g h

/-- The same dual criterion expressed entirely as set integrals on the
ambient space. -/
theorem exists_setIntegral_sequence [T2Space E]
    (S : Submodule ℂ (∀ i, C(↥(K i),A))) (g : ∀ i, C(↥(K i),A))
    (h : ∀ ℓ : (∀ i, C(↥(K i),A)) →L[ℂ] ℂ, (∀ f ∈ S, ℓ f = 0) →
      (∀ f, ‖ℓ f‖ ≤ ∑ i, ∫ x in K i, ‖zeroExtend (K i) (f i) x‖ ∂μ) → ℓ g = 0) :
    ∃ u : ℕ → (∀ i, C(↥(K i),A)), (∀ n, u n ∈ S) ∧
      ∀ i, Tendsto (fun n => ∫ x in K i,
        ‖zeroExtend (K i) (u n i) x - zeroExtend (K i) (g i) x‖ ∂μ) atTop (𝓝 0) := by
  have hk (i : ι) : IsCompact (K i) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨u,hu,ht⟩ := exists_patch_sequence μ K S g (by
    intro ℓ hℓ hb
    apply h ℓ hℓ
    intro f
    exact (hb f).trans_eq (Finset.sum_congr rfl fun i _ =>
      patchNorm_zeroExtend μ (K i) (hk i) (f i)))
  refine ⟨u,hu,fun i => (ht i).congr' (Eventually.of_forall fun n => ?_)⟩
  exact patchNorm_sub_eq μ (K i) (hk i) (u n i) (g i) _ _
    (fun x => (zeroExtend_val _ _ x).symm) (fun x => (zeroExtend_val _ _ x).symm)

end NonlinearBKNMorphism.ChartSeparation
