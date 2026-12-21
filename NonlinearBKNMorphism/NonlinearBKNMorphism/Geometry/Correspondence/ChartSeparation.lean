import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic

/-!
# Simultaneous chartwise L¹ approximation by complex Hahn–Banach

Pass from the product of sup-norm spaces to the product of the L¹ spaces.
A norming functional on the quotient by the closed image of the subspace
pulls back to a functional bounded by the sum of the L¹ norms. Its vanishing
implies approximation by one sequence simultaneously on all charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChartSeparation

open Filter Set MeasureTheory
open scoped Topology

section Separation

variable {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Testing the annihilator with a prescribed majorant places the image
in the closure. The map to the normed target need not be injective. -/
theorem image_mem_closure (T : B →L[ℂ] D) {q : B → ℝ} (hq : ∀ f, ‖T f‖ ≤ q f)
    (S : Submodule ℂ B) (g : B)
    (h : ∀ ℓ : B →L[ℂ] ℂ, (∀ f ∈ S, ℓ f = 0) → (∀ f, ‖ℓ f‖ ≤ q f) → ℓ g = 0) :
    T g ∈ closure (T '' (S : Set B)) := by
  let Z := (S.map T.toLinearMap).topologicalClosure
  have : IsClosed (Z : Set D) := isClosed_closure
  let Q := Z.mkQL
  obtain ⟨φ,hφ,he⟩ := exists_dual_vector'' ℂ (Q (T g))
  have hz : φ (Q (T g)) = 0 := by
    apply h (φ.comp (Q.comp T))
    · intro f hf
      have hT : T f ∈ Z := subset_closure (show T f ∈ S.map T.toLinearMap from ⟨f,hf,rfl⟩)
      have hqf : Q (T f) = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hT
      exact (congrArg φ hqf).trans (map_zero φ)
    · intro f
      refine (φ.le_opNorm (Q (T f))).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) hφ).trans
        ((Submodule.Quotient.norm_mk_le Z (T f)).trans (hq f))
  have hn : ‖Q (T g)‖ = 0 := by
    simpa using congrArg norm (he.symm.trans hz)
  exact (Submodule.Quotient.mk_eq_zero Z).mp (norm_eq_zero.mp hn)

/-- The norm closure gives actual preimages in `S`, including when some
of the target coordinates have zero measure. -/
theorem exists_image_sequence (T : B →L[ℂ] D) {q : B → ℝ} (hq : ∀ f, ‖T f‖ ≤ q f)
    (S : Submodule ℂ B) (g : B)
    (h : ∀ ℓ : B →L[ℂ] ℂ, (∀ f ∈ S, ℓ f = 0) → (∀ f, ‖ℓ f‖ ≤ q f) → ℓ g = 0) :
    ∃ u : ℕ → B, (∀ n, u n ∈ S) ∧ Tendsto (fun n => T (u n)) atTop (𝓝 (T g)) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (image_mem_closure T hq S g h)
  choose u hu he using hf
  exact ⟨u,hu,(show (fun n => T (u n)) = f from funext he).symm ▸ ht⟩

end Separation

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

section Chart

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]

omit [NormedSpace ℂ A] in
private theorem integrable (f : C(X,A)) : Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def chartLinear : C(X,A) →ₗ[ℂ] Lp A 1 ν where
  toFun f := (integrable ν f).toL1 f
  map_add' f g := Integrable.toL1_add _ _ (integrable ν f) (integrable ν g)
  map_smul' c f := Integrable.toL1_smul _ (integrable ν f) c

private theorem chartLinear_norm (f : C(X,A)) :
    ‖chartLinear ν f‖ = ∫ x, ‖f x‖ ∂ν := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Integrable.coeFn_toL1 (integrable ν f)] with x hx using congrArg norm hx

/-- Continuous map into the L¹ classes for arbitrary finite measures.
A compact domain suffices, even without a countable base. -/
def chartMap : C(X,A) →L[ℂ] Lp A 1 ν :=
  (chartLinear ν).mkContinuous (ν.real univ) fun f => by
    rw [chartLinear_norm]
    refine (integral_mono (integrable ν f).norm (integrable_const ‖f‖)
      (fun x => f.norm_coe_le_norm x)).trans ?_
    rw [integral_const,smul_eq_mul]

theorem chartMap_norm (f : C(X,A)) : ‖chartMap ν f‖ = ∫ x, ‖f x‖ ∂ν :=
  chartLinear_norm ν f

end Chart

variable {ι : Type*} [Fintype ι] {K : ι → Type*}
    [∀ i, TopologicalSpace (K i)] [∀ i, CompactSpace (K i)]
    [∀ i, MeasurableSpace (K i)] [∀ i, OpensMeasurableSpace (K i)]
    (μ : ∀ i, Measure (K i)) [∀ i, IsFiniteMeasure (μ i)]

/-- A single test on the finite family produces one simultaneous sequence. -/
theorem exists_sequence (S : Submodule ℂ (∀ i, C(K i,A))) (g : ∀ i, C(K i,A))
    (h : ∀ ℓ : (∀ i, C(K i,A)) →L[ℂ] ℂ, (∀ f ∈ S, ℓ f = 0) →
      (∀ f, ‖ℓ f‖ ≤ ∑ i, ∫ x, ‖f i x‖ ∂μ i) → ℓ g = 0) :
    ∃ u : ℕ → (∀ i, C(K i,A)), (∀ n, u n ∈ S) ∧
      ∀ i, Tendsto (fun n => ∫ x, ‖u n i x - g i x‖ ∂μ i) atTop (𝓝 0) := by
  let T : (∀ i, C(K i,A)) →L[ℂ] (∀ i, Lp A 1 (μ i)) :=
    ContinuousLinearMap.pi fun i =>
      (chartMap (μ i)).comp (ContinuousLinearMap.proj (φ := fun j => C(K j,A)) i)
  have hT (f : ∀ i, C(K i,A)) : ‖T f‖ ≤ ∑ i, ∫ x, ‖f i x‖ ∂μ i := by
    have hi (i : ι) : 0 ≤ ∫ x, ‖f i x‖ ∂μ i := integral_nonneg fun _ => norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hi i)).mpr
    intro i
    exact (chartMap_norm (μ i) (f i)).le.trans
      (Finset.single_le_sum (fun j _ => hi j) (Finset.mem_univ i))
  obtain ⟨u,hu,ht⟩ := exists_image_sequence T hT S g h
  refine ⟨u,hu,fun i => ?_⟩
  have hl := ((tendsto_pi_nhds.mp ht i).sub
    (tendsto_const_nhds (x := T g i))).norm
  simp only [sub_self,norm_zero] at hl
  have he (n : ℕ) :
      ‖T (u n) i - T g i‖ = ∫ x, ‖u n i x - g i x‖ ∂μ i := by
    change ‖chartMap (μ i) (u n i) - chartMap (μ i) (g i)‖ = _
    rw [← map_sub,chartMap_norm]
    rfl
  exact hl.congr' (Eventually.of_forall he)

end NonlinearBKNMorphism.ChartSeparation
