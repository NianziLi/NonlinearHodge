import NonlinearBKNMorphism.Analysis.ChernLu.NormalRaw
import NonlinearBKNMorphism.Analysis.ChernLu.NormalLinear

/-!
# A normal frame attached to any Hermitian form

Normalize in fixed chart coordinates on each fiber. On the base we
also compute the dual metric explicitly in the inverse frame.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

section Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [FiniteDimensional ℂ V]

theorem inverse_gram (G F : V →L[ℂ] V) (hu : IsUnit G)
    (h : ∀ v w, inner ℂ (G (F v)) (F w) = inner ℂ v w) : Ring.inverse G = F * star F := by
  have h₁ : star F * G * F = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℂ
    intro w
    change inner ℂ (ContinuousLinearMap.adjoint F (G (F v))) w = inner ℂ v w
    rw [ContinuousLinearMap.adjoint_inner_left, h]
  have hi : Function.LeftInverse (star F * G) F := fun v => DFunLike.congr_fun h₁ v
  have hs : Function.Surjective F := LinearMap.injective_iff_surjective
    (f := F.toLinearMap) |>.mp hi.injective
  have h₂ : F * (star F * G) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := hs v
    exact congrArg F (hi w)
  calc
    Ring.inverse G = (F * (star F * G)) * Ring.inverse G := by rw [h₂, one_mul]
    _ = _ := by rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end Matrix

section Dual

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

def canonicalQ (s : S) := normalGauge (rawMetric Ω hΩ s) (position Ω hΩ s s)

def canonicalG (s : S) := normalized (rawMetric Ω hΩ s) (position Ω hΩ s s)

theorem canonicalG_smooth (s : S) :
    ContDiffAt ℝ 2 (canonicalG Ω hΩ s) (position Ω hΩ s s) :=
  normalized_smooth (rawMetric_smooth Ω hΩ s)

theorem canonicalG_center (s : S) :
    canonicalG Ω hΩ s (position Ω hΩ s s) = 1 :=
  normalized_center (rawMetric_center Ω hΩ s)

theorem canonicalG_jet (s : S) :
    HasFDerivAt (canonicalG Ω hΩ s) (0 : Model B →L[ℝ] Model B →L[ℂ] Model B)
      (position Ω hΩ s s) :=
  normalized_jet (rawMetric_smooth Ω hΩ s) (rawMetric_center Ω hΩ s)
    (Eventually.of_forall (rawMetric_star Ω hΩ s))

theorem canonical_gram (s : S) :
    ∀ᶠ t in 𝓝 s, ∀ v w : B,
      let F := tangentChange Ω hΩ (canonicalQ Ω hΩ s) s t
      inner ℂ (canonicalG Ω hΩ s (position Ω hΩ s t) (F v)) (F w) =
      inner ℂ (unitary Ω hΩ t v) (unitary Ω hΩ t w) := by
  have h : Tendsto (position Ω hΩ s) (𝓝 s) (𝓝 (position Ω hΩ s s)) :=
    ((unitary Ω hΩ s).continuousAt.comp ((chartAt B s).continuousAt (mem_chart_source B s))).tendsto
  filter_upwards [h.eventually (normalized_gram (M := rawMetric Ω hΩ s)),
    (chartAt B s).open_source.eventually_mem (mem_chart_source B s)] with t ht hs
  intro v w F
  refine (ht (unitary Ω hΩ s (chartD s t v)) (unitary Ω hΩ s (chartD s t w))).trans ?_
  let L := rawMap Ω hΩ s (position Ω hΩ s t)
  change inner ℂ (ContinuousLinearMap.adjoint L (L _)) _ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  unfold L
  rw [rawMap_apply Ω hΩ s t hs,rawMap_apply Ω hΩ s t hs]

def canonicalFiber : FiberFrame Ω hΩ where
  Q := canonicalQ Ω hΩ
  G s z := (canonicalG Ω hΩ s z).restrictScalars ℝ
  center _ := normalGauge_center
  hol _ := normalGauge_hol
  normal s := normalized_normalAt (rawMetric_smooth Ω hΩ s) (rawMetric_center Ω hΩ s)
    (Eventually.of_forall (rawMetric_star Ω hΩ s))
  gram := canonical_gram Ω hΩ

abbrev axes (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :
    OrthonormalBasis (Index B) ℂ (Model B) := EuclideanSpace.basisFun (Index B) ℂ

theorem unitary_axis (s : S) (i : Index B) :
    unitary Ω hΩ s (unitaryFrame Ω hΩ s i) = axes B i := by
  ext j
  simp [unitary, axes, Finsupp.single_apply, eq_comm]

theorem unitary_symm_axis (s : S) (i : Index B) :
    (unitary Ω hΩ s).symm (axes B i) = unitaryFrame Ω hΩ s i := by
  rw [← unitary_axis Ω hΩ s i, ContinuousLinearEquiv.symm_apply_apply]

def coefficient (j k : Index B) : (Model B →L[ℂ] Model B) →L[ℝ] ℂ :=
  ((innerSL ℂ (axes B k)).comp (ContinuousLinearMap.apply ℂ (Model B) (axes B j))).restrictScalars ℝ

def dualMatrix (s : S) (j k : Index B) (x : B) : ℂ :=
  coefficient j k (Ring.inverse (canonicalG Ω hΩ s (unitary Ω hΩ s x)))

def dualFrame (s : S) (j : Index B) (x : B) : B :=
  (unitary Ω hΩ s).symm (Ring.inverse (canonicalQ Ω hΩ s (unitary Ω hΩ s x)) (axes B j))

theorem dual_center (s : S) (j : Index B) :
    dualFrame Ω hΩ s j (chartAt B s s) = unitaryFrame Ω hΩ s j := by
  unfold dualFrame
  change (unitary Ω hΩ s).symm
    (Ring.inverse (canonicalQ Ω hΩ s (position Ω hΩ s s)) (axes B j)) = _
  rw [canonicalQ, normalGauge_center, Ring.inverse_one]
  exact unitary_symm_axis _ _ _ _

theorem dual_value (s : S) (j k : Index B) :
    dualMatrix Ω hΩ s j k (chartAt B s s) = if k = j then 1 else 0 := by
  change coefficient j k (Ring.inverse (canonicalG Ω hΩ s (position Ω hΩ s s))) = _
  rw [canonicalG_center, Ring.inverse_one]
  exact (axes B).inner_eq_ite k j

theorem dual_hol (s : S) (j : Index B) :
    ContDiffAt ℂ 2 (dualFrame Ω hΩ s j) (chartAt B s s) := by
  have hq : ContDiffAt ℂ 2 (canonicalQ Ω hΩ s) (position Ω hΩ s s) := normalGauge_hol
  have h := inverse_hol hq normalGauge_center
  have hc := h.comp (chartAt B s s) (f := unitary Ω hΩ s) (unitary Ω hΩ s).contDiff.contDiffAt
  exact (unitary Ω hΩ s).symm.contDiff.contDiffAt.comp _
    (hc.clm_apply (contDiffAt_const (c := axes B j)))

theorem dual_smooth (s : S) (j k : Index B) :
    ContDiffAt ℝ 2 (dualMatrix Ω hΩ s j k) (chartAt B s s) := by
  have h := inverse_smooth (canonicalG_smooth Ω hΩ s) (canonicalG_center Ω hΩ s)
  have he : ContDiffAt ℝ 2 (unitary Ω hΩ s) (chartAt B s s) :=
    (unitary Ω hΩ s).contDiff.contDiffAt.restrict_scalars ℝ
  exact (coefficient j k).contDiff.contDiffAt.comp _ (h.comp (f := unitary Ω hΩ s) (chartAt B s s) he)

theorem dual_flat (s : S) (j k : Index B) :
    fderiv ℝ (dualMatrix Ω hΩ s j k) (chartAt B s s) = 0 := by
  have h := inverse_jet (canonicalG_jet Ω hΩ s) (canonicalG_center Ω hΩ s)
  have he := (unitary Ω hΩ s).hasFDerivAt (x := chartAt B s s) |>.restrictScalars ℝ
  exact ((coefficient j k).hasFDerivAt.comp _ (h.comp (f := unitary Ω hΩ s) (chartAt B s s) he)).fderiv.trans (by ext; simp)

omit [FiniteDimensional ℂ B] in
theorem matrix_entries {G F : Model B →L[ℂ] Model B} (hu : IsUnit G)
    (h : ∀ v w, inner ℂ (G (F v)) (F w) = inner ℂ v w) (j k : Index B) :
    coefficient j k (Ring.inverse G) =
      ∑ i, conj (inner ℂ (axes B j) (F (axes B i))) * inner ℂ (axes B k) (F (axes B i)) := by
  rw [inverse_gram G F hu h]
  let e := axes B
  change inner ℂ (e k) (F (ContinuousLinearMap.adjoint F (e j))) = _
  rw [← e.sum_repr (ContinuousLinearMap.adjoint F (e j)), map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

theorem frame_expansion (s t : S)
    (hq : IsUnit (canonicalQ Ω hΩ s (position Ω hΩ s t))) (v : B) :
    let F := tangentChange Ω hΩ (canonicalQ Ω hΩ s) s t
    chartD s t v =
      ∑ j, inner ℂ (axes B j) (F v) • dualFrame Ω hΩ s j (chartAt B s t) := by
  intro F
  let Q := canonicalQ Ω hΩ s (position Ω hΩ s t)
  let U := unitary Ω hΩ s
  let e := axes B
  have he : ∑ j, inner ℂ (e j) (F v) • e j = F v := by
    simpa only [OrthonormalBasis.repr_apply_apply] using e.sum_repr (F v)
  let R := U.symm.toContinuousLinearMap.comp (Ring.inverse Q)
  change _ = ∑ j, inner ℂ (e j) (F v) • R (e j)
  simp only [← map_smul R, ← map_sum]
  rw [he]
  change _ = U.symm ((Ring.inverse Q * Q) (U (chartD s t v)))
  rw [Ring.inverse_mul_cancel Q hq]
  exact (U.symm_apply_apply _).symm

private theorem entries_at (t : S) (G : Model B →L[ℂ] Model B) (F : B →L[ℂ] Model B)
    (hu : IsUnit G) (ht : ∀ v w, inner ℂ (G (F v)) (F w) =
      inner ℂ (unitary Ω hΩ t v) (unitary Ω hΩ t w)) (j k : Index B) :
    coefficient j k (Ring.inverse G) =
      ∑ i, conj (inner ℂ (axes B j) (F (unitaryFrame Ω hΩ t i))) *
        inner ℂ (axes B k) (F (unitaryFrame Ω hΩ t i)) := by
  let W := unitary Ω hΩ t
  let L := F.comp W.symm.toContinuousLinearMap
  have h (v w) : inner ℂ (G (L v)) (L w) = inner ℂ v w := by
    refine (ht (W.symm v) (W.symm w)).trans ?_
    change inner ℂ (W (W.symm v)) (W (W.symm w)) = _
    rw [W.apply_symm_apply, W.apply_symm_apply]
  rw [matrix_entries hu h]
  simp only [L, W, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, unitary_symm_axis]

theorem dual_gram (s : S) :
    ∀ᶠ x in 𝓝 (chartAt B s s),
      let t := (chartAt B s).symm x
      ∃ L : Index B → Index B → ℂ,
        (∀ i, chartD s t (unitaryFrame Ω hΩ t i) = ∑ j, L i j • dualFrame Ω hΩ s j x) ∧
        (∀ j k, dualMatrix Ω hΩ s j k x = ∑ i, conj (L i j) * L i k) := by
  let U := unitary Ω hΩ s
  have hp : Tendsto U (𝓝 (chartAt B s s)) (𝓝 (position Ω hΩ s s)) := U.continuousAt.tendsto
  have hq : ContDiffAt ℂ 2 (canonicalQ Ω hΩ s) (position Ω hΩ s s) := normalGauge_hol
  have hg := canonicalG_smooth Ω hΩ s
  filter_upwards [in_target (B := B) s,
    (near_center (B := B) s).eventually (canonical_gram Ω hΩ s),
    hp.eventually (unit_near hq.continuousAt normalGauge_center),
    hp.eventually (unit_near hg.continuousAt (canonicalG_center Ω hΩ s))]
    with x hx ht hQ hG
  intro t
  let F := tangentChange Ω hΩ (canonicalQ Ω hΩ s) s t
  have he : position Ω hΩ s t = U x := congrArg U ((chartAt B s).right_inv hx)
  have hu : IsUnit (canonicalQ Ω hΩ s (position Ω hΩ s t)) := by rw [he]; exact hQ
  have hu' : IsUnit (canonicalG Ω hΩ s (position Ω hΩ s t)) := by rw [he]; exact hG
  refine ⟨fun i j => inner ℂ (axes B j) (F (unitaryFrame Ω hΩ t i)),?_,?_⟩
  · intro i
    have h := frame_expansion Ω hΩ s t hu (unitaryFrame Ω hΩ t i)
    have hx' : chartAt B s t = x := (chartAt B s).right_inv hx
    dsimp only at h
    rw [hx'] at h
    exact h
  · intro j k
    have h := entries_at Ω hΩ t _ F hu' ht j k
    rw [he] at h
    exact h

def canonicalBase : BaseFrame Ω hΩ where
  e := dualFrame Ω hΩ
  H := dualMatrix Ω hΩ
  center := dual_center Ω hΩ
  hol := dual_hol Ω hΩ
  gram := dual_gram Ω hΩ
  smooth := dual_smooth Ω hΩ
  value s j := (dual_value Ω hΩ s j j).trans (ite_eq_left rfl)
  orthogonal s j k h := (dual_value Ω hΩ s j k).trans (ite_eq_right (Ne.symm h))
  flat := dual_flat Ω hΩ

end Dual

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (u : Suspension.HolomorphicSections B V f)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η) {μ κ : ℝ}

include C hH hi in
/-- Theorem 3.19 for a suspension. The curvature matrices are computed
from the given forms without any compatibility data for sections. -/
theorem hermitian_schwarz (hM : CompactSpace S ∨ Schwarz.OmoriYau (unitaryFrame Ω hΩ))
    (hm : 0 ≤ μ)
    (hb : ∀ s, Frame.LowerBound (BaseFrame.cotangent Ω hΩ (canonicalBase Ω hΩ) s) (-μ))
    (hk : 0 < κ)
    (hc : ∀ y r v, κ * ‖r‖ ^ 2 * ‖v‖ ^ 2 ≤
      FiberFrame.curvature η hη (canonicalFiber η hη) y r v) :
    (∀ p : P.carrier, (∑ i, pull A H u η p (unitaryFrame Ω hΩ (A.π p) i)) ≤ κ⁻¹ * μ ∧
      ∀ v : B, 0 ≤ pull A H u η p v ∧
        pull A H u η p v ≤ κ⁻¹ * μ * Coupling.Global.val Ω (A.π p) ![v,I • v]) ∧
      (μ = 0 → IsFlat u.val H) :=
  schwarz_of_metrics A H C hH u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hi
    hM hm hb hk hc

end NonlinearBKNMorphism.ChernLu.Normal

