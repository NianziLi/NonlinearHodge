import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFlowDifferentialEvolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose

namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

/- Li–Sheng, G-harmonic metrics and Higgs bundles, Theorem 5.16,
   local heat-flow argument. Pair the differential evolution with du.
   Nonpositive target curvature leaves only the spatial Ricci term,
   which vanishes in the time direction. -/

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

noncomputable def differentialHeatOperator
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (u : E × ℝ → F)
    (p : E × ℝ) (e : ι → E) (Z : E × ℝ) : F :=
  covHess (productChristoffel Γ) Λ u p (0, 1) Z -
    ∑ i, covThird (productChristoffel Γ) Λ u p (e i, 0) (e i, 0) Z

theorem pairedDifferentialEvolution [CompleteSpace E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (u : E × ℝ → F)
    (U : Set E) (I : Set ℝ) (hU : IsOpen U) (hI : IsOpen I)
    (p : E × ℝ) (hp : p ∈ U ×ˢ I)
    (hu : ContDiffOn ℝ (2 + 1) u (U ×ˢ I))
    (hg : ContDiffOn ℝ 2 g U)
    (hs : ∀ y ∈ U, ∀ V W, g y V W = g y W V)
    (hc : ∀ y ∈ U, MetricCompatibleAt g Γ y)
    (hdΓ : DifferentiableOn ℝ Γ U)
    (hΓ : ∀ y ∈ U, ∀ V W, Γ y V W = Γ y W V)
    (hdΛ : DifferentiableAt ℝ Λ (u p))
    (hΛ : ∀ q ∈ U ×ˢ I, ∀ V W, Λ (u q) V W = Λ (u q) W V)
    (heat : ∀ q ∈ U ×ˢ I, ∃ b : ι → E, SpatialFrame g q.1 b ∧
      fderiv ℝ u q (0, 1) =
        ∑ i, covHess (productChristoffel Γ) Λ u q (b i, 0) (b i, 0))
    (e : ι → E) (he : SpatialFrame g p.1 e)
    (hnpc : ∀ V W : F, h (u p) V (curvature Λ (u p) V W W) ≤ 0) :
    (∑ i, h (u p) (fderiv ℝ u p (e i, 0))
      (differentialHeatOperator Γ Λ u p e (e i, 0))) ≤
      -(∑ i, h (u p) (fderiv ℝ u p (e i, 0))
        (fderiv ℝ u p (ricciSharp Γ p.1 e (e i), 0))) ∧
    h (u p) (fderiv ℝ u p (0, 1))
      (differentialHeatOperator Γ Λ u p e (0, 1)) ≤ 0 := by
  have paired (X : E) (a : ℝ) :
      h (u p) (fderiv ℝ u p (X, a))
        (differentialHeatOperator Γ Λ u p e (X, a)) ≤
      -h (u p) (fderiv ℝ u p (X, a))
        (fderiv ℝ u p (ricciSharp Γ p.1 e X, 0)) := by
    have hev := (differentialEvolution g Γ Λ u U I hU hI p hp hu hg hs hc
      hdΓ hΓ hdΛ hΛ heat e he X a).2
    unfold differentialHeatOperator
    rw [hev, map_sub, map_sum, sub_le_iff_le_add, neg_add_cancel]
    exact Finset.sum_nonpos fun i _ => hnpc _ _
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => paired (e i) 0
  · have hz : ricciSharp Γ p.1 e 0 = 0 := by
      simp [ricciSharp, curvature]
    have ht := paired 0 1
    rw [hz, show ((0 : E), (0 : ℝ)) = (0 : E × ℝ) from rfl,
      map_zero, map_zero, neg_zero] at ht
    exact ht

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

open Filter
open scoped Topology

set_option maxHeartbeats 2700000

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]



theorem metricPair_fderiv
    (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (u a b : E → F) (x : E)
    (hu : DifferentiableAt ℝ u x) (hh : DifferentiableAt ℝ h (u x))
    (hc : MetricCompatibleAt h Λ (u x))
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (Z : E) :
    DifferentiableAt ℝ (fun y => h (u y) (a y) (b y)) x ∧
    fderiv ℝ (fun y => h (u y) (a y) (b y)) x Z =
      h (u x) (fderiv ℝ a x Z + Λ (u x) (fderiv ℝ u x Z) (a x)) (b x) +
      h (u x) (a x) (fderiv ℝ b x Z + Λ (u x) (fderiv ℝ u x Z) (b x)) := by
  have hd : HasFDerivAt (fun y => h (u y))
      ((fderiv ℝ h (u x)).comp (fderiv ℝ u x)) x :=
    hh.hasFDerivAt.comp x hu.hasFDerivAt
  have hp := (hd.clm_apply ha.hasFDerivAt).clm_apply hb.hasFDerivAt
  refine ⟨hp.differentiableAt, ?_⟩
  refine (DFunLike.congr_fun hp.fderiv Z).trans ?_
  simp [hc (fderiv ℝ u x Z), add_left_comm, add_comm]

noncomputable def flowVelocity (u : E × ℝ → F) (p : E × ℝ) : F :=
  fderiv ℝ u p (0, 1)

noncomputable def velocitySquare (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (u : E × ℝ → F) (p : E × ℝ) : ℝ :=
  h (u p) (flowVelocity u p) (flowVelocity u p)

/-- The scalar operator ∂ₜ − Δ in a spatial orthonormal frame at p. -/
noncomputable def scalarHeatOperator (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (b : E × ℝ → ℝ) (p : E × ℝ) (e : ι → E) : ℝ :=
  fderiv ℝ b p (0, 1) -
    ∑ i, (fderiv ℝ (fun q => fderiv ℝ b q (e i, 0)) p (e i, 0) -
      fderiv ℝ b p (productChristoffel Γ p (e i, 0) (e i, 0)))

variable (Γ : E → E →L[ℝ] E →L[ℝ] E)
  (Λ : F → F →L[ℝ] F →L[ℝ] F)
  (h : F → F →L[ℝ] F →L[ℝ] ℝ) (u : E × ℝ → F)

private theorem timeSlot_zero (p A : E × ℝ) :
    productChristoffel Γ p A (0, 1) = 0 := by
  change (Γ p.1 A.1 0, (0 : ℝ)) = (0, 0)
  rw [map_zero]

theorem flowVelocity_covDeriv (p : E × ℝ)
    (hw : DifferentiableAt ℝ (fderiv ℝ u) p) (A : E × ℝ) :
    DifferentiableAt ℝ (flowVelocity u) p ∧
    fderiv ℝ (flowVelocity u) p A +
      Λ (u p) (fderiv ℝ u p A) (flowVelocity u p) =
      covHess (productChristoffel Γ) Λ u p A (0, 1) := by
  have ht : HasFDerivAt (fun _ : E × ℝ => ((0, 1) : E × ℝ))
      (0 : (E × ℝ) →L[ℝ] (E × ℝ)) p := hasFDerivAt_const _ _
  have hd := hw.hasFDerivAt.clm_apply ht
  refine ⟨hd.differentiableAt, ?_⟩
  have he : fderiv ℝ (flowVelocity u) p A =
      fderiv ℝ (fderiv ℝ u) p A (0, 1) := by
    unfold flowVelocity
    refine (DFunLike.congr_fun hd.fderiv A).trans ?_
    simp
  rw [he]
  unfold covHess flowVelocity
  rw [timeSlot_zero, map_zero, sub_zero]

theorem velocitySquare_fderiv (p : E × ℝ)
    (hu : DifferentiableAt ℝ u p)
    (hw : DifferentiableAt ℝ (fderiv ℝ u) p)
    (hh : DifferentiableAt ℝ h (u p))
    (hc : MetricCompatibleAt h Λ (u p))
    (hs : ∀ V W, h (u p) V W = h (u p) W V) (A : E × ℝ) :
    fderiv ℝ (velocitySquare h u) p A =
      h (u p) (flowVelocity u p) (covHess (productChristoffel Γ) Λ u p A (0, 1)) +
      h (u p) (flowVelocity u p) (covHess (productChristoffel Γ) Λ u p A (0, 1)) := by
  have hv := flowVelocity_covDeriv Γ Λ u p hw A
  have hd := (metricPair_fderiv h Λ u (flowVelocity u) (flowVelocity u)
    p hu hh hc hv.1 hv.1 A).2
  rw [hv.2, hs (covHess (productChristoffel Γ) Λ u p A (0, 1))
    (flowVelocity u p)] at hd
  exact hd

/-- The time slot of the product connection is parallel. The correction
from differentiating the spatial direction is exactly the scalar Hessian
correction, leaving the squared covariant derivative of the velocity. -/
theorem velocityBochner (p : E × ℝ) (e : ι → E)
    (hu : ContDiffAt ℝ (2 + 1) u p)
    (hΓ : DifferentiableAt ℝ Γ p.1)
    (hΛ : DifferentiableAt ℝ Λ (u p))
    (hh : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ h (u q) ∧
      MetricCompatibleAt h Λ (u q) ∧ ∀ V W, h (u q) V W = h (u q) W V) :
    scalarHeatOperator Γ (velocitySquare h u) p e =
      2 * (h (u p) (flowVelocity u p)
        (differentialHeatOperator Γ Λ u p e (0, 1)) -
        ∑ i, h (u p)
          (covHess (productChristoffel Γ) Λ u p (e i, 0) (0, 1))
          (covHess (productChristoffel Γ) Λ u p (e i, 0) (0, 1))) := by
  have hu₂ : ContDiffAt ℝ 2 u p :=
    hu.of_le (le_add_of_nonneg_right zero_le_one)
  have hw : ContDiffAt ℝ 2 (fderiv ℝ u) p :=
    hu.fderiv_right (m := 2) le_rfl
  have hd := hu₂.differentiableAt (by simp)
  have hdw := hw.differentiableAt (by simp)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) p :=
    (hw.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hm := hh.self_of_nhds
  have first := velocitySquare_fderiv Γ Λ h u p hd hdw hm.1 hm.2.1 hm.2.2
  have second (A : E × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ (velocitySquare h u) q A) p A -
        fderiv ℝ (velocitySquare h u) p (productChristoffel Γ p A A) =
      (h (u p) (flowVelocity u p) (covThird (productChristoffel Γ) Λ u p A A (0, 1)) +
        h (u p) (covHess (productChristoffel Γ) Λ u p A (0, 1))
          (covHess (productChristoffel Γ) Λ u p A (0, 1))) +
      (h (u p) (flowVelocity u p) (covThird (productChristoffel Γ) Λ u p A A (0, 1)) +
        h (u p) (covHess (productChristoffel Γ) Λ u p A (0, 1))
          (covHess (productChristoffel Γ) Λ u p A (0, 1))) := by
    let H := fun q => covHess (productChristoffel Γ) Λ u q A (0, 1)
    let P := fun q => h (u q) (flowVelocity u q) (H q)
    have heq : (fun q => fderiv ℝ (velocitySquare h u) q A) =ᶠ[𝓝 p]
        (fun q => P q + P q) := by
      filter_upwards [hu₂.eventually (by simp), hh] with q hq hmq
      exact velocitySquare_fderiv Γ Λ h u q (hq.differentiableAt (by simp))
        ((hq.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))
        hmq.1 hmq.2.1 hmq.2.2 A
    have hH : DifferentiableAt ℝ H p :=
      (covHess_fderiv (productChristoffel Γ) Λ u p hd hdw hdd
        (productChristoffel_fderiv Γ p hΓ).1 hΛ A A (0, 1)).1
    have hv := flowVelocity_covDeriv Γ Λ u p hdw A
    have hP := metricPair_fderiv h Λ u (flowVelocity u) H p hd hm.1 hm.2.1 hv.1 hH A
    have hdP : DifferentiableAt ℝ P p := hP.1
    have hsum : fderiv ℝ (fun q => P q + P q) p A =
        fderiv ℝ P p A + fderiv ℝ P p A :=
      DFunLike.congr_fun (hdP.hasFDerivAt.add hdP.hasFDerivAt).fderiv A
    have dp : fderiv ℝ P p A =
        h (u p) (flowVelocity u p)
          (fderiv ℝ H p A + Λ (u p) (fderiv ℝ u p A) (H p)) +
        h (u p) (H p) (H p) := by
      have he := hP.2
      rw [hv.2, add_comm] at he
      exact he
    have hthird : covThird (productChristoffel Γ) Λ u p A A (0, 1) =
        fderiv ℝ H p A + Λ (u p) (fderiv ℝ u p A) (H p) -
          covHess (productChristoffel Γ) Λ u p (productChristoffel Γ p A A) (0, 1) := by
      have hz : covHess (productChristoffel Γ) Λ u p A 0 = 0 := by
        simp [covHess]
      unfold covThird
      rw [timeSlot_zero, hz, sub_zero]
    rw [heq.fderiv_eq, hsum, dp, first (productChristoffel Γ p A A),
      add_sub_add_comm, hthird, map_sub]
    simp only [H, add_sub_right_comm]
  unfold scalarHeatOperator differentialHeatOperator
  rw [first (0, 1), map_sub, map_sum, two_mul]
  simp only [second, Finset.sum_add_distrib]
  rw [add_sub_add_comm, sub_sub]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

open Filter
open scoped Topology

set_option maxHeartbeats 2700000

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]



noncomputable def spatialDifferential (u : E × ℝ → F) (q : E × ℝ) : E →ₗ[ℝ] F :=
  ((fderiv ℝ u q).comp (ContinuousLinearMap.inl ℝ E ℝ)).toLinearMap

noncomputable def spatialPair (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (u : E × ℝ → F) (B : E × ℝ → E →ₗ[ℝ] F) (q : E × ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun V W => h (u q) (spatialDifferential u q V) (B q W))
    (by intros; simp only [map_add, add_apply])
    (by intros; simp only [map_smul, smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

noncomputable def spatialHessSlot (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (u : E × ℝ → F)
    (Z q : E × ℝ) : E →ₗ[ℝ] F where
  toFun V := covHess (productChristoffel Γ) Λ u q Z
    (ContinuousLinearMap.inl ℝ E ℝ V)
  map_add' V W := by
    simp only [covHess, map_add, sub_eq_add_neg, neg_add_rev]
    ac_rfl
  map_smul' c V := by
    simp only [covHess, map_smul, smul_add, smul_sub, RingHom.id_apply]

noncomputable def spatialEnergy (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (h : F → F →L[ℝ] F →L[ℝ] ℝ) (u : E × ℝ → F)
    (x : E) (b : ι → E) : E × ℝ → ℝ :=
  spatialTrace g x b (spatialPair h u (spatialDifferential u))

variable (g : E → E →L[ℝ] E →L[ℝ] ℝ)
  (Γ : E → E →L[ℝ] E →L[ℝ] E)
  (Λ : F → F →L[ℝ] F →L[ℝ] F)
  (h : F → F →L[ℝ] F →L[ℝ] ℝ) (u : E × ℝ → F)

theorem spatialDifferential_covDeriv (p : E × ℝ)
    (hw : DifferentiableAt ℝ (fderiv ℝ u) p) (Z : E × ℝ) (V : E) :
    DifferentiableAt ℝ (fun q => spatialDifferential u q V) p ∧
    fderiv ℝ (fun q => spatialDifferential u q V) p Z +
      Λ (u p) (fderiv ℝ u p Z) (spatialDifferential u p V) -
      spatialDifferential u p (Γ p.1 Z.1 V) =
        spatialHessSlot Γ Λ u Z p V := by
  have ht : HasFDerivAt (fun _ : E × ℝ => ((V, 0) : E × ℝ))
      (0 : (E × ℝ) →L[ℝ] (E × ℝ)) p := hasFDerivAt_const _ _
  have hd := hw.hasFDerivAt.clm_apply ht
  refine ⟨hd.differentiableAt, ?_⟩
  have he : fderiv ℝ (fun q => spatialDifferential u q V) p Z =
      fderiv ℝ (fderiv ℝ u) p Z (V, 0) := by
    change fderiv ℝ (fun q => fderiv ℝ u q (V, 0)) p Z = _
    refine (DFunLike.congr_fun hd.fderiv Z).trans ?_
    simp
  rw [he]
  rfl

/-- Covariant product rule under spatial metric contraction. -/
theorem spatialPairTrace_fderiv [CompleteSpace E]
    (B : E × ℝ → E →ₗ[ℝ] F) (p : E × ℝ) (e : ι → E)
    (hg : DifferentiableAt ℝ g p.1)
    (hi : ∀ᶠ y in 𝓝 p.1, (g y).IsInvertible)
    (hc : MetricCompatibleAt g Γ p.1)
    (hs : ∀ V W, g p.1 V W = g p.1 W V)
    (he : SpatialFrame g p.1 e)
    (hu : DifferentiableAt ℝ u p)
    (hw : DifferentiableAt ℝ (fderiv ℝ u) p)
    (hh : DifferentiableAt ℝ h (u p))
    (hm : MetricCompatibleAt h Λ (u p))
    (hB : ∀ V, DifferentiableAt ℝ (fun q => B q V) p)
    (Z : E × ℝ) :
    fderiv ℝ (spatialTrace g p.1 e (spatialPair h u B)) p Z =
      ∑ i, (h (u p) (spatialHessSlot Γ Λ u Z p (e i)) (B p (e i)) +
        h (u p) (spatialDifferential u p (e i))
          (fderiv ℝ (fun q => B q (e i)) p Z +
            Λ (u p) (fderiv ℝ u p Z) (B p (e i)) - B p (Γ p.1 Z.1 (e i)))) := by
  have hD (V : E) := spatialDifferential_covDeriv Γ Λ u p hw Z V
  have hP (V W : E) := metricPair_fderiv h Λ u
    (fun q => spatialDifferential u q V) (fun q => B q W)
    p hu hh hm (hD V).1 (hB W) Z
  have hd (V W : E) : DifferentiableAt ℝ (fun q => spatialPair h u B q V W) p :=
    (hP V W).1
  rw [(spatialTrace_fderiv g Γ p e (spatialPair h u B) hg hi hc hs
    he.unit he.orth he.expand hd Z).2]
  apply Finset.sum_congr rfl
  intro i _
  have hp := (hP (e i) (e i)).2
  change fderiv ℝ (fun q => h (u q) (spatialDifferential u q (e i)) (B q (e i))) p Z -
    h (u p) (spatialDifferential u p (Γ p.1 Z.1 (e i))) (B p (e i)) -
    h (u p) (spatialDifferential u p (e i)) (B p (Γ p.1 Z.1 (e i))) = _
  rw [hp, ← (hD (e i)).2]
  simp only [map_sub, sub_apply]
  simp only [sub_eq_add_neg]
  ac_rfl

/-- The fixed reference frame defines the energy on a neighborhood.
At the evaluation point one can use any orthonormal frame. -/
theorem spatialEnergy_fderiv [CompleteSpace E]
    (x : E) (b : ι → E) (hb : SpatialFrame g x b)
    (hsx : ∀ V W, g x V W = g x W V)
    (p : E × ℝ) (e : ι → E) (he : SpatialFrame g p.1 e)
    (hg : DifferentiableAt ℝ g p.1)
    (hfr : ∀ᶠ y in 𝓝 p.1, (g y).IsInvertible ∧ ∃ c : ι → E, SpatialFrame g y c)
    (hc : MetricCompatibleAt g Γ p.1)
    (hs : ∀ V W, g p.1 V W = g p.1 W V)
    (hu : DifferentiableAt ℝ u p)
    (hw : DifferentiableAt ℝ (fderiv ℝ u) p)
    (hh : DifferentiableAt ℝ h (u p))
    (hm : MetricCompatibleAt h Λ (u p))
    (hsym : ∀ V W, h (u p) V W = h (u p) W V)
    (Z : E × ℝ) :
    fderiv ℝ (spatialEnergy g h u x b) p Z =
      2 * spatialTrace g x b (spatialPair h u (spatialHessSlot Γ Λ u Z)) p := by
  have hi : ∀ᶠ y in 𝓝 p.1, (g y).IsInvertible := hfr.mono fun _ hy => hy.1
  have hproj : Tendsto (fun q : E × ℝ => q.1) (𝓝 p) (𝓝 p.1) :=
    continuousAt_fst
  have heq : spatialEnergy g h u x b =ᶠ[𝓝 p]
      spatialTrace g p.1 e (spatialPair h u (spatialDifferential u)) := by
    filter_upwards [hproj.eventually hfr] with q hq
    obtain ⟨hinv, c, hcf⟩ := hq
    unfold spatialEnergy
    exact (spatialTrace_eq_frame g x b _ q c hsx hb hcf hinv).trans
      (spatialTrace_eq_frame g p.1 e _ q c hs he hcf hinv).symm
  have hD (V : E) := spatialDifferential_covDeriv Γ Λ u p hw Z V
  have hd := spatialPairTrace_fderiv g Γ Λ h u (spatialDifferential u)
    p e hg hi hc hs he hu hw hh hm (fun V => (hD V).1) Z
  rw [heq.fderiv_eq, hd, spatialTrace_eq_frame g x b
    (spatialPair h u (spatialHessSlot Γ Λ u Z)) p e hsx hb he hi.self_of_nhds,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hD (e i)).2, hsym (spatialHessSlot Γ Λ u Z p (e i))
    (spatialDifferential u p (e i)), two_mul]
  rfl

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

open Filter
open scoped Topology

set_option maxHeartbeats 2700000

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- An orthonormal frame identifies the inverse metric, including in dimension zero. -/
theorem SpatialFrame.metricInvertible
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} {e : ι → E}
    (he : SpatialFrame g x e) (hs : ∀ V W, g x V W = g x W V) :
    (g x).IsInvertible := by
  let L : (E →L[ℝ] ℝ) → E := fun f => ∑ i, f (e i) • e i
  have hr (f : E →L[ℝ] ℝ) : g x (L f) = f := by
    apply ContinuousLinearMap.ext
    intro V
    rw [hs (L f) V]
    have hf := congrArg f (he.expand V)
    simp only [map_sum, map_smul, smul_eq_mul] at hf
    simp only [L, map_sum, map_smul, smul_eq_mul]
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (f (e i))
      (g x V (e i)))).trans hf
  let iso : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    { toLinearEquiv :=
        { (g x).toLinearMap with
          invFun := L
          left_inv := he.expand
          right_inv := hr }
      continuous_toFun := (g x).continuous
      continuous_invFun := by
        change Continuous (fun f : E →L[ℝ] ℝ => ∑ i, f (e i) • e i)
        fun_prop }
  exact ⟨iso, rfl⟩

private theorem twice_fderiv (P : E → ℝ) (p Z : E) :
    fderiv ℝ (fun q => 2 * P q) p Z = 2 * fderiv ℝ P p Z := by
  by_cases hd : DifferentiableAt ℝ P p
  · simp only [two_mul]
    exact DFunLike.congr_fun (hd.hasFDerivAt.add hd.hasFDerivAt).fderiv Z
  · have hn : ¬ DifferentiableAt ℝ (fun q => 2 * P q) p := by
      intro h2
      apply hd
      have hc : DifferentiableAt ℝ (fun _ : E => (2 : ℝ)⁻¹) p :=
        (hasFDerivAt_const _ _).differentiableAt
      have hh : DifferentiableAt ℝ (fun q => (2 : ℝ)⁻¹ * (2 * P q)) p :=
        hc.mul h2
      simpa only [← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
        one_mul] using hh
    rw [fderiv_zero_of_not_differentiableAt hn,
      fderiv_zero_of_not_differentiableAt hd]
    simp



theorem spatialEnergyBochner [CompleteSpace E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (h : F → F →L[ℝ] F →L[ℝ] ℝ) (u : E × ℝ → F)
    (x : E) (b : ι → E) (hb : SpatialFrame g x b)
    (hsx : ∀ V W, g x V W = g x W V)
    (p : E × ℝ) (e : ι → E) (he : SpatialFrame g p.1 e)
    (hu : ContDiffAt ℝ (2 + 1) u p)
    (hΓ : DifferentiableAt ℝ Γ p.1)
    (hΛ : DifferentiableAt ℝ Λ (u p))
    (hg : ∀ᶠ y in 𝓝 p.1, DifferentiableAt ℝ g y ∧
      MetricCompatibleAt g Γ y ∧ (∀ V W, g y V W = g y W V) ∧
      ∃ c : ι → E, SpatialFrame g y c)
    (hh : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ h (u q) ∧
      MetricCompatibleAt h Λ (u q) ∧ ∀ V W, h (u q) V W = h (u q) W V) :
    scalarHeatOperator Γ (spatialEnergy g h u x b) p e =
      2 * ((∑ i, h (u p) (spatialDifferential u p (e i))
        (differentialHeatOperator Γ Λ u p e (e i, 0))) -
        ∑ j, ∑ i, h (u p)
          (spatialHessSlot Γ Λ u (e j, 0) p (e i))
          (spatialHessSlot Γ Λ u (e j, 0) p (e i))) := by
  have hu₂ : ContDiffAt ℝ 2 u p :=
    hu.of_le (le_add_of_nonneg_right zero_le_one)
  have hw : ContDiffAt ℝ 2 (fderiv ℝ u) p :=
    hu.fderiv_right (m := 2) le_rfl
  have hd := hu₂.differentiableAt (by simp)
  have hdw := hw.differentiableAt (by simp)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) p :=
    (hw.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have gm := hg.self_of_nhds
  have hm := hh.self_of_nhds
  have hfr : ∀ᶠ y in 𝓝 p.1, (g y).IsInvertible ∧
      ∃ c : ι → E, SpatialFrame g y c := by
    filter_upwards [hg] with y hy
    obtain ⟨c, hc⟩ := hy.2.2.2
    exact ⟨hc.metricInvertible hy.2.2.1, c, hc⟩
  have hi : ∀ᶠ y in 𝓝 p.1, (g y).IsInvertible := hfr.mono fun _ hy => hy.1
  have hproj : Tendsto (fun q : E × ℝ => q.1) (𝓝 p) (𝓝 p.1) :=
    continuousAt_fst
  let H := spatialHessSlot Γ Λ u
  let P := fun A => spatialTrace g p.1 e (spatialPair h u (H A))
  have first (A : E × ℝ) :
      (fun q => fderiv ℝ (spatialEnergy g h u x b) q A) =ᶠ[𝓝 p]
        (fun q => 2 * P A q) := by
    filter_upwards [hu₂.eventually (by simp), hh, hproj.eventually hg,
      hproj.eventually hfr.eventually_nhds] with q hq hmq hgq hfrq
    obtain ⟨c, hc⟩ := hgq.2.2.2
    have hf := spatialEnergy_fderiv g Γ Λ h u x b hb hsx q c hc hgq.1
      hfrq hgq.2.1 hgq.2.2.1 (hq.differentiableAt (by simp))
      ((hq.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))
      hmq.1 hmq.2.1 hmq.2.2 A
    have hinv := hfrq.self_of_nhds.1
    refine hf.trans (congrArg (fun r : ℝ => 2 * r) ?_)
    exact (spatialTrace_eq_frame g x b (spatialPair h u (H A)) q c
      hsx hb hc hinv).trans (spatialTrace_eq_frame g p.1 e
        (spatialPair h u (H A)) q c gm.2.2.1 he hc hinv).symm
  have firstAt (A : E × ℝ) :
      fderiv ℝ (spatialEnergy g h u x b) p A =
        2 * ∑ i, h (u p) (spatialDifferential u p (e i)) (H A p (e i)) := by
    refine (first A).self_of_nhds.trans (congrArg (fun r : ℝ => 2 * r) ?_)
    exact spatialTrace_eq_frame g p.1 e (spatialPair h u (H A)) p e
      gm.2.2.1 he he hi.self_of_nhds
  have hthird (A : E × ℝ) (V : E) :
      (fderiv ℝ (fun q => H A q V) p A +
        Λ (u p) (fderiv ℝ u p A) (H A p V) - H A p (Γ p.1 A.1 V)) -
        H (productChristoffel Γ p A A) p V =
      covThird (productChristoffel Γ) Λ u p A A (V, 0) := by
    rw [sub_right_comm]
    rfl
  have second (A : E × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ (spatialEnergy g h u x b) q A) p A -
        fderiv ℝ (spatialEnergy g h u x b) p (productChristoffel Γ p A A) =
      2 * ∑ i, (h (u p) (spatialDifferential u p (e i))
          (covThird (productChristoffel Γ) Λ u p A A (e i, 0)) +
        h (u p) (H A p (e i)) (H A p (e i))) := by
    have hH (V : E) : DifferentiableAt ℝ (fun q => H A q V) p :=
      (covHess_fderiv (productChristoffel Γ) Λ u p hd hdw hdd
        (productChristoffel_fderiv Γ p hΓ).1 hΛ A A (V, 0)).1
    have hP := spatialPairTrace_fderiv g Γ Λ h u (H A) p e gm.1 hi
      gm.2.1 gm.2.2.1 he hd hdw hm.1 hm.2.1 hH A
    rw [(first A).fderiv_eq, twice_fderiv, firstAt (productChristoffel Γ p A A),
      ← mul_sub]
    apply congrArg (fun r : ℝ => 2 * r)
    unfold P
    rw [hP, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_sub_assoc, ← map_sub, hthird, add_comm]
  unfold scalarHeatOperator
  rw [firstAt (0, 1)]
  simp only [second, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← mul_sub, ← sub_sub]
  simp only [differentialHeatOperator, map_sub, map_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j i => h (u p) (spatialDifferential u p (e i))
    (covThird (productChristoffel Γ) Λ u p (e j, 0) (e j, 0) (e i, 0)))]
  rfl

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

open Filter
open scoped Topology

set_option maxHeartbeats 2700000

variable {E F ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]



private theorem ricciCovectorLower
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (x : E) (e : ι → E) (he : SpatialFrame g x e) (C : ℝ)
    (hRic : ∀ V, -C * g x V V ≤ g x (ricciSharp Γ x e V) V)
    (ξ : E →ₗ[ℝ] ℝ) :
    -C * (∑ i, ξ (e i) * ξ (e i)) ≤
      ∑ i, ξ (e i) * ξ (ricciSharp Γ x e (e i)) := by
  let R : E →ₗ[ℝ] E :=
    { toFun := ricciSharp Γ x e
      map_add' := by
        intro V W
        unfold ricciSharp
        rw [← neg_add_rev, ← Finset.sum_add_distrib]
        apply congrArg (fun Z : E => -Z)
        apply Finset.sum_congr rfl
        intro i _
        simp only [curvature, map_add, add_apply,
          sub_eq_add_neg, neg_add_rev]
        ac_rfl
      map_smul' := by
        intro a V
        simp only [ricciSharp, curvature, map_smul, smul_apply,
          RingHom.id_apply, smul_neg, Finset.smul_sum, smul_add, smul_sub] }
  let X := ∑ i, ξ (e i) • e i
  have dual (V : E) : g x V X = ξ V := by
    have hv := congrArg ξ (he.expand V)
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    simp only [X, map_sum, map_smul, smul_eq_mul]
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (ξ (e i))
      (g x V (e i)))).trans hv
  have hb := hRic X
  rw [dual X, dual (ricciSharp Γ x e X)] at hb
  change -C * ξ X ≤ ξ (R X) at hb
  simp only [X, map_sum, map_smul, smul_eq_mul] at hb
  exact hb

private theorem ricciDifferentialLower
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (x : E) (y : F) (e : ι → E) (d : κ → F)
    (he : SpatialFrame g x e) (hd : SpatialFrame h y d)
    (hs : ∀ V W, h y V W = h y W V)
    (C : ℝ) (hRic : ∀ V, -C * g x V V ≤ g x (ricciSharp Γ x e V) V)
    (L : E →ₗ[ℝ] F) :
    -C * (∑ i, h y (L (e i)) (L (e i))) ≤
      ∑ i, h y (L (e i)) (L (ricciSharp Γ x e (e i))) := by
  let ξ := fun k => (h y (d k)).toLinearMap.comp L
  have pair (V W : E) : h y (L V) (L W) = ∑ k, ξ k V * ξ k W := by
    have hv := congrArg (h y (L W)) (hd.expand (L V))
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    rw [hs (L V) (L W), ← hv]
    apply Finset.sum_congr rfl
    intro k _
    rw [hs (L V) (d k), hs (L W) (d k)]
    rfl
  have tracePair (a : ι → E) :
      (∑ i, h y (L (e i)) (L (a i))) =
        ∑ k, ∑ i, ξ k (e i) * ξ k (a i) := by
    simp only [pair]
    rw [Finset.sum_comm]
  rw [tracePair e, tracePair (fun i => ricciSharp Γ x e (e i)), Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => ricciCovectorLower g Γ x e he C hRic (ξ k)

/-- The two scalar differential inequalities for the spatial energy and
squared velocity. The Ricci lower bound is taken in the convention
Ric ≥ -C g, so the spatial energy has coefficient 2C. -/
theorem heatDensityInequalities [CompleteSpace E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (h : F → F →L[ℝ] F →L[ℝ] ℝ) (u : E × ℝ → F)
    (U : Set E) (I : Set ℝ) (hU : IsOpen U) (hI : IsOpen I)
    (x : E) (b : ι → E) (hb : SpatialFrame g x b)
    (hsx : ∀ V W, g x V W = g x W V)
    (p : E × ℝ) (hp : p ∈ U ×ˢ I)
    (hu : ContDiffOn ℝ (2 + 1) u (U ×ˢ I))
    (hg : ContDiffOn ℝ 2 g U)
    (hs : ∀ y ∈ U, ∀ V W, g y V W = g y W V)
    (hc : ∀ y ∈ U, MetricCompatibleAt g Γ y)
    (hdΓ : DifferentiableOn ℝ Γ U)
    (hΓ : ∀ y ∈ U, ∀ V W, Γ y V W = Γ y W V)
    (hdΛ : DifferentiableAt ℝ Λ (u p))
    (hΛ : ∀ q ∈ U ×ˢ I, ∀ V W, Λ (u q) V W = Λ (u q) W V)
    (hh : ∀ q ∈ U ×ˢ I, DifferentiableAt ℝ h (u q) ∧
      MetricCompatibleAt h Λ (u q) ∧ ∀ V W, h (u q) V W = h (u q) W V)
    (heat : ∀ q ∈ U ×ˢ I, ∃ c : ι → E, SpatialFrame g q.1 c ∧
      fderiv ℝ u q (0, 1) =
        ∑ i, covHess (productChristoffel Γ) Λ u q (c i, 0) (c i, 0))
    (e : ι → E) (he : SpatialFrame g p.1 e)
    (d : κ → F) (hd : SpatialFrame h (u p) d)
    (hnpc : ∀ V W : F, h (u p) V (curvature Λ (u p) V W W) ≤ 0)
    (C : ℝ) (hRic : ∀ V, -C * g p.1 V V ≤ g p.1 (ricciSharp Γ p.1 e V) V) :
    scalarHeatOperator Γ (spatialEnergy g h u x b) p e ≤
      2 * C * spatialEnergy g h u x b p ∧
    scalarHeatOperator Γ (velocitySquare h u) p e ≤ 0 := by
  have hspace := hU.mem_nhds hp.1
  have hnear := (hU.prod hI).mem_nhds hp
  have hu₃ := hu.contDiffAt hnear
  have hdΓp := hdΓ.differentiableAt hspace
  have hgn : ∀ᶠ y in 𝓝 p.1, DifferentiableAt ℝ g y ∧
      MetricCompatibleAt g Γ y ∧ (∀ V W, g y V W = g y W V) ∧
      ∃ c : ι → E, SpatialFrame g y c := by
    filter_upwards [hspace] with y hy
    obtain ⟨c, hf, _⟩ := heat (y, p.2) ⟨hy, hp.2⟩
    exact ⟨(hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp),
      hc y hy, hs y hy, c, hf⟩
  have hhn : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ h (u q) ∧
      MetricCompatibleAt h Λ (u q) ∧ ∀ V W, h (u q) V W = h (u q) W V := by
    filter_upwards [hnear] with q hq
    exact hh q hq
  have hpos (V : F) : 0 ≤ h (u p) V V := by
    have hv := congrArg (h (u p) V) (hd.expand V)
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    rw [← hv]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hinv := he.metricInvertible (hs p.1 hp.1)
  have henergy : spatialEnergy g h u x b p =
      ∑ i, h (u p) (spatialDifferential u p (e i)) (spatialDifferential u p (e i)) :=
    spatialTrace_eq_frame g x b (spatialPair h u (spatialDifferential u))
      p e hsx hb he hinv
  have paired := pairedDifferentialEvolution g h Γ Λ u U I hU hI p hp
    hu hg hs hc hdΓ hΓ hdΛ hΛ heat e he hnpc
  have hr := ricciDifferentialLower g Γ h p.1 (u p) e d he hd
    (hh p hp).2.2 C hRic (spatialDifferential u p)
  rw [neg_mul] at hr
  have hr' := neg_le.mp hr
  constructor
  · rw [spatialEnergyBochner g Γ Λ h u x b hb hsx p e he hu₃ hdΓp hdΛ hgn hhn,
      henergy, mul_assoc (2 : ℝ) C]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    have hdiscard : 0 ≤ ∑ j, ∑ i, h (u p)
        (spatialHessSlot Γ Λ u (e j, 0) p (e i))
        (spatialHessSlot Γ Λ u (e j, 0) p (e i)) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hpos _
    exact (sub_le_self _ hdiscard).trans (paired.1.trans hr')
  · rw [velocityBochner Γ Λ h u p e hu₃ hdΓp hdΛ hhn]
    apply mul_nonpos_of_nonneg_of_nonpos zero_le_two
    apply sub_nonpos.mpr
    exact paired.2.trans (Finset.sum_nonneg fun i _ => hpos _)



theorem zeroSliceIdentities
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (h : F → F →L[ℝ] F →L[ℝ] ℝ) (u : E × ℝ → F)
    (y : E) (b : ι → E) (hb : SpatialFrame g y b)
    (hsy : ∀ V W, g y V W = g y W V)
    (x : E) (e : ι → E) (he : SpatialFrame g x e)
    (hs : ∀ V W, g x V W = g x W V)
    (hu : ContDiffAt ℝ 2 u (x, 0))
    (heat : ∃ c : ι → E, SpatialFrame g x c ∧
      fderiv ℝ u (x, 0) (0, 1) =
        ∑ j, covHess (productChristoffel Γ) Λ u (x, 0) (c j, 0) (c j, 0)) :
    let f := fun z : E => u (z, 0)
    (∑ j, h (f x) (fderiv ℝ f x (e j)) (fderiv ℝ f x (e j))) =
      spatialEnergy g h u y b (x, 0) ∧
    (∑ j, covHess Γ Λ f x (e j) (e j)) = flowVelocity u (x, 0) := by
  intro f
  let i := ContinuousLinearMap.inl ℝ E ℝ
  let P : ((E × ℝ) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip i
  have hi : Tendsto (fun z => i z) (𝓝 x) (𝓝 (x, (0 : ℝ))) :=
    i.continuous.continuousAt
  have hfirst : fderiv ℝ f =ᶠ[𝓝 x]
      (fun z => P (fderiv ℝ u (i z))) := by
    filter_upwards [hi.eventually (hu.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z
      i.hasFDerivAt).fderiv
  have hw : DifferentiableAt ℝ (fderiv ℝ u) (x, 0) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hsecond : fderiv ℝ (fderiv ℝ f) x =
      P.comp ((fderiv ℝ (fderiv ℝ u) (x, 0)).comp i) := by
    rw [hfirst.fderiv_eq]
    exact (P.hasFDerivAt.comp x
      (hw.hasFDerivAt.comp x i.hasFDerivAt)).fderiv
  have hess (V W : E) : covHess Γ Λ f x V W =
      covHess (productChristoffel Γ) Λ u (x, 0) (V, 0) (W, 0) := by
    unfold covHess
    rw [hsecond, hfirst.self_of_nhds]; rfl
  have hinv := he.metricInvertible hs
  constructor
  · rw [hfirst.self_of_nhds]
    exact (spatialTrace_eq_frame g y b
      (spatialPair h u (spatialDifferential u)) (x, 0) e hsy hb he hinv).symm
  · obtain ⟨c, hc, ht⟩ := heat
    simp only [hess]
    have heTrace := spatialTrace_eq_frame g x e (spatialHessian Γ Λ u)
      (x, 0) e hs he he hinv
    have hcTrace := spatialTrace_eq_frame g x e (spatialHessian Γ Λ u)
      (x, 0) c hs he hc hinv
    exact (heTrace.symm.trans hcTrace).trans ht.symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

open Filter
open scoped Topology

set_option maxHeartbeats 2700000

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]



private theorem SpatialFrame.metricPositive
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} {e : ι → E}
    (he : SpatialFrame g x e) (V : E) (hV : V ≠ 0) :
    0 < g x V V := by
  have hex : ∃ i, g x V (e i) ≠ 0 := by
    by_contra hn
    have hz (i : ι) : g x V (e i) = 0 := by
      by_contra hi
      exact hn ⟨i, hi⟩
    apply hV
    exact (he.expand V).symm.trans (by simp only [hz, zero_smul, Finset.sum_const_zero])
  obtain ⟨i, hi⟩ := hex
  have hv := congrArg (g x V) (he.expand V)
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  rw [← hv]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private theorem curvaturePairScale
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x W V : E) (a b : ℝ) :
    curvature Γ x (a • W) (b • V) (a • W) =
      a • (b • (a • curvature Γ x W V W)) := by
  simp only [curvature, map_smul, smul_apply,
    smul_add, smul_sub, smul_smul, mul_left_comm, mul_comm]

/-- A compact source coordinate set has a common lower Ricci bound.
The empty set and zero-dimensional model require no choice of a unit vector. -/
theorem compactRicciLowerBound [ProperSpace E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (K : Set E) (hK : IsCompact K)
    (hg : ∀ x ∈ K, ContinuousAt g x)
    (hΓ : ∀ x ∈ K, ContDiffAt ℝ 1 Γ x)
    (hframe : ∀ x ∈ K, ∃ e : ι → E, SpatialFrame g x e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ e : ι → E, SpatialFrame g x e →
      ∀ V : E, -C * g x V V ≤ g x (ricciSharp Γ x e V) V := by
  let S := Metric.sphere (0 : E) 1
  have hS : IsCompact S := isCompact_sphere (0 : E) 1
  have hne (V : E) (hV : V ∈ S) : V ≠ 0 := by
    intro hz
    subst V
    simp [S] at hV
  have positive (x : E) (hx : x ∈ K) (V : E) (hV : V ≠ 0) :
      0 < g x V V := by
    obtain ⟨e, he⟩ := hframe x hx
    exact he.metricPositive V hV
  let R : E × E × E → ℝ := fun p =>
    g p.1 (curvature Γ p.1 p.2.1 p.2.2 p.2.1) p.2.2 /
      (g p.1 p.2.1 p.2.1 * g p.1 p.2.2 p.2.2)
  have hR : ContinuousOn R (K ×ˢ (S ×ˢ S)) := by
    intro p hp
    have hgp : ContinuousAt (fun q : E × E × E => g q.1) p :=
      (hg p.1 hp.1).comp continuousAt_fst
    have hcp : ContinuousAt (fun q : E × E × E => Γ q.1) p :=
      (hΓ p.1 hp.1).continuousAt.comp continuousAt_fst
    have hdp : ContinuousAt (fun q : E × E × E => fderiv ℝ Γ q.1) p :=
      ((hΓ p.1 hp.1).fderiv_right (m := 0) (by simp)).continuousAt.comp
        continuousAt_fst
    have hw : ContinuousAt (fun q : E × E × E => q.2.1) p :=
      continuousAt_fst.comp continuousAt_snd
    have hv : ContinuousAt (fun q : E × E × E => q.2.2) p :=
      continuousAt_snd.comp continuousAt_snd
    have hcurv : ContinuousAt (fun q : E × E × E =>
        curvature Γ q.1 q.2.1 q.2.2 q.2.1) p := by
      unfold curvature
      have h₁ := ((hdp.clm_apply (𝕜 := ℝ) hw).clm_apply (𝕜 := ℝ) hv).clm_apply (𝕜 := ℝ) hw
      have h₂ := ((hdp.clm_apply (𝕜 := ℝ) hv).clm_apply (𝕜 := ℝ) hw).clm_apply (𝕜 := ℝ) hw
      have h₃ := (hcp.clm_apply (𝕜 := ℝ) hw).clm_apply (𝕜 := ℝ) ((hcp.clm_apply (𝕜 := ℝ) hv).clm_apply (𝕜 := ℝ) hw)
      have h₄ := (hcp.clm_apply (𝕜 := ℝ) hv).clm_apply (𝕜 := ℝ) ((hcp.clm_apply (𝕜 := ℝ) hw).clm_apply (𝕜 := ℝ) hw)
      exact ((h₁.sub h₂).add h₃).sub h₄
    have hnum := (hgp.clm_apply (𝕜 := ℝ) hcurv).clm_apply (𝕜 := ℝ) hv
    have hden := ((hgp.clm_apply (𝕜 := ℝ) hw).clm_apply (𝕜 := ℝ) hw).mul
      ((hgp.clm_apply (𝕜 := ℝ) hv).clm_apply (𝕜 := ℝ) hv)
    exact (hnum.div hden (mul_pos
      (positive p.1 hp.1 p.2.1 (hne _ hp.2.1))
      (positive p.1 hp.1 p.2.2 (hne _ hp.2.2))).ne').continuousWithinAt
  obtain ⟨D, hD⟩ := ((hK.prod (hS.prod hS)).image_of_continuousOn hR).bddAbove
  let B := max D 0
  have hB : 0 ≤ B := le_max_right _ _
  have normalized (V : E) (hV : V ≠ 0) : ‖V‖⁻¹ • V ∈ S := by
    have hn := norm_pos_iff.mpr hV
    change ‖V‖⁻¹ • V ∈ Metric.sphere (0 : E) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have bound (x : E) (hx : x ∈ K) (W V : E) :
      g x (curvature Γ x W V W) V ≤ B * (g x W W * g x V V) := by
    by_cases hw : W = 0
    · simp [hw, curvature]
    by_cases hv : V = 0
    · simp [hv, curvature]
    let a := ‖W‖⁻¹
    let b := ‖V‖⁻¹
    have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hw)
    have hb : 0 < b := inv_pos.mpr (norm_pos_iff.mpr hv)
    have haw : a • W ∈ S := normalized W hw
    have hbv : b • V ∈ S := normalized V hv
    have hq : R (x, a • W, b • V) ≤ B :=
      (hD ⟨(x, a • W, b • V), ⟨hx, haw, hbv⟩, rfl⟩).trans (le_max_left _ _)
    change g x (curvature Γ x (a • W) (b • V) (a • W)) (b • V) /
      (g x (a • W) (a • W) * g x (b • V) (b • V)) ≤ B at hq
    have hden := mul_pos (positive x hx _ (hne _ haw))
      (positive x hx _ (hne _ hbv))
    have hr := (div_le_iff₀ hden).mp hq
    rw [curvaturePairScale] at hr
    apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos ha ha) (mul_pos hb hb))).mp
    simp only [map_smul, smul_apply, smul_eq_mul,
      mul_assoc, mul_left_comm, mul_comm] at hr ⊢
    exact hr
  refine ⟨(Fintype.card ι : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
  intro x hx e he V
  have hsum : (∑ i, g x (curvature Γ x (e i) V (e i)) V) ≤
      (Fintype.card ι : ℝ) * (B * g x V V) := by
    calc
      _ ≤ ∑ _i : ι, B * g x V V := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [he.unit i, one_mul] using bound x hx (e i) V
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change -((Fintype.card ι : ℝ) * B) * g x V V ≤
    (g x).flip V (ricciSharp Γ x e V)
  rw [ricciSharp, map_neg, map_sum, neg_mul, neg_le_neg_iff, mul_assoc]
  exact hsum



noncomputable def dampedDensity (C : ℝ) (b : E × ℝ → ℝ) (p : E × ℝ) : ℝ :=
  Real.exp (-C * p.2) * b p

private theorem dampedDensity_fderiv (C : ℝ) (b : E × ℝ → ℝ)
    (p Z : E × ℝ) (hb : DifferentiableAt ℝ b p) :
    fderiv ℝ (dampedDensity C b) p Z =
      Real.exp (-C * p.2) * fderiv ℝ b p Z +
        b p * (Z.2 * (Real.exp (-C * p.2) * (-C))) := by
  have hw : HasDerivAt (fun t : ℝ => Real.exp (-C * t))
      (Real.exp (-C * p.2) * (-C)) p.2 := by
    simpa only [mul_one, Function.comp_def] using
      (Real.hasDerivAt_exp (-C * p.2)).comp p.2
        ((hasDerivAt_id' p.2).const_mul (-C))
  have hd := hw.hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
  have hp := hd.mul hb.hasFDerivAt
  unfold dampedDensity
  refine (DFunLike.congr_fun hp.fderiv Z).trans ?_
  simp [smul_eq_mul, mul_left_comm, mul_comm, add_comm]

private theorem dampedDensity_spatial (C : ℝ) (b : E × ℝ → ℝ)
    (p : E × ℝ) (V : E) (hb : DifferentiableAt ℝ b p) :
    fderiv ℝ (dampedDensity C b) p (V, 0) =
      Real.exp (-C * p.2) * fderiv ℝ b p (V, 0) := by
  rw [dampedDensity_fderiv C b p (V, 0) hb]
  simp only [zero_mul, mul_zero, add_zero]

theorem dampedDensity_heatOperator
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (C : ℝ) (b : E × ℝ → ℝ)
    (p : E × ℝ) (e : ι → E) (hb : ContDiffAt ℝ 2 b p) :
    scalarHeatOperator Γ (dampedDensity C b) p e =
      Real.exp (-C * p.2) * (scalarHeatOperator Γ b p e - C * b p) := by
  have hd := hb.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (fderiv ℝ b) p :=
    (hb.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have second (V : E) :
      fderiv ℝ (fun q => fderiv ℝ (dampedDensity C b) q (V, 0)) p (V, 0) =
        Real.exp (-C * p.2) *
          fderiv ℝ (fun q => fderiv ℝ b q (V, 0)) p (V, 0) := by
    let B := fun q => fderiv ℝ b q (V, 0)
    have heq : (fun q => fderiv ℝ (dampedDensity C b) q (V, 0)) =ᶠ[𝓝 p]
        dampedDensity C B := by
      filter_upwards [hb.eventually (by simp)] with q hq
      exact dampedDensity_spatial C b q V (hq.differentiableAt (by simp))
    have ht : HasFDerivAt (fun _ : E × ℝ => ((V, 0) : E × ℝ))
        (0 : (E × ℝ) →L[ℝ] (E × ℝ)) p := hasFDerivAt_const _ _
    have hB : DifferentiableAt ℝ B p :=
      (hw.hasFDerivAt.clm_apply (𝕜 := ℝ) ht).differentiableAt
    rw [heq.fderiv_eq]
    exact dampedDensity_spatial C B p V hB
  have correction (V : E) :
      fderiv ℝ (dampedDensity C b) p (productChristoffel Γ p (V, 0) (V, 0)) =
        Real.exp (-C * p.2) *
          fderiv ℝ b p (productChristoffel Γ p (V, 0) (V, 0)) :=
    dampedDensity_spatial C b p (Γ p.1 V V) hd
  unfold scalarHeatOperator
  rw [dampedDensity_fderiv C b p (0, 1) hd]
  simp only [second, correction, ← mul_sub, ← Finset.mul_sum, one_mul]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem dampedDensity_zero (C : ℝ) (b : E × ℝ → ℝ) (x : E) :
    dampedDensity C b (x, 0) = b (x, 0) := by
  simp only [dampedDensity, mul_zero, Real.exp_zero, one_mul]

/-- The exponential transform produces a nonnegative scalar heat
subsolution with a uniform comparison to the original density.
Taking C = 0 also covers the squared velocity. -/
theorem dampedDensitySubsolution
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (C : ℝ) (b : E × ℝ → ℝ)
    (p : E × ℝ) (e : ι → E) (hC : 0 ≤ C)
    (ht : p.2 ∈ Set.Ioo (-1 : ℝ) 1)
    (hb : ContDiffAt ℝ 2 b p) (hpos : 0 ≤ b p)
    (hsub : scalarHeatOperator Γ b p e ≤ C * b p) :
    scalarHeatOperator Γ (dampedDensity C b) p e ≤ 0 ∧
      0 ≤ dampedDensity C b p ∧ dampedDensity C b p ≤ Real.exp C * b p := by
  constructor
  · rw [dampedDensity_heatOperator Γ C b p e hb]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr hsub)
  · unfold dampedDensity
    refine ⟨mul_nonneg (Real.exp_pos _).le hpos, ?_⟩
    apply mul_le_mul_of_nonneg_right _ hpos
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_le]
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left ht.1.le hC

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
