import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Filter
open scoped Topology

namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

/- Li–Sheng, G-harmonic metrics and Higgs bundles, Theorem 5.16,
   local heat-flow argument. In source and target coordinates the two
   Christoffel maps give the induced connection on the differential.
   The outer covariant derivative occupies the first tensor slot. -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (Γ : E → E →L[ℝ] E →L[ℝ] E)
  (Λ : F → F →L[ℝ] F →L[ℝ] F) (u : E → F)

/-- The coordinate expression for the covariant derivative of du. -/
noncomputable def covHess (x B C : E) : F :=
  fderiv ℝ (fderiv ℝ u) x B C +
    Λ (u x) (fderiv ℝ u x B) (fderiv ℝ u x C) -
    fderiv ℝ u x (Γ x B C)

/-- The induced connection differentiates both covariant slots. -/
noncomputable def covThird (x A B C : E) : F :=
  fderiv ℝ (fun y => covHess Γ Λ u y B C) x A +
    Λ (u x) (fderiv ℝ u x A) (covHess Γ Λ u x B C) -
    covHess Γ Λ u x (Γ x A B) C -
    covHess Γ Λ u x B (Γ x A C)

/-- Torsion freeness of both connections gives symmetry of ∇du. -/
theorem covHess_symm (x : E) (hu : ContDiffAt ℝ 2 u x)
    (hΓ : ∀ B C, Γ x B C = Γ x C B)
    (hΛ : ∀ V W, Λ (u x) V W = Λ (u x) W V) (B C : E) :
    covHess Γ Λ u x B C = covHess Γ Λ u x C B := by
  unfold covHess
  rw [hu.isSymmSndFDerivAt (by simp) B C, hΓ B C,
    hΛ (fderiv ℝ u x B) (fderiv ℝ u x C)]

/-- Differentiating the Hessian symmetry exchanges the last two slots
of ∇²du. Neighborhood hypotheses allow arbitrary open coordinate domains. -/
theorem covThird_symm (x : E)
    (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y)
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ B C, Γ y B C = Γ y C B)
    (hΛ : ∀ᶠ y in 𝓝 x, ∀ V W, Λ (u y) V W = Λ (u y) W V)
    (A B C : E) :
    covThird Γ Λ u x A B C = covThird Γ Λ u x A C B := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ v w,
      covHess Γ Λ u y v w = covHess Γ Λ u y w v := by
    filter_upwards [hu, hΓ, hΛ] with y hy h₁ h₂
    exact covHess_symm Γ Λ u y hy h₁ h₂
  have hx := hs.self_of_nhds
  have he : (fun y => covHess Γ Λ u y B C) =ᶠ[𝓝 x]
      (fun y => covHess Γ Λ u y C B) :=
    hs.mono fun _ hy => hy B C
  unfold covThird
  rw [he.fderiv_eq, hx B C, hx (Γ x A B) C, hx B (Γ x A C),
    sub_right_comm]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (Γ : E → E →L[ℝ] E →L[ℝ] E)
  (Λ : F → F →L[ℝ] F →L[ℝ] F) (u : E → F)

/-- Coordinate product rule for the Hessian in the heat-flow argument
for Li–Sheng, Theorem 5.16. The two differentiated Christoffel terms
will contribute the target and source curvatures upon antisymmetrization. -/
theorem covHess_fderiv (x : E)
    (hu : DifferentiableAt ℝ u x)
    (hw : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hh : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hΓ : DifferentiableAt ℝ Γ x)
    (hΛ : DifferentiableAt ℝ Λ (u x)) (A B C : E) :
    DifferentiableAt ℝ (fun y => covHess Γ Λ u y B C) x ∧
    fderiv ℝ (fun y => covHess Γ Λ u y B C) x A =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x A B C +
        (Λ (u x) (fderiv ℝ u x B) (fderiv ℝ (fderiv ℝ u) x A C) +
          (Λ (u x) (fderiv ℝ (fderiv ℝ u) x A B) (fderiv ℝ u x C) +
            fderiv ℝ Λ (u x) (fderiv ℝ u x A)
              (fderiv ℝ u x B) (fderiv ℝ u x C))) -
        (fderiv ℝ u x (fderiv ℝ Γ x A B C) +
          fderiv ℝ (fderiv ℝ u) x A (Γ x B C)) := by
  have hc (V : E) : HasFDerivAt (fun _ : E => V) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const _ _
  have hL : HasFDerivAt (fun y => Λ (u y))
      ((fderiv ℝ Λ (u x)).comp (fderiv ℝ u x)) x :=
    hΛ.hasFDerivAt.comp x hu.hasFDerivAt
  have hB := hw.hasFDerivAt.clm_apply (hc B)
  have hC := hw.hasFDerivAt.clm_apply (hc C)
  have hSecond := (hh.hasFDerivAt.clm_apply (hc B)).clm_apply (hc C)
  have hTarget := (hL.clm_apply hB).clm_apply hC
  have hSource := hw.hasFDerivAt.clm_apply
    ((hΓ.hasFDerivAt.clm_apply (hc B)).clm_apply (hc C))
  have h := (hSecond.add hTarget).sub hSource
  refine ⟨h.differentiableAt, ?_⟩
  refine (DFunLike.congr_fun h.fderiv A).trans ?_
  simp [add_assoc, add_left_comm, add_comm]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

set_option maxHeartbeats 2700000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Curvature in coordinates, with the convention
R(A,B) = [∇_A,∇_B] - ∇_[A,B]. -/
noncomputable def curvature (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (x A B C : E) : E :=
  fderiv ℝ Γ x A B C - fderiv ℝ Γ x B A C +
    Γ x A (Γ x B C) - Γ x B (Γ x A C)

variable (Γ : E → E →L[ℝ] E →L[ℝ] E)
  (Λ : F → F →L[ℝ] F →L[ℝ] F) (u : E → F)

/-- The commutator on the differential in the heat-flow argument for
Li–Sheng, Theorem 5.16. Reversing the source curvature arguments
incorporates the minus sign of the covariant tensor slot. -/
theorem covThird_comm (x : E) (hu : ContDiffAt ℝ 2 u x)
    (hw : ContDiffAt ℝ 2 (fderiv ℝ u) x)
    (hh : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hdΓ : DifferentiableAt ℝ Γ x)
    (hdΛ : DifferentiableAt ℝ Λ (u x))
    (hΓ : ∀ B C, Γ x B C = Γ x C B) (A B C : E) :
    covThird Γ Λ u x A B C - covThird Γ Λ u x B A C =
      curvature Λ (u x) (fderiv ℝ u x A) (fderiv ℝ u x B) (fderiv ℝ u x C) +
        fderiv ℝ u x (curvature Γ x B A C) := by
  have hd := covHess_fderiv Γ Λ u x (hu.differentiableAt (by simp))
    (hw.differentiableAt (by simp)) hh hdΓ hdΛ
  unfold covThird
  rw [(hd A B C).2, (hd B A C).2, hΓ A B,
    hu.isSymmSndFDerivAt (by simp) A B,
    hw.isSymmSndFDerivAt (by simp) A B]
  simp only [covHess, curvature, map_add, map_sub]
  abel

/-- Spatial contraction of the commutator. The direction Z can have
both spatial and temporal components. The identity also holds for an
empty spatial frame. -/
theorem covThird_trace {ι : Type*} [Fintype ι] (x : E)
    (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y)
    (hw : ContDiffAt ℝ 2 (fderiv ℝ u) x)
    (hh : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (hdΓ : DifferentiableAt ℝ Γ x)
    (hdΛ : DifferentiableAt ℝ Λ (u x))
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ B C, Γ y B C = Γ y C B)
    (hΛ : ∀ᶠ y in 𝓝 x, ∀ V W, Λ (u y) V W = Λ (u y) W V)
    (e : ι → E) (Z : E) :
    (∑ i, covThird Γ Λ u x Z (e i) (e i)) -
      (∑ i, covThird Γ Λ u x (e i) (e i) Z) =
    (∑ i, curvature Λ (u x) (fderiv ℝ u x Z)
      (fderiv ℝ u x (e i)) (fderiv ℝ u x (e i))) +
      fderiv ℝ u x (∑ i, curvature Γ x (e i) Z (e i)) := by
  rw [← Finset.sum_sub_distrib, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [covThird_symm Γ Λ u x hu hΓ hΛ (e i) (e i) Z]
  exact covThird_comm Γ Λ u x hu.self_of_nhds hw hh hdΓ hdΛ
    hΓ.self_of_nhds Z (e i) (e i)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (g : E → E →L[ℝ] E →L[ℝ] ℝ)
  (Γ : E → E →L[ℝ] E →L[ℝ] E)

/-- The coordinate equation ∇g = 0 on constant coordinate fields. -/
def MetricCompatibleAt (x : E) : Prop :=
  ∀ A V W, fderiv ℝ g x A V W =
    g x (Γ x A V) W + g x V (Γ x A W)

/-- Differentiate metric compatibility and commute the two ordinary
coordinate derivatives to obtain skew-adjointness of curvature. -/
theorem curvature_metric_skew (x : E)
    (hg : ContDiffAt ℝ 2 g x)
    (hdΓ : DifferentiableAt ℝ Γ x)
    (hc : ∀ᶠ y in 𝓝 x, MetricCompatibleAt g Γ y)
    (A B V W : E) :
    g x (curvature Γ x A B V) W +
      g x V (curvature Γ x A B W) = 0 := by
  have hconst (U : E) : HasFDerivAt (fun _ : E => U) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const _ _
  have hgd := (hg.differentiableAt (by simp)).hasFDerivAt
  let f : E → ℝ := fun y => g y V W
  have hV : ContDiffAt ℝ 2 (fun _ : E => V) x := contDiffAt_const
  have hW : ContDiffAt ℝ 2 (fun _ : E => W) x := contDiffAt_const
  have hf : ContDiffAt ℝ 2 f x := (hg.clm_apply hV).clm_apply hW
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hd (P Q : E) :
      fderiv ℝ (fderiv ℝ f) x P Q =
        (g x (fderiv ℝ Γ x P Q V) W + fderiv ℝ g x P (Γ x Q V) W) +
        (g x V (fderiv ℝ Γ x P Q W) + fderiv ℝ g x P V (Γ x Q W)) := by
    have he : (fun y => fderiv ℝ f y Q) =ᶠ[𝓝 x]
        (fun y => g y (Γ y Q V) W + g y V (Γ y Q W)) := by
      filter_upwards [hc, hnear] with y hy hgy
      have hk (U : E) : HasFDerivAt (fun _ : E => U) (0 : E →L[ℝ] E) y :=
        hasFDerivAt_const _ _
      have hfy := ((hgy.differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hk V)).clm_apply (hk W)
      have heval : fderiv ℝ f y Q = fderiv ℝ g y Q V W := by
        simpa [f] using DFunLike.congr_fun hfy.fderiv Q
      exact heval.trans (hy Q V W)
    have hl := hdf.hasFDerivAt.clm_apply (hconst Q)
    have hQ := hdΓ.hasFDerivAt.clm_apply (hconst Q)
    have h₁ := (hgd.clm_apply (hQ.clm_apply (hconst V))).clm_apply (hconst W)
    have h₂ := (hgd.clm_apply (hconst V)).clm_apply (hQ.clm_apply (hconst W))
    have heq := hl.fderiv.symm.trans
      (he.fderiv_eq.trans (h₁.add h₂).fderiv)
    simpa [add_assoc, add_left_comm, add_comm] using DFunLike.congr_fun heq P
  have h₁ := hd A B
  have h₂ := hd B A
  have hx := hc.self_of_nhds
  rw [hf.isSymmSndFDerivAt (by simp) A B,
    hx A (Γ x B V) W, hx A V (Γ x B W)] at h₁
  rw [hx B (Γ x A V) W, hx B V (Γ x A W)] at h₂
  have hz := sub_eq_zero.mpr (h₁.symm.trans h₂)
  simp only [curvature, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  rw [← hz]
  abel

/-- The spatial curvature contraction, with the sign determined by the
Ricci convention in the heat-flow argument for Li–Sheng, Theorem 5.16.
The pairing identity below identifies it with Ricci sharp for an
orthonormal basis, including the empty basis in dimension zero. -/
noncomputable def ricciSharp {ι : Type*} [Fintype ι]
    (x : E) (e : ι → E) (X : E) : E :=
  -(∑ i, curvature Γ x (e i) X (e i))

theorem ricciSharp_pair {ι : Type*} [Fintype ι] (x : E)
    (hg : ContDiffAt ℝ 2 g x)
    (hdΓ : DifferentiableAt ℝ Γ x)
    (hc : ∀ᶠ y in 𝓝 x, MetricCompatibleAt g Γ y)
    (hs : ∀ V W, g x V W = g x W V)
    (e : ι → E) (X Y : E) :
    g x (ricciSharp Γ x e X) Y =
      ∑ i, g x (curvature Γ x (e i) X Y) (e i) := by
  rw [hs (ricciSharp Γ x e X) Y, ricciSharp, map_neg, map_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := curvature_metric_skew g Γ x hg hdΓ hc (e i) X Y (e i)
  exact (eq_neg_of_add_eq_zero_left h).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

set_option maxHeartbeats 2700000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/- Li–Sheng, Theorem 5.16, local heat-flow argument. In a product
chart the spatial Christoffel map acts on the spatial projections of
both arguments and has zero temporal component. -/

private noncomputable def liftSlot {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : G →L[ℝ] H) : (E →L[ℝ] G) →L[ℝ] (E × ℝ) →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ (E × ℝ) G H j).comp
    ((ContinuousLinearMap.compL ℝ (E × ℝ) E G).flip
      (ContinuousLinearMap.fst ℝ E ℝ))

variable (Γ : E → E →L[ℝ] E →L[ℝ] E)

noncomputable def productChristoffel (p : E × ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ) :=
  liftSlot (E := E) (liftSlot (E := E) (ContinuousLinearMap.inl ℝ E ℝ))
    (Γ p.1)

theorem productChristoffel_apply (p A B : E × ℝ) :
    productChristoffel Γ p A B = (Γ p.1 A.1 B.1, 0) := by
  rfl

theorem productChristoffel_symm (p : E × ℝ)
    (hΓ : ∀ V W, Γ p.1 V W = Γ p.1 W V) (A B : E × ℝ) :
    productChristoffel Γ p A B = productChristoffel Γ p B A := by
  rw [productChristoffel_apply, productChristoffel_apply, hΓ A.1 B.1]

theorem productChristoffel_fderiv (p : E × ℝ)
    (hΓ : DifferentiableAt ℝ Γ p.1) :
    DifferentiableAt ℝ (productChristoffel Γ) p ∧
      ∀ A B C : E × ℝ,
        fderiv ℝ (productChristoffel Γ) p A B C =
          (fderiv ℝ Γ p.1 A.1 B.1 C.1, 0) := by
  let pr := ContinuousLinearMap.fst ℝ E ℝ
  let L := liftSlot (E := E) (liftSlot (E := E)
    (ContinuousLinearMap.inl ℝ E ℝ))
  have hd : HasFDerivAt (productChristoffel Γ)
      (L.comp ((fderiv ℝ Γ p.1).comp pr)) p :=
    L.hasFDerivAt.comp p (hΓ.hasFDerivAt.comp p pr.hasFDerivAt)
  refine ⟨hd.differentiableAt, ?_⟩
  intro A B C
  rw [hd.fderiv] <;> rfl

/-- The time factor contributes no curvature, even when the middle
argument has both spatial and temporal components. -/
theorem productCurvature (p : E × ℝ) (hΓ : DifferentiableAt ℝ Γ p.1)
    (A B C : E × ℝ) :
    curvature (productChristoffel Γ) p A B C =
      (ContinuousLinearMap.inl ℝ E ℝ) (curvature Γ p.1 A.1 B.1 C.1) := by
  have hd := (productChristoffel_fderiv Γ p hΓ).2
  unfold curvature
  simp only [hd, productChristoffel_apply, map_sub, map_add] <;> rfl

/-- The sign agrees with `ricciSharp_pair` for every spatial
orthonormal basis. The contraction also works for the empty frame. -/
theorem productCurvature_trace {ι : Type*} [Fintype ι]
    (p : E × ℝ) (hΓ : DifferentiableAt ℝ Γ p.1)
    (e : ι → E) (Z : E × ℝ) :
    (∑ i, curvature (productChristoffel Γ) p (e i, 0) Z (e i, 0)) =
      -(ContinuousLinearMap.inl ℝ E ℝ) (ricciSharp Γ p.1 e Z.1) := by
  rw [ricciSharp, map_neg, neg_neg, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact productCurvature Γ p hΓ (e i, 0) Z (e i, 0)

/-- The time vector is parallel. Consequently the heat equation on a
neighborhood identifies ∇_t du evaluated on Z with the pullback
covariant derivative of the tension along Z. -/
theorem covHess_time (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (u τ : E × ℝ → F) (p : E × ℝ)
    (hu : ContDiffAt ℝ 2 u p)
    (hΛ : ∀ V W, Λ (u p) V W = Λ (u p) W V)
    (heat : (fun q => fderiv ℝ u q (0, 1)) =ᶠ[𝓝 p] τ)
    (Z : E × ℝ) :
    covHess (productChristoffel Γ) Λ u p (0, 1) Z =
      fderiv ℝ τ p Z + Λ (u p) (fderiv ℝ u p Z) (τ p) := by
  have hw : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hc : HasFDerivAt (fun _ : E × ℝ => ((0, 1) : E × ℝ))
      (0 : (E × ℝ) →L[ℝ] (E × ℝ)) p := hasFDerivAt_const _ _
  have ht : fderiv ℝ τ p Z = fderiv ℝ (fderiv ℝ u) p Z (0, 1) := by
    rw [← heat.fderiv_eq]
    simpa using DFunLike.congr_fun (hw.hasFDerivAt.clm_apply hc).fderiv Z
  have he : fderiv ℝ u p (0, 1) = τ p := heat.self_of_nhds
  have hp : productChristoffel Γ p (0, 1) Z = 0 := by
    rw [productChristoffel_apply]
    change (Γ p.1 0 Z.1, (0 : ℝ)) = (0, 0)
    simp only [map_zero, ContinuousLinearMap.zero_apply]
  unfold covHess
  rw [hp, map_zero, sub_zero, ht,
    hu.isSymmSndFDerivAt (by simp) (0, 1) Z,
    hΛ (fderiv ℝ u p (0, 1)) (fderiv ℝ u p Z), he]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow


namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (g : E → E →L[ℝ] E →L[ℝ] ℝ)

/-- In a fixed basis orthonormal at x these are the inverse metric
coefficients at y. The two covectors are lowered at the center x. -/
noncomputable def inverseMetricCoeff (x V W y : E) : ℝ :=
  g x ((g y).inverse (g x V)) W

private theorem metric_inverse_left (L : E →L[ℝ] E →L[ℝ] ℝ)
    (hL : L.IsInvertible) (V : E) : L.inverse (L V) = V := by
  rcases hL with ⟨M, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact M.symm_apply_apply V

private theorem metric_inverse_right (L : E →L[ℝ] E →L[ℝ] ℝ)
    (hL : L.IsInvertible) (v : E →L[ℝ] ℝ) : L (L.inverse v) = v := by
  rcases hL with ⟨M, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact M.apply_symm_apply v

/-- Li–Sheng, Theorem 5.16, local heat-flow argument. Differentiating
an inverse metric coefficient in the fixed spatial frame produces the
negative metric derivative. Metric compatibility then supplies the two
covariant-slot corrections in the derivative of the spatial trace. -/
theorem inverseMetricCoeff_fderiv [CompleteSpace E] (x : E)
    (hg : DifferentiableAt ℝ g x)
    (hi : ∀ᶠ y in 𝓝 x, (g y).IsInvertible) (V W : E) :
    inverseMetricCoeff g x V W x = g x V W ∧
    DifferentiableAt ℝ (inverseMetricCoeff g x V W) x ∧
    ∀ A : E, fderiv ℝ (inverseMetricCoeff g x V W) x A =
      -fderiv ℝ g x A V W := by
  let b : E → E := fun y => (g y).inverse (g x V)
  have hbx : b x = V := metric_inverse_left (g x) hi.self_of_nhds V
  have hd : DifferentiableAt ℝ (fun y => (g y).inverse) x :=
    ((hi.self_of_nhds.contDiffAt_map_inverse (n := 1)).differentiableAt
      (by simp)).comp x hg
  have hv : HasFDerivAt (fun _ : E => g x V)
      (0 : E →L[ℝ] E →L[ℝ] ℝ) x := hasFDerivAt_const _ _
  have hb : DifferentiableAt ℝ b x :=
    (hd.hasFDerivAt.clm_apply hv).differentiableAt
  have hw : HasFDerivAt (fun _ : E => W) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const _ _
  have he : (fun y => g y (b y) W) =ᶠ[𝓝 x] (fun _ => g x V W) := by
    filter_upwards [hi] with y hy
    exact DFunLike.congr_fun (metric_inverse_right (g y) hy (g x V)) W
  have hzero : HasFDerivAt (fun _ : E => g x V W) (0 : E →L[ℝ] ℝ) x :=
    hasFDerivAt_const _ _
  have hprod := (hg.hasFDerivAt.clm_apply hb.hasFDerivAt).clm_apply hw
  have heq := hprod.fderiv.symm.trans (he.fderiv_eq.trans hzero.fderiv)
  let L : E →L[ℝ] ℝ := (g x).flip W
  have hk : HasFDerivAt (inverseMetricCoeff g x V W)
      (L.comp (fderiv ℝ b x)) x := L.hasFDerivAt.comp x hb.hasFDerivAt
  refine ⟨?_, hk.differentiableAt, ?_⟩
  · change g x (b x) W = g x V W
    rw [hbx]
  · intro A
    rw [hk.fderiv]
    change g x (fderiv ℝ b x A) W = -fderiv ℝ g x A V W
    apply eq_neg_of_add_eq_zero_left
    simpa [hbx, add_comm] using DFunLike.congr_fun heq A

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

set_option maxHeartbeats 2700000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem finiteSum_fderiv {ι : Type*} (s : Finset ι)
    (f : ι → E → F) (x A : E)
    (hd : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x ∧
      fderiv ℝ (fun y => ∑ i ∈ s, f i y) x A =
        ∑ i ∈ s, fderiv ℝ (f i) x A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : HasFDerivAt (fun _ : E => (0 : F)) (0 : E →L[ℝ] F) x :=
      hasFDerivAt_const _ _
    exact ⟨h.differentiableAt, DFunLike.congr_fun h.fderiv A⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := (hd i).hasFDerivAt.add ih.1.hasFDerivAt
    refine ⟨h.differentiableAt, ?_⟩
    refine (DFunLike.congr_fun h.fderiv A).trans ?_
    rw [ContinuousLinearMap.add_apply, ih.2]

variable {ι : Type*} [Fintype ι]
  (g : E → E →L[ℝ] E →L[ℝ] ℝ)
  (Γ : E → E →L[ℝ] E →L[ℝ] E)

/-- Spatial metric contraction in the fixed coordinate frame e,
orthonormal at the spatial center x. The inverse metric varies with q. -/
noncomputable def spatialTrace (x : E) (e : ι → E)
    (H : E × ℝ → E →ₗ[ℝ] E →ₗ[ℝ] F) (q : E × ℝ) : F :=
  ∑ i, ∑ j, inverseMetricCoeff g x (e i) (e j) q.1 • H q (e i) (e j)

/-- Li–Sheng, Theorem 5.16, local heat-flow argument. Differentiating
spatial contraction in a product chart gives precisely the two source
connection corrections. The orthonormal basis is expressed by its
pairings and reconstruction formula, also valid for the empty basis. -/
theorem spatialTrace_fderiv [CompleteSpace E]
    (p : E × ℝ) (e : ι → E)
    (H : E × ℝ → E →ₗ[ℝ] E →ₗ[ℝ] F)
    (hg : DifferentiableAt ℝ g p.1)
    (hi : ∀ᶠ y in 𝓝 p.1, (g y).IsInvertible)
    (hc : MetricCompatibleAt g Γ p.1)
    (hs : ∀ V W, g p.1 V W = g p.1 W V)
    (hu : ∀ i, g p.1 (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → g p.1 (e i) (e j) = 0)
    (hexp : ∀ V, (∑ i, g p.1 V (e i) • e i) = V)
    (hH : ∀ V W, DifferentiableAt ℝ (fun q => H q V W) p)
    (Z : E × ℝ) :
    spatialTrace g p.1 e H p = ∑ i, H p (e i) (e i) ∧
    fderiv ℝ (spatialTrace g p.1 e H) p Z =
      ∑ i, (fderiv ℝ (fun q => H q (e i) (e i)) p Z -
        H p (Γ p.1 Z.1 (e i)) (e i) - H p (e i) (Γ p.1 Z.1 (e i))) := by
  classical
  have diag (f : ι → ι → F) :
      (∑ i, ∑ j, g p.1 (e i) (e j) • f i j) = ∑ i, f i i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [hu i, one_smul]
    · intro j _ hji
      rw [ho i j (Ne.symm hji), zero_smul]
    · simp
  have hinv (i j : ι) := inverseMetricCoeff_fderiv g p.1 hg hi (e i) (e j)
  have hcenter (i j : ι) :
      inverseMetricCoeff g p.1 (e i) (e j) p.1 = g p.1 (e i) (e j) :=
    (hinv i j).1
  have contract :
      (∑ i, ∑ j, fderiv ℝ g p.1 Z.1 (e i) (e j) • H p (e i) (e j)) =
        (∑ i, H p (e i) (Γ p.1 Z.1 (e i))) +
        (∑ i, H p (Γ p.1 Z.1 (e i)) (e i)) := by
    simp only [hc Z.1, add_smul, Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (H p (e i)) (hexp (Γ p.1 Z.1 (e i)))
      simpa only [map_sum, map_smul] using h
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg ((H p).flip (e i)) (hexp (Γ p.1 Z.1 (e i)))
      simp only [map_sum, map_smul] at h
      refine Eq.trans ?_ h
      apply Finset.sum_congr rfl
      intro j _
      rw [hs (e j) (Γ p.1 Z.1 (e i))]
      rfl
  let T (i j : ι) (q : E × ℝ) :=
    inverseMetricCoeff g p.1 (e i) (e j) q.1 • H q (e i) (e j)
  have ht (i j : ι) :
      DifferentiableAt ℝ (T i j) p ∧
      fderiv ℝ (T i j) p Z =
        g p.1 (e i) (e j) • fderiv ℝ (fun q => H q (e i) (e j)) p Z -
        fderiv ℝ g p.1 Z.1 (e i) (e j) • H p (e i) (e j) := by
    have h := hinv i j
    have hcoeff : HasFDerivAt
        (fun q : E × ℝ => inverseMetricCoeff g p.1 (e i) (e j) q.1)
        ((fderiv ℝ (inverseMetricCoeff g p.1 (e i) (e j)) p.1).comp
          (ContinuousLinearMap.fst ℝ E ℝ)) p :=
      h.2.1.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
    have hprod := hcoeff.smul (hH (e i) (e j)).hasFDerivAt
    refine ⟨hprod.differentiableAt, ?_⟩
    refine (DFunLike.congr_fun hprod.fderiv Z).trans ?_
    simp [h.1, h.2.2, sub_eq_add_neg, add_comm]
  have hrow (i : ι) := finiteSum_fderiv Finset.univ (T i) p Z
    (fun j => (ht i j).1)
  have hall := finiteSum_fderiv Finset.univ (fun i q => ∑ j, T i j q) p Z
    (fun i => (hrow i).1)
  constructor
  · unfold spatialTrace
    simp only [hcenter]
    exact diag (fun i j => H p (e i) (e j))
  · refine hall.2.trans ?_
    simp only [fun i => (hrow i).2, fun i j => (ht i j).2,
      Finset.sum_sub_distrib]
    rw [diag (fun i j => fderiv ℝ (fun q => H q (e i) (e j)) p Z), contract]
    abel

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

set_option maxHeartbeats 2700000

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

variable (g : E → E →L[ℝ] E →L[ℝ] ℝ)

/-- An orthonormal basis in spatial coordinates, with the usual
reconstruction identity. This description includes dimension zero. -/
structure SpatialFrame (x : E) (e : ι → E) : Prop where
  unit : ∀ i, g x (e i) (e i) = 1
  orth : ∀ i j, i ≠ j → g x (e i) (e j) = 0
  expand : ∀ V, (∑ i, g x V (e i) • e i) = V

/-- The inverse of the metric in an orthonormal frame is the map
sending a covector to the sum of its components times the frame. -/
private theorem frame_invertible (x : E) (e : ι → E)
    (hs : ∀ V W, g x V W = g x W V) (he : SpatialFrame g x e) :
    (g x).IsInvertible := by
  let J : (E →L[ℝ] ℝ) → E := fun f => ∑ i, f (e i) • e i
  have hJ : Continuous J := by
    unfold J
    fun_prop
  have hl : Function.LeftInverse J (g x) := by
    intro V
    exact he.expand V
  have hr : Function.RightInverse J (g x) := by
    intro f
    apply ContinuousLinearMap.ext
    intro V
    rw [hs (J f) V]
    unfold J
    have h := congrArg f (he.expand V)
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
  let M : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    { toLinearEquiv :=
        { (g x).toLinearMap with
          invFun := J
          left_inv := hl
          right_inv := hr }
      continuous_toFun := (g x).continuous
      continuous_invFun := hJ }
  exact ⟨M, rfl⟩

/-- The inverse-metric contraction in a fixed frame agrees with the
orthonormal trace at every other point of the coordinate domain. -/
theorem spatialTrace_eq_frame (x : E) (e : ι → E)
    (H : E × ℝ → E →ₗ[ℝ] E →ₗ[ℝ] F) (q : E × ℝ) (b : ι → E)
    (hs : ∀ V W, g x V W = g x W V)
    (he : SpatialFrame g x e) (hb : SpatialFrame g q.1 b)
    (hi : (g q.1).IsInvertible) :
    spatialTrace g x e H q = ∑ j, H q (b j) (b j) := by
  have row (i : ι) :
      (∑ j, inverseMetricCoeff g x (e i) (e j) q.1 • H q (e i) (e j)) =
        ∑ j, g x (b j) (e i) • H q (e i) (b j) := by
    let v := (g q.1).inverse (g x (e i))
    have hv (j : ι) : g q.1 v (b j) = g x (b j) (e i) := by
      have h : g q.1 v = g x (e i) := metric_inverse_right (g q.1) hi _
      rw [h, hs (e i) (b j)]
    have h := congrArg (H q (e i)) ((he.expand v).trans (hb.expand v).symm)
    simp only [map_sum, map_smul, hv] at h
    exact h
  unfold spatialTrace
  refine (Finset.sum_congr rfl (fun i _ => row i)).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg ((H q).flip (b j)) (he.expand (b j))
  simp only [map_sum, map_smul] at h
  have hflip (V : E) : (H q).flip (b j) V = H q V (b j) := rfl
  simpa only [hflip] using h

variable (Γ : E → E →L[ℝ] E →L[ℝ] E)
  (Λ : F → F →L[ℝ] F →L[ℝ] F) (u : E × ℝ → F)

/-- The spatial restriction of the covariant derivative of the full
space-time differential, as a bilinear map in its two spatial slots. -/
noncomputable def spatialHessian (q : E × ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] F :=
  let J := ContinuousLinearMap.inl ℝ E ℝ
  LinearMap.mk₂ ℝ
    (fun V W : E => covHess (productChristoffel Γ) Λ u q (J V) (J W))
    (by
      intros
      simp only [covHess, map_add, ContinuousLinearMap.add_apply]
      abel)
    (by
      intros
      simp only [covHess, map_smul, ContinuousLinearMap.smul_apply,
        smul_add, smul_sub])
    (by
      intros
      simp only [covHess, map_add, ContinuousLinearMap.add_apply]
      abel)
    (by
      intros
      simp only [covHess, map_smul, ContinuousLinearMap.smul_apply,
        smul_add, smul_sub])

theorem spatialHessian_apply (q : E × ℝ) (V W : E) :
    spatialHessian Γ Λ u q V W =
      covHess (productChristoffel Γ) Λ u q (V, 0) (W, 0) := rfl

/-- Li–Sheng, G-harmonic metrics and Higgs bundles, Theorem 5.16,
local heat-flow argument. We work in arbitrary spatial and target
coordinates on a product neighborhood U × I. The metric and Christoffel
coefficients satisfy the coordinate Levi-Civita equations. Only torsion
freeness is needed for the target connection. The heat equation uses
an orthonormal basis at each point, with no derivative of that basis
assumed. The first conclusion identifies the Ricci vector by its metric
pairing. The second is the evolution of du on the full vector (X,a).
The coordinate proof only needs three derivatives of u, two of the
spatial metric, and one of the connection coefficients. -/
theorem differentialEvolution [CompleteSpace E]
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
    (e : ι → E) (he : SpatialFrame g p.1 e) (X : E) (a : ℝ) :
    (∀ Y, g p.1 (ricciSharp Γ p.1 e X) Y =
      ∑ i, g p.1 (curvature Γ p.1 (e i) X Y) (e i)) ∧
    covHess (productChristoffel Γ) Λ u p (0, 1) (X, a) -
      (∑ i, covThird (productChristoffel Γ) Λ u p (e i, 0) (e i, 0) (X, a)) =
      (∑ i, curvature Λ (u p) (fderiv ℝ u p (X, a))
        (fderiv ℝ u p (e i, 0)) (fderiv ℝ u p (e i, 0))) -
        fderiv ℝ u p (ricciSharp Γ p.1 e X, 0) := by
  have hneighborhood := (hU.prod hI).mem_nhds hp
  have hspace := hU.mem_nhds hp.1
  have hg₂ : ContDiffAt ℝ 2 g p.1 := hg.contDiffAt hspace
  have hd : DifferentiableAt ℝ Γ p.1 := hdΓ.differentiableAt hspace
  have hcompat : ∀ᶠ y in 𝓝 p.1, MetricCompatibleAt g Γ y := by
    filter_upwards [hspace] with y hy
    exact hc y hy
  refine ⟨ricciSharp_pair g Γ p.1 hg₂ hd hcompat (hs p.1 hp.1) e X, ?_⟩
  have hu₃ : ContDiffAt ℝ (2 + 1) u p := hu.contDiffAt hneighborhood
  have hu₂ : ContDiffAt ℝ 2 u p :=
    hu₃.of_le (le_add_of_nonneg_right zero_le_one)
  have hw : ContDiffAt ℝ 2 (fderiv ℝ u) p :=
    hu₃.fderiv_right (m := 2) le_rfl
  have hh : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) p :=
    (hw.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hn : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 u q := hu₂.eventually (by simp)
  have hprod : ∀ᶠ q in 𝓝 p, ∀ B C,
      productChristoffel Γ q B C = productChristoffel Γ q C B := by
    filter_upwards [hneighborhood] with q hq
    exact productChristoffel_symm Γ q (hΓ q.1 hq.1)
  have htarget : ∀ᶠ q in 𝓝 p, ∀ V W, Λ (u q) V W = Λ (u q) W V := by
    filter_upwards [hneighborhood] with q hq
    exact hΛ q hq
  have hinv : ∀ᶠ y in 𝓝 p.1, (g y).IsInvertible := by
    filter_upwards [hspace] with y hy
    obtain ⟨b, hb, _⟩ := heat (y, p.2) ⟨hy, hp.2⟩
    exact frame_invertible g y b (hs y hy) hb
  have hheat : (fun q => fderiv ℝ u q (0, 1)) =ᶠ[𝓝 p]
      spatialTrace g p.1 e (spatialHessian Γ Λ u) := by
    filter_upwards [hneighborhood] with q hq
    obtain ⟨b, hb, heq⟩ := heat q hq
    have hi := frame_invertible g q.1 b (hs q.1 hq.1) hb
    exact heq.trans (spatialTrace_eq_frame g p.1 e (spatialHessian Γ Λ u)
      q b (hs p.1 hp.1) he hb hi).symm
  have hdprod := (productChristoffel_fderiv Γ p hd).1
  have hH (V W : E) :
      DifferentiableAt ℝ (fun q => spatialHessian Γ Λ u q V W) p := by
    exact (covHess_fderiv (productChristoffel Γ) Λ u p
      (hu₂.differentiableAt (by simp)) (hw.differentiableAt (by simp))
      hh hdprod hdΛ (X, a) (V, 0) (W, 0)).1
  have htrace := spatialTrace_fderiv g Γ p e (spatialHessian Γ Λ u)
    (hg₂.differentiableAt (by simp)) hinv (hc p.1 hp.1) (hs p.1 hp.1)
    he.unit he.orth he.expand hH (X, a)
  have htime : covHess (productChristoffel Γ) Λ u p (0, 1) (X, a) =
      ∑ i, covThird (productChristoffel Γ) Λ u p (X, a) (e i, 0) (e i, 0) := by
    rw [covHess_time Γ Λ u (spatialTrace g p.1 e (spatialHessian Γ Λ u))
      p hu₂ (hΛ p hp) hheat (X, a), htrace.2, htrace.1, map_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [spatialHessian_apply, covThird, productChristoffel_apply]
    abel
  have hcomm := covThird_trace (productChristoffel Γ) Λ u p hn hw hh
    hdprod hdΛ hprod htarget (fun i => (e i, 0)) (X, a)
  rw [productCurvature_trace Γ p hd e (X, a), map_neg,
    ← sub_eq_add_neg] at hcomm
  rw [htime]
  exact hcomm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
