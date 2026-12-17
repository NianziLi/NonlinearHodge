import ComplexFiberBundle.Geometry.HodgeVariation.DiskTransitionDerivative

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Classical
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

namespace DiskMotion.LocalDirections

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {D : CurveDisks X ι} {J : Type} [Fintype J] {P : LocalDirections D J}
  {T : P.cover.Embeddings} {u : J → ℂ} {v : ι ⊕ J → X → ℂ}


def localPotential (P : LocalDirections D J) (r : ι ⊕ J) (k : J) : ℂ → ℂ :=
  if r = .inr k then P.potential k else 0

theorem sum_potential (P : LocalDirections D J) (r : ι ⊕ J) (u : J → ℂ) (x : X) :
    ∑ k, u k * P.localPotential r k (D.e (P.center r) x) = P.cover.velocity r x u := by
  cases r with
  | inl i =>
    change _ = (0:ℂ) * _
    simp [localPotential]
  | inr j =>
    change _ = u j * P.potential j (D.e (P.center (.inr j)) x)
    simp [localPotential,ite_apply,mul_ite]

theorem local_difference {i : ι} {z : ℂ} (hz : z ∈ ball (0:ℂ) 1)
    {r : ι ⊕ J} (hr : (D.e i).symm z ∈ P.domain r) (k : J) :
    DifferentiableAt ℂ (fun t => extend (D.potential (P.a k) i) t -
      D.g i (P.center r) t * P.localPotential r k (D.w i (P.center r) t)) z := by
  have hu := D.potential_is_primitive (P.a k)
  have h₁ := (hu.smooth i z hz).differentiableAt (by simp)
  by_cases h : r = .inr k
  · subst r
    let j := P.j k
    have hj : (D.e i).symm z ∈ (D.d j).inner (1/4) := P.small k hr
    have ht : z ∈ D.overlap i j := ⟨ball_subset_closedBall hz,hj.1,
      ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 3/4) hj.2)⟩
    have h₂ := (hu.smooth j _ (mem_ball_zero_iff.mpr (D.overlap_inner i j ht))).differentiableAt
      (by simp)
    have hg := (D.overlap_g i j ht).differentiableAt
    have hw := (D.overlap_w i j ht).differentiableAt
    rw [localPotential,ite_eq_left rfl]
    change DifferentiableAt ℂ (fun t => extend (D.potential (P.a k) i) t -
      D.g i j t * extend (D.potential (P.a k) j) (D.w i j t)) z
    apply hol_difference (g := fun t => D.g i j t *
      extend (D.potential (P.a k) j) (D.w i j t)) h₁
      ((hg.restrictScalars ℝ).mul (h₂.comp z (hw.restrictScalars ℝ)))
    rw [dbar_transport hg hw h₂,hu.deriv i _ hz,
      hu.deriv j _ (mem_ball_zero_iff.mpr (D.overlap_inner i j ht)),D.form_change _ ht]
  have hs : (D.e i).symm z ∉ tsupport (P.a k).val := by
    intro hm
    cases r with
    | inl j => exact hr.2 (mem_iUnion.mpr ⟨k,hm⟩)
    | inr j => exact disjoint_left.mp (P.sep (show j ≠ k from fun e =>
        h (congrArg Sum.inr e))) hr (P.inside k hm)
  have he : dbar (extend (D.potential (P.a k) i)) z 1 = dbar (fun _ => (0:ℂ)) z 1 := by
    rw [hu.deriv i z hz,dbar_eq_zero_of_differentiableAt (differentiableAt_const (0:ℂ))]
    simp [CurveDisks.localForm,image_eq_zero_of_notMem_tsupport hs]
  have hh := hol_difference h₁ (differentiableAt_const (0:ℂ)) he
  simpa [localPotential,h] using hh

end DiskMotion.LocalDirections

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
