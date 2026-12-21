import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuLocalSign

noncomputable section
open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


local instance changeTopology : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance changeModule : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule


variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A Q : HMat n} {x : E} {F : E → E} {J : E →L[ℝ] E}
  {B B' : E → E →L[ℝ] HMat n}


private def conjugation (A Q : HMat n) : HMat n →L[ℝ] HMat n :=
  ((ContinuousLinearMap.mul ℝ (HMat n)).flip A).comp (ContinuousLinearMap.mul ℝ (HMat n) Q)

private theorem conjugation_apply (A Q X : HMat n) :
    conjugation A Q X = Q * X * A := rfl

private theorem conjugation_mul (h : A * Q = 1) (X Y : HMat n) :
    conjugation A Q X * conjugation A Q Y = conjugation A Q (X * Y) := by
  simp only [conjugation_apply]
  rw [← mul_assoc,← mul_assoc,mul_assoc (Q * X) A Q,h,mul_one,mul_assoc Q X Y]

private theorem conjugation_br (h : A * Q = 1) (X Y : HMat n) :
    br (conjugation A Q X) (conjugation A Q Y) = conjugation A Q (br X Y) := by
  rw [br,br,map_sub,conjugation_mul h,conjugation_mul h]

private theorem conjugation_pair (h : A * Q = 1) (X Y : HMat n) :
    pair (conjugation A Q X) (conjugation A Q Y) = pair X Y := by
  unfold pair
  rw [conjugation_mul h,conjugation_apply,Matrix.trace_mul_cycle,h,one_mul]

theorem U_coordinate
    (hF : ContDiffAt ℝ ∞ F x) (hB : ContDiffAt ℝ ∞ B (F x))
    (hB' : ContDiffAt ℝ ∞ B' x) (h : A * Q = 1)
    (hJ : ∀ᶠ y in 𝓝 x, ∀ w, fderiv ℝ F y (J w) = J (fderiv ℝ F y w))
    (he : ∀ᶠ y in 𝓝 x, ∀ w, B' y w = Q * B (F y) (fderiv ℝ F y w) * A)
    (u v : E) :
    U J B' x u v = Q * (U J B (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) +
      B (F x) (J (fderiv ℝ (fderiv ℝ F) x u v))) * A := by
  let L := conjugation A Q
  let V := fun y => J (fderiv ℝ F y v)
  let M := fun y => B (F y) (V y)
  have dF := hF.differentiableAt (by simp)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dv : DifferentiableAt ℝ (fun y => fderiv ℝ F y v) x :=
    d₂.clm_apply (differentiableAt_const _)
  have dV : DifferentiableAt ℝ V x := J.differentiableAt.comp x dv
  have hV : fderiv ℝ V x u = J (fderiv ℝ (fderiv ℝ F) x u v) := by
    have hv : fderiv ℝ (fun y => fderiv ℝ F y v) x u = fderiv ℝ (fderiv ℝ F) x u v := by
      rw [fderiv_clm_apply d₂ (differentiableAt_const v)]
      simp
    rw [← hv]
    exact congrArg (fun A : E →L[ℝ] E => A u) (J.hasFDerivAt.comp x dv.hasFDerivAt).fderiv
  have df := hB.differentiableAt (by simp)
  have db : DifferentiableAt ℝ (B ∘ F) x := df.comp x dF
  have dM : DifferentiableAt ℝ M x := db.clm_apply dV
  have hM : fderiv ℝ M x u = fderiv ℝ B (F x) (fderiv ℝ F x u) (V x) +
      B (F x) (J (fderiv ℝ (fderiv ℝ F) x u v)) := by
    change fderiv ℝ (fun y => (B ∘ F) y (V y)) x u = _
    rw [fderiv_clm_apply db dV,fderiv_comp x df dF,add_apply,
      ContinuousLinearMap.comp_apply,hV,add_comm]
    rfl
  have hW : (fun y => B' y (J v)) =ᶠ[𝓝 x] L ∘ M := by
    filter_upwards [he,hJ] with y hy hj
    rw [hy,hj]
    rfl
  have hD : fderiv ℝ B' x u (J v) = L (fderiv ℝ M x u) := by
    rw [← derivative_apply (hB'.differentiableAt (by simp)),hW.fderiv_eq (𝕜:=ℝ)]
    exact congrArg (fun A : E →L[ℝ] HMat n => A u) (L.hasFDerivAt.comp x dM.hasFDerivAt).fderiv
  have hh (w : E) : B' x w = conjugation A Q (B (F x) (fderiv ℝ F x w)) :=
    he.self_of_nhds w
  unfold U
  rw [hD,hM,hh,hh,hJ.self_of_nhds,conjugation_br h]
  change L _ + (1/2:ℝ) • L _ = L (_ + _)
  rw [map_add,map_add,map_add,map_smul]
  unfold V
  abel

theorem T_coordinate
    (hF : ContDiffAt ℝ ∞ F x) (hB : ContDiffAt ℝ ∞ B (F x))
    (hB' : ContDiffAt ℝ ∞ B' x) (h : A * Q = 1)
    (hJ : ∀ᶠ y in 𝓝 x, ∀ w, fderiv ℝ F y (J w) = J (fderiv ℝ F y w))
    (he : ∀ᶠ y in 𝓝 x, ∀ w, B' y w = Q * B (F y) (fderiv ℝ F y w) * A)
    (u v : E) :
    T J B' x u v = Q * T J B (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) * A := by
  unfold T
  rw [U_coordinate hF hB hB' h hJ he,U_coordinate hF hB hB' h hJ he,
    (hF.isSymmSndFDerivAt (by simp)).eq u v,← sub_mul,← mul_sub,add_sub_add_right_eq_sub]

/-- Pull back through a holomorphic coordinate change and a constant change
of flat frame. The scalar three-form is independent of the frame. -/
theorem C_coordinate
    (hF : ContDiffAt ℝ ∞ F x) (hB : ContDiffAt ℝ ∞ B (F x))
    (hB' : ContDiffAt ℝ ∞ B' x) (h : A * Q = 1)
    (hJ : ∀ᶠ y in 𝓝 x, ∀ w, fderiv ℝ F y (J w) = J (fderiv ℝ F y w))
    (he : ∀ᶠ y in 𝓝 x, ∀ w, B' y w = Q * B (F y) (fderiv ℝ F y w) * A)
    (u v w : E) :
    C J B' x u v w = C J B (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have hw (a b c : E) : pair (B' x (J a)) (T J B' x b c) =
      pair (B (F x) (J (fderiv ℝ F x a))) (T J B (F x) (fderiv ℝ F x b) (fderiv ℝ F x c)) := by
    rw [he.self_of_nhds,hJ.self_of_nhds,T_coordinate hF hB hB' h hJ he]
    exact conjugation_pair h _ _
  unfold C
  rw [hw,hw,hw]


theorem C_reduction {H R H' R' : E → HMat n}
    (hF : ContDiffAt ℝ ∞ F x)
    (hH : ContDiffAt ℝ ∞ H (F x)) (hR : ContDiffAt ℝ ∞ R (F x))
    (hH' : ContDiffAt ℝ ∞ H' x) (hR' : ContDiffAt ℝ ∞ R' x)
    (hr : ∀ᶠ y in 𝓝 (F x), H y * R y = 1)
    (hr' : ∀ᶠ y in 𝓝 x, H' y * R' y = 1)
    (h : A * Q = 1) (hJ : ∀ᶠ y in 𝓝 x, ∀ w, fderiv ℝ F y (J w) = J (fderiv ℝ F y w))
    (he : ∀ᶠ y in 𝓝 x, H' y = Aᴴ * H (F y) * A)
    (u v w : E) :
    C J (reductionForm H' R') x u v w =
      C J (reductionForm H R) (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  refine C_coordinate hF (reductionForm_smooth hH hR) (reductionForm_smooth hH' hR')
    h hJ ?_ u v w
  have hd : ContDiffAt ℝ 1 F x := hF.of_le (by simp)
  have ha : ContDiffAt ℝ 1 H (F x) := hH.of_le (by simp)
  filter_upwards [hd.eventually (by simp),
    hF.continuousAt.eventually (ha.eventually (by simp)),
    hF.continuousAt.eventually hr,hr',he.eventually_nhds] with y hy hy' hi hi' hy''
  exact reductionForm_frame (hy.differentiableAt (by simp))
    (hy'.differentiableAt (by simp)) hi hi' A Q h hy''


section ReverseTrace

open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow

variable {ι : Type*} [Fintype ι] {g : E → E →L[ℝ] E →L[ℝ] ℝ}

private theorem frame_independent (hs : ∀ u v, g x u v = g x v u)
    {e f : ι → E} (he : SpatialFrame g x e) (hf : SpatialFrame g x f)
    (L : E →L[ℝ] E →L[ℝ] HMat n) :
    ∑ i, L (e i) (e i) = ∑ j, L (f j) (f j) := by
  calc
    _ = ∑ i, ∑ j, g x (e i) (f j) • L (f j) (e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := congrArg (fun u => L u (e i)) (hf.expand (e i))
      simpa only [map_sum,map_smul,sum_apply,smul_apply] using h.symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := congrArg (L (f j)) (he.expand (f j))
      simp only [map_sum,map_smul] at h
      simpa only [hs (f j)] using h

/-- The vanishing mixed component gives the harmonic trace for any
other Hermitian metric with Kähler connection symmetry. -/
theorem trace_of_mixed (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (hs : ∀ u v, g x u v = g x v u)
    (hg : ∀ u v, g x (J u) (J v) = g x u v)
    (Γ : E →L[ℝ] E →L[ℝ] E) (hΓ : ∀ u, Γ (J u) (J u) = -Γ u u)
    (B : E → E →L[ℝ] HMat n)
    (h : ∀ u v, T J B x u v = 0)
    {e : ι → E} (he : SpatialFrame g x e) :
    ∑ i, (fderiv ℝ B x (e i) (e i) - B x (Γ (e i) (e i))) = 0 := by
  let L : E →L[ℝ] E →L[ℝ] HMat n :=
    fderiv ℝ B x - ((ContinuousLinearMap.compL ℝ E E (HMat n)) (B x)).comp Γ
  have hd (u : E) : L u u + L (J u) (J u) = 0 := by
    have ht := h u (J u)
    simp only [T,U,hJ,map_neg,br,mul_neg,neg_mul,sub_self,smul_zero,add_zero] at ht
    change fderiv ℝ B x u u - B x (Γ u u) +
      (fderiv ℝ B x (J u) (J u) - B x (Γ (J u) (J u))) = 0
    rw [hΓ,map_neg,← sub_eq_zero.mp ht]
    abel
  have hsum : ∑ i, (L (e i) (e i) + L (J (e i)) (J (e i))) = 0 :=
    Finset.sum_eq_zero fun i _ => hd (e i)
  have hrot := frame_independent hs he (rotateFrame J hJ hg he) L
  rw [Finset.sum_add_distrib,← hrot,← two_smul ℝ,smul_eq_zero] at hsum
  exact hsum.resolve_left (by norm_num)

theorem trace_of_vanishing (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (hs : ∀ u v, g x u v = g x v u)
    (hg : ∀ u v, g x (J u) (J v) = g x u v)
    (Γ : E →L[ℝ] E →L[ℝ] E) (hΓ : ∀ u, Γ (J u) (J u) = -Γ u u)
    (B : E → E →L[ℝ] HMat n)
    (h : ∀ u v, Vanishing J B x u v)
    {e : ι → E} (he : SpatialFrame g x e) :
    ∑ i, (fderiv ℝ B x (e i) (e i) - B x (Γ (e i) (e i))) = 0 :=
  trace_of_mixed J hJ hs hg Γ hΓ B (fun u v => (h u v).1) he

end ReverseTrace

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
