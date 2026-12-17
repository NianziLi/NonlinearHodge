import ComplexFiberBundle.Geometry.Mabuchi.StripHessian
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω A : Forms n Y} {u v : Y → ℝ} {a : ℝ → Y → ℝ}
  {c : Patch n Y} {z h x : Coord n} {r K L M : ℝ}


private theorem lip_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : E) (R : ℝ) (f : E → F) (hs : ∀ z ∈ closedBall x R, ContDiffAt ℝ ∞ f z) :
    ∃ D : ℝ, ∀ z ∈ closedBall x R, ∀ y ∈ closedBall x R, ‖f y - f z‖ ≤ D * ‖y-z‖ := by
  have hd : ContinuousOn (fderiv ℝ f) (closedBall x R) :=
    fun z hz => ((hs z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hd
  exact ⟨D,fun _ hz _ hy => (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hs z hz).differentiableAt (by simp)) hD hz hy⟩

theorem metric_bounds (hA : Kahler A) (c : Patch n Y) (x : Coord n)
    (R : ℝ) (h : closedBall x R ⊆ c.dom) :
    ∃ m D : ℝ, 0 < m ∧ 0 ≤ D ∧
    (∀ z ∈ closedBall x R, ∀ w, m * ‖w‖^2 ≤ A c z w (Complex.I • w)) ∧
    ∀ z ∈ closedBall x R, ∀ z' ∈ closedBall x R, ∀ w,
      A c z' w (Complex.I • w) - A c z w (Complex.I • w) ≤ D * ‖z' - z‖ * ‖w‖^2 := by
  have hs (z) (hz : z ∈ closedBall x R) : ContDiffAt ℝ ∞ (A c) z :=
    (hA.1 c).1.contDiffAt (c.openDom.mem_nhds (h hz))
  obtain ⟨D,hD⟩ := lip_const x R (A c) hs
  let Q := fun p : Coord n × Coord n => A c p.1 p.2 (Complex.I • p.2)
  have hq : ContinuousOn Q (closedBall x R ×ˢ sphere 0 1) := by
    have hc : ContinuousOn (fun p : Coord n × Coord n => A c p.1) (closedBall x R ×ˢ sphere 0 1) :=
      ((hA.1 c).1.continuousOn.comp continuousOn_fst (fun _ hp => h hp.1))
    exact (hc.clm_apply continuousOn_snd).clm_apply ((continuousOn_const (c := Complex.I)).smul continuousOn_snd)
  obtain ⟨m,hm,hb⟩ := ((isCompact_closedBall x R).prod (isCompact_sphere (0 : Coord n) 1)).exists_forall_le'
    hq (a := 0) (by
      rintro ⟨z,w⟩ ⟨hz,hw⟩
      exact ((hA.1 c).2.2 z (h hz)).2.2.1 w (by
        intro hzero
        simp [hzero] at hw))
  refine ⟨m,max D 0,hm,le_max_right _ _,?_,?_⟩
  · intro z hz w
    by_cases hw : w = 0
    · simp [hw]
    have hn := norm_pos_iff.mpr hw
    have hw' : ‖w‖⁻¹ • w ∈ sphere (0 : Coord n) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
        inv_mul_cancel₀ hn.ne']
    have hp := hb (z,‖w‖⁻¹ • w) ⟨hz,hw'⟩
    change m ≤ A c z (‖w‖⁻¹ • w) (Complex.I • ‖w‖⁻¹ • w) at hp
    rw [smul_comm Complex.I, map_smul, map_smul (A c z) ‖w‖⁻¹ w, smul_apply,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq, inv_pow,le_inv_mul_iff₀ (pow_pos hn 2)] at hp
    exact (mul_comm _ _).le.trans hp
  · intro z hz y hy w
    have hb' := hD z hz y hy
    let T := A c y - A c z
    have ht : ‖T‖ ≤ max D 0 * ‖y - z‖ :=
      hb'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hi : ‖Complex.I • w‖ = ‖w‖ := by rw [norm_smul,Complex.norm_I,one_mul]
    have he := (T w).le_opNorm (Complex.I • w)
    rw [hi] at he
    change T w (Complex.I • w) ≤ _
    rw [sq,← mul_assoc]
    exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)))

theorem penalty_exists (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B) :
    ∃ (β : E → ℝ) (D : ℝ), ContDiff ℝ ∞ β ∧ β 0 = 0 ∧ (∀ z, 0 ≤ β z) ∧
      (∀ z, R ≤ ‖z‖ → B ≤ β z) ∧ 0 ≤ D ∧ ∀ z w, d2 β z w ≤ D * ‖w‖^2 := by
  let X := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] X := toEuclidean
  let T : E →L[ℝ] X := ‖e.symm.toContinuousLinearMap‖ • e.toContinuousLinearMap
  let q := fun z => ‖T z‖^2
  let F : E →L[ℝ] E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E X ℝ).flip T).comp ((innerSL ℝ).comp T)
  have hd : fderiv ℝ q = ⇑((2 : ℕ) • F) := by
    funext z
    exact (T.hasFDerivAt.norm_sq).fderiv
  have ht (a : E) : ‖a‖ ≤ ‖T a‖ := by
    change ‖a‖ ≤ ‖‖e.symm.toContinuousLinearMap‖ • e a‖
    rw [norm_smul,Real.norm_eq_abs,abs_norm]
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e a)
  let b := B / R^2
  have hb : 0 ≤ b := div_nonneg hB (sq_nonneg _)
  have hc : ContDiff ℝ ∞ q := T.contDiff.norm_sq ℝ
  refine ⟨fun z => 0 + b * q z,b * (2 * ‖T‖^2),contDiff_const.add
    (contDiff_const.mul hc),by simp [q],fun z => by simp only [zero_add]; exact mul_nonneg hb (sq_nonneg _),
    ?_,by positivity,?_⟩
  · intro z hz
    simp only [zero_add]
    have hq : R^2 ≤ q z := pow_le_pow_left₀ hR.le (hz.trans (ht z)) 2
    exact (div_mul_cancel₀ B (pow_ne_zero 2 hR.ne')).symm.le.trans
      (mul_le_mul_of_nonneg_left hq hb)
  intro z w
  rw [d2_axpy (f := fun _ => 0) contDiffAt_const hc.contDiffAt]
  have hq : d2 q z w = 2 * ‖T w‖^2 := by
    rw [d2,hd,ContinuousLinearMap.fderiv]
    simp only [smul_apply,nsmul_eq_mul,Nat.cast_ofNat,two_mul]
    change inner ℝ (T w) (T w) + inner ℝ (T w) (T w) = _
    rw [real_inner_self_eq_norm_sq]
  have h0 : d2 (fun _ : E => 0) z w = 0 := by
    simp [d2]
  rw [hq,h0,zero_add,mul_assoc b, mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm w) 2) (by norm_num)) hb

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift
end


noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω A : Forms n Y} {u v : Y → ℝ} {a : ℝ → Y → ℝ}
  {c : Patch n Y} {z h x : Coord n} {r K L M : ℝ}


def shifted (u : Coord n → ℝ) (a : ℝ × Coord n → ℝ)
    (h z : Coord n) (β : Coord n → ℝ) (K L : ℝ) (p : ℝ × Coord n) :=
  u p.2 + (1 - K * ‖h‖) * (a (p + (0,h)) - u (p.2 + h)) +
    ‖h‖ * (p.1 * p.1 - L * p.1 - β (p.2 + -z))

variable {U β : Coord n → ℝ} {F : ℝ × Coord n → ℝ} {p : ℝ × Coord n}

theorem smooth_shift (hβ : ContDiff ℝ ∞ β) (hu : ContDiffAt ℝ ∞ U p.2)
    (hu' : ContDiffAt ℝ ∞ U (p.2 + h)) (ha : ContDiffAt ℝ ∞ F (p + (0,h)))
    (z : Coord n) (K L : ℝ) : ContDiffAt ℝ ∞ (shifted U F h z β K L) p := by
  have hf : ContDiffAt ℝ ∞ (fun q => F (q + (0,h))) p :=
    ha.comp p (contDiffAt_id.add contDiffAt_const)
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => U (q.2 + h)) p :=
    hu'.comp p (contDiffAt_snd.add contDiffAt_const)
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => β (q.2 + -z)) p :=
    hβ.contDiffAt.comp p (contDiffAt_snd.add contDiffAt_const)
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => q.1 * q.1 - L * q.1) p :=
    (contDiffAt_fst.mul contDiffAt_fst).sub (contDiffAt_const.mul contDiffAt_fst)
  exact ((hu.comp p contDiffAt_snd).add (contDiffAt_const.mul (hf.sub hg))).add
    (contDiffAt_const.mul (hp.sub hb))

theorem d2_shift (hβ : ContDiff ℝ ∞ β) (hu : ContDiffAt ℝ ∞ U p.2)
    (hu' : ContDiffAt ℝ ∞ U (p.2 + h)) (ha : ContDiffAt ℝ ∞ F (p + (0,h)))
    (z : Coord n) (K L : ℝ) (t : ℝ) (w : Coord n) :
    d2 (shifted U F h z β K L) p (t,w) =
      d2 U p.2 w + (1-K*‖h‖) * (d2 F (p+(0,h)) (t,w) - d2 U (p.2+h) w) +
        ‖h‖ * (2*t^2 - d2 β (p.2 + -z) w) := by
  let T := ContinuousLinearMap.snd ℝ ℝ (Coord n)
  let S := ContinuousLinearMap.fst ℝ ℝ (Coord n)
  let I := ContinuousLinearMap.id ℝ (ℝ × Coord n)
  have hf : ContDiffAt ℝ ∞ (fun q => F (I q + (0,h))) p :=
    ha.comp p (I.contDiff.contDiffAt.add contDiffAt_const)
  have hg : ContDiffAt ℝ ∞ (fun q => U (T q + h)) p :=
    hu'.comp p (T.contDiff.contDiffAt.add contDiffAt_const)
  have hb : ContDiffAt ℝ ∞ (fun q => β (T q + -z)) p :=
    hβ.contDiffAt.comp p (T.contDiff.contDiffAt.add contDiffAt_const)
  have hp : ContDiffAt ℝ ∞ (fun q => S q * S q - L * S q) p :=
    (S.contDiff.contDiffAt.mul S.contDiff.contDiffAt).sub (contDiffAt_const.mul S.contDiff.contDiffAt)
  have hc : ContDiffAt ℝ ∞ (fun q => U (T q)) p := hu.comp p T.contDiff.contDiffAt
  have h₁ := hc.add ((contDiffAt_const (c := 1 - K * ‖h‖)).mul (hf.sub hg))
  change d2 (fun q => (U (T q) + (1 - K * ‖h‖) * (F (I q + (0,h)) - U (T q + h))) +
    ‖h‖ * (S q * S q - L * S q - β (T q + -z))) p (t,w) = _
  rw [d2_axpy h₁ (hp.sub hb),d2_axpy hc (hf.sub hg),d2_sub hp hb,d2_sub hf hg,
    d2_time S L p,d2_proj (G := U) (p := p) T hu,
    d2_affine (G := F) (p := p) I (0,h) ha,d2_affine (G := U) (p := p) T h hu',
    d2_affine (G := β) (p := p) T (-z) hβ.contDiffAt]
  rfl

theorem metric_formula
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (hx : x ∈ c.dom) (w : Coord n) :
    2 * Ω c x w (Complex.I • w) + d2 (u ∘ c.param) x w + d2 (u ∘ c.param) x (Complex.I • w) =
      2 * A c x w (Complex.I • w) := by
  rw [he c x hx]
  unfold ddc d2
  dsimp only
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,sub_neg_eq_add]
  ring

private theorem strict_algebra {d m D N q K b b' t s r r' H H' W W' U V U' V' : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K) (he : K*m = D+N+1) (ha : 0 ≤ 1-K*d)
    (hpos : m*q^2 ≤ b') (hdif : b'-b ≤ D*d*q^2) (ht : t ≤ N*q^2) (hs : s ≤ N*q^2)
    (h₀ : 2*W + U + V = 2*b) (h₁ : 2*W' + U' + V' = 2*b')
    (hm : 0 ≤ 2*W' + H + H') (hne : 0 < q^2 + r^2 + r'^2) :
    0 < 2*W + (U + (1-K*d)*(H-U') + d*(2*r^2-t)) +
      (V + (1-K*d)*(H'-V') + d*(2*r'^2-s)) := by
  have h := mul_pos (show 0 < 2*d by positivity) hne
  linarith only [h,h₀,hdif,mul_nonneg ha hm,mul_le_mul_of_nonneg_left ht hd.le,
    mul_le_mul_of_nonneg_left hs hd.le,mul_le_mul_of_nonneg_left hpos (mul_nonneg hK hd.le),
    congrArg (fun x => (1-K*d)*x) h₁,congrArg (fun x => d*q^2*x) he]

theorem strict_shift (hu : Endpoint Ω u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (ha : Subgeodesic Ω u v a) (hβ : ContDiff ℝ ∞ β)
    {D N m : ℝ} (hβ' : ∀ z w, d2 β z w ≤ N * ‖w‖^2)
    (hd : 0 < ‖h‖) (hK : 0 ≤ K) (hKm : K*m = D+N+1) (hsmall : 0 ≤ 1-K*‖h‖)
    (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom) (hp' : p.2 + h ∈ c.dom)
    (hpos : ∀ w, m * ‖w‖^2 ≤ A c (p.2+h) w (Complex.I • w))
    (hdif : ∀ w, A c (p.2+h) w (Complex.I • w) - A c p.2 w (Complex.I • w)
      ≤ D * ‖h‖ * ‖w‖^2) (z : Coord n) (L : ℝ) :
    StrictMixed Ω c (shifted (u ∘ c.param) (localPath c a) h z β K L) p := by
  have hx : p + (0,h) ∈ Ioo (0:ℝ) 1 ×ˢ c.dom := by
    exact ⟨by simpa using hp.1,hp'⟩
  have hF := (ha.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds hx)
  have h₁ := (hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds hp.2)
  have h₂ := (hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds hp')
  intro t s w hw
  have hne : 0 < ‖w‖^2 + t^2 + s^2 := by
    rcases hw with ht|hs|hw <;> positivity
  have hi := hβ' (p.2 + -z) (Complex.I • w)
  rw [norm_smul,Complex.norm_I,one_mul] at hi
  change 0 < 2 * Ω c p.2 w (Complex.I • w) +
    d2 (shifted (u ∘ c.param) (localPath c a) h z β K L) p (t,w) +
    d2 (shifted (u ∘ c.param) (localPath c a) h z β K L) p (s,Complex.I • w)
  rw [d2_shift hβ h₁ h₂ hF, d2_shift hβ h₁ h₂ hF]
  exact strict_algebra hd hK hKm hsmall (hpos w) (hdif w) (hβ' _ _) hi
    (metric_formula he hp.2 w) (metric_formula he hp' w) (ha.mixed c _ hx t s w) hne

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift
end
