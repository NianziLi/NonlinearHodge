import ComplexFiberBundle.Geometry.Mabuchi.StripStrict
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeTest

noncomputable section
open Filter Set Topology Metric
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


section Quadratic

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A strict homogeneous quadratic inequality tolerates a small homogeneous error. -/
private theorem angle_penalty [FiniteDimensional ℝ E] {P Q : E → ℝ}
    (hP : Continuous P) (hQ : Continuous Q)
    (hp : ∀ (t : ℝ) (v : E), P (t • v) = t^2 * P v)
    (hq : ∀ (t : ℝ) (v : E), Q (t • v) = t^2 * Q v)
    (h : ∀ v, v ≠ 0 → 0 < Q v) : ∃ ε : ℝ, 0 < ε ∧ ∀ v, v ≠ 0 → ε * P v < Q v := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := {x : ℝ × E | x.1 * P x.2 < Q x.2}
  have ho : IsOpen S :=
    isOpen_lt (continuous_fst.mul (hP.comp continuous_snd)) (hQ.comp continuous_snd)
  have hs : ({0} : Set ℝ) ×ˢ sphere (0:E) 1 ⊆ S := by
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    change t = 0 at ht
    have hn : v ≠ 0 := by
      intro he
      have h' : dist v 0 = 1 := hv
      simp [he] at h'
    change t * P v < Q v
    rw [ht,zero_mul]
    exact h v hn
  obtain ⟨V,W,hV,_,hv,hw,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:E) 1) ho hs
  obtain ⟨ε,hε,hε'⟩ := (Filter.Eventually.and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
      (hV.mem_nhds (hv (mem_singleton 0))) : V ∈ 𝓝[>] (0:ℝ)))
    self_mem_nhdsWithin).exists
  refine ⟨ε,hε',fun v hne => ?_⟩
  let c := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hne)
  have hunit : c • v ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  have he : ε * P (c • v) < Q (c • v) :=
    hsub (show (ε,c • v) ∈ V ×ˢ W from ⟨hε,hw hunit⟩)
  rw [hp,hq,mul_left_comm] at he
  exact lt_of_mul_lt_mul_left he (sq_nonneg _)

/-- The maximizing angular velocity for the Hessian with penalty ε θ² is
linear in the initial direction. Dropping the penalty at the maximizer only
increases the resulting value. -/
private theorem angle_schur (H : E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)
    (h : H (0,1) (0,1) ≤ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ L : E →L[ℝ] ℝ, ∀ v : E, ∀ t : ℝ,
      H (v,t) (v,t) - ε * t^2 ≤ H (v,L v) (v,L v) := by
  let e : E × ℝ := (0,1)
  let d := ε - H e e
  have hd : 0 < d := sub_pos.mpr (h.trans_lt he)
  let B := (H e + H.flip e).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let L := (2*d)⁻¹ • B
  have hL (v : E) : B v = (2*d) * L v := by
    change B v = (2*d) * ((2*d)⁻¹ * B v)
    rw [mul_inv_cancel_left₀ (by positivity : 2*d ≠ 0)]
  have hexp (v : E) (t : ℝ) :
      H (v,t) (v,t) = H (v,0) (v,0) + t * B v + t^2 * H e e := by
    have hv : (v,t) = ((v,0) : E × ℝ) + t • e := by simp [e,Prod.smul_mk]
    rw [hv]
    change H ((v,0) + t • e) ((v,0) + t • e) =
      H (v,0) (v,0) + t * (H e (v,0) + H (v,0) e) + t^2 * H e e
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  refine ⟨L,fun v t => ?_⟩
  rw [hexp v t,hexp v (L v),hL v]
  have h₁ := mul_nonneg hd.le (sq_nonneg (t - L v))
  have h₂ := mul_nonneg he.le (sq_nonneg (L v))
  unfold d at h₁ ⊢
  linarith only [h₁,h₂]

/-- Pullback by an affine map introduces no acceleration term. -/
private theorem angle_affine_hessian {F : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ F x)
    (A : E →L[ℝ] D) (p v : E) :
    fderiv ℝ (fderiv ℝ (fun q => F (x + A (q-p)))) p v v =
      fderiv ℝ (fderiv ℝ F) x (A v) (A v) := by
  let j := fun q => x + A (q-p)
  have h0 : j p = x := by simp [j]
  have hj (q) : HasFDerivAt j A q := by
    have hh : HasFDerivAt (fun y : E => y-p) (ContinuousLinearMap.id ℝ E) q :=
      (hasFDerivAt_id q).sub_const p
    exact (show HasFDerivAt (fun y => A (y-p)) A q by
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using A.hasFDerivAt.comp q hh).const_add x
  have hj' : Tendsto j (𝓝 p) (𝓝 x) := h0 ▸ (hj p).continuousAt.tendsto
  let C := (ContinuousLinearMap.compL ℝ E D ℝ).flip A
  have hg : fderiv ℝ (F ∘ j) =ᶠ[𝓝 p] C ∘ (fderiv ℝ F) ∘ j := by
    have hf' : ContDiffAt ℝ 2 F x := hf.of_le (by simp)
    filter_upwards [hj'.eventually (hf'.eventually (by simp))] with q h
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp q (hj q)).fderiv
  have hF : ContDiffAt ℝ 1 (fderiv ℝ F) x := hf.fderiv_right (by simp)
  have h' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) (j p) := by
    rw [h0]
    exact (hF.differentiableAt one_ne_zero).hasFDerivAt
  have h := (C.hasFDerivAt.comp p (h'.comp p (hj p))).congr_of_eventuallyEq hg
  change fderiv ℝ (fderiv ℝ (F ∘ j)) p v v = _
  rw [h.fderiv]
  rfl

end Quadratic

section Maximum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E × ℝ → ℝ} {U : E → ℝ} {p : E}

private theorem angle_nonpos (hf : ContDiffAt ℝ ∞ F (p,0))
    (hm : IsLocalMax (fun x => F x - U x.1) (p,0)) :
    fderiv ℝ (fderiv ℝ F) (p,0) (0,1) (0,1) ≤ 0 := by
  let A := ContinuousLinearMap.inr ℝ E ℝ
  let j := fun t : ℝ => (p,(0:ℝ)) + A (t - 0)
  let h := F ∘ j
  have h0 : j 0 = (p,0) := by simp [j]
  have hj : ContDiff ℝ ∞ j :=
    contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hh : ContDiffAt ℝ ∞ h 0 := by
    exact (show ContDiffAt ℝ ∞ F (j 0) by rwa [h0]).comp 0 hj.contDiffAt
  have hm' : IsLocalMax (h - fun _ => U p) 0 := by
    have hmx : ∀ᶠ y in 𝓝 (p,(0:ℝ)), F y - U y.1 ≤ F (p,0) - U p := hm
    have hj' : Tendsto j (𝓝 0) (𝓝 (p,(0:ℝ))) := h0 ▸ hj.continuous.tendsto 0
    change ∀ᶠ t in 𝓝 (0:ℝ), F (j t) - U p ≤ F (j 0) - U p
    rw [h0]
    filter_upwards [hj'.eventually hmx] with t ht
    have e : (j t).1 = p := by simp [j,A]
    rwa [e] at ht
  have hr := hessian_upper contDiffAt_const (hh.of_le (by simp)) hm' 1
  have hzero : fderiv ℝ (fderiv ℝ (fun _ : ℝ => U p)) 0 = 0 := by simp
  rw [hzero] at hr
  have eh : fderiv ℝ (fderiv ℝ h) 0 1 1 = fderiv ℝ (fderiv ℝ F) (p,0) (0,1) (0,1) :=
    angle_affine_hessian hf A 0 1
  rw [eh] at hr
  exact hr

private theorem angle_lift (hf : ContDiffAt ℝ ∞ F (p,0))
    (hm : IsLocalMax (fun x => F x - U x.1) (p,0)) {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → ℝ, ContDiffAt ℝ ∞ g p ∧ g p = F (p,0) ∧ IsLocalMax (g-U) p ∧
      ∀ (v : E) (t : ℝ), fderiv ℝ (fderiv ℝ F) (p,0) (v,t) (v,t) - ε * t^2 ≤
        fderiv ℝ (fderiv ℝ g) p v v := by
  obtain ⟨L,hL⟩ := angle_schur _ (angle_nonpos hf hm) he
  let A := (ContinuousLinearMap.id ℝ E).prod L
  let j := fun q => (p,(0:ℝ)) + A (q-p)
  have h0 : j p = (p,0) := by simp [j]
  have hj : ContDiff ℝ ∞ j :=
    contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨F ∘ j,(show ContDiffAt ℝ ∞ F (j p) by rwa [h0]).comp p hj.contDiffAt,
    congrArg F h0,?_,?_⟩
  · have hmx : ∀ᶠ y in 𝓝 (p,(0:ℝ)), F y - U y.1 ≤ F (p,0) - U p := hm
    have hj' : Tendsto j (𝓝 p) (𝓝 (p,(0:ℝ))) := h0 ▸ hj.continuous.tendsto p
    change ∀ᶠ q in 𝓝 p, F (j q) - U q ≤ F (j p) - U p
    rw [h0]
    filter_upwards [hj'.eventually hmx] with q hq
    have e : (j q).1 = q := by simp [j,A]
    rwa [e] at hq
  · intro v t
    exact (hL v t).trans_eq (angle_affine_hessian hf A p v).symm

end Maximum

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {c : Patch n Y} {p : ℝ × Coord n}
  {F : (ℝ × Coord n) × ℝ → ℝ} {U : ℝ × Coord n → ℝ}

/-- Eliminate the angular coordinate of a strict lower test at fixed angle zero.
The affine graph retains its value and local contact even for a nonsmooth U. -/
theorem strip_angle_eliminate_eq
    (hf : ContDiffAt ℝ ∞ F (p,0)) (hm : IsLocalMax (fun x => F x - U x.1) (p,0))
    (hs : ∀ (r s : ℝ) (w : Coord n), (r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) →
      0 < 2 * Ω c p.2 w (Complex.I • w) +
        fderiv ℝ (fderiv ℝ F) (p,0) ((r,w),-s) ((r,w),-s) +
        fderiv ℝ (fderiv ℝ F) (p,0) ((s,Complex.I • w),r) ((s,Complex.I • w),r)) :
    ∃ g : ℝ × Coord n → ℝ, ContDiffAt ℝ ∞ g p ∧ g p = F (p,0) ∧
      IsLocalMax (g-U) p ∧ StrictMixed Ω c g p := by
  let H := fderiv ℝ (fderiv ℝ F) (p,0)
  let P := fun d : ℝ × ℝ × Coord n => d.1^2 + d.2.1^2
  let a := fun d : ℝ × ℝ × Coord n => ((d.1,d.2.2),-d.2.1)
  let b := fun d : ℝ × ℝ × Coord n => ((d.2.1,Complex.I • d.2.2),d.1)
  let Q := fun d : ℝ × ℝ × Coord n =>
    2 * Ω c p.2 d.2.2 (Complex.I • d.2.2) + H (a d) (a d) + H (b d) (b d)
  have hP : Continuous P := by unfold P; fun_prop
  have hQ : Continuous Q := by unfold Q a b; fun_prop
  have hp (t : ℝ) (d) : P (t • d) = t^2 * P d := by
    rcases d with ⟨r,s,w⟩
    simp only [P,Prod.smul_mk,smul_eq_mul]
    ring
  have hq (t : ℝ) (d) : Q (t • d) = t^2 * Q d := by
    have ha : a (t • d) = t • a d := by simp [a,Prod.smul_mk]
    have hb : b (t • d) = t • b d := by simp [b,Prod.smul_mk,smul_comm Complex.I t]
    unfold Q
    rw [ha,hb]
    simp only [Prod.smul_snd,smul_comm Complex.I t,map_smul,smul_apply,smul_eq_mul]
    ring
  have hpos (d) (hd : d ≠ 0) : 0 < Q d := by
    rcases d with ⟨r,s,w⟩
    apply hs r s w
    by_contra! h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact hd rfl
  obtain ⟨ε,he,hε⟩ := angle_penalty hP hQ hp hq hpos
  obtain ⟨g,hg,hg0,hgm,hgH⟩ := angle_lift hf hm he
  refine ⟨g,hg,hg0,hgm,fun r s w hn => ?_⟩
  have hd : (r,s,w) ≠ (0 : ℝ × ℝ × Coord n) := by
    rintro h
    have hr : r = 0 := congrArg Prod.fst h
    have hs : s = 0 := congrArg (fun d => d.2.1) h
    have hw : w = 0 := congrArg (fun d => d.2.2) h
    exact hn.elim (fun h => h hr) (fun h => h.elim (fun h => h hs) (fun h => h hw))
  have h := hε _ hd
  dsimp only [P,Q,a,b,H] at h
  linarith only [h,hgH (r,w) (-s),hgH (s,Complex.I • w) r]

theorem strip_angle_eliminate
    (hf : ContDiffAt ℝ ∞ F (p,0)) (hm : IsLocalMax (fun x => F x - U x.1) (p,0))
    (hs : ∀ (r s : ℝ) (w : Coord n), (r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) →
      0 < 2 * Ω c p.2 w (Complex.I • w) +
        fderiv ℝ (fderiv ℝ F) (p,0) ((r,w),-s) ((r,w),-s) +
        fderiv ℝ (fderiv ℝ F) (p,0) ((s,Complex.I • w),r) ((s,Complex.I • w),r)) :
    ∃ g : ℝ × Coord n → ℝ, ContDiffAt ℝ ∞ g p ∧ IsLocalMax (g-U) p ∧ StrictMixed Ω c g p := by
  obtain ⟨g,hg,_,hm',hs'⟩ := strip_angle_eliminate_eq hf hm hs
  exact ⟨g,hg,hm',hs'⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
