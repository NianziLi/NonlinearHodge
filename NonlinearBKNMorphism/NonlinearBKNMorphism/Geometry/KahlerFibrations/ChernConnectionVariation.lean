import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernAngularCalculus

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

private lemma time_integral_derivative (F : ℝ × ℝ → ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F (0,s)) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..1, F (t,s))
      (∫ s in (0:ℝ)..1, deriv (fun u => F (u,s)) 0) 0 := by
  let U := {p | ContDiffAt ℝ 1 F p}
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact (show ContDiffAt ℝ 1 F p from hp).eventually (by simp)
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨a,s⟩ ⟨ha,hs⟩
    change a = 0 at ha
    subst a
    exact (h s hs).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨u,v,hu,_,hu₀,hv,huv⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc hopen hsub
  have hi : uIcc (0:ℝ) 1 = Icc (0:ℝ) 1 := uIcc_of_le zero_le_one
  have hc : ContDiffOn ℝ 1 F (u ×ˢ uIcc (0:ℝ) 1) := by
    rw [hi]
    intro p hp
    exact (show ContDiffAt ℝ 1 F p from huv ⟨hp.1,hv hp.2⟩).contDiffWithinAt
  have H := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun t s => F (t,s)) (hu.mem_nhds (hu₀ (mem_singleton 0))) hc
  have hi' : IntervalIntegrable
      (fun s => fderiv ℝ (fun t => F (t,s)) 0) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [hi]
    intro s hs
    have h₀ : ContDiffAt ℝ ∞ (Function.uncurry (fun s t => F (t,s))) (s,0) :=
      (h s hs).comp (s,0) (contDiffAt_snd.prodMk contDiffAt_fst)
    have h₁ : ContDiffAt ℝ ∞ (fun r => fderiv ℝ (fun t => F (t,r)) 0) s :=
      h₀.fderiv (contDiffAt_const (c := (0:ℝ))) (by simp)
    exact h₁.continuousAt.continuousWithinAt
  have hd := H.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hi'] at hd
  exact hd

private def lineForm (z : ℝ × ℝ → Coord n) (f : Coord n → ℝ) (v p : ℝ × ℝ) : ℝ :=
  connection f (z p) (fderiv ℝ z p v) 0

private lemma line_smooth {z : ℝ × ℝ → Coord n} {f : Coord n → ℝ} {p : ℝ × ℝ}
    (hz : ContDiffAt ℝ ∞ z p) (hf : ContDiffAt ℝ ∞ f (z p)) (v : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (lineForm z f v) p := by
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ f) (z p) := hf.fderiv_right (by simp)
  have hZ : ContDiffAt ℝ ∞ (fderiv ℝ z) p := hz.fderiv_right (by simp)
  have hv := (hZ.clm_apply (contDiffAt_const (c := v))).const_smul Complex.I
  exact contDiffAt_const.sub (((hF.comp p hz).clm_apply hv).div_const 2)

private lemma line_derivative {z : ℝ × ℝ → Coord n} {f : Coord n → ℝ}
    {p : ℝ × ℝ} (hz : ContDiffAt ℝ ∞ z p) (hf : ContDiffAt ℝ ∞ f (z p))
    (v w : ℝ × ℝ) :
    fderiv ℝ (lineForm z f v) p w =
      -((fderiv ℝ (fderiv ℝ f) (z p) (fderiv ℝ z p w) (Complex.I • fderiv ℝ z p v) +
          fderiv ℝ f (z p) (Complex.I • fderiv ℝ (fderiv ℝ z) p w v)) / 2) := by
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ f) (z p) := hf.fderiv_right (by simp)
  have hZ : ContDiffAt ℝ ∞ (fderiv ℝ z) p := hz.fderiv_right (by simp)
  have ha := (hF.differentiableAt (by simp)).hasFDerivAt.comp p
    (hz.differentiableAt (by simp)).hasFDerivAt
  have hb := ((hZ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v p (𝕜 := ℝ))).const_smul Complex.I
  have hc := ((ha.clm_apply hb).const_smul (2:ℝ)⁻¹).const_sub (0:ℝ)
  unfold lineForm connection
  simp only [div_eq_inv_mul]
  refine (DFunLike.congr_fun hc.fderiv w).trans ?_
  simp
  ring

private lemma time_direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : ℝ × ℝ → F} {p : ℝ × ℝ} (h : DifferentiableAt ℝ z p) :
    deriv (fun u => z (u,p.2)) p.1 = fderiv ℝ z p (1,0) := by
  have hh : HasDerivAt (fun u => (u,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (h.hasFDerivAt.comp_hasDerivAt p.1 hh).deriv

private lemma curve_direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : ℝ × ℝ → F} {p : ℝ × ℝ} (h : DifferentiableAt ℝ z p) :
    deriv (fun s => z (p.1,s)) p.2 = fderiv ℝ z p (0,1) := by
  have hh : HasDerivAt (fun s => (p.1,s)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact (h.hasFDerivAt.comp_hasDerivAt p.2 hh).deriv

/-- First variation of the Chern connection integral on a varying
curve. Both endpoints are allowed to move. -/
theorem connection_variation (z : ℝ × ℝ → Coord n) (f : Coord n → ℝ)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ z (0,s) ∧ ContDiffAt ℝ ∞ f (z (0,s))) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..1,
      connection f (z (t,s)) (deriv (fun r => z (t,r)) s) 0)
      ((∫ s in (0:ℝ)..1, curvature f (z (0,s)) (deriv (fun u => z (u,s)) 0)
        (deriv (fun r => z (0,r)) s)) +
        connection f (z (0,1)) (deriv (fun u => z (u,1)) 0) 0 -
        connection f (z (0,0)) (deriv (fun u => z (u,0)) 0) 0) 0 := by
  let a : ℝ × ℝ := (1,0)
  let b : ℝ × ℝ := (0,1)
  let F := fun p : ℝ × ℝ => connection f (z p) (deriv (fun r => z (p.1,r)) p.2) 0
  let G := lineForm z f a
  have hab : uIcc (0:ℝ) 1 = Icc (0:ℝ) 1 := uIcc_of_le zero_le_one
  have eqF (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : F =ᶠ[𝓝 (0,s)] lineForm z f b := by
    have h₁ := (hs s h).1.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    filter_upwards [h₁.eventually (by simp)] with p hp
    unfold F lineForm b
    rw [curve_direction (hp.differentiableAt (by simp))]
  have hF (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ F (0,s) :=
    (line_smooth (hs s h).1 (hs s h).2 b).congr_of_eventuallyEq (eqF s h)
  have hG (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ G (0,s) :=
    line_smooth (hs s h).1 (hs s h).2 a
  let P := fun s : ℝ => fderiv ℝ F (0,s) a
  let Q := fun s : ℝ => fderiv ℝ G (0,s) b
  have hin (D : ℝ × ℝ → ℝ) (v : ℝ × ℝ)
      (hd : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ D (0,s)) :
      IntervalIntegrable (fun s => fderiv ℝ D (0,s) v) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [hab]
    intro s h
    have hc : ContDiffAt ℝ ∞ (fderiv ℝ D) (0,s) := (hd s h).fderiv_right (by simp)
    exact ((hc.continuousAt.comp (f := fun r : ℝ => ((0:ℝ),r))
      (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const).continuousWithinAt
  have hq : (∫ s in (0:ℝ)..1, Q s) = G (0,1) - G (0,0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => G (0,s)) _ (hin G b hG)
    rw [hab]
    intro s h
    have hl : HasDerivAt (fun u => ((0:ℝ),u)) b s :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact ((hG s h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hl
  have cur (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      curvature f (z (0,s)) (deriv (fun u => z (u,s)) 0) (deriv (fun r => z (0,r)) s) =
      P s - Q s := by
    obtain ⟨hz,hf⟩ := hs s h
    have hd := hz.differentiableAt (by simp)
    unfold P Q G
    rw [time_direction hd, curve_direction hd, (eqF s h).fderiv_eq,
      line_derivative hz hf, line_derivative hz hf,
      hz.isSymmSndFDerivAt (by simp) a b]
    unfold curvature a b
    ring
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have he (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      connection f (z (0,s)) (deriv (fun u => z (u,s)) 0) 0 = G (0,s) := by
    rw [time_direction ((hs s h).1.differentiableAt (by simp))]
    rfl
  refine (time_integral_derivative F hF).congr_deriv ?_
  have hp : (∫ s in (0:ℝ)..1, deriv (fun u => F (u,s)) 0) = ∫ s in (0:ℝ)..1, P s := by
    apply intervalIntegral.integral_congr
    rw [hab]
    intro s h
    exact time_direction ((hF s h).differentiableAt (by simp))
  have hcur : (∫ s in (0:ℝ)..1, curvature f (z (0,s)) (deriv (fun u => z (u,s)) 0)
      (deriv (fun r => z (0,r)) s)) = ∫ s in (0:ℝ)..1, P s - Q s := by
    apply intervalIntegral.integral_congr
    rw [hab]
    exact cur
  rw [hp,he 1 h₁,he 0 h₀,hcur,intervalIntegral.integral_sub (hin F a hF) (hin G b hG)]
  change (∫ s in (0:ℝ)..1, P s) =
    (∫ s in (0:ℝ)..1, P s) - (∫ s in (0:ℝ)..1, Q s) + G (0,1) - G (0,0)
  rw [hq]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
