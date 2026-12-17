import ComplexFiberBundle.Geometry.Mabuchi.DeltaLocalDirections

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {x : Coord n} {t : ℝ}

variable {W : ℝ → Coord n → Coord n} {f g : ℝ → Coord n → ℝ} {χ : ℝ → ℝ}

theorem locD_add (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hg : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => g p.1 p.2) (t,x)) :
    locD W (fun s y => f s y + g s y) t x = locD W f t x + locD W g t x := by
  have df := hf.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  rw [locD_fderiv (l := fun s y => f s y + g s y) W (show DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2 + g p.1 p.2) (t,x) from df.add dg),locD_fderiv W df,locD_fderiv W dg,
    fderiv_fun_add df dg,add_apply]

theorem locD_sub (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hg : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => g p.1 p.2) (t,x)) :
    locD W (fun s y => f s y - g s y) t x = locD W f t x - locD W g t x := by
  have df := hf.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  rw [locD_fderiv (l := fun s y => f s y - g s y) W (show DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2 - g p.1 p.2) (t,x) from df.sub dg),locD_fderiv W df,locD_fderiv W dg,
    fderiv_fun_sub df dg,sub_apply]

theorem locD_mul (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hg : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => g p.1 p.2) (t,x)) :
    locD W (fun s y => f s y * g s y) t x = f t x * locD W g t x + locD W f t x * g t x := by
  have df := hf.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  rw [locD_fderiv (l := fun s y => f s y * g s y) W (show DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2 * g p.1 p.2) (t,x) from df.mul dg),locD_fderiv W df,locD_fderiv W dg,
    fderiv_fun_mul df dg]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem locD_const_mul (W : ℝ → Coord n → Coord n) (a : ℝ)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x)) :
    locD W (fun s y => a * f s y) t x = a * locD W f t x := by
  have he : locD W (fun _ _ => a) t x = 0 := by
    rw [locD_fderiv (l := fun _ _ => a) W (differentiableAt_const a),fderiv_const_apply,zero_apply]
  rw [locD_mul W (f := fun _ _ => a) contDiffAt_const hf,he,zero_mul,add_zero]

theorem locD_smooth
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => (locD W f) p.1 p.2) (t,x) := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  apply (hd.clm_apply ((contDiffAt_const (c := (1:ℝ))).prodMk hW.neg)).congr_of_eventuallyEq
  filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with p hp
  exact locD_fderiv W (hp.differentiableAt (by simp))

private theorem locD_compose (W : ℝ → Coord n → Coord n)
    (hf : DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hχ : DifferentiableAt ℝ χ (f t x)) :
    locD W (fun s y => χ (f s y)) t x = deriv χ (f t x) * locD W f t x := by
  rw [locD_fderiv (l := fun s y => χ (f s y)) W (hχ.comp (t,x) hf),locD_fderiv W hf,mul_comm]
  exact DFunLike.congr_fun (hχ.hasDerivAt.hasFDerivAt.comp (t,x) hf.hasFDerivAt).fderiv (1,-W t x)

theorem locD_comp (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hχ : ContDiffAt ℝ ∞ χ (f t x)) :
    locD W (fun s y => χ (f s y)) t x = deriv χ (f t x) * locD W f t x :=
  locD_compose W (hf.differentiableAt (by simp)) (hχ.differentiableAt (by simp))

theorem locD_comp₂
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hχ : ContDiffAt ℝ ∞ χ (f t x)) :
    locD W (locD W (fun s y => χ (f s y))) t x =
      deriv (deriv χ) (f t x) * (locD W f t x)^2 + deriv χ (f t x) * locD W (locD W f) t x := by
  have hd : ContDiffAt ℝ ∞ (deriv χ) (f t x) :=
    (hχ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => (fun s y => deriv χ (f s y)) p.1 p.2) (t,x) :=
    ContDiffAt.comp (g := deriv χ) (t,x) hd hf
  have he : ∀ᶠ p in 𝓝 (t,x), locD W (fun s y => χ (f s y)) p.1 p.2 =
      deriv χ (f p.1 p.2) * locD W f p.1 p.2 := by
    have hh := (hχ.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      hf.continuousAt.eventually hh] with p hp h'
    exact locD_compose W (hp.differentiableAt (by simp)) (h'.differentiableAt (by simp))
  rw [locD_congr (l := locD W (fun s y => χ (f s y)))
    (f := fun s y => deriv χ (f s y) * locD W f s y) W he,
    locD_mul (f := fun s y => deriv χ (f s y)) W hv (locD_smooth hW hf),locD_comp W hf hd]
  ring


theorem locZ_add (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hg : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => g p.1 p.2) (t,x)) :
    locZ W (fun s y => f s y + g s y) t x = locZ W f t x + locZ W g t x := by
  have df := hf.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  rw [locZ_fderiv (l := fun s y => f s y + g s y) W (show DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2 + g p.1 p.2) (t,x) from df.add dg),locZ_fderiv W df,locZ_fderiv W dg,
    fderiv_fun_add df dg,add_apply]

theorem locZ_sub (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hg : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => g p.1 p.2) (t,x)) :
    locZ W (fun s y => f s y - g s y) t x = locZ W f t x - locZ W g t x := by
  have df := hf.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  rw [locZ_fderiv (l := fun s y => f s y - g s y) W (show DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2 - g p.1 p.2) (t,x) from df.sub dg),locZ_fderiv W df,locZ_fderiv W dg,
    fderiv_fun_sub df dg,sub_apply]

theorem locZ_mul (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hg : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => g p.1 p.2) (t,x)) :
    locZ W (fun s y => f s y * g s y) t x = f t x * locZ W g t x + locZ W f t x * g t x := by
  have df := hf.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  rw [locZ_fderiv (l := fun s y => f s y * g s y) W (show DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2 * g p.1 p.2) (t,x) from df.mul dg),locZ_fderiv W df,locZ_fderiv W dg,
    fderiv_fun_mul df dg]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem locZ_const_mul (W : ℝ → Coord n → Coord n) (a : ℝ)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x)) :
    locZ W (fun s y => a * f s y) t x = a * locZ W f t x := by
  have he : locZ W (fun _ _ => a) t x = 0 := by
    rw [locZ_fderiv (l := fun _ _ => a) W (differentiableAt_const a),fderiv_const_apply,zero_apply]
  rw [locZ_mul W (f := fun _ _ => a) contDiffAt_const hf,he,zero_mul,add_zero]

theorem locZ_smooth
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => (locZ W f) p.1 p.2) (t,x) := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  apply (hd.clm_apply ((contDiffAt_const (c := (0:ℝ))).prodMk hW)).congr_of_eventuallyEq
  filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with p hp
  exact locZ_fderiv W (hp.differentiableAt (by simp))

private theorem locZ_compose (W : ℝ → Coord n → Coord n)
    (hf : DifferentiableAt ℝ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hχ : DifferentiableAt ℝ χ (f t x)) :
    locZ W (fun s y => χ (f s y)) t x = deriv χ (f t x) * locZ W f t x := by
  rw [locZ_fderiv (l := fun s y => χ (f s y)) W (hχ.comp (t,x) hf),locZ_fderiv W hf,mul_comm]
  exact DFunLike.congr_fun (hχ.hasDerivAt.hasFDerivAt.comp (t,x) hf.hasFDerivAt).fderiv (0,W t x)

theorem locZ_comp (W : ℝ → Coord n → Coord n)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hχ : ContDiffAt ℝ ∞ χ (f t x)) :
    locZ W (fun s y => χ (f s y)) t x = deriv χ (f t x) * locZ W f t x :=
  locZ_compose W (hf.differentiableAt (by simp)) (hχ.differentiableAt (by simp))

theorem locZ_comp₂
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hχ : ContDiffAt ℝ ∞ χ (f t x)) :
    locZ W (locZ W (fun s y => χ (f s y))) t x =
      deriv (deriv χ) (f t x) * (locZ W f t x)^2 + deriv χ (f t x) * locZ W (locZ W f) t x := by
  have hd : ContDiffAt ℝ ∞ (deriv χ) (f t x) :=
    (hχ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => (fun s y => deriv χ (f s y)) p.1 p.2) (t,x) :=
    ContDiffAt.comp (g := deriv χ) (t,x) hd hf
  have he : ∀ᶠ p in 𝓝 (t,x), locZ W (fun s y => χ (f s y)) p.1 p.2 =
      deriv χ (f p.1 p.2) * locZ W f p.1 p.2 := by
    have hh := (hχ.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      hf.continuousAt.eventually hh] with p hp h'
    exact locZ_compose W (hp.differentiableAt (by simp)) (h'.differentiableAt (by simp))
  rw [locZ_congr (l := locZ W (fun s y => χ (f s y)))
    (f := fun s y => deriv χ (f s y) * locZ W f s y) W he,
    locZ_mul (f := fun s y => deriv χ (f s y)) W hv (locZ_smooth hW hf),locZ_comp W hf hd]
  ring


end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
