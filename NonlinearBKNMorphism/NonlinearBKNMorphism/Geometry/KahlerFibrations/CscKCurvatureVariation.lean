import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

section Mixed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Commute the time derivative with the spatial Fréchet derivative. -/
private theorem space_time {h : ℝ → E → F} {u : E → F} {t : ℝ} {x : E}
    (hc : ContDiffAt ℝ 2 (fun q : ℝ × E => h q.1 q.2) (t,x))
    (ht : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => h s y) (u y) t) :
    HasDerivAt (fun s => fderiv ℝ (h s) x) (fderiv ℝ u x) t := by
  let H := fun q : ℝ × E => h q.1 q.2
  let j := ContinuousLinearMap.inr ℝ ℝ E
  let e : ℝ × E := (1,0)
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) (t,x) :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hS : IsSymmSndFDerivAt ℝ H (t,x) := hc.isSymmSndFDerivAt (by simp)
  have hxy : ∀ᶠ q in 𝓝 (t,x), DifferentiableAt ℝ H q :=
    (hc.eventually (by simp)).mono fun _ hg => hg.differentiableAt (by simp)
  have htime (y : E) : HasDerivAt (fun s : ℝ => (s,y)) e t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have he : u =ᶠ[𝓝 x] (fun y => fderiv ℝ H (t,y) e) := by
    filter_upwards [ht, ((hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt.eventually hxy)]
      with y hy h
    have d : DifferentiableAt ℝ H (t,y) := h
    have hh := d.hasFDerivAt.comp_hasDerivAt t (htime y)
    exact hy.unique hh
  have hs : (fun s => fderiv ℝ (h s) x) =ᶠ[𝓝 t]
      (fun s => (fderiv ℝ H (s,x)).comp j) := by
    filter_upwards [(htime x).continuousAt.eventually hxy] with s h'
    exact (h'.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
  have hd := ((h2.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).clm_apply
    (hasFDerivAt_const e x (𝕜 := ℝ))).fderiv
  have hf : fderiv ℝ u x = (fderiv ℝ (fderiv ℝ H) (t,x) e).comp j := by
    simp only [Function.comp_def,ContinuousLinearMap.comp_zero,zero_add] at hd
    rw [he.fderiv_eq,hd]
    ext v
    exact hS (j v) e
  have hpart := h2.hasFDerivAt.comp_hasDerivAt t (htime x)
  let R := (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip j
  have hder := R.hasFDerivAt.comp_hasDerivAt t hpart
  rw [hf]
  exact hder.congr_of_eventuallyEq hs

theorem hessian_variation {h : ℝ → E → F} {u : E → F} {t : ℝ} {x : E}
    (hc : ContDiffAt ℝ ∞ (fun q : ℝ × E => h q.1 q.2) (t,x))
    (ht : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => h s y) (u y) t) :
    HasDerivAt (fun s => fderiv ℝ (fderiv ℝ (h s)) x) (fderiv ℝ (fderiv ℝ u) x) t := by
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (h q.1) q.2) (t,x) := by
    refine ContDiffAt.fderiv (n := ∞) (f := fun q : ℝ × E => h q.1) (g := Prod.snd) ?_
      contDiffAt_snd (by simp)
    exact hc.comp ((t,x),x) (f := fun p : (ℝ × E) × E => (p.1.1,p.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  refine space_time (h := fun s => fderiv ℝ (h s)) (u := fderiv ℝ u)
    (hg.of_le (by simp)) ?_
  have hc2 := (hc.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
  filter_upwards [eventually_eventually_nhds.mpr ht,
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt.eventually hc2] with y hy hcy
  exact space_time (h := h) hcy hy



theorem linear_variation {f : ℝ → E} {u : E} {t : ℝ}
    (L : E →L[ℝ] F) (hd : HasDerivAt f u t) :
    HasDerivAt (fun s => L (f s)) (L u) t := by
  exact L.hasFDerivAt.comp_hasDerivAt t hd

private def continuousEnd [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E) : E →L[ℝ] E :=
  L.toContinuousLinearMap

end Mixed

private def complexHessianMap (n : ℕ) : Bilinear n →L[ℝ] Bilinear n :=
  continuousEnd (E := Bilinear n) ({
    toFun := fun H : Bilinear n => (2:ℝ)⁻¹ • (H.flip.comp (J n) - (H.flip.comp (J n)).flip)
    map_add' := by
      intro X Y
      ext v w
      simp only [smul_apply,sub_apply,
        add_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul]
      ring
    map_smul' := by
      intro r X
      ext v w
      simp only [smul_apply,sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        RingHom.id_apply, smul_eq_mul]
      ring } : Bilinear n →ₗ[ℝ] Bilinear n)

/-- Time variation of the complex Hessian as a real bilinear form. -/
theorem curv_variation {h : ℝ → Coord n → ℝ} {u : Coord n → ℝ} {t : ℝ} {x : Coord n}
    (hc : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => h q.1 q.2) (t,x))
    (ht : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => h s y) (u y) t) :
    HasDerivAt (fun s => curv (h s) x) (curv u x) t := by
  exact linear_variation (E := Bilinear n) (F := Bilinear n) (complexHessianMap n)
    (hessian_variation (h := h) hc ht)

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
