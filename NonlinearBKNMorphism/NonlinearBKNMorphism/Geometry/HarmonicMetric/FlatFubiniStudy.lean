import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates

/-!
# Flat times Fubini–Study in two complex coordinates

Both scale factors are arbitrary positive constants. We work in
the real bilinear convention of the scalar curvature definition.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.FlatFS

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256

abbrev Z := Coord 2

def rx (i : Fin 2) : Z →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj i : Z →L[ℂ] ℂ).restrictScalars ℝ)

def iy (i : Fin 2) : Z →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.proj i : Z →L[ℂ] ℂ).restrictScalars ℝ)

def area (i : Fin 2) : Bilinear 2 :=
  (rx i).smulRight (iy i) - (iy i).smulRight (rx i)

theorem area_apply (i : Fin 2) (v w : Z) :
    area i v w = (v i).re * (w i).im - (v i).im * (w i).re := rfl

def denom (x : Z) := 1 + (x 1).re ^ 2 + (x 1).im ^ 2

def dot (x v : Z) := (x 1).re * (v 1).re + (x 1).im * (v 1).im

def metric (a b : ℝ) (x : Z) : Bilinear 2 :=
  a • area 0 + (b / denom x ^ 2) • area 1

theorem metric_apply (a b : ℝ) (x v w : Z) :
    metric a b x v w = a * area 0 v w + (b / denom x ^ 2) * area 1 v w := rfl

theorem pos (x : Z) : 0 < denom x := by unfold denom; positivity

theorem smooth : ContDiff ℝ ∞ denom := by
  change ContDiff ℝ ∞ (fun x => 1 + rx 1 x ^ 2 + iy 1 x ^ 2)
  fun_prop

theorem denominator_deriv (x v : Z) : fderiv ℝ denom x v = 2 * dot x v := by
  have h := (((rx 1).hasFDerivAt (x := x)).pow 2).const_add (1:ℝ)
  have h' := h.add (((iy 1).hasFDerivAt (x := x)).pow 2)
  rw [show fderiv ℝ denom x = _ from h'.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  change 2 * (rx 1 x) ^ (2-1) * rx 1 v + 2 * (iy 1 x) ^ (2-1) * iy 1 v =
    2 * (rx 1 x * rx 1 v + iy 1 x * iy 1 v)
  ring

theorem metric_smooth (a b : ℝ) : ContDiff ℝ ∞ (metric a b) := by
  have h : ContDiff ℝ ∞ (fun x => b / denom x ^ 2) :=
    contDiff_const.div (smooth.pow 2) (fun x => pow_ne_zero 2 (pos x).ne')
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (area 1)
  have hL : ContDiff ℝ ∞ L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := Bilinear 2) L
  exact (contDiff_const (c := a • area 0)).add (hL.comp h)

theorem along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → E} {x : Z} (h : DifferentiableAt ℝ f x) (v : Z) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

theorem metric_deriv (a b : ℝ) (x v w y : Z) :
    fderiv ℝ (metric a b) x v w y = -4 * b * dot x v / denom x ^ 3 * area 1 w y := by
  have h₀ := (pos x).ne'
  have h := ((hasDerivAt_const (0:ℝ) b).div
    ((along (smooth.differentiable (by simp) x) v).pow 2) (by simpa using pow_ne_zero 2 h₀))
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (area 1)
  have h' := (L.hasFDerivAt.comp_hasDerivAt 0 h).const_add (a • area 0)
  rw [(along ((metric_smooth a b).differentiable (by simp) x) v).unique h']
  simp [L,denominator_deriv]
  field_simp
  ring_nf
  simp

theorem closed (a b : ℝ) (x v w y : Z) :
    fderiv ℝ (metric a b) x v w y + fderiv ℝ (metric a b) x w y v +
      fderiv ℝ (metric a b) x y v w = 0 := by
  simp only [metric_deriv,dot,area_apply]
  ring

theorem positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x v : Z) (hv : v ≠ 0) :
    0 < metric a b x v (I • v) := by
  have h (i : Fin 2) : area i v (I • v) = ‖v i‖ ^ 2 := by
    simp [area_apply,Complex.sq_norm,Complex.normSq_apply]
  rw [metric_apply,h,h]
  have h₀ : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! e
    exact hv (by funext i; fin_cases i <;> simp [e])
  have hd := pos x
  rcases h₀ with hn | hn <;> positivity

theorem kahler {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    LocalKahler univ (metric a b) := by
  refine ⟨(metric_smooth a b).contDiffOn,
    fun _ hx => (hx (mem_univ _)).elim, fun x _ => ⟨?_,?_,positive ha hb x,closed a b x⟩⟩
  · intro v
    simp [metric_apply,area_apply,mul_comm]
  · intro v w
    have h (i : Fin 2) : area i (I • v) (I • w) = area i v w := by
      simp [area_apply]
      ring
    rw [metric_apply,h,h,metric_apply]

end NonlinearBKNMorphism.Polarized.Jumping.FlatFS

