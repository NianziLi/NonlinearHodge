import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000

variable {n : ℕ}

/-- Complex derivative and Levi form in the parameter plane. -/
def dt (u : ℂ → ℝ) (t : ℂ) : ℂ :=
  ((fderiv ℝ u t 1 : ℂ) - Complex.I * (fderiv ℝ u t Complex.I : ℂ)) / 2

def leviT (u : ℂ → ℝ) (t : ℂ) : ℝ :=
  (fderiv ℝ (fderiv ℝ u) t 1 1 + fderiv ℝ (fderiv ℝ u) t Complex.I Complex.I) / 4

namespace Plane

def d (v : ℂ) (u : ℂ → ℝ) (t : ℂ) := fderiv ℝ u t v

structure Jet (v : ℂ) (u : ℂ → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 u 0
  first : d v u 0 = a
  second : d v (d v u) 0 = b

variable {u w : ℂ → ℝ} {v : ℂ} {a b c e : ℝ}

theorem jet (h : ContDiffAt ℝ 2 u 0) (v : ℂ) :
    Jet v u (d v u 0) (d v (d v u) 0) := ⟨h,rfl,rfl⟩

theorem diff (h : ContDiffAt ℝ 2 u 0) (v : ℂ) : DifferentiableAt ℝ (d v u) 0 :=
  ((h.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem d2 (h : ContDiffAt ℝ 2 u 0) (v : ℂ) :
    d v (d v u) 0 = fderiv ℝ (fderiv ℝ u) 0 v v := by
  unfold d
  rw [fderiv_clm_apply ((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    (differentiableAt_const _)]
  simp

theorem levi (h : Jet 1 u a b) (k : Jet Complex.I u c e) :
    leviT u 0 = (b + e) / 4 := by
  rw [leviT,← d2 h.smooth,← d2 h.smooth,h.second,k.second]

theorem dcongr (h : u =ᶠ[𝓝 (0 : ℂ)] w) : d v u 0 = d v w 0 := by
  rw [d,d,h.fderiv_eq]

theorem Jet.congr (p : Jet v u a b) (h : w =ᶠ[𝓝 (0 : ℂ)] u) : Jet v w a b :=
  ⟨p.smooth.congr_of_eventuallyEq h,(dcongr h).trans p.first,
    (dcongr (h.fderiv.mono (fun _ h => congrArg (fun f : ℂ →L[ℝ] ℝ => f v) h))).trans p.second⟩

theorem con (v : ℂ) (r : ℝ) : Jet v (fun _ => r) 0 0 := by
  refine ⟨contDiffAt_const,?_,?_⟩ <;> unfold d <;> simp

theorem linear (v : ℂ) (L : ℂ →L[ℝ] ℝ) : Jet v L (L v) 0 := by
  refine ⟨L.contDiff.contDiffAt,?_,?_⟩ <;> unfold d <;> simp [L.hasFDerivAt.fderiv]

theorem dadd {t : ℂ} (h : DifferentiableAt ℝ u t) (k : DifferentiableAt ℝ w t) :
    d v (fun t => u t + w t) t = d v u t + d v w t := by
  simp only [d,fderiv_fun_add h k,add_apply]

theorem dmul {t : ℂ} (h : DifferentiableAt ℝ u t) (k : DifferentiableAt ℝ w t) :
    d v (fun t => u t * w t) t = u t * d v w t + w t * d v u t := by
  simp only [d,fderiv_fun_mul h k,add_apply,
    smul_apply,smul_eq_mul]

theorem dexp {t : ℂ} (h : DifferentiableAt ℝ u t) :
    d v (fun t => Real.exp (u t)) t = Real.exp (u t) * d v u t := by
  simp only [d,fderiv_exp h,smul_apply,smul_eq_mul]

theorem near (h : ContDiffAt ℝ 2 u 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℝ u t :=
  (h.eventually (by simp)).mono (fun _ k => k.differentiableAt (by simp))

theorem Jet.add (p : Jet v u a b) (q : Jet v w c e) :
    Jet v (fun t => u t + w t) (a+c) (b+e) := by
  have he : d v (fun t => u t + w t) =ᶠ[𝓝 (0 : ℂ)] fun t => d v u t + d v w t := by
    filter_upwards [near p.smooth,near q.smooth] with t h k using dadd h k
  refine ⟨p.smooth.add q.smooth,?_,?_⟩
  · rw [he.eq_of_nhds,p.first,q.first]
  · rw [dcongr he,dadd (diff p.smooth v) (diff q.smooth v),p.second,q.second]

theorem Jet.neg (p : Jet v u a b) :
    Jet v (fun t => -u t) (-a) (-b) := by
  have he : d v (fun t => -u t) = fun t => -d v u t := by funext t; simp [d]
  refine ⟨p.smooth.neg,?_,?_⟩
  · simp only [he,p.first]
  · rw [he,← p.second]
    unfold d
    simp only [fderiv_fun_neg,neg_apply]

theorem Jet.sub (p : Jet v u a b) (q : Jet v w c e) :
    Jet v (fun t => u t - w t) (a-c) (b-e) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

theorem Jet.mul (p : Jet v u a b) (q : Jet v w c e) :
    Jet v (fun t => u t * w t) (u 0 * c + w 0 * a) (u 0 * e + 2 * a * c + w 0 * b) := by
  have he : d v (fun t => u t * w t) =ᶠ[𝓝 (0 : ℂ)]
      fun t => u t * d v w t + w t * d v u t := by
    filter_upwards [near p.smooth,near q.smooth] with t h k using dmul h k
  refine ⟨p.smooth.mul q.smooth,?_,?_⟩
  · rw [he.eq_of_nhds,p.first,q.first]
  · have h := (near p.smooth).self_of_nhds
    have k := (near q.smooth).self_of_nhds
    have hd := diff p.smooth v
    have kd := diff q.smooth v
    rw [dcongr he,dadd (u := fun t => u t * d v w t) (w := fun t => w t * d v u t) (h.mul kd) (k.mul hd),dmul h kd,dmul k hd,p.first,q.first,
      p.second,q.second]
    ring

theorem Jet.exp (p : Jet v u a b) :
    Jet v (fun t => Real.exp (u t)) (Real.exp (u 0) * a)
      (Real.exp (u 0) * (b + a^2)) := by
  have he : d v (fun t => Real.exp (u t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => Real.exp (u t) * d v u t := by
    filter_upwards [near p.smooth] with t h using dexp h
  refine ⟨p.smooth.exp,?_,?_⟩
  · rw [he.eq_of_nhds,p.first]
  · have h := (near p.smooth).self_of_nhds
    rw [dcongr he,dmul h.exp (diff p.smooth v),dexp h,p.first,p.second]
    ring

end Plane

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
