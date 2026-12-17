import ComplexFiberBundle.Geometry.Mabuchi.BergmanApproximation
import ComplexFiberBundle.Geometry.Mabuchi.BergmanPointwise
import ComplexFiberBundle.Geometry.Mabuchi.BergmanUniformUpper
import ComplexFiberBundle.Geometry.Mabuchi.GaussianDensity
import ComplexFiberBundle.Geometry.Mabuchi.BBLocalKernel

noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ}

open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open Complex (I)

theorem slice_curv_invariant {f : Coord n → ℝ} {x : Coord n}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hx : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : Coord n) :
    curv f x (I • v) (I • w) = curv f x v w := by
  have h := second_derivative_symmetric_of_eventually
    (hd.mono fun _ hy => hy.hasFDerivAt) hx.hasFDerivAt
  have hii (u : Coord n) : I • I • u = -u := by rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [curv_apply,curv_apply,hii,hii,map_neg,map_neg,h (I • w) v,h (I • v) w]
  ring

theorem local_kernel_limit (n : ℕ) : BB.LocalKernelLimit n := by
  intro z r hr φ hc ha ht hd hnn
  obtain ⟨M,hM⟩ := uniform_upper isCompact_Icc hr hc ht
  obtain ⟨C,hC,hg⟩ := gaussian_density n
  let f : StripPoint n → Coord n → ℝ := fun p w => φ (p.1,w)
  let A := fun p : StripPoint n => curv (f p) p.2
  let B := fun R N : ℕ => fun p => logKernel (familyWeight R N φ p) + Real.log C
  let J := fun R : ℕ => fun p => C / (∫ w in disk n R, Real.exp (-(A p w (I • w)) / 2))
  obtain ⟨L,hL⟩ := ht
  have hnh (p : StripPoint n) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r) :
      closedBall z (2*r) ∈ 𝓝 p.2 :=
    mem_of_superset (isOpen_ball.mem_nhds (show p.2 ∈ ball z (2*r) from
      mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hp.2) (by linarith)))) ball_subset_closedBall
  have hf (p : StripPoint n) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r) :
      ∀ y ∈ closedBall z (2*r), DifferentiableAt ℝ (f p) y :=
    fun y hy => (hL p.1 hp.1 y hy).1
  refine ⟨⟨B,J,M + Real.log C,?_,?_,?_,?_⟩⟩
  · intro R hR
    exact familyWeight_approx hr (by exact_mod_cast hR) hc ha (Real.log C)
  · intro R hR
    filter_upwards [hM R (by exact_mod_cast hR)] with N hN p hp
    dsimp [B]
    linarith [hN p hp]
  · intro R hR p hp ho
    have h := familyWeight_kernel_limit hr (R := R) (by exact_mod_cast hR)
      hc hp (hnh p hp) (fun y hy => (hf p hp y hy).differentiableWithinAt) (hd p hp ho) hC
    simpa only [J,B,A,f,neg_div] using h
  · intro p hp ho
    have halt : ∀ v w, A p v w = -A p w v := by
      intro v w
      simp only [A,curv_apply]
      ring
    have hI : ∀ v w, A p (I • v) (I • w) = A p v w :=
      slice_curv_invariant (eventually_of_mem (hnh p hp) (hf p hp)) (hd p hp ho)
    exact hg (A p) halt hI (hnn p hp ho) (fun R => disk n R)
      (monotone_disk_nat n) (fun _ => isBounded_disk _ _)
      (fun _ => (isOpen_disk _ _).measurableSet) (iUnion_disk_nat n)

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end