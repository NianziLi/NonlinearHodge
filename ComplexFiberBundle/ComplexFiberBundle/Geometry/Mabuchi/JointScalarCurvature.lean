import ComplexFiberBundle.Geometry.KahlerFibrations.CscKScalarVariation

noncomputable section
open Set
open scoped ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Take the spatial derivative while retaining joint smoothness. -/
private theorem spatial_joint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ → E → F} {t : ℝ} {x : E}
    (hd : ContDiffAt ℝ ∞ (fun p : ℝ × E => h p.1 p.2) (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => fderiv ℝ (h p.1) p.2) (t,x) := by
  refine ContDiffAt.fderiv (n := ∞) (f := fun p : ℝ × E => h p.1) (g := Prod.snd) ?_
    contDiffAt_snd (by simp)
  exact hd.comp ((t,x),x) (f := fun p : (ℝ × E) × E => (p.1.1,p.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

/-- Scalar curvature is smooth jointly in the real parameter and the
spatial variables. Only the central form is assumed to be Kähler. -/
theorem scalar_joint {n : ℕ} {η : ℝ → Coord n → Bilinear n} {t : ℝ} {x : Coord n}
    {U : Set (Coord n)} (hη : LocalKahler U (η t)) (hx : x ∈ U)
    (hd : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => η p.1 p.2) (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => scalar (η p.1) p.2) (t,x) := by
  let h := fun s => logDens (η s)
  have h₁ := spatial_joint (h := h) (logDens_smoothAt hη hx hd)
  have h₂ := spatial_joint (h := fun s => fderiv ℝ (h s)) h₁
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (η t x) :=
    (local_invertible hη hx).contDiffAt_map_inverse
  unfold scalar traceA
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro ij _
  apply ContDiffAt.mul
  · have ht := (hi.comp (t,x) hd).clm_apply (contDiffAt_const (c := delta ij.1))
    exact contDiffAt_const.mul ((delta ij.2).contDiff.contDiffAt.comp (t,x) ht)
  · let v := realFrame n ij.2
    let w := realFrame n ij.1
    simp_rw [curv_apply]
    have term (u z : Coord n) := (h₂.clm_apply (contDiffAt_const (c := u))).clm_apply
      (contDiffAt_const (c := Complex.I • z))
    exact ((term w v).sub (term v w)).div_const 2

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
