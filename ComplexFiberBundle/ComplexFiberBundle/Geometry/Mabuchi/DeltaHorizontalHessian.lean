import ComplexFiberBundle.Geometry.Mabuchi.DeltaLocalDirections
import ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKCurvatureVariation
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private space_time from ComplexFiberBundle.Geometry.KahlerFibrations.CscKCurvatureVariation

variable {n : ℕ} {t : ℝ} {x : Coord n}
  {f : ℝ → Coord n → ℝ} {W Z : ℝ → Coord n → Coord n}

private theorem mixed_velocity
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x)) :
    let v := fun y => deriv (fun s => f s y) t
    DifferentiableAt ℝ v x ∧
      HasDerivAt (fun s => fderiv ℝ (f s) x) (fderiv ℝ v x) t := by
  intro v
  let H := fun p : ℝ × Coord n => f p.1 p.2
  let e : ℝ × Coord n := (1,0)
  have ht (y : Coord n) : HasDerivAt (fun s : ℝ => (s,y)) e t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have h₁ := (hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
  have hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => f s y) (fderiv ℝ H (t,y) e) t := by
    filter_upwards [(hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt.eventually h₁] with y hy
    exact (hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (ht y)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ H) (t,x) := hf.fderiv_right (by simp)
  have hs := (hd.differentiableAt (by simp)).comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  exact ⟨(hs.clm_apply (differentiableAt_const e)).congr_of_eventuallyEq
    (hv.mono fun _ h => h.deriv),space_time (h := f) (hf.of_le (by simp))
    (hv.mono fun _ h => h.differentiableAt.hasDerivAt)⟩

/-- The second material and rotated derivatives have a first-order drift.
Adding its opposite leaves exactly the horizontal complex Hessian. -/
theorem horizontal_hessian
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x))
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hZ : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => Z p.1 p.2) (t,x))
    (he : Z t x = J n (W t x)) :
    locD W (locD W f) t x + locZ Z (locZ Z f) t x +
      fderiv ℝ (f t) x (deriv (fun s => W s x) t -
        fderiv ℝ (W t) x (W t x) - fderiv ℝ (Z t) x (Z t x)) =
      deriv (deriv (fun s => f s x)) t -
      2 * fderiv ℝ (fun y => deriv (fun s => f s y) t) x (W t x) +
      2 * curv (f t) x (W t x) (J n (W t x)) := by
  have ht : ContDiffAt ℝ ∞ (fun s => f s x) t :=
    hf.comp t (f := fun s => (s,x)) (contDiffAt_id.prodMk contDiffAt_const)
  have hx : ContDiffAt ℝ ∞ (f t) x :=
    hf.comp x (f := fun y => (t,y)) (contDiffAt_const.prodMk contDiffAt_id)
  have hw : DifferentiableAt ℝ (fun s => W s x) t :=
    (hW.differentiableAt (by simp)).comp t (f := fun s => (s,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have dw := (hW.differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  have dz := (hZ.differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  have hw' : DifferentiableAt ℝ (W t) x := dw.differentiableAt
  have hz' : DifferentiableAt ℝ (Z t) x := dz.differentiableAt
  have h₂ : ContDiffAt ℝ ∞ (deriv (fun s => f s x)) t :=
    (ht.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hd := ((hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hv,hm⟩ := mixed_velocity (f := f) hf
  have h₁ := (h₂.differentiableAt (by simp)).hasDerivAt.sub (hm.clm_apply hw.hasDerivAt)
  have h₃ := hv.hasFDerivAt.sub (hd.clm_apply hw'.hasFDerivAt)
  have h₄ := hd.clm_apply hz'.hasFDerivAt
  simp only [Pi.sub_def] at h₁ h₃
  unfold locD locZ
  rw [h₁.deriv,h₃.fderiv,h₄.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
    sub_apply,map_sub,he,J_apply,curv_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  ring

theorem horizontal_hessian_fixed {g : Coord n → ℝ}
    (hg : ContDiffAt ℝ ∞ g x)
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hZ : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => Z p.1 p.2) (t,x))
    (he : Z t x = J n (W t x)) :
    locD W (locD W (fun _ => g)) t x + locZ Z (locZ Z (fun _ => g)) t x +
      fderiv ℝ g x (deriv (fun s => W s x) t -
        fderiv ℝ (W t) x (W t x) - fderiv ℝ (Z t) x (Z t x)) =
      2 * curv g x (W t x) (J n (W t x)) := by
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => g p.2) (t,x) :=
    hg.comp (t,x) contDiffAt_snd
  simpa using horizontal_hessian (f := fun _ => g) h hW hZ he

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open IntegralTransport PotentialConnection
open private gradPair from ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

/-- At a point where W is half the gradient of the velocity, the two
horizontal derivatives of the potential recover the material derivative
of the velocity minus the reference Kähler term. -/
theorem horizontal_potential (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hform : ∀ s (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ s c z a b = Ω c z a b + ddc (U s) c z a b)
    (c : Patch n Y) (hx : x ∈ c.dom)
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hZ : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => Z p.1 p.2) (t,x))
    (hw : W t x = (1/2:ℝ) • field (ρ t) (timePotential U t) c x)
    (he : Z t x = J n (W t x)) :
    let f := fun s => U s ∘ c.param
    locD W (locD W f) t x + locZ Z (locZ Z f) t x +
      fderiv ℝ (f t) x (deriv (fun s => W s x) t -
        fderiv ℝ (W t) x (W t x) - fderiv ℝ (Z t) x (Z t x)) =
      locD W (fun s => timePotential U s ∘ c.param) t x -
        2 * Ω c x (W t x) (J n (W t x)) := by
  intro f
  have hf : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 p.2) (t,x) :=
    (hU c).contDiffAt (prod_mem_nhds univ_mem (c.openDom.mem_nhds hx))
  let v := timePotential U t ∘ c.param
  have hp : ρ t c x (field (ρ t) (timePotential U t) c x) (J n (W t x)) =
      fderiv ℝ v x (W t x) :=
    DFunLike.congr_fun (gradPair (ρ t c) v (((hρ t).1 c).2.2 x hx).2.2.1) (W t x)
  have h : ρ t c x (W t x) (J n (W t x)) = (1/2:ℝ) * fderiv ℝ v x (W t x) := by
    refine (congrArg (fun a => ρ t c x a (J n (W t x))) hw).trans ?_
    rw [map_smul,smul_apply,smul_eq_mul,hp]
  rw [hform t c x hx] at h
  rw [horizontal_hessian (f := f) hf hW hZ he,curv_apply]
  change deriv (deriv (fun s => U s (c.param x))) t - 2 * fderiv ℝ v x (W t x) +
      2 * ddc (U t) c x (W t x) (J n (W t x)) =
    deriv (deriv (fun s => U s (c.param x))) t - fderiv ℝ v x (W t x) -
      2 * Ω c x (W t x) (J n (W t x))
  linarith only [h]


end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
