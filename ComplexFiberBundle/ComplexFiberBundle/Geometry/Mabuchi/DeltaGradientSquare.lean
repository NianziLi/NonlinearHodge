import ComplexFiberBundle.Geometry.Mabuchi.DeltaStripHessian
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection WeakGeodesic OrbitMinimum
namespace ComplexFiberBundle.Geometry.Mabuchi.Aubin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open private gradPair iotaGrad metricSymmetric from
  ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

private theorem gradientSquare {A : Bilinear n}
    (ha : ∀ v, A v v = 0)
    (hj : ∀ v w, A (Complex.I • v) (Complex.I • w) = A v w)
    (hp : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v))
    (X w : Coord n) (r s : ℝ) :
    0 ≤ 2 * A w (Complex.I • w) + 2*r * A X (Complex.I • w) +
      2*s * A X (Complex.I • (Complex.I • w)) + (r^2+s^2)/2 * A X (Complex.I • X) := by
  let g := metricOf n A
  have hs (v u) : g v u = g u v := metricSymmetric ha hj v u
  have hi (v u) : g (Complex.I • v) u = -g v (Complex.I • u) := by
    dsimp only [g]
    rw [metricOf_apply,metricOf_apply,hj,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]
  have hj' : g (Complex.I • X) (Complex.I • X) = g X X := by
    rw [hi,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]
  have hz : g X (Complex.I • X) = 0 := by
    dsimp only [g]
    rw [metricOf_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,ha,neg_zero]
  let Z := (2:ℝ) • w + r • X - s • (Complex.I • X)
  have hpos : 0 ≤ g Z Z := by
    by_cases h : Z = 0
    · simp [h]
    exact (hp Z h).le
  have eq : g Z Z = 2 * (2 * g w w + 2*r * g X w + 2*s * g X (Complex.I • w) +
      (r^2+s^2)/2 * g X X) := by
    dsimp only [Z]
    simp only [map_sub,map_add,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,
      hs w X,hs w (Complex.I • X),hj',hi X w,hi X X,hz]
    ring
  rw [eq] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by norm_num : (0:ℝ) < 2)

variable [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Pointwise gradient norm in any holomorphic parametrization. -/
theorem actionInPatch {v : Y → ℝ} (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    gradientAction Ω v v (c.param z) = fderiv ℝ (v ∘ c.param) z (field Ω v c z) := by
  let d := selectedChart n (c.param z)
  have hy : c.param z ∈ chartSet d := selected_mem _
  let g := changeParam c d
  let P := fderiv ℝ g z
  obtain ⟨hgz,hg,he⟩ := transition_data c d hz hy
  have hR : DifferentiableAt ℝ g z := hg.restrictScalars ℝ
  have hI (a : Coord n) : P (Complex.I • a) = Complex.I • P a := by
    have hp : P = (fderiv ℂ g z).restrictScalars ℝ :=
      (hg.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hp]
    exact map_smul (fderiv ℂ g z) _ _
  have hcomp : fderiv ℝ (v ∘ c.param) z = (fderiv ℝ (v ∘ d.param) (g z)).comp P := by
    apply HasFDerivAt.fderiv
    apply ((patchDiff hv d (g z) hgz).hasFDerivAt.comp z hR.hasFDerivAt).congr_of_eventuallyEq
    exact he.mono fun x hx => congrArg v hx
  have ht (a b : Coord n) : Ω c z a b = Ω d (g z) (P a) (P b) :=
    hΩ.2 c d z g hz hgz hg he a b
  have hi : Function.Injective P := by
    intro a b hab
    apply pairInjective (good_in_chart hΩ c hz).2
    apply ContinuousLinearMap.ext
    intro w
    rw [ht a w,ht b w,hab]
  have hs : Function.Surjective P := ontoEnd P.toLinearMap hi
  have hcon (p : Patch n Y) (x) (hx : x ∈ p.dom) :
      Ω p x (field Ω v p x) = dcOne (v ∘ p.param) x :=
    iotaGrad (Ω p) (v ∘ p.param) ((hΩ.1 p).2.2 x hx).2.2.1
  have hw : P (field Ω v c z) = field Ω v d (g z) := by
    apply pairInjective (good_in_chart hΩ d hgz).2
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨a,rfl⟩ := hs w
    rw [← ht,hcon c z hz,hcon d (g z) hgz,dcOne_apply,dcOne_apply,hcomp,
      ContinuousLinearMap.comp_apply,hI]
  change fderiv ℝ (v ∘ d.param) (g z) (field Ω v d (g z)) = _
  rw [hcomp,ContinuousLinearMap.comp_apply,hw]

def stripSpeed (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) (t : ℝ) (y : Y) : ℝ :=
  timePotential (timePotential U) t y -
    (1/2:ℝ) * gradientAction (ρ t) (timePotential U t) (timePotential U t) y

theorem stripSpeed_lower (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (t r s : ℝ) (w : Coord n) :
    (r^2+s^2) * stripSpeed ρ U t (c.param z) ≤
      (r^2+s^2) * timePotential (timePotential U) t (c.param z) +
      2*r * fderiv ℝ (timePotential U t ∘ c.param) z w +
      2*s * fderiv ℝ (timePotential U t ∘ c.param) z (Complex.I • w) +
      2 * ρ t c z w (Complex.I • w) := by
  let X := field (ρ t) (timePotential U t) c z
  have h := ((hρ t).1 c).2.2 z hz
  have hh := gradientSquare h.1 h.2.1 h.2.2.1 X w r s
  have hp (v : Coord n) : ρ t c z X (Complex.I • v) =
      fderiv ℝ (timePotential U t ∘ c.param) z v :=
    DFunLike.congr_fun (gradPair (ρ t c) _ h.2.2.1) v
  rw [hp,hp,hp] at hh
  rw [stripSpeed,actionInPatch (hρ t) (smoothTime hU univ_mem) c hz]
  dsimp only [X] at hh
  linarith only [hh]

end ComplexFiberBundle.Geometry.Mabuchi.Aubin
end
