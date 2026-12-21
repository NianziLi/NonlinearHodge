import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalVectorApprox
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberLocalSmoothing

/-! # The curl of a smoothed Beltrami field

The scalar curl in a fixed frame is a constant real-linear map of the
full derivative. It therefore commutes with local smoothing on the
region reached by the kernel.
-/

noncomputable section
open Complex Set Metric Filter ContinuousLinearMap MeasureTheory
open scoped ContDiff Topology
open NzLean.HolomorphicConnections.FiberHomotopy
open NzLean.HolomorphicConnections.FiberSmoothing

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m k : ℕ} {A : Field n m} {x : TotalModel n m}
    {h D a b R : ℝ} {U K : Set (TotalModel n m)}
    {μ : Measure (TotalModel n m)}
    {κ χ : TotalModel n m → ℝ}

abbrev First (n m : ℕ) := TotalModel n m →L[ℝ] EndR m

def traceAt (l : Fin m) (p : TotalModel n m) (j : Fin m) :
    First n m →L[ℝ] ℂ :=
  (evalC l).comp ((ContinuousLinearMap.apply ℝ (Coord m) (axis j)).comp
    (ContinuousLinearMap.apply ℝ (EndR m) p))

private def combine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g p q : F →L[ℝ] ℂ) : F →L[ℝ] ℂ :=
  ((2:ℂ)⁻¹ * I) • ((f - I • g) - (p - I • q))

def curlSymbol (n : ℕ) (l i j : Fin m) : First n m →L[ℝ] ℂ :=
  combine (F := First n m) (traceAt l ((0,standard m (axis i)):TotalModel n m) j)
    (traceAt l ((0,axis i):TotalModel n m) j)
    (traceAt l ((0,standard m (axis j)):TotalModel n m) i)
    (traceAt l ((0,axis j):TotalModel n m) i)

theorem curl_symbol_eq (ha : DifferentiableAt ℝ A x) (l i j : Fin m) :
    curl (box n m) (entry A l) i j x = curlSymbol n l i j (fderiv ℝ A x) := by
  rw [curl_entry ha]
  rfl

theorem curl_regularized (hm : LocalSmoothing μ κ χ h D k K U) (ho : IsOpen U)
    (hK : K ⊆ U) (ha : ContDiffOn ℝ ∞ A U) (hx : closedBall x (k*h) ⊆ K)
    (l i j : Fin m) :
    curl (box n m) (entry (localS μ κ χ k A) l) i j x =
      localS μ κ χ k (curl (box n m) (entry A l) i j) x := by
  have hs := hm.smooth A ha
  rw [curl_symbol_eq (hs.differentiable (by simp) x),hm.deriv A ha x hx]
  have h' : ContDiffOn ℝ ∞ (fderiv ℝ A) U := ha.fderiv_of_isOpen ho (by simp)
  change (curlSymbol n l i j ∘ localS μ κ χ k (fderiv ℝ A)) x = _
  rw [← hm.post _ _ h']
  exact hm.localizes _ _ x (fun y hy =>
    (curl_symbol_eq ((ha.contDiffAt (ho.mem_nhds (hK (hx hy)))).differentiableAt
      (by simp)) l i j).symm)

theorem local_ball {E : Type} [NormedAddCommGroup E] {x : E} {g : ℝ}
    (hg : b+g < R) (hx : ‖x‖ ≤ b) : closedBall x g ⊆ closedBall 0 R := by
  intro y hy
  rw [mem_closedBall] at hy ⊢
  have he := dist_triangle y x 0
  rw [dist_zero_right] at he ⊢
  rw [dist_zero_right] at he
  linarith

/-- The cost of keeping the same derivative order or gaining one. -/
def smoothingCost (h D : ℝ) (k : ℕ) := 1 + 2^k + 2^k * (D/h)

theorem cost_nonneg (hh : 0 < h) (hD : 0 ≤ D) (k : ℕ) : 0 ≤ smoothingCost h D k := by
  unfold smoothingCost
  positivity

theorem smooth_more {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} {j : ℕ} {M : ℝ} (hh : 0 < h) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (he : SmoothBounds h D k f g x)
    (hb : ∀ y ∈ closedBall x (k*h), JetAt j M f y) :
    JetAt (j+1) (smoothingCost h D k * M) g x := by
  intro i hi
  cases i with
  | zero =>
    refine (he.same 0 M hM (fun y hy => hb y hy 0 (Nat.zero_le _))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM
  | succ i =>
    refine (he.gain i M hM (fun y hy => hb y hy i (Nat.le_of_succ_le_succ hi))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hM

theorem curl_regularized_bound
    (hm : LocalSmoothing μ κ χ h D k (closedBall 0 R) U) (ho : IsOpen U)
    (hK : closedBall 0 R ⊆ U) (ha : ContDiffOn ℝ ∞ A U)
    (hh : 0 < h) (hD : 0 ≤ D) (hg : b + k*h < R)
    (ha₀ : 0 ≤ a) (hb : ∀ y ∈ closedBall (0:TotalModel n m) R,
      JetAt 1 a A y ∧ Compatible (standard m) A y)
    (l i j : Fin m) (hx : ‖x‖ ≤ b) :
    Jet 1 (smoothingCost h D k * (2*a*a))
      (curl (box n m) (entry (localS μ κ χ k A) l) i j) x := by
  let G := curl (box n m) (entry A l) i j
  have sb := hm.estimates G (curl_smooth ho ha l i j) x (local_ball hg hx)
  have hm' (y : TotalModel n m) (hy : y ∈ closedBall x (k*h)) : JetAt 0 (2*a*a) G y := by
    have hK' := local_ball hg hx hy
    obtain ⟨hJ,hc⟩ := hb y hK'
    have h₀ : ‖A y‖ ≤ a := by simpa only [norm_iteratedFDeriv_zero] using hJ 0 (by decide)
    have h₁ : ‖fderiv ℝ A y‖ ≤ a := by simpa only [norm_iteratedFDeriv_one] using hJ 1 le_rfl
    have hs := (ha.contDiffAt (ho.mem_nhds (hK hK'))).differentiableAt (by simp)
    intro d hd
    rw [Nat.eq_zero_of_le_zero hd,norm_iteratedFDeriv_zero]
    exact (curl_entry_bound hs hc l i j).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left h₁ zero_le_two) h₀ (norm_nonneg _) (by positivity))
  have h' : Jet 1 (smoothingCost h D k * (2*a*a)) (localS μ κ χ k G) x :=
    smooth_more hh hD (by positivity) sb hm'
  apply h'.congr
  have hx' : ‖x‖ + k*h < R := by linarith
  filter_upwards [(continuous_norm.add continuous_const).continuousAt.eventually
    (gt_mem_nhds hx')] with y hy
  exact (curl_regularized hm ho hK ha
    (local_ball (show ‖y‖ + k*h < R from hy) le_rfl) l i j).symm


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
