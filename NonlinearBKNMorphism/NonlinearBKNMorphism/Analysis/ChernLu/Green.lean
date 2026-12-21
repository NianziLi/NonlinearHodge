module
public import NonlinearBKNMorphism.Analysis.ChernLu.Relative
import all NonlinearBKNMorphism.Analysis.ChernLu.Bochner
import all NonlinearBKNMorphism.Analysis.ChernLu.Relative
import all NonlinearBKNMorphism.Analysis.Schwarz.Relative
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrated relative Bochner formula and the extension defect

The Green formulas below are the inputs of the compact Hermitian
calculation. The mixed traces, the signed curvature term and the estimates
are computed from the connection coefficients in the local frames.
-/
public noncomputable section

open Filter Complex MeasureTheory
open scoped Topology

namespace NonlinearBKNMorphism.ChernLu.Frame

variable {E V T M ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [TopologicalSpace M] [ChartedSpace E M]
  {B : M → Module.Basis ι ℂ E} {v : M → ι → V} {p : M}
  (s : Frame B v p T)

def dx (i : ι) := cov (s.P i + s.C i) (B p i)
def dy (i : ι) := cov (s.Q i + s.D i) (I • B p i)

/-- The squared (1,0) derivative, without assuming that α is holomorphic. -/
def primeNorm : ℝ :=
  let x := chartAt E p p
  ∑ i, ‖(2 : ℝ)⁻¹ • (s.dx i s.a x - I • s.dy i s.a x)‖ ^ 2

/-- The squared (0,1) derivative. -/
def barNorm : ℝ :=
  let x := chartAt E p p
  ∑ i, ‖(2 : ℝ)⁻¹ • (s.dx i s.a x + I • s.dy i s.a x)‖ ^ 2

/-- Negative traces of Dbar D' and D' Dbar, paired with the section.
The coordinate fields are constant throughout each differentiation. -/
def primeTrace : ℝ :=
  let x := chartAt E p p
  ∑ i, -(inner ℂ (s.dx i (s.dx i s.a) x + s.dy i (s.dy i s.a) x -
    I • s.dx i (s.dy i s.a) x + I • s.dy i (s.dx i s.a) x) (s.a x)).re / 4

def barTrace : ℝ :=
  let x := chartAt E p p
  ∑ i, -(inner ℂ (s.dx i (s.dx i s.a) x + s.dy i (s.dy i s.a) x +
    I • s.dx i (s.dy i s.a) x - I • s.dy i (s.dx i s.a) x) (s.a x)).re / 4

/-- The commutator term is computed pointwise and is independent of
compactness and the first-order Green formulas. -/
theorem trace_difference (h : ContDiffAt ℝ 2 s.a (chartAt E p p)) :
    s.barTrace - s.primeTrace = (1/2 : ℝ) * s.total := by
  unfold barTrace primeTrace total
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cov_commutator h ((s.hP i).add (s.hC i)) ((s.hQ i).add (s.hD i))]
  simp only [dx, dy, neg_smul, smul_sub, inner_add_left, inner_sub_left, inner_neg_left,
    add_re, sub_re, neg_re]
  ring

variable [MeasurableSpace M] (μ : Measure M) (t : ∀ p, Frame B v p T)

/-- The two individual Green formulas in local unitary frames.
Here τ and τbar are the real torsion pairings with the section. In the
Kähler case both vanish. No relation between the two traces is assumed. -/
structure Green (τ τbar : M → ℝ) : Prop where
  prime : (∫ p, (t p).primeNorm ∂μ) =
    (∫ p, (t p).primeTrace ∂μ) - ∫ p, τ p ∂μ
  bar : (∫ p, (t p).barNorm ∂μ) =
    (∫ p, (t p).barTrace ∂μ) - ∫ p, τbar p ∂μ
  intPrime : Integrable (fun p => (t p).primeTrace) μ
  intBar : Integrable (fun p => (t p).barTrace) μ
  intTau : Integrable τ μ
  intTauBar : Integrable τbar μ

/-- Integrated identity of Proposition 3.14. The equality identifying
the squared defect with the (0,1) derivative is used at each point.
The unsquared identity in holomorphic coordinates is extension_defect. -/
theorem integrated {τ τbar : M → ℝ} (hG : Green μ t τ τbar)
    (ha : ∀ p, ContDiffAt ℝ 2 (t p).a (chartAt E p p))
    (defect : M → ℝ) (he : ∀ p, defect p = (t p).barNorm) :
    (∫ p, defect p ∂μ) = (∫ p, (t p).primeNorm ∂μ) +
      (1/2 : ℝ) * (∫ p, (t p).total ∂μ) + ∫ p, (τ p - τbar p) ∂μ := by
  have h : (∫ p, (t p).barTrace ∂μ) - (∫ p, (t p).primeTrace ∂μ) =
      (1/2 : ℝ) * (∫ p, (t p).total ∂μ) := by
    rw [← integral_sub hG.intBar hG.intPrime, ← integral_const_mul]
    exact integral_congr_ae <| Eventually.of_forall fun p => (t p).trace_difference (ha p)
  rw [show defect = _ from funext he, hG.bar, hG.prime, integral_sub hG.intTau hG.intTauBar]
  linarith

/-- Seminegativity of the vertical curvature tested on the full tangent
space of the target. Here G is the connection of the vertical bundle. -/
def GriffithsNonpositive : Prop :=
  ∀ r : T, ∀ w : V, 0 ≤ signedPair s.G (s.u (chartAt E p p)) r (I • r) w

omit [MeasurableSpace M] in
theorem target_nonneg (h : s.GriffithsNonpositive)
    (hu : DifferentiableAt ℂ s.u (chartAt E p p)) : 0 ≤ s.target := by
  unfold target
  simp only [hu.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', map_smul]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _

theorem extension_defect_gap (hG : Green μ t 0 0)
    (ha : ∀ p, ContDiffAt ℝ 2 (t p).a (chartAt E p p))
    (defect : M → ℝ) (he : ∀ p, defect p = (t p).barNorm)
    {c : ℝ} (hb : ∀ p, c * Schwarz.energy v p ≤ (t p).base)
    (hcurv : ∀ p, (t p).GriffithsNonpositive)
    (hu : ∀ p, DifferentiableAt ℂ (t p).u (chartAt E p p))
    (hi : Integrable (Schwarz.energy v) μ)
    (ht : Integrable (fun p => (t p).total) μ) :
    (∫ p, (t p).primeNorm ∂μ) + (c/2) * (∫ p, Schwarz.energy v p ∂μ)
      ≤ ∫ p, defect p ∂μ := by
  have h := integral_mono (hi.const_mul c) ht (fun p => show c * Schwarz.energy v p ≤ _ by
    rw [tensor_expansion]
    exact (hb p).trans (le_add_of_nonneg_right ((t p).target_nonneg (hcurv p) (hu p))))
  rw [integral_const_mul] at h
  rw [integrated μ t hG ha defect he]
  simp only [Pi.zero_apply, sub_self, integral_zero, add_zero]
  linarith

theorem horizontal_of_zero_defect [OpensMeasurableSpace M] [μ.IsOpenPosMeasure]
    (hG : Green μ t 0 0) (ha : ∀ p, ContDiffAt ℝ 2 (t p).a (chartAt E p p))
    (he : ∀ p, (t p).barNorm = 0)
    {c : ℝ} (hc : 0 < c) (hb : ∀ p, c * Schwarz.energy v p ≤ (t p).base)
    (hcurv : ∀ p, (t p).GriffithsNonpositive)
    (hu : ∀ p, DifferentiableAt ℂ (t p).u (chartAt E p p))
    (hi : Integrable (Schwarz.energy v) μ)
    (ht : Integrable (fun p => (t p).total) μ)
    (hcont : Continuous (Schwarz.energy v)) : ∀ p i, v p i = 0 := by
  have gap := extension_defect_gap μ t hG ha (fun _ => 0) (fun p => (he p).symm)
    hb hcurv hu hi ht
  rw [integral_zero] at gap
  have hprime : 0 ≤ ∫ p, (t p).primeNorm ∂μ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro p
  apply (Schwarz.energy_zero v p).mp
  by_contra hn
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hcont hi (Schwarz.energy_nonneg v) hn
  linarith [mul_pos (half_pos hc) hpos]

end NonlinearBKNMorphism.ChernLu.Frame
