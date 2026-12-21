module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.Jets
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curvature of the linearized connections

We work in section-centered coordinates. The connection matrix of a
horizontal lift `v ↦ (v, H_v)` is `-jet H`. The Higgs matrix is `+jet θ`.
The curvature of a metric dual connection is the negative adjoint of the
original curvature. This last fact explains the sign change at the end
of the proof of Theorem `thm:hE_harmonic`.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology InnerProduct

namespace NonlinearBKNMorphism.HarmonicMetric

section Equations

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev FieldForm (B E : Type*) := B → FieldCoeff B E
abbrev EndForm (B E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  B → EndCoeff B E

def lin (H : FieldForm B E) : EndForm B E := fun v => jet (H v)

/-- Curvature evaluated on constant base directions, in a product chart. -/
def curvature (H : FieldForm B E) (v w : B) : FieldCoeff B E :=
  (base (H w) v - base (H v) w) + vbracket (H v) (H w)

/-- Pseudocurvature, using the (0,1) lift G and the Higgs field T.
The mixed component uses the argument order (0,1), (1,0). -/
structure HiggsAt (G T : FieldForm B E) (s : B) : Prop where
  integrable : ∀ v w, ∀ᶠ z in 𝓝 (0:E),
    (dbar (G w) v - dbar (G v) w + vbracket (G v) (G w)) (s,z) = 0
  holomorphic : ∀ v w, ∀ᶠ z in 𝓝 (0:E),
    (dbar (T w) v + vbracket (G v) (T w)) (s,z) = 0
  commute : ∀ v w, ∀ᶠ z in 𝓝 (0:E), vbracket (T v) (T w) (s,z) = 0

def matrixCurvature (A : EndForm B E) (v w s : B) (e : E) :=
  derivEnd (A w) v s e - derivEnd (A v) w s e +
  (A v s (A w s e) - A w s (A v s e))

/-- The three components of the square of ∂̄ + A + T. -/
structure LinearHiggsAt (A T : EndForm B E) (s : B) : Prop where
  integrable : ∀ v w e,
    dbarEnd (A w) v s e - dbarEnd (A v) w s e +
      (A v s (A w s e) - A w s (A v s e)) = 0
  holomorphic : ∀ v w e,
    dbarEnd (T w) v s e + (A v s (T w s e) - T w s (A v s e)) = 0
  commute : ∀ v w e, T v s (T w s e) = T w s (T v s e)

variable {H G T : FieldForm B E} {s : B}

omit [NormedAddCommGroup B] [NormedSpace ℂ B] in
lemma vertical_zero {W : FieldCoeff B E} (e : E)
    (h : ∀ᶠ z in 𝓝 (0:E), W (s,z) = 0) :
    fderiv ℝ (fiber W s) 0 e = 0 := by
  have he : fiber W s =ᶠ[𝓝 0] fun _ => (0:E) := h
  rw [he.fderiv_eq]
  simp

lemma derivEnd_neg (A : EndCoeff B E) (v s : B) (e : E) :
    derivEnd (-A) v s e = - derivEnd A v s e := by
  change fderiv ℝ (-(fun t => A t e)) s v = _
  rw [fderiv_neg]
  rfl

lemma dbarEnd_neg (A : EndCoeff B E) (v s : B) (e : E) :
    dbarEnd (-A) v s e = - dbarEnd A v s e := by
  simp only [dbarEnd, derivEnd_neg, smul_neg, ← neg_add]

/-- Linearization along a flat section. -/
theorem flat_linearization (hH : ∀ v, Regular (H v) s)
    (hz : ∀ v, H v (s,0) = 0)
    (hF : ∀ v w, ∀ᶠ z in 𝓝 (0:E), curvature H v w (s,z) = 0) (v w : B) (e : E) :
    matrixCurvature (-lin H) v w s e = 0 := by
  have d := vertical_zero (s := s) (W := curvature H v w) e (hF v w)
  change fderiv ℝ (fiber (base (H w) v) s - fiber (base (H v) w) s +
    fiber (vbracket (H v) (H w)) s) 0 e = 0 at d
  have hv := diff_base (hH w) v
  have hw := diff_base (hH v) w
  rw [fderiv_add (hv.sub hw) (diff_bracket (hH v) (hH w)), fderiv_sub hv hw,
    add_apply, sub_apply, vertical_base (hH w), vertical_base (hH v),
    vertical_bracket (hH v) (hH w) (hz v) (hz w)] at d
  simp only [matrixCurvature, Pi.neg_apply, derivEnd_neg, neg_apply, map_neg, neg_neg, lin]
  refine Eq.trans ?_ (congrArg Neg.neg d |>.trans neg_zero)
  abel

/-- Linearization along a Higgs section in an arbitrary smooth frame
on the base, using fiberwise holomorphic coordinates. -/
theorem higgs_linearization (hG : ∀ v, Regular (G v) s) (hT : ∀ v, Regular (T v) s)
    (hg : ∀ v, G v (s,0) = 0) (ht : ∀ v, T v (s,0) = 0)
    (h : HiggsAt G T s) :
    LinearHiggsAt (-lin G) (lin T) s := by
  constructor
  · intro v w e
    have d := vertical_zero (s := s)
      (W := dbar (G w) v - dbar (G v) w + vbracket (G v) (G w)) e (h.integrable v w)
    change fderiv ℝ (fiber (dbar (G w) v) s - fiber (dbar (G v) w) s +
      fiber (vbracket (G v) (G w)) s) 0 e = 0 at d
    have hv := diff_dbar (hG w) v
    have hw := diff_dbar (hG v) w
    rw [fderiv_add (hv.sub hw) (diff_bracket (hG v) (hG w)), fderiv_sub hv hw,
      add_apply, sub_apply, vertical_dbar (hG w), vertical_dbar (hG v),
      vertical_bracket (hG v) (hG w) (hg v) (hg w)] at d
    simp only [Pi.neg_apply, dbarEnd_neg, neg_apply, map_neg, neg_neg, lin]
    refine Eq.trans ?_ (congrArg Neg.neg d |>.trans neg_zero)
    abel
  · intro v w e
    have d := vertical_zero (s := s)
      (W := dbar (T w) v + vbracket (G v) (T w)) e (h.holomorphic v w)
    change fderiv ℝ (fiber (dbar (T w) v) s +
      fiber (vbracket (G v) (T w)) s) 0 e = 0 at d
    rw [fderiv_add (diff_dbar (hT w) v) (diff_bracket (hG v) (hT w)),
      add_apply, vertical_dbar (hT w), vertical_bracket (hG v) (hT w) (hg v) (ht w)] at d
    simp only [Pi.neg_apply, neg_apply, map_neg, lin]
    refine Eq.trans ?_ d
    abel
  · intro v w e
    have d := vertical_zero (s := s) (W := vbracket (T w) (T v)) e (h.commute w v)
    rw [vertical_bracket (hT w) (hT v) (ht w) (ht v)] at d
    exact sub_eq_zero.mp d

end Equations

section MetricDual

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A D : EndForm B E} {s : B}

lemma dual_deriv (hd : ∀ᶠ t in 𝓝 s, ∀ w, D w t = -(A w t)†)
    (hA : ∀ v e, DifferentiableAt ℝ (fun t => A v t e) s)
    (hD : ∀ v e, DifferentiableAt ℝ (fun t => D v t e) s)
    (v w : B) (e f : E) :
    inner ℂ (derivEnd (D w) v s e) f = -inner ℂ e (derivEnd (A w) v s f) := by
  have h : (fun t => inner ℂ (D w t e) f) =ᶠ[𝓝 s] -(fun t => inner ℂ e (A w t f)) := by
    filter_upwards [hd] with t ht
    simp only [ht w, neg_apply, inner_neg_left, adjoint_inner_left, Pi.neg_apply]
  have h0 := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_neg, neg_apply, fderiv_inner_apply ℂ (hD w e) (differentiableAt_const f),
    fderiv_inner_apply ℂ (differentiableAt_const e) (hA w f)] at h0
  simpa [derivEnd] using h0

/-- The two connections have opposite adjoint curvatures. -/
theorem dual_curvature (hd : ∀ᶠ t in 𝓝 s, ∀ w, D w t = -(A w t)†)
    (hA : ∀ v e, DifferentiableAt ℝ (fun t => A v t e) s)
    (hD : ∀ v e, DifferentiableAt ℝ (fun t => D v t e) s)
    (v w : B) (e f : E) :
    inner ℂ (matrixCurvature D v w s e) f =
      -inner ℂ e (matrixCurvature A v w s f) := by
  simp only [matrixCurvature, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    dual_deriv hd hA hD, hd.self_of_nhds, neg_apply, inner_neg_left, adjoint_inner_left]
  abel

theorem dual_flat (hd : ∀ᶠ t in 𝓝 s, ∀ w, D w t = -(A w t)†)
    (hA : ∀ v e, DifferentiableAt ℝ (fun t => A v t e) s)
    (hD : ∀ v e, DifferentiableAt ℝ (fun t => D v t e) s)
    (hF : ∀ v w e, matrixCurvature A v w s e = 0) (v w : B) (e : E) :
    matrixCurvature D v w s e = 0 := by
  apply ext_inner_right ℂ
  intro f
  rw [dual_curvature hd hA hD, hF]
  simp

end MetricDual

end NonlinearBKNMorphism.HarmonicMetric
