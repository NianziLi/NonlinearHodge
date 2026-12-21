import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Real changes of coordinates for the mixed Higgs equation

In real coordinates write the two horizontal lifts as A and B. In a
complex chart their images differ by multiplication by i. The same
relation for the brackets with a given field V implies the Cauchy–Riemann
identity for the image of V in those two directions. This only uses the
symmetry of the second derivative of the coordinate change.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.RotatedFields

open Filter VectorField NonlinearHodge.PaperGeometry
open scoped Topology ContDiff

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def push (q : D → E) (V : D → D) (y : D) : E := fderiv ℝ q y (V y)

variable {x : D} {q : D → E} {A B V : D → D}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem diff (hq : ContDiffAt ℝ 2 q x) (hv : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (push q V) x :=
  ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply hv

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem derivative (hq : ContDiffAt ℝ 2 q x) (hv : DifferentiableAt ℝ V x) (v : D) :
    fderiv ℝ (push q V) x v = fderiv ℝ q x (fderiv ℝ V x v) +
      fderiv ℝ (fderiv ℝ q) x v (V x) := by
  have hd := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact DFunLike.congr_fun (hd.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem commutator (hq : ContDiffAt ℝ 2 q x)
    (ha : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ V x) :
    fderiv ℝ (push q V) x (A x) = fderiv ℝ (push q A) x (V x) +
      fderiv ℝ q x (lieBracket ℝ A V x) := by
  rw [derivative hq hv, derivative hq ha, (hq.isSymmSndFDerivAt (by simp)).eq (A x) (V x),
    lieBracket_eq, map_sub]
  abel

theorem rotate (hq : ContDiffAt ℝ 2 q x)
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    (hv : DifferentiableAt ℝ V x)
    (r : push q B =ᶠ[𝓝 x] fun y => Complex.I • push q A y)
    (h : fderiv ℝ q x (lieBracket ℝ B V x) =
      Complex.I • fderiv ℝ q x (lieBracket ℝ A V x)) :
    fderiv ℝ (push q V) x (B x) = Complex.I • fderiv ℝ (push q V) x (A x) := by
  have e := DFunLike.congr_fun ((diff hq ha).hasFDerivAt.const_smul Complex.I).fderiv (V x)
  rw [commutator hq hb hv, commutator hq ha hv, r.fderiv_eq, h, smul_add]
  exact congrArg (· + _) e

/-- Local inverse and regularity needed for reading a vector field in a chart. -/
structure Coordinates (q : D → E) (x : D) : Prop where
  smooth : ContDiffAt ℝ 2 q x
  inverse : ∃ p : E → D, p (q x) = x ∧ DifferentiableAt ℝ p (q x) ∧
    q ∘ p =ᶠ[𝓝 (q x)] id

variable {Y Z : E → E}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem Coordinates.surj (c : Coordinates q x) :
    Function.Surjective (fderiv ℝ q x) := by
  obtain ⟨p,e,hp,h⟩ := c.inverse
  have hq : DifferentiableAt ℝ q (p (q x)) := e.symm ▸ c.smooth.differentiableAt (by norm_num)
  have d := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hq hp, e, fderiv_id] at d
  exact fun w => ⟨_, DFunLike.congr_fun d w⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem Coordinates.regular (c : Coordinates q x) (hv : DifferentiableAt ℝ V x)
    (r : push q V =ᶠ[𝓝 x] Y ∘ q) : DifferentiableAt ℝ Y (q x) := by
  obtain ⟨p,e,hp,h⟩ := c.inverse
  have hd : DifferentiableAt ℝ (push q V) (p (q x)) := by rw [e]; exact diff c.smooth hv
  apply (hd.comp _ hp).congr_of_eventuallyEq
  have ht : Tendsto p (𝓝 (q x)) (𝓝 x) := by
    simpa only [e] using hp.continuousAt.tendsto
  filter_upwards [ht.eventually r,h] with y hy hy'
  exact (congrArg Y hy'.symm).trans hy.symm

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem Coordinates.transport (c : Coordinates q x) (hv : DifferentiableAt ℝ V x)
    (r : push q V =ᶠ[𝓝 x] Y ∘ q) (u : D) :
    fderiv ℝ Y (q x) (fderiv ℝ q x u) = fderiv ℝ (push q V) x u := by
  rw [r.fderiv_eq, fderiv_comp _ (c.regular hv r) (c.smooth.differentiableAt (by norm_num))]
  rfl

theorem Coordinates.commute (c : Coordinates q x)
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    (ra : push q A =ᶠ[𝓝 x] Y ∘ q) (rb : push q B =ᶠ[𝓝 x] Z ∘ q)
    (hy : DifferentiableAt ℂ Y (q x)) (hz : DifferentiableAt ℂ Z (q x))
    (h : lieBracket ℝ A B x = 0) :
    lieBracket ℂ Y Z (q x) = 0 := by
  have r₁ : Y (q x) = fderiv ℝ q x (A x) := ra.eq_of_nhds.symm
  have r₂ : Z (q x) = fderiv ℝ q x (B x) := rb.eq_of_nhds.symm
  have ht (v : E) : fderiv ℂ Y (q x) v = fderiv ℝ Y (q x) v :=
    DFunLike.congr_fun (hy.hasFDerivAt.restrictScalars ℝ).fderiv.symm v
  have hu (v : E) : fderiv ℂ Z (q x) v = fderiv ℝ Z (q x) v :=
    DFunLike.congr_fun (hz.hasFDerivAt.restrictScalars ℝ).fderiv.symm v
  change fderiv ℂ Z (q x) (Y (q x)) - fderiv ℂ Y (q x) (Z (q x)) = 0
  rw [ht, hu, r₁, r₂, c.transport hb rb, c.transport ha ra,
    commutator c.smooth ha hb, h, map_zero, add_zero, sub_self]

/-- It suffices to check the two rotation identities on a spanning
set of tangent vectors in the original real coordinates. -/
theorem Coordinates.holomorphic (c : Coordinates q x) (hv : DifferentiableAt ℝ V x)
    (r : push q V =ᶠ[𝓝 x] Y ∘ q)
    (test : ∀ u : D, ∃ v : D,
      fderiv ℝ q x v = Complex.I • fderiv ℝ q x u ∧
      fderiv ℝ (push q V) x v = Complex.I • fderiv ℝ (push q V) x u) :
    DifferentiableAt ℂ Y (q x) := by
  refine differentiableAt_complex_of_real (c.regular hv r) ?_
  intro w
  obtain ⟨u,rfl⟩ := c.surj w
  obtain ⟨v,h₁,h₂⟩ := test u
  rw [← h₁,c.transport hv r,c.transport hv r,h₂]

end NonlinearBKNMorphism.Graphs.RotatedFields
