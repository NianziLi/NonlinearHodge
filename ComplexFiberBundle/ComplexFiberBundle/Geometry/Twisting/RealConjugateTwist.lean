import ComplexFiberBundle.Geometry.Twisting.RealLiftCorrection

/-!
Li–Sheng, arXiv:2602.13838v3, Lemma 6.23 (lem:barJ_real),
Joint moduli spaces of stable Higgs bundles, line 2730.

We use the complexified real tangent fibers, conjugation and complex-linear
extension from Lemma 6.1. The three integrable complex structures live on
the same smooth manifold and satisfy J_C = J_A J_B.

This proves the tangent identity used in the Dolbeault comparison.
The parent Theorem 1.16 (= 6.32) still requires the geometry of arbitrary
curve families, the moduli spaces and the nonabelian Hodge comparison.
-/

noncomputable section

namespace NzLean.VariationNonabelianHodgeStructure.Lemma623

open NzLean.VariationNonabelianHodgeStructure.Lemma61
open scoped Manifold ContDiff

/-- The quaternionic sign follows from the three complex-structure
squares and the prescribed order of composition. -/
private lemma negBA {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B C : V →ₗ[ℝ] V)
    (sqA : ∀ u, A (A u) = -u)
    (sqB : ∀ u, B (B u) = -u)
    (sqC : ∀ u, C (C u) = -u)
    (hC : ∀ u, C u = A (B u)) (w : V) :
    -(B (A w)) = C w := by
  have hCB : A w = -(C (B w)) := by
    rw [hC (B w), sqB w, map_neg, neg_neg]
  have hCA : A (B (A w)) = B w := by
    rw [← hC (A w), hCB, map_neg, sqC (B w), neg_neg]
  rw [hC w, ← hCA, sqA (B (A w))]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- The paper's (1,0)-part is the graph of half the real vector.
The codomain is the actual +i eigenspace of the complexified J_B. -/
def part10 (B : ComplexStructure I Y) (y : Y) (v : TangentSpace I y) :
    HolTangent B y :=
  graph (B.J y) (B.square y) ((2 : ℝ)⁻¹ • v)

/-- Real and imaginary coordinates of (v - i J_B v)/2. -/
lemma part10_parts (B : ComplexStructure I Y) (y : Y)
    (v : TangentSpace I y) :
    (part10 B y v).val =
      parts ((2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • (-(B.J y v))) := by
  apply complexified_ext
  · rfl
  · change -(B.J y ((2 : ℝ)⁻¹ • v)) = (2 : ℝ)⁻¹ • (-(B.J y v))
    rw [map_smul, smul_neg]

/-- Lemma 6.23. Equality of real tangent vectors under J_A is equivalent
 to equality of their B-holomorphic parts after conjugation and J_A. -/
theorem barJReal (A B C : ComplexStructure I Y)
    (hC : ∀ (p : Y) (u : TangentSpace I p),
      C.J p u = A.J p (B.J p u))
    (y : Y) (v w : TangentSpace I y) :
    v = A.J y w ↔
      (part10 B y v).val =
        complexify (A.J y) (bar (part10 B y w).val) := by
  -- Conjugation reverses the imaginary component. Applying J_A gives
  -- the two components J_A w / 2 and J_C w / 2.
  have hbar : complexify (A.J y) (bar (part10 B y w).val) =
      parts ((2 : ℝ)⁻¹ • A.J y w) ((2 : ℝ)⁻¹ • C.J y w) := by
    rw [part10_parts B y w]
    apply complexified_ext
    · change A.J y ((2 : ℝ)⁻¹ • w) = (2 : ℝ)⁻¹ • A.J y w
      exact map_smul (A.J y) ((2 : ℝ)⁻¹) w
    · change A.J y (-((2 : ℝ)⁻¹ • (-(B.J y w)))) =
        (2 : ℝ)⁻¹ • C.J y w
      rw [smul_neg, neg_neg, map_smul, hC y w]
  rw [hbar, part10_parts B y v]
  constructor
  · intro hv
    -- The real equation implies the imaginary equation by -J_B J_A = J_C.
    have hBA := negBA (A.J y) (B.J y) (C.J y)
      (A.square y) (B.square y) (C.square y) (hC y) w
    rw [hv, hBA]
  · intro he
    -- Taking real parts and cancelling the factor 1/2 recovers v = J_A w.
    have hr : (2 : ℝ)⁻¹ • v = (2 : ℝ)⁻¹ • A.J y w :=
      congrArg realPart he
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    simpa only [smul_inv_smul₀ htwo] using
      congrArg (fun z : TangentSpace I y => (2 : ℝ) • z) hr

end NzLean.VariationNonabelianHodgeStructure.Lemma623

end
