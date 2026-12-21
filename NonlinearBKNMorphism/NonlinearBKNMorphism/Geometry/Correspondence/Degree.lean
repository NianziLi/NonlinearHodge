import NonlinearBKNMorphism.Geometry.Correspondence.Conjugate
import NonlinearBKNMorphism.Geometry.Correspondence.Integral
import NonlinearBKNMorphism.Geometry.Coupling.Horizontal

/-!
# The combined degree and the normal identities

Local unitary frames need not vary continuously. The regularity conditions
below are on the invariant scalar traces. The inputs for the first
identity use the horizontal evaluation of minimal coupling. The inputs
for the second one use the two directional derivatives of the comoment
one-form and the vanishing of its integrated exterior derivative.
-/
noncomputable section
namespace NonlinearBKNMorphism

open MeasureTheory Coupling

/-- The ambient two-form on the total tangent space, restricted to one
horizontal pair and the vertical space. -/
structure LiftPair (E T : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup T] [Module ℝ T] where
  V : T
  W : T
  ι : E →ₗ[ℝ] T
  ω : T →ₗ[ℝ] T →ₗ[ℝ] ℝ
  alt : ω.IsAlt
  res : ∀ x y, ω (ι x) (ι y) = (inner ℂ x y).im
  left : ∀ x, ω V (ι x) = 0
  right : ∀ x, ω W (ι x) = 0

/-- Evaluation of the pulled back form on the chosen real pair. -/
def LiftPair.pull {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup T] [Module ℝ T] (R : LiftPair E T) (p q : E) : ℝ :=
  R.ω (R.V + R.ι (p + q)) (R.W + R.ι (Complex.I • (p - q)))

namespace Frame

variable {S : Type*} {n : ℕ} {E L T : S → Type*}
    [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    [∀ s, AddCommGroup (T s)] [∀ s, Module ℝ (T s)]
    (C : (s : S) → Fin n → Components (E s))
    (F : (s : S) → Submodule ℂ (E s)) [∀ s, (F s).HasOrthogonalProjection]
    (d : (s : S) → Fin n → Direction (E s) (L s))
    (R : (s : S) → Fin n → LiftPair (E s) (T s))
    (ζ : S → Fin n → ℝ)

def normal (s : S) (i : Fin n) := (C s i).normal (F s)

/-- Definition 5.22 in a unitary frame, before division by the dimension. -/
def density (s : S) : ℝ :=
  ∑ i, ((R s i).pull (C s i).p (C s i).q - ζ s i + (C s i).correction (F s))

def anomaly (s : S) : ℝ := ∑ i, ((C s i).proj (F s)).pairing

def divergence (s : S) : ℝ := ∑ i, (d s i).dAlpha (C s i).p (C s i).q

/-- The evaluation and bracket hypotheses used in both normal identities. -/
structure Compatible : Prop where
  theta : ∀ s i, (C s i).t = (d s i).ev (d s i).theta
  thetaBar : ∀ s i, (C s i).b = (d s i).ev (d s i).thetaBar
  preserves : ∀ s i, (d s i).Preserves
  pseudo : ∀ s i, (d s i).pseudoDouble = 0

/-- Minimal coupling on the horizontal pair, with ζ kept explicit. -/
def Minimal : Prop := ∀ s i, (R s i).ω (R s i).V (R s i).W =
  -(d s i).μ (diag ⁅(d s i).A, (d s i).B⁆) + ζ s i

theorem harmonic_difference (h : Compatible C d) (m : Minimal d R ζ)
    (flat : ∀ s i, (d s i).curvature = 0) (s : S) :
    prime (normal C F) s - doublePrime (normal C F) s = density C F R ζ s := by
  unfold prime doublePrime density
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold normal
  rw [Components.normal_difference]
  apply congrArg (· + _)
  exact harmonic_identity _ _ _ _ _ _ _ (d s i) (h.theta s i) (h.thetaBar s i)
    (horizontal_identity _ _ _ _ _ _ (R s i).alt (R s i).res (R s i).left (R s i).right)
    (m s i) (h.preserves s i) (flat s i) (h.pseudo s i)

theorem harmonic_anomaly (h : Compatible C d) (s : S) :
    conjugate (normal C F) s - energy (normal C F) s =
      -2 * divergence C d s - anomaly C F s := by
  unfold conjugate energy divergence anomaly
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : C s i = (d s i).coefficients (C s i).p (C s i).q := by
    unfold Direction.coefficients
    rw [← h.theta, ← h.thetaBar]
  unfold normal
  rw [e]
  exact (d s i).harmonic_normal_dc _ _ _ (h.preserves s i) (h.pseudo s i)

variable [MeasurableSpace S] (μ : Measure S)

def combinedDegree : ℝ := ∫ s, density C F R ζ s / n ∂μ

variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Theorem 5.27, integrated criterion for a compact base of dimension n.
In the sub-fibration notation of the paper this n is dim Σ. -/
theorem compact_degree (hn : 0 < n) (h : Compatible C d) (m : Minimal d R ζ)
    (flat : ∀ s i, (d s i).curvature = 0)
    (hp : Continuous (prime (normal C F))) (hq : Continuous (doublePrime (normal C F))) :
    ((∫ s, prime (normal C F) s ∂μ) - (∫ s, doublePrime (normal C F) s ∂μ) =
      (n : ℝ) * combinedDegree C F R ζ μ) ∧
    (Flat (normal C F) → combinedDegree C F R ζ μ = 0) ∧
    (Higgs (normal C F) → 0 ≤ combinedDegree C F R ζ μ ∧
      (Flat (normal C F) ↔ combinedDegree C F R ζ μ = 0)) := by
  have eq := integrate_degree μ (normal C F) hn (density C F R ζ) hp hq (harmonic_difference C F d R ζ h m flat)
  exact ⟨eq, degree_criterion hn hp eq⟩

/-- Theorem 5.34 with a Stokes input for the pulled-back form. -/
theorem compact_anomaly (h : Compatible C d)
    (hc : Continuous (conjugate (normal C F))) (he : Continuous (energy (normal C F)))
    (ha : Continuous (anomaly C F)) (hd : Continuous (divergence C d))
    (stokes : ∫ s, divergence C d s ∂μ = 0) :
    ((∫ s, conjugate (normal C F) s ∂μ) - (∫ s, energy (normal C F) s ∂μ) =
      -(∫ s, anomaly C F s ∂μ)) ∧
    (Higgs (normal C F) → (∫ s, anomaly C F s ∂μ) = 0) ∧
    (Flat (normal C F) → (Higgs (normal C F) ↔ (∫ s, anomaly C F s ∂μ) = 0)) := by
  have hi : ∀ {f : S → ℝ}, Continuous f → Integrable f μ :=
    fun {_} hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := harmonic_anomaly C F d h
  refine ⟨?_, obstruction _ _ _ hc (hi ha) (hi hd) stokes e⟩
  rw [← integral_sub (hi hc) (hi he)]
  simp only [e, integral_sub ((hi hd).const_mul (-2)) (hi ha), integral_const_mul, stokes,
    mul_zero, zero_sub]

end Frame
end NonlinearBKNMorphism
