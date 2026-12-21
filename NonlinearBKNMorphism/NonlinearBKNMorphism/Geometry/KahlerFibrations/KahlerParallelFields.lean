import NonlinearBKNMorphism.Geometry.KahlerFibrations.RelativeSymplecticConnection
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import Mathlib.Tactic.Linarith

/-! # Parallel fields and infinitesimal Kähler automorphisms -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.KahlerParallel

open RelativeSymplectic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- Multiplication by i on the underlying real tangent. -/
def complexStructure : V →L[ℝ] V := Complex.I • ContinuousLinearMap.id ℝ V

@[simp] theorem complexStructure_apply (v : V) : complexStructure v = Complex.I • v := rfl

/-- In a holomorphic coordinate system the fiber complex structure is
constant. These are the Christoffel equations for the Levi-Civita
connection of a Kähler metric at the specified point. -/
structure KahlerMetricAt (g : V → Form V) (p : V) where
  christoffel : V →L[ℝ] V →L[ℝ] V
  positive : ∀ v : V, v ≠ 0 → 0 < g p v v
  hermitian : ∀ u v, g p (Complex.I • u) (Complex.I • v) = g p u v
  torsionFree : ∀ u v, christoffel u v = christoffel v u
  metricCompatible : ∀ a u v, fderiv ℝ g p a u v =
    g p (christoffel a u) v + g p u (christoffel a v)
  parallelI : ∀ u v, christoffel u (Complex.I • v) = Complex.I • christoffel u v

variable {g : V → Form V} {p : V} (G : KahlerMetricAt g p)

/-- The covariant derivative of the field, using its actual real
Fréchet derivative and the Christoffel tensor. -/
def covariantDerivative (X : V → V) : V →L[ℝ] V :=
  fderiv ℝ X p + G.christoffel.flip (X p)

/-- Lie derivative of the metric on constant tangent directions. -/
def metricLie (g : V → Form V) (X : V → V) (p u v : V) : ℝ :=
  RelativeSymplectic.lieDerivative g X (fun _ => u) (fun _ => v) p

omit [IsScalarTower ℝ ℂ V] in
/-- The Killing equation in a torsion-free metric connection. -/
theorem metricLie_eq_covariant (hg : DifferentiableAt ℝ g p) (X : V → V) (u v : V) :
    metricLie g X p u v = g p (covariantDerivative G X u) v + g p u (covariantDerivative G X v) := by
  rw [metricLie, RelativeSymplectic.lieDerivative_eq hg (differentiableAt_const u) (differentiableAt_const v)]
  rw [G.metricCompatible, G.torsionFree (X p) u, G.torsionFree (X p) v]
  simp only [covariantDerivative,ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply,
    map_add]
  ring

/-- In a Kähler chart differentiating the rotated field rotates the
covariant derivative. -/
theorem covariantDerivative_rotate {X : V → V} (hX : DifferentiableAt ℝ X p) (u : V) :
    covariantDerivative G (fun z => Complex.I • X z) u = Complex.I • covariantDerivative G X u := by
  let I : V →L[ℝ] V := complexStructure
  have dI : DifferentiableAt ℝ (I : V → V) (X p) := I.differentiableAt
  have h := fderiv_comp p dI hX
  change fderiv ℝ (fun z => Complex.I • X z) p = (fderiv ℝ I (X p)).comp (fderiv ℝ X p) at h
  rw [ContinuousLinearMap.fderiv] at h
  simp only [covariantDerivative,h,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,G.parallelI,smul_add,I,complexStructure_apply]

private theorem covariantDerivative_commutes {X : V → V} (hX : DifferentiableAt ℂ X p) (u : V) :
    covariantDerivative G X (Complex.I • u) = Complex.I • covariantDerivative G X u := by
  have dX : fderiv ℝ X p (Complex.I • u) = Complex.I • fderiv ℝ X p u := by
    rw [hX.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ X p).map_smul Complex.I u
  simp only [covariantDerivative,ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply]
  rw [dX,G.torsionFree (Complex.I • u) (X p),G.parallelI,G.torsionFree (X p) u,smul_add]

omit [IsScalarTower ℝ ℂ V] in
private theorem covariantDerivative_eq_zero_of_killing_pair (G : KahlerMetricAt g p)
    (M : V →L[ℝ] V)
    (complex : ∀ u, M (Complex.I • u) = Complex.I • M u)
    (killing : ∀ u v, g p (M u) v + g p u (M v) = 0)
    (killingI : ∀ u v, g p (Complex.I • M u) v + g p u (Complex.I • M v) = 0) :
    M = 0 := by
  have skewI (u v : V) : g p (Complex.I • u) v = -g p u (Complex.I • v) := by
    have h := G.hermitian u (Complex.I • v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  ext u
  have adjoint (v : V) : g p (Complex.I • M u) v = g p u (Complex.I • M v) := by
    rw [skewI]
    have h := killing u (Complex.I • v)
    rw [complex] at h
    linarith
  have zero (v : V) : g p (Complex.I • M u) v = 0 := by
    have h := killingI u v
    rw [← adjoint] at h
    linarith
  have hi : Complex.I • M u = 0 := by
    by_contra ne
    exact (ne_of_gt (G.positive _ ne)) (zero _)
  have h := congrArg (Complex.I • ·) hi
  simpa only [smul_smul,Complex.I_mul_I,neg_one_smul,smul_zero,neg_eq_zero,
    ContinuousLinearMap.zero_apply] using h

/-- The parallel fields are exactly the holomorphic fields whose real
field and its complex rotation are both Killing. This is the local
Levi-Civita calculation in Lemma 4.9. -/
theorem parallel_iff_holomorphic_killing_pair (hg : DifferentiableAt ℝ g p)
    {X : V → V} (hX : DifferentiableAt ℝ X p) :
    covariantDerivative G X = 0 ↔
      DifferentiableAt ℂ X p ∧ ∀ u v,
        metricLie g X p u v = 0 ∧ metricLie g (fun z => Complex.I • X z) p u v = 0 := by
  constructor
  · intro parallel
    have eq (u : V) : fderiv ℝ X p u = -G.christoffel u (X p) := by
      have h := congrArg (fun M : V →L[ℝ] V => M u) parallel
      exact eq_neg_of_add_eq_zero_left h
    refine ⟨differentiableAt_complex_of_real hX (fun u => ?_),fun u v => ⟨?_,?_⟩⟩
    · rw [eq,eq,G.torsionFree (Complex.I • u) (X p),G.parallelI,G.torsionFree (X p) u,smul_neg]
    · rw [metricLie_eq_covariant G hg,parallel]
      simp
    · rw [metricLie_eq_covariant G hg,covariantDerivative_rotate G hX u,covariantDerivative_rotate G hX v,parallel]
      simp
  · rintro ⟨hol,killing⟩
    apply covariantDerivative_eq_zero_of_killing_pair G _ (covariantDerivative_commutes G hol)
    · intro u v
      rw [← metricLie_eq_covariant G hg]
      exact (killing u v).1
    · intro u v
      rw [← covariantDerivative_rotate G hX u,← covariantDerivative_rotate G hX v,← metricLie_eq_covariant G hg]
      exact (killing u v).2

end NonlinearHodge.PaperGeometry.KahlerParallel
