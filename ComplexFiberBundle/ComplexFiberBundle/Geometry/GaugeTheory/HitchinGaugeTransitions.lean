import ComplexFiberBundle.Analysis.Elliptic.HitchinGaugeRegularity

/-! # Changes of frame for the reconstructed infinitesimal gauge -/

noncomputable section

open CategoryTheory Set
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

section Algebra

variable {X A : Type*} [Groupoid X] [Ring A]

/-- The reconstructed gauge respects changes between parameter-independent
frames of the underlying bundle. -/
theorem gaugeLaw_changeFrame (D D' : TransportVariation X A) (g : X → Aˣ)
    (transport : ∀ {x y : X} (P : x ⟶ y),
      D'.transport P = g y * D.transport P * (g x)⁻¹)
    (variation : ∀ {x y : X} (P : x ⟶ y),
      D'.variation P = (g y : A) * D.variation P * (↑(g x)⁻¹ : A))
    (z : X → A)
    (gauge : ∀ {x y : X} (P : x ⟶ y),
      D.variation P = z y * (D.transport P : A) - (D.transport P : A) * z x) :
    ∀ {x y : X} (P : x ⟶ y),
      D'.variation P =
        ((g y : A) * z y * (↑(g y)⁻¹ : A)) * (D'.transport P : A) -
        (D'.transport P : A) * ((g x : A) * z x * (↑(g x)⁻¹ : A)) := by
  intro x y P
  rw [transport,variation,gauge]
  simp only [Units.val_mul]
  have cancel (k : Aˣ) (w : A) : (↑k⁻¹ : A) * ((k : A) * w) = w := by
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  simp only [mul_assoc,cancel,mul_sub,sub_mul]

/-- If the input transport comes from a structure group, its
right-translated variation and adjoint action keep the reconstructed
gauge in the given adjoint fibers. -/
theorem gauge_mem_adjoint_fiber (D : TransportVariation X A) (b : X)
    (adjointFiber : X → AddSubgroup A) (z : X → A)
    (atBase : z b ∈ adjointFiber b)
    (gauge : ∀ {x y : X} (P : x ⟶ y),
      D.variation P = z y * (D.transport P : A) - (D.transport P : A) * z x)
    (paths : ∀ x : X, b ⟶ x)
    (rightTranslated : ∀ x, D.variation (paths x) * (↑(D.transport (paths x))⁻¹ : A) ∈ adjointFiber x)
    (preserve : ∀ x ⦃v : A⦄, v ∈ adjointFiber b →
      (D.transport (paths x) : A) * v * (↑(D.transport (paths x))⁻¹ : A) ∈ adjointFiber x) :
    ∀ x, z x ∈ adjointFiber x := by
  intro x
  let P := paths x
  have h : z x * (D.transport P : A) =
      D.variation P + (D.transport P : A) * z b := sub_eq_iff_eq_add.mp (gauge P).symm
  have eq := congrArg (fun v : A => v * (↑(D.transport P)⁻¹ : A)) h
  change (z x * (D.transport P : A)) * (↑(D.transport P)⁻¹ : A) =
    (D.variation P + (D.transport P : A) * z b) * (↑(D.transport P)⁻¹ : A) at eq
  rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, add_mul] at eq
  rw [eq]
  exact (adjointFiber x).add_mem (rightTranslated x) (preserve x atBase)

end Algebra

section Smooth

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Conjugation by a smooth change of frame preserves the smoothness
of the local representative of the adjoint-bundle section. -/
theorem contDiffOn_gauge_changeFrame {U : Set E} {z g : E → A}
    (smooth : ContDiffOn ℝ ∞ z U) (frame : ContDiffOn ℝ ∞ g U)
    (units : ∀ x ∈ U, IsUnit (g x)) :
    ContDiffOn ℝ ∞ (fun x => g x * z x * Ring.inverse (g x)) U := by
  have invert : ContDiffOn ℝ ∞ (fun x => Ring.inverse (g x)) U := by
    intro x hx
    have h : ContDiffAt ℝ ∞ Ring.inverse (g x) := by
      rw [← (units x hx).unit_spec]
      exact contDiffAt_ringInverse ℝ (units x hx).unit
    exact h.comp_contDiffWithinAt x (frame x hx)
  exact (frame.mul smooth).mul invert

end Smooth

end NonlinearHodge.PaperGeometry.RelativeHolonomy
