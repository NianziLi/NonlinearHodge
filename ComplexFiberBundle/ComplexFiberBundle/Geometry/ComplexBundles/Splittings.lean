import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Linear splittings and vertical adjustments

This is the fiberwise linear algebra of Lemma 2.4 of Li–Sheng (arXiv:2602.13838v3).
For the restricted tangent projection in Definition 2.3, the kernel is the
vertical tangent space. The passage to smooth sections of the Hom bundle,
and existence of a global smooth reference splitting, require bundle geometry.
-/

namespace NonlinearHodge.PaperGeometry.Splittings

variable {R E B : Type*} [Ring R] [AddCommGroup E] [AddCommGroup B]
  [Module R E] [Module R B]

/-- A linear right inverse of a fixed projection. -/
def Splitting (p : E →ₗ[R] B) :=
  {s : B →ₗ[R] E // ∀ b, p (s b) = b}

variable {p : E →ₗ[R] B}

/-- The change from the reference splitting to the target takes values in the kernel. -/
def difference (reference target : Splitting p) : B →ₗ[R] LinearMap.ker p :=
  LinearMap.codRestrict (LinearMap.ker p) (target.val - reference.val) (by
    intro b
    change p (target.val b - reference.val b) = 0
    rw [map_sub, target.property, reference.property, sub_self])

/-- Add a kernel-valued linear map to a right inverse. -/
def translate (reference : Splitting p) (a : B →ₗ[R] LinearMap.ker p) : Splitting p :=
  ⟨(LinearMap.ker p).subtype.comp a + reference.val, by
    intro b
    change p ((a b : E) + reference.val b) = b
    rw [map_add, LinearMap.map_coe_ker, reference.property, zero_add]⟩

theorem translate_zero (s : Splitting p) : translate s 0 = s := by
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change (0 : E) + s.val b = s.val b
  exact zero_add _

theorem translate_add (s : Splitting p) (a b : B →ₗ[R] LinearMap.ker p) :
    translate s (a + b) = translate (translate s b) a := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change ((a x : E) + (b x : E)) + s.val x = (a x : E) + ((b x : E) + s.val x)
  exact add_assoc _ _ _

theorem difference_translate (s : Splitting p) (a : B →ₗ[R] LinearMap.ker p) :
    difference s (translate s a) = a := by
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  change ((a b : E) + s.val b) - s.val b = (a b : E)
  simp

theorem translate_difference (s t : Splitting p) : translate s (difference s t) = t := by
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change (t.val b - s.val b) + s.val b = t.val b
  exact sub_add_cancel _ _

/-- Choosing a splitting identifies the space of splittings with the space of
vertical linear maps. -/
def verticalCoordinates (s : Splitting p) : Splitting p ≃ (B →ₗ[R] LinearMap.ker p) where
  toFun := difference s
  invFun := translate s
  left_inv := translate_difference s
  right_inv := difference_translate s

/-- Each pair of splittings determines a unique vertical adjustment. -/
theorem existsUnique_vertical_adjustment (s t : Splitting p) :
    ∃! a : B →ₗ[R] LinearMap.ker p, translate s a = t := by
  refine ⟨difference s t, translate_difference s t, ?_⟩
  intro a ha
  calc
    a = difference s (translate s a) := (difference_translate s a).symm
    _ = difference s t := congrArg (difference s) ha

end NonlinearHodge.PaperGeometry.Splittings
