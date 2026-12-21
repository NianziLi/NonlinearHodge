import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Theorem 3.5 in the cohomology module of the total complex

The two indices are the Čech and Dolbeault degrees, in this order. We retain
only degrees up to two. The degree-one cohomology module is the quotient of
the kernel of the outgoing differential by the range of the incoming map
restricted to this kernel. All maps, kernels and quotients are mathlib objects.

The geometric instance must still provide the coefficient modules of sections,
the local curvature formula and the comparison with sheaf cohomology.
-/

namespace NonlinearHodge.PaperGeometry.Extension

variable {R C00 C10 C01 C20 C11 C02 : Type*} [Ring R]
  [AddCommGroup C00] [Module R C00] [AddCommGroup C10] [Module R C10]
  [AddCommGroup C01] [Module R C01] [AddCommGroup C20] [Module R C20]
  [AddCommGroup C11] [Module R C11] [AddCommGroup C02] [Module R C02]

/-- The portions of the two differentials needed in cohomological degree one. -/
structure Bicomplex (R C00 C10 C01 C20 C11 C02 : Type*) [Ring R]
    [AddCommGroup C00] [Module R C00] [AddCommGroup C10] [Module R C10]
    [AddCommGroup C01] [Module R C01] [AddCommGroup C20] [Module R C20]
    [AddCommGroup C11] [Module R C11] [AddCommGroup C02] [Module R C02] where
  delta0 : C00 →ₗ[R] C10
  dbar0 : C00 →ₗ[R] C01
  delta10 : C10 →ₗ[R] C20
  dbar10 : C10 →ₗ[R] C11
  delta01 : C01 →ₗ[R] C11
  dbar01 : C01 →ₗ[R] C02
  cech_sq : ∀ x, delta10 (delta0 x) = 0
  dolbeault_sq : ∀ x, dbar01 (dbar0 x) = 0
  commute : ∀ x, delta01 (dbar0 x) = dbar10 (delta0 x)

variable (D : Bicomplex R C00 C10 C01 C20 C11 C02)

def totalZero : C00 →ₗ[R] (C10 × C01) := D.delta0.prod D.dbar0

/-- The three bidegrees of d(c,r) are δc, δr − ∂̄c, and ∂̄r. -/
def totalOne : (C10 × C01) →ₗ[R] (C20 × C11 × C02) :=
  let fst := LinearMap.fst R C10 C01
  let snd := LinearMap.snd R C10 C01
  (D.delta10.comp fst).prod (((D.delta01.comp snd) - (D.dbar10.comp fst)).prod (D.dbar01.comp snd))

theorem total_squared (γ : C00) : totalOne D (totalZero D γ) = 0 := by
  change (D.delta10 (D.delta0 γ), D.delta01 (D.dbar0 γ) - D.dbar10 (D.delta0 γ), D.dbar01 (D.dbar0 γ)) = (0, 0, 0)
  rw [D.cech_sq, D.commute, sub_self, D.dolbeault_sq]

/-- The degree-zero differential regarded as taking values in cycles. -/
def boundary : C00 →ₗ[R] LinearMap.ker (totalOne D) :=
  (totalZero D).codRestrict _ (total_squared D)

abbrev H1 := (LinearMap.ker (totalOne D)) ⧸ (LinearMap.range (boundary D))

def classOf (x : LinearMap.ker (totalOne D)) : H1 D :=
  (LinearMap.range (boundary D)).mkQ x

/-- Equality of classes is equivalent to a degree-zero primitive for y − x. -/
theorem class_eq_iff (x y : LinearMap.ker (totalOne D)) :
    classOf D x = classOf D y ↔ ∃ γ, boundary D γ = y - x := by
  rw [eq_comm]
  exact Submodule.Quotient.eq (LinearMap.range (boundary D))

theorem cech_cycle (γ : C00) (c : C10)
    (hdelta : D.delta0 γ = -c) (hhol : D.dbar10 c = 0) :
    (c, (0 : C01)) ∈ LinearMap.ker (totalOne D) := by
  have hc : D.delta10 c = 0 := by
    have h := D.cech_sq γ
    simpa [hdelta] using h
  change (D.delta10 c, D.delta01 0 - D.dbar10 c, D.dbar01 0) = (0, 0, 0)
  simp [hc, hhol]

theorem curvature_cycle (γ : C00) (c : C10) (r : C01)
    (hdelta : D.delta0 γ = -c) (hdbar : D.dbar0 γ = r) (hhol : D.dbar10 c = 0) :
    ((0 : C10), r) ∈ LinearMap.ker (totalOne D) := by
  have hglue : D.delta01 r = 0 := by simpa [hdbar, hdelta, hhol] using D.commute γ
  have hclosed : D.dbar01 r = 0 := by simpa [hdbar] using D.dolbeault_sq γ
  change (D.delta10 0, D.delta01 r - D.dbar10 0, D.dbar01 r) = (0, 0, 0)
  simp [hglue, hclosed]

/-- The sign witness γ identifies the Čech extension and Dolbeault curvature
representatives in the mathlib quotient module of cycles by boundaries. -/
theorem extension_eq_curvature (γ : C00) (c : C10) (r : C01)
    (hdelta : D.delta0 γ = -c) (hdbar : D.dbar0 γ = r) (hhol : D.dbar10 c = 0) :
    classOf D ⟨(c, 0), cech_cycle D γ c hdelta hhol⟩ =
      classOf D ⟨(0, r), curvature_cycle D γ c r hdelta hdbar hhol⟩ := by
  apply (class_eq_iff D _ _).2
  refine ⟨γ, Subtype.ext ?_⟩
  change (D.delta0 γ, D.dbar0 γ) = (0 - c, r - 0)
  simp [hdelta, hdbar]

end NonlinearHodge.PaperGeometry.Extension
