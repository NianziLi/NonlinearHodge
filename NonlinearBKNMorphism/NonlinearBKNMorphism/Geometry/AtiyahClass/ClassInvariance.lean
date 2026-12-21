import NonlinearBKNMorphism.Cohomology.KodairaSpencer.Extension

/-!
# Representatives and their independence of the chosen splitting

The Čech class only uses a holomorphic cocycle. The Dolbeault class only uses
a compatible family of closed forms. Neither definition uses a primitive
relating the two representatives.
-/

namespace NonlinearHodge.PaperGeometry.Extension

variable {R C00 C10 C01 C20 C11 C02 : Type*} [Ring R]
  [AddCommGroup C00] [Module R C00] [AddCommGroup C10] [Module R C10]
  [AddCommGroup C01] [Module R C01] [AddCommGroup C20] [Module R C20]
  [AddCommGroup C11] [Module R C11] [AddCommGroup C02] [Module R C02]

variable (D : Bicomplex R C00 C10 C01 C20 C11 C02)

def cechRepresentative (c : C10) (closed : D.delta10 c = 0) (hol : D.dbar10 c = 0) :
    LinearMap.ker (totalOne D) :=
  ⟨(c, 0), by
    change (D.delta10 c, D.delta01 0 - D.dbar10 c, D.dbar01 0) = (0, 0, 0)
    simp [closed, hol]⟩

def dolbeaultRepresentative (r : C01) (glues : D.delta01 r = 0) (closed : D.dbar01 r = 0) :
    LinearMap.ker (totalOne D) :=
  ⟨(0, r), by
    change (D.delta10 0, D.delta01 r - D.dbar10 0, D.dbar01 r) = (0, 0, 0)
    simp [glues, closed]⟩

def cechClass (c : C10) (hc : D.delta10 c = 0) (hol : D.dbar10 c = 0) : H1 D :=
  classOf D (cechRepresentative D c hc hol)

def dolbeaultClass (r : C01) (glues : D.delta01 r = 0) (closed : D.dbar01 r = 0) : H1 D :=
  classOf D (dolbeaultRepresentative D r glues closed)

/-- Changing local splittings changes the Čech cocycle by the coboundary
of a holomorphic degree-zero cochain. -/
theorem cechClass_change {c c' : C10} (hc hol hc' hol') (a : C00)
    (change : c' - c = D.delta0 a) (holomorphic : D.dbar0 a = 0) :
    cechClass D c hc hol = cechClass D c' hc' hol' := by
  apply (class_eq_iff D _ _).2
  refine ⟨a, Subtype.ext ?_⟩
  change (D.delta0 a, D.dbar0 a) = (c' - c, (0 : C01) - 0)
  rw [← change, holomorphic, sub_zero]

/-- Changing a global smooth connection shifts its curvature representative
by the Dolbeault differential of the global vertical difference. -/
theorem dolbeaultClass_change {r r' : C01} (hr closed hr' closed') (a : C00)
    (global : D.delta0 a = 0) (change : r' - r = D.dbar0 a) :
    dolbeaultClass D r hr closed = dolbeaultClass D r' hr' closed' := by
  apply (class_eq_iff D _ _).2
  refine ⟨a, Subtype.ext ?_⟩
  change (D.delta0 a, D.dbar0 a) = ((0 : C10) - 0, r' - r)
  rw [← change, global, sub_zero]

theorem cechClass_eq_dolbeaultClass (γ : C00) (c : C10) (r : C01)
    (hc hol hr closed) (overlap : D.delta0 γ = -c) (localForm : D.dbar0 γ = r) :
    cechClass D c hc hol = dolbeaultClass D r hr closed :=
  extension_eq_curvature D γ c r overlap localForm hol

end NonlinearHodge.PaperGeometry.Extension
