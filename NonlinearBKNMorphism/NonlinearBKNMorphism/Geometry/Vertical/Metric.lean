module
public import NonlinearBKNMorphism.Geometry.Vertical.Connection

/-!
# Vertical Hermitian compatibility and the Chern characterization

We compute with the complex-bilinear extension of the relative two-form,
extended by zero on horizontal fields. No invariance of the full complex
structure under symplectic parallel transport is used.
-/
@[expose] public section
noncomputable section

namespace NonlinearBKNMorphism.Vertical.Horizontal

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {C : Chart A} (D : Horizontal C)

/-- Conjugation on the coefficient algebra and its action on fields.
The horizontal projection is real. -/
structure RealStructure where
  conj : A ≃+* A
  bar : Fields A →+ Fields A
  action : ∀ Z a, bar Z (conj a) = conj (Z a)
  invol : ∀ Z, bar (bar Z) = Z
  real : ∀ Z, bar (D.H Z) = D.H (bar Z)

variable {D} (R : D.RealStructure)

theorem RealStructure.bar_bracket (X Y : Fields A) :
    R.bar ⁅X, Y⁆ = ⁅R.bar X, R.bar Y⁆ := by
  ext a
  obtain ⟨b,rfl⟩ := R.conj.surjective a
  rw [R.action, Derivation.commutator_apply, Derivation.commutator_apply,
    R.action, R.action, R.action, R.action, map_sub]

/-- The two vanishing conditions record that a (1,1)-form vanishes on
like types and on horizontal arguments. -/
structure RelativeForm where
  ω : Fields A →ₗ[A] Fields A →ₗ[A] A
  alternating : ∀ X, ω X X = 0
  left : ∀ X (W : C.V), ω (X - (C.pr X).val) (R.bar W) = 0
  right : ∀ Y (U : C.V), ω U (R.bar (Y - (C.pr Y).val)) = 0

namespace RelativeForm
variable {R} (g : RelativeForm R)

/-- The manuscript uses h(∂α,∂β) = 2gαβ and ωαβ = i gαβ. -/
def hermitian (W U : C.V) : A := (2 / Complex.I : ℂ) • g.ω W (R.bar U)

theorem left_project (X : Fields A) (W : C.V) :
    g.ω X (R.bar W) = g.ω (C.pr X) (R.bar W) := by
  have h := g.left X W
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  exact h

theorem right_project (Y : Fields A) (W : C.V) :
    g.ω W (R.bar Y) = g.ω W (R.bar (C.pr Y)) := by
  have h := g.right Y W
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h

theorem hermitian_add_left (W U Y : C.V) :
    g.hermitian (W + U) Y = g.hermitian W Y + g.hermitian U Y := by
  simp only [hermitian, Submodule.coe_add, map_add, LinearMap.add_apply, smul_add]

theorem hermitian_add_right (W U Y : C.V) :
    g.hermitian W (U + Y) = g.hermitian W U + g.hermitian W Y := by
  simp only [hermitian, Submodule.coe_add, map_add, smul_add]

/-- Lie derivative of ω evaluated on a vertical pair. -/
def lieDerivative (X Y Z : Fields A) : A :=
  X (g.ω Y Z) - g.ω ⁅X,Y⁆ Z - g.ω Y ⁅X,Z⁆

/-- Only the mixed vertical components of the symplecticity condition
are used in the proof. -/
def Symplectic : Prop :=
  ∀ (Z : Fields A) (W U : C.V), g.lieDerivative (D.H Z) W (R.bar U) = 0

def Compatible (T : Fields A → C.V → C.V) : Prop :=
  ∀ (Z : Fields A) (W U : C.V),
    Z (g.hermitian W U) = g.hermitian (T Z W) U + g.hermitian W (T (R.bar Z) U)

/-- Compatibility for horizontal fields is derived from symplecticity,
using the mixed-type part of the Lie derivative and its conjugate. -/
theorem horizontal_metric (h : g.Symplectic) (Z : Fields A) (W U : C.V) :
    (D.H Z) (g.hermitian W U) =
      g.hermitian (C.projected (D.H Z) W) U +
      g.hermitian W (C.projected (D.H (R.bar Z)) U) := by
  have he := h Z W U
  unfold lieDerivative at he
  have hb := R.bar_bracket (D.H (R.bar Z)) U
  rw [R.real, R.invol] at hb
  rw [← hb, g.left_project ⁅D.H Z, W.val⁆ U, g.right_project ⁅D.H (R.bar Z), U.val⁆ W] at he
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at he
  unfold hermitian Chart.projected
  rw [Derivation.map_smul, he, smul_add]

variable (F : D.FiberConnection)

/-- Preservation of the given metric by the input fiber connection. -/
def FiberCompatible : Prop :=
  ∀ (Z : LinearMap.ker D.H) (W U : C.V),
    Z.val (g.hermitian W U) = g.hermitian (F.act Z W) U +
      g.hermitian W (F.act ⟨R.bar Z.val, by
        rw [LinearMap.mem_ker, ← R.real, show D.H Z.val = 0 from Z.property, map_zero]⟩ U)

/-- Lemma 2.17. -/
theorem vert_conn_metric (hs : g.Symplectic) (hf : g.FiberCompatible F) :
    g.Compatible (D.connection F) := by
  intro Z W U
  have hv : (D.vert (R.bar Z)).val = R.bar (D.vert Z).val := by
    rw [vert_val, vert_val, map_sub, R.real]
  have h₁ : (D.vert Z).val (g.hermitian W U) = g.hermitian (F.act (D.vert Z) W) U +
      g.hermitian W (F.act (D.vert (R.bar Z)) U) := by
    rw [hf (D.vert Z)]
    exact congrArg (fun Y => g.hermitian (F.act (D.vert Z) W) U +
      g.hermitian W (F.act Y U)) (Subtype.ext hv.symm)
  calc
    Z (g.hermitian W U) =
      (D.vert Z).val (g.hermitian W U) + D.H Z (g.hermitian W U) := by
        rw [← add_apply, D.decompose]
    _ = _ := by
      rw [h₁, g.horizontal_metric hs]
      simp only [connection, hermitian_add_left, hermitian_add_right]
      abel

/-- The Chern characterization, with the canonical Dolbeault component
on the induced antiholomorphic distribution. -/
def IsChern (T : Fields A → C.V → C.V) : Prop :=
  g.Compatible T ∧ ∀ (Z : C.anti) (W : C.V), T Z W = C.dbar Z W

/-- Corollary 2.18 in a holomorphic chart. -/
theorem vert_conn_is_chern (hs : g.Symplectic) (hf : g.FiberCompatible F)
    (hd : D.FiberDolbeault F) : g.IsChern (D.connection F) :=
  ⟨g.vert_conn_metric F hs hf, D.vert01_induced_dbar F hd⟩

/-- Uniqueness uses nondegeneracy of the vertical Hermitian pairing
and the type decomposition of the complexified tangent space. -/
theorem chern_unique
    (nondeg : ∀ v w, (∀ u, g.hermitian v u = g.hermitian w u) → v = w)
    (split : ∀ Z : Fields A, ∃ X Y : C.anti, Z = X.val + R.bar Y.val)
    {T T' : Fields A → C.V → C.V}
    (ha : ∀ X Y W, T (X+Y) W = T X W + T Y W)
    (ha' : ∀ X Y W, T' (X+Y) W = T' X W + T' Y W)
    (h : g.IsChern T) (h' : g.IsChern T') : T = T' := by
  funext Z W
  obtain ⟨X,Y,rfl⟩ := split Z
  rw [ha, ha', h.2 X, h'.2 X]
  apply congrArg (C.dbar X W + ·)
  apply nondeg
  intro U
  have eq := (h.1 (R.bar Y) W U).symm.trans (h'.1 (R.bar Y) W U)
  rw [R.invol, h.2 Y, h'.2 Y] at eq
  exact add_right_cancel eq

end RelativeForm
end NonlinearBKNMorphism.Vertical.Horizontal
