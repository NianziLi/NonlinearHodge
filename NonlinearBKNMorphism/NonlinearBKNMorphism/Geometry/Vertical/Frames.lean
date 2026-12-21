module
public import NonlinearBKNMorphism.Geometry.Vertical.Coordinates

/-!
# The vertical connection in an adapted frame

The horizontal projection is constructed from lifts of coordinate fields.
The fiber coefficients are a matrix-valued one-form along vertical fields.
We verify the hypotheses used in the intrinsic construction and the
formula for a general, possibly nonprojectable, horizontal field.
-/
@[expose] public section
noncomputable section
namespace NonlinearBKNMorphism.Vertical.Coordinates

variable {A ι κ : Type*} [CommRing A] [Algebra ℂ A]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
  (P : Coordinates A ι κ) (Γ : κ → ι → A)

def frame : (P.chart Γ).V ≃ₗ[A] (ι → A) where
  toFun W i := W.val (P.z i)
  invFun := P.sectionField Γ
  left_inv := by
    rintro ⟨X,w,rfl⟩
    apply Subtype.ext
    change P.field (fun i => P.field w (P.z i)) = P.field w
    simp
  right_inv w := funext (P.field_coordinate w)
  map_add' W U := by funext i; rfl
  map_smul' a W := by funext i; rfl

theorem frame_section (w : ι → A) : P.frame Γ (P.sectionField Γ w) = w :=
  (P.frame Γ).apply_symm_apply w

/-- The coordinate projection onto the base and conjugate components. -/
def basePair : Fields A →ₗ[A] ((κ → A) × (κ → A)) where
  toFun Z := (fun j => Z (P.s j), fun j => Z (P.sb j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An adapted splitting of the differential in the pair of base
coordinates gives a pure horizontal projection. -/
def ofLift (L : ((κ → A) × (κ → A)) →ₗ[A] Fields A)
    (right : ∀ t, P.basePair (L t) = t) (pure : ∀ t, P.coeff Γ (L t) = 0) :
    Horizontal (P.chart Γ) where
  H := L.comp P.basePair
  idem Z := by simp [right]
  horizontal Z := by
    apply Subtype.ext
    change P.field (P.coeff Γ (L (P.basePair Z))) = 0
    rw [pure, map_zero]
  vertical := by
    rintro ⟨X,w,rfl⟩
    have h : P.basePair (P.field w) = 0 := by
      ext j <;> simp [basePair]
    change L (P.basePair (P.field w)) = 0
    rw [h, map_zero]
  pure := by
    intro Z hz
    apply (P.anti_iff Γ _).mpr
    refine ⟨?_, pure (P.basePair Z)⟩
    intro j
    exact (congrArg (fun t => t.1 j) (right (P.basePair Z))).trans
      (((P.anti_iff Γ _).mp hz).1 j)

/-- In an adapted frame the first-order part of the fiber connection
is differentiation of its coefficients. -/
def fiber (D : Horizontal (P.chart Γ))
    (M : LinearMap.ker D.H →ₗ[A] Module.End A (ι → A)) : D.FiberConnection where
  act := {
    toFun Z W := (P.frame Γ).symm
      ((fun i => Z.val (P.frame Γ W i)) + M Z (P.frame Γ W))
    map_add' X Y := by
      funext W
      apply (P.frame Γ).injective
      simp only [Pi.add_apply, map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add,
        add_apply]
      funext i
      simp only [LinearMap.add_apply, Pi.add_apply]
      abel
    map_smul' a Z := by
      funext W
      apply (P.frame Γ).injective
      simp only [Pi.smul_apply, map_smul, LinearEquiv.apply_symm_apply,
        Submodule.coe_smul_of_tower, smul_apply]
      funext i
      simp [mul_add]
  }
  add Z W U := by
    apply (P.frame Γ).injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Pi.add_apply, map_add]
    abel
  leibniz Z g W := by
    apply (P.frame Γ).injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
    ring

theorem fiber_apply (D : Horizontal (P.chart Γ))
    (M : LinearMap.ker D.H →ₗ[A] Module.End A (ι → A))
    (Z : LinearMap.ker D.H) (W : (P.chart Γ).V) (i : ι) :
    P.frame Γ ((P.fiber Γ D M).act Z W) i =
      Z.val (P.frame Γ W i) + M Z (P.frame Γ W) i := by
  simp [fiber]

/-- In a vertical antiholomorphic direction, vanishing of the fiber
(0,1) connection matrix suffices. -/
theorem fiber_dolbeault (D : Horizontal (P.chart Γ))
    (v : ∀ Z : LinearMap.ker D.H, P.basePair Z = 0)
    (M : LinearMap.ker D.H →ₗ[A] Module.End A (ι → A))
    (hm : ∀ Z : LinearMap.ker D.H, Z.val ∈ (P.chart Γ).anti → M Z = 0) :
    D.FiberDolbeault (P.fiber Γ D M) := by
  intro Z hz W
  obtain ⟨w,rfl⟩ := (P.frame Γ).symm.surjective W
  apply (P.frame Γ).injective
  funext i
  rw [P.fiber_apply, hm _ hz, LinearMap.zero_apply, Pi.zero_apply, add_zero,
    LinearEquiv.apply_symm_apply]
  let Y : (P.chart Γ).anti := ⟨Z.val,hz⟩
  have hb (j) : Y.val (P.sb j) = 0 := congrArg (fun t => t.2 j) (v Z)
  change Z.val (w i) = ((P.chart Γ).dbar Y (P.sectionField Γ w)).val (P.z i)
  rw [induced_dbar]
  simp [hb,Y]

theorem horizontal_coordinates (D : Horizontal (P.chart Γ))
    (F : D.FiberConnection) (X : Fields A) (w : ι → A) (i : ι) :
    let H := D.H X
    P.frame Γ (D.connection F H (P.sectionField Γ w)) i =
      H (w i) - P.field w (H (P.z i)) +
        ∑ j, Γ j i * P.field w (H (P.sb j)) := by
  dsimp only
  rw [D.connection_horizontal]
  change ((P.chart Γ).pr ⁅D.H X, P.field w⁆).val (P.z i) = _
  rw [projected_coordinate]
  simp [coeff, Derivation.commutator_apply, Finset.sum_neg_distrib]

end NonlinearBKNMorphism.Vertical.Coordinates
