module
public import NonlinearBKNMorphism.Geometry.Vertical.Canonical

/-!
# Vertical and fiberwise connections

In Definition 2.14 the fiberwise connection only acts on vertical
directions. Its extension to all directions is constructed here with
a horizontal projection and the commutator of derivations.
-/

@[expose] public section
noncomputable section
namespace NonlinearBKNMorphism.Vertical

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The projection onto the complexified horizontal distribution of a
pure connection. Preservation of the antiholomorphic distribution and
vanishing of the vertical (1,0) projection on horizontal vectors are the
two type conditions needed here. -/
structure Horizontal (C : Chart A) where
  H : Fields A →ₗ[A] Fields A
  idem : ∀ Z, H (H Z) = H Z
  horizontal : ∀ Z, C.pr (H Z) = 0
  vertical : ∀ W : C.V, H W = 0
  pure : ∀ Z ∈ C.anti, H Z ∈ C.anti

namespace Horizontal

variable {C : Chart A} (D : Horizontal C)

def vert : Fields A →ₗ[A] LinearMap.ker D.H :=
  (LinearMap.id - D.H).codRestrict _ fun Z => by
    rw [LinearMap.mem_ker]
    change D.H (Z - D.H Z) = 0
    rw [map_sub, D.idem, sub_self]

theorem vert_val (Z : Fields A) : (D.vert Z).val = Z - D.H Z := rfl

theorem decompose (Z : Fields A) : (D.vert Z).val + D.H Z = Z :=
  sub_add_cancel _ _

/-- A connection in fiber directions has no values specified on
horizontal fields. -/
structure FiberConnection where
  act : LinearMap.ker D.H →ₗ[A] (C.V → C.V)
  add : ∀ Z W U, act Z (W + U) = act Z W + act Z U
  leibniz : ∀ (Z : LinearMap.ker D.H) (g : A) (W : C.V),
    act Z (g • W) = (Z.val g) • W + g • act Z W

variable (F : D.FiberConnection)

/-- Definition 2.14. -/
def connection (Z : Fields A) (W : C.V) : C.V :=
  F.act (D.vert Z) W + C.projected (D.H Z) W

theorem connection_vertical (Z : LinearMap.ker D.H) (W : C.V) :
    D.connection F Z W = F.act Z W := by
  have hz : D.H Z = 0 := Z.property
  have hv : D.vert Z = Z := Subtype.ext (by rw [vert_val, hz, sub_zero])
  simp [connection, hv, hz, Chart.projected]

theorem connection_horizontal (Z : Fields A) (W : C.V) :
    D.connection F (D.H Z) W = C.projected (D.H Z) W := by
  have hv : D.vert (D.H Z) = 0 := Subtype.ext (by rw [vert_val, D.idem, sub_self]; rfl)
  simp [connection, hv, D.idem]

theorem add_left (X Y : Fields A) (W : C.V) :
    D.connection F (X + Y) W = D.connection F X W + D.connection F Y W := by
  simp only [connection, map_add, Pi.add_apply, Chart.projected_add_left]
  abel

theorem add_right (X : Fields A) (W U : C.V) :
    D.connection F X (W + U) = D.connection F X W + D.connection F X U := by
  simp only [connection, F.add, Chart.projected_add_right]
  abel

/-- Lemma 2.15, first law. -/
theorem smul_left (g : A) (X : Fields A) (W : C.V) :
    D.connection F (g • X) W = g • D.connection F X W := by
  simp only [connection, map_smul, Pi.smul_apply, C.projected_mul g _ (D.horizontal X),
    smul_add]

/-- Lemma 2.15, second law. -/
theorem leibniz (g : A) (X : Fields A) (W : C.V) :
    D.connection F X (g • W) = (X g) • W + g • D.connection F X W := by
  have h := Derivation.congr_fun (D.decompose X) g
  rw [add_apply] at h
  simp only [connection, F.leibniz, C.projected_leibniz, smul_add]
  rw [← h, add_smul]
  abel

theorem connection_unique (T : Fields A → C.V → C.V)
    (ha : ∀ Z Y W, T (Z + Y) W = T Z W + T Y W)
    (hv : ∀ (Z : LinearMap.ker D.H) W, T Z W = F.act Z W)
    (hh : ∀ Z W, T (D.H Z) W = C.projected (D.H Z) W) :
    T = D.connection F := by
  funext Z W
  calc
    T Z W = T ((D.vert Z).val + D.H Z) W := by rw [D.decompose]
    _ = _ := by rw [ha, hv, hh]; rfl

/-- The sole type condition on the given fiber connection, on vertical
(0,1) directions. -/
def FiberDolbeault : Prop :=
  ∀ Z : LinearMap.ker D.H, Z.val ∈ C.anti → ∀ W : C.V, F.act Z W = C.projected Z W

/-- Lemma 2.16. The vertical (0,1) condition extends to all (0,1)
directions, including nonprojectable ones. -/
theorem vert01_induced_dbar (hf : D.FiberDolbeault F) (Z : C.anti) (W : C.V) :
    D.connection F Z W = C.dbar Z W := by
  have hz : (D.vert Z).val ∈ C.anti :=
    C.anti.sub_mem Z.property (D.pure _ Z.property)
  rw [connection, hf _ hz, ← Chart.projected_add_left, D.decompose]
  rfl

end Horizontal
end NonlinearBKNMorphism.Vertical
