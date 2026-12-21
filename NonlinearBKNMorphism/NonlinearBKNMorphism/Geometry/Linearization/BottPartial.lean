import NonlinearBKNMorphism.Geometry.Linearization.BottProjectable

/-!
# Bott partial connection on the normal quotient

The vertical representative of a normal section provides a canonical
definition. At every point of zero horizontal curvature the result
agrees with the bracket using any smooth representative. The connection
laws and the formula along a horizontal section hold for the quotient
itself.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 1000000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)

variable (H : RealConnection B V f) {x : X}
  {Z Z' W : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
  {ξ η : (x : X) → Normal H x}

def normalRep (ξ : (x : X) → Normal H x) (x : X) : TangentSpace IX x :=
  (normalEquiv H x (ξ x)).val

/-- The partial derivative on normal sections in a horizontal direction.
The domain condition on the first argument is imposed in the laws below. -/
def bott (Z : (x : X) → TangentSpace IX x) (ξ : (x : X) → Normal H x) (x : X) : Normal H x :=
  bottClass H Z (normalRep H ξ) x

section

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IB ∞ S]

theorem normalRep_class (ξ : (x : X) → Normal H x) (x : X) :
    normalClass H x (normalRep H ξ x) = ξ x :=
  (normalEquiv H x).symm_apply_apply _

theorem normalRep_regular (hW : RegularFieldAt W x)
    (hw : ∀ᶠ y in 𝓝 x, normalClass H y (W y) = ξ y) : RegularFieldAt (normalRep H ξ) x := by
  unfold RegularFieldAt at *
  apply ((H.smooth _).comp x hW).congr_of_eventuallyEq
  filter_upwards [hw] with y hy
  unfold normalRep
  rw [← hy]
  rfl

end

/-- Formula defining the Bott connection using an arbitrary smooth
representative of the germ. -/
theorem bott_eq_class (hH : FlatAt H x) (hZ : RegularFieldAt Z x)
    (hz : ∀ᶠ y in 𝓝 x, normalClass H y (Z y) = 0) (hW : RegularFieldAt W x)
    (hw : ∀ᶠ y in 𝓝 x, normalClass H y (W y) = ξ y) :
    bott H Z ξ x = normalClass H x (mlieBracket IX Z W x) :=
  bott_congr H hH hZ hZ (normalRep_regular H hW hw) hW hz hz rfl
    (hw.mono fun y hy => (normalRep_class H ξ y).trans hy.symm)

/-- Flatness implies involutivity of the horizontal distribution, for
arbitrary smooth horizontal fields, including nonprojectable ones. -/
theorem horizontal_involutive (hH : FlatAt H x) (hZ : RegularFieldAt Z x)
    (hz : ∀ᶠ y in 𝓝 x, normalClass H y (Z y) = 0) (hW : RegularFieldAt W x)
    (hw : ∀ᶠ y in 𝓝 x, normalClass H y (W y) = 0) :
    mlieBracket IX Z W x ∈ LinearMap.range (H.lift x) := by
  have h : bott H Z 0 x = normalClass H x (mlieBracket IX Z W x) :=
    bott_eq_class H hH hZ hz hW hw
  have e : normalRep H 0 = 0 := by
    funext y
    exact congrArg Subtype.val (map_zero (normalEquiv H y))
  rw [bott,bottClass,e,mlieBracket_zero_right,Pi.zero_apply,map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h.symm

section Laws

omit [IsManifold IB ∞ S]
local instance : CompleteSpace (B × V) := FiniteDimensional.completeSpace ℝ (B × V)

theorem bott_add_left (hZ : RegularFieldAt Z x) (hZ' : RegularFieldAt Z' x) :
    bott H (Z + Z') ξ x = bott H Z ξ x + bott H Z' ξ x := by
  unfold RegularFieldAt at hZ hZ'
  unfold bott bottClass
  rw [mlieBracket_add_left (V := Z) (V₁ := Z') (hZ.mdifferentiableAt (by simp))
    (hZ'.mdifferentiableAt (by simp)),map_add]

theorem bott_smul_left {g : X → ℝ} (hg : MDifferentiableAt IX 𝓘(ℝ,ℝ) g x)
    (hZ : RegularFieldAt Z x) (hz : normalClass H x (Z x) = 0) :
    bott H (g • Z) ξ x = g x • bott H Z ξ x := by
  unfold RegularFieldAt at hZ
  unfold bott bottClass
  rw [mlieBracket_smul_left (V := Z) hg (hZ.mdifferentiableAt (by simp)),map_add,
    map_smul,map_smul,hz,smul_zero,zero_add]

theorem bott_add_right (hξ : RegularFieldAt (normalRep H ξ) x)
    (hη : RegularFieldAt (normalRep H η) x) :
    bott H Z (ξ + η) x = bott H Z ξ x + bott H Z η x := by
  have he : normalRep H (ξ + η) = normalRep H ξ + normalRep H η := by
    funext y
    exact congrArg Subtype.val (map_add (normalEquiv H y) (ξ y) (η y))
  unfold RegularFieldAt at hξ hη
  unfold bott bottClass
  rw [he,mlieBracket_add_right (W := normalRep H ξ) (W₁ := normalRep H η)
    (hξ.mdifferentiableAt (by simp)) (hη.mdifferentiableAt (by simp)),map_add]

theorem bott_leibniz {g : X → ℝ} (hg : MDifferentiableAt IX 𝓘(ℝ,ℝ) g x)
    (hξ : RegularFieldAt (normalRep H ξ) x) :
    bott H Z (g • ξ) x = mvfderiv IX g x (Z x) • ξ x + g x • bott H Z ξ x := by
  have he : normalRep H (g • ξ) = g • normalRep H ξ := by
    funext y
    exact congrArg Subtype.val (map_smul (normalEquiv H y) (g y) (ξ y))
  unfold RegularFieldAt at hξ
  unfold bott bottClass
  rw [he,mlieBracket_smul_right (W := normalRep H ξ) hg (hξ.mdifferentiableAt (by simp)),
    map_add,map_smul,map_smul,normalRep_class]

end Laws

/-- Remark 2.39 for a section of the quotient bundle itself. For a
horizontal section this is the same pullback derivative as in 2.38. -/
theorem bott_pullback (u : SmoothSection B V f) (hf : IsFlat u H) (s : S)
    (v : (t : S) → TangentSpace IB t)
    (hv : ContMDiffAt IB (ModelWithCorners.tangent IB) ∞
      (fun t => (⟨t,v t⟩ : TangentBundle IB S)) s)
    (hξ : RegularFieldAt (normalRep H ξ) (u.map s)) :
    normalEquiv H (u.map s) (bott H (projectedLift H v) ξ (u.map s)) =
      derivative u H (fun t => normalEquiv H (u.map t) (ξ (u.map t))) s (v s) :=
  bott_lift u H v hf hv hξ (Eventually.of_forall fun _ => rfl)

end NonlinearBKNMorphism.Linearization.RealChart
