import NonlinearBKNMorphism.Geometry.Linearization.RealPullback

/-!
# The normal quotient of an Ehresmann distribution

Identify the quotient of the tangent space by the horizontal space with
the vertical tangent. Compute the normal component of the bracket in
an arbitrary adapted chart at a point of zero horizontal curvature.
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

variable (H : RealConnection B V f)

/-- The actual quotient by the horizontal distribution. -/
abbrev Normal (x : X) := TangentSpace IX x ⧸ LinearMap.range (H.lift x)

def normalClass (x : X) : RealT B V x →ₗ[ℝ] Normal H x :=
  (LinearMap.range (H.lift x)).mkQ

/-- The normal quotient is canonically identified with the vertical
space once the horizontal lift is fixed. -/
def normalEquiv (x : X) : Normal H x ≃ₗ[ℝ] verticalSpace B V f x where
  toLinearMap := (LinearMap.range (H.lift x)).liftQ (verticalProjection H x) (by
    rintro _ ⟨b,rfl⟩
    exact verticalProjection_horizontal H x b)
  invFun v := normalClass H x v.val
  left_inv q := by
    refine Submodule.Quotient.induction_on _ q ?_
    intro v
    change normalClass H x (v - H.lift x (D E B f x v)) = normalClass H x v
    have hz : normalClass H x (H.lift x (D E B f x v)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [map_sub,hz,sub_zero]
  right_inv v := verticalProjection_vertical H x v

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IB ∞ S] in
theorem normalEquiv_apply (x : X) (v : RealT B V x) :
    normalEquiv H x (normalClass H x v) = verticalProjection H x v := rfl

/-- The local flatness condition uses the same coordinate curvature
as the global predicate `Flat`. -/
def FlatAt (x : X) : Prop :=
  ∀ r, f x ∈ (chartAt B r).source → ∀ a b : B, curvatureAxis H r a b x = 0

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IB ∞ S] in
theorem Flat.at_point (h : Flat H) (x : X) : FlatAt H x :=
  fun r => h r x

/-- Flat on a neighborhood of the image of a section. -/
def FlatNear (u : SmoothSection B V f) : Prop :=
  ∀ s, ∀ᶠ x in 𝓝 (u.map s), FlatAt H x

/-- A smooth local representative in the actual tangent bundle. -/
def RegularFieldAt (Z : (x : X) → TangentSpace IX x) (x : X) : Prop :=
  ContMDiffAt IX (ModelWithCorners.tangent IX) ∞
    (fun t => (⟨t,Z t⟩ : TangentBundle IX X)) x

/-- The class of the bracket of actual vector fields. -/
def bottClass (Z W : (x : X) → TangentSpace IX x) (x : X) : Normal H x :=
  normalClass H x (mlieBracket IX Z W x)

namespace Bott

variable {Γ : B × V → B →L[ℝ] V} {p : B × V} {Z W : B × V → B × V}

/-- Vertical reading of the normal class. -/
def normal (Γ : E → B →L[ℝ] V) (Z : E → E) (p : E) : V := (Z p).2 - Γ p (Z p).1

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

theorem normal_diff (hΓ : DifferentiableAt ℝ Γ p) (hW : DifferentiableAt ℝ W p) :
    DifferentiableAt ℝ (normal Γ W) p :=
  hW.snd.sub (hΓ.clm_apply hW.fst)

theorem normal_derivative (hΓ : DifferentiableAt ℝ Γ p) (hW : DifferentiableAt ℝ W p) (v : E) :
    fderiv ℝ (normal Γ W) p v =
      (fderiv ℝ W p v).2 - (Γ p (fderiv ℝ W p v).1 + fderiv ℝ Γ p v (W p).1) := by
  have a := hasFDerivAt_snd.comp p hW.hasFDerivAt
  have b := hasFDerivAt_fst.comp p hW.hasFDerivAt
  exact DFunLike.congr_fun (a.sub (hΓ.hasFDerivAt.clm_apply b)).fderiv v

theorem flat_axes (hΓ : DifferentiableAt ℝ Γ p)
    (hf : ∀ a b : B, lieBracket ℝ (fun z => (a,Γ z a)) (fun z => (b,Γ z b)) p = 0)
    (a b : B) :
    fderiv ℝ Γ p (a,Γ p a) b = fderiv ℝ Γ p (b,Γ p b) a := by
  have d (c : B) (w : E) :
      (fderiv ℝ (fun z => (c,Γ z c)) p w).2 = fderiv ℝ Γ p w c := by
    have h := (hasFDerivAt_const c p).prodMk (hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const c p))
    rw [h.fderiv]
    simp
  have h := congrArg Prod.snd (hf a b)
  rw [lieBracket,Prod.snd_sub,d,d] at h
  exact sub_eq_zero.mp h

/-- The first jet of the chosen representative enters only through
the first jet of its vertical component. -/
theorem normal_bracket (hΓ : DifferentiableAt ℝ Γ p)
    (hf : ∀ a b : B, lieBracket ℝ (fun z => (a,Γ z a)) (fun z => (b,Γ z b)) p = 0)
    (hZ : DifferentiableAt ℝ Z p) (hW : DifferentiableAt ℝ W p)
    (hz : normal Γ Z =ᶠ[𝓝 p] fun _ => 0) :
    normal Γ (lieBracket ℝ Z W) p =
      fderiv ℝ (normal Γ W) p (Z p) - fderiv ℝ Γ p (0,normal Γ W p) (Z p).1 := by
  have e : ((Z p).1,Γ p (Z p).1) = Z p :=
    Prod.ext rfl (sub_eq_zero.mp (show (Z p).2 - Γ p (Z p).1 = 0 from hz.eq_of_nhds)).symm
  have h := flat_axes hΓ hf (Z p).1 (W p).1
  rw [e] at h
  have d : fderiv ℝ Γ p (W p) (Z p).1 =
      fderiv ℝ Γ p (Z p) (W p).1 + fderiv ℝ Γ p (0,normal Γ W p) (Z p).1 := by
    have w : ((W p).1,Γ p (W p).1) + ((0 : B),normal Γ W p) = W p := by
      apply Prod.ext <;> simp [normal]
    rw [h,← add_apply,← map_add,w]
  have dz := normal_derivative hΓ hZ (W p)
  rw [hz.fderiv_eq,fderiv_const_apply,zero_apply,eq_comm,sub_eq_zero] at dz
  rw [normal_derivative hΓ hW]
  unfold normal lieBracket
  rw [Prod.snd_sub,Prod.fst_sub,map_sub,dz,d]
  unfold normal
  abel

end Bott

end NonlinearBKNMorphism.Linearization.RealChart
