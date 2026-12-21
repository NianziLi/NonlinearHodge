import NonlinearBKNMorphism.Geometry.HarmonicMetric.HarmonicReduction
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy

/-! # Descent of orbit-valued harmonic metrics to the relative tangent bundle -/

noncomputable section
open Function
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.SuspendedMetric

universe u
variable {G Γ E : Type u} [Group G] [Group Γ] [MulAction Γ E]
variable (Y : ComplexManifold.{u}) [MulAction G Y.carrier]
local notation "J" => 𝓘(ℂ,Y.model)

abbrev Pair := Y.carrier × (Y.model × Y.model)
structure Tensor where
  eval : Pair Y → ℂ

variable (hol : ∀ g : G, MDifferentiable (𝓘(ℂ, Y.model)) (𝓘(ℂ, Y.model)) (fun y : Y.carrier => (g • y : Y.carrier)))

def jac (f : Y.carrier → Y.carrier) (y : Y.carrier) : Y.model →L[ℂ] Y.model :=
  mfderiv J J f y

theorem jac_id (y : Y.carrier) : jac Y id y = ContinuousLinearMap.id ℂ Y.model := mfderiv_id

theorem jac_comp {f g : Y.carrier → Y.carrier} (y : Y.carrier)
    (hg : MDifferentiableAt J J g (f y)) (hf : MDifferentiableAt J J f y) :
    jac Y (g ∘ f) y = (jac Y g (f y)).comp (jac Y f y) := mfderiv_comp y hg hf

/-- Action on two tangent vectors at the same point of the reference fiber. -/
def tangentPair (g : G) (t : Pair Y) : Pair Y :=
  (g • t.1, jac Y (fun y : Y.carrier => g • y) t.1 t.2.1,
    jac Y (fun y : Y.carrier => g • y) t.1 t.2.2)

theorem tangentPair_one (z : Pair Y) : tangentPair Y (1 : G) z = z := by
  rcases z with ⟨y,u,v⟩
  have h : (fun z : Y.carrier => (1 : G) • z) = id := funext (one_smul G)
  unfold tangentPair
  rw [h,jac_id]
  simp

include hol in
theorem tangentPair_mul (g h : G) (z : Pair Y) :
    tangentPair Y (g*h) z = tangentPair Y g (tangentPair Y h z) := by
  have he : (fun y : Y.carrier => (g*h) • y) =
      (fun y : Y.carrier => g • y) ∘ (fun y : Y.carrier => h • y) := funext (mul_smul g h)
  unfold tangentPair
  rw [he, jac_comp Y (f := fun y : Y.carrier => h • y) (g := fun y : Y.carrier => g • y) z.1 (hol g _) (hol h _)]
  simp [mul_smul]

def pullAction : MulAction G (Tensor Y) where
  smul g ω := ⟨fun t => ω.eval (tangentPair Y g⁻¹ t)⟩
  one_smul ω := by
    change Tensor.mk (fun z => ω.eval (tangentPair Y (1 : G)⁻¹ z)) = ω
    simp [tangentPair_one]
  mul_smul g h ω := by
    change Tensor.mk (fun z => ω.eval (tangentPair Y (g*h)⁻¹ z)) =
      Tensor.mk (fun z => ω.eval (tangentPair Y h⁻¹ (tangentPair Y g⁻¹ z)))
    simp [mul_inv_rev,tangentPair_mul Y hol]

/-- The Hermitian form is linear in its second argument. -/
structure PositiveHermitian (ω : Tensor Y) : Prop where
  add (y u v w) : ω.eval (y,u,v+w) = ω.eval (y,u,v) + ω.eval (y,u,w)
  smul (c : ℂ) (y u v) : ω.eval (y,u,c • v) = c * ω.eval (y,u,v)
  hermitian (y u v) : ω.eval (y,u,v) = star (ω.eval (y,v,u))
  positive (y) (u : Y.model) (hu : u ≠ 0) : 0 < (ω.eval (y,u,u)).re

include hol in
theorem injective_tangent (g : G) (y : Y.carrier) :
    Function.Injective (jac Y (fun z : Y.carrier => g • z) y) := by
  apply Function.LeftInverse.injective (g := mfderiv J J (fun z : Y.carrier => g⁻¹ • z) (g • y))
  intro v
  have he : (fun z : Y.carrier => g⁻¹ • z) ∘ (fun z : Y.carrier => g • z) = id :=
    funext (inv_smul_smul g)
  change ((jac Y (fun z : Y.carrier => g⁻¹ • z) (g • y)).comp (jac Y (fun z : Y.carrier => g • z) y)) v = v
  rw [← jac_comp Y (f := fun z : Y.carrier => g • z) (g := fun z : Y.carrier => g⁻¹ • z) y (hol g⁻¹ _) (hol g _), he, jac_id]
  rfl

theorem positiveHermitian_pull (g : G) (ω : Tensor Y) (good : PositiveHermitian Y ω) :
    PositiveHermitian Y ((pullAction Y hol).smul g ω) where
  add y u v w := by
    change ω.eval (_,_,jac Y _ y (v+w)) = _
    rw [map_add,good.add]
    rfl
  smul c y u v := by
    change ω.eval (_,_,jac Y _ y (c • v)) = _
    rw [map_smul,good.smul]
    rfl
  hermitian y u v := good.hermitian _ _ _
  positive y u hu := good.positive _ _ (fun h => hu ((injective_tangent Y hol g⁻¹ y) (h.trans (map_zero _).symm)))

variable (ρ : Γ →* G)
def deckPairs : MulAction Γ (Pair Y) where
  smul γ t := tangentPair Y (ρ γ) t
  one_smul z := by change tangentPair Y (ρ 1) z = z; rw [map_one,tangentPair_one]
  mul_smul a b z := by change tangentPair Y (ρ (a*b)) z = _; rw [map_mul,tangentPair_mul Y hol]; rfl

/-- Pairs of vertical vectors in the suspension, presented by two fiber
vectors at y above the same lift of the base point. -/
abbrev VerticalPairs (E : Type u) [MulAction Γ E] :=
  @Suspension.Total Γ E (Pair Y) _ _ (deckPairs Y hol ρ)

variable (ω : Tensor Y)
local notation "K" => @MulAction.stabilizer G (Tensor Y) _ (pullAction Y hol) ω

/-- Apply the actual push-forward action on Hermitian tensors to the
coset selected by the harmonic map. -/
def family (H : E → G ⧸ K) (x : E) : Tensor Y := by
  letI := pullAction Y hol
  exact MulAction.ofQuotientStabilizer G ω (H x)

theorem family_on_coset (g : G) : family Y hol ω (fun _ : E => QuotientGroup.mk g) =
    fun _ => (pullAction Y hol).smul g ω := rfl

theorem family_positive (H : E → G ⧸ K) (x : E) (good : PositiveHermitian Y ω) :
    PositiveHermitian Y (family Y hol ω H x) := by
  letI := pullAction Y hol
  obtain ⟨g,hg⟩ := MulAction.ofQuotientStabilizer_mem_orbit G ω (H x)
  change PositiveHermitian Y (MulAction.ofQuotientStabilizer G ω (H x))
  rw [← hg]
  exact positiveHermitian_pull Y hol g ω good

theorem evaluation_invariant (H : E → G ⧸ K) (equiv : ∀ γ x, H (γ • x) = ρ γ • H x)
    (γ : Γ) (x : E) (z : Pair Y) :
    (family Y hol ω H (γ • x)).eval (tangentPair Y (ρ γ) z) = (family Y hol ω H x).eval z := by
  letI := pullAction Y hol
  have hh : family Y hol ω H (γ • x) = ρ γ • family Y hol ω H x := by
    unfold family
    rw [equiv,MulAction.ofQuotientStabilizer_smul]
  rw [hh]
  change (family Y hol ω H x).eval (tangentPair Y (ρ γ)⁻¹ (tangentPair Y (ρ γ) z)) = _
  rw [← tangentPair_mul Y hol,inv_mul_cancel,tangentPair_one]

def descend (H : E → G ⧸ K) (equiv : ∀ γ x, H (γ • x) = ρ γ • H x) :
    VerticalPairs Y hol ρ E → ℂ := Quotient.lift (fun z : E × Pair Y => (family Y hol ω H z.1).eval z.2)
  (by
    intro a b hab
    obtain ⟨γ,hγ⟩ := hab
    change (γ • b.1,tangentPair Y (ρ γ) b.2) = a at hγ
    subst a
    exact evaluation_invariant Y hol ρ ω H equiv γ b.1 b.2)

/-- The Donaldson–Corlette analytic existence statement is an input.
The tensor below, its well-definedness on actual quotient representatives,
and Hermitian positivity on every fiber are proved in Lean. -/
theorem exists_harmonic_fiber_metric
    (harmonic : (E → G ⧸ K) → Prop)
    (donaldsonCorlette : ∃ H, harmonic H ∧ ∀ γ x, H (γ • x) = ρ γ • H x)
    (good : PositiveHermitian Y ω) :
    ∃ w : VerticalPairs Y hol ρ E → ℂ, ∃ H : E → G ⧸ K, harmonic H ∧
      (∀ γ x, H (γ • x) = ρ γ • H x) ∧
      (∀ x t, w (Quotient.mk _ (x,t)) = (family Y hol ω H x).eval t) ∧
      ∀ x : E, PositiveHermitian Y (⟨fun t => w (Quotient.mk _ (x,t))⟩ : Tensor Y) := by
  obtain ⟨H,hh,he⟩ := donaldsonCorlette
  exact ⟨descend Y hol ρ ω H he,H,hh,he,fun _ _ => rfl, fun x => family_positive Y hol ω H x good⟩

end NonlinearHodge.PaperGeometry.SuspendedMetric
