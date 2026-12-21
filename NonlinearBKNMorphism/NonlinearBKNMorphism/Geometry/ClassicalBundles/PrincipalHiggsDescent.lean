import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalClasses

/-!
# Principal Higgs fields and adjoint-valued forms

Only type and invariance are needed for the pointwise comparison. The
descent therefore also applies to almost Higgs fields without imposing
integrability equations.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open ComplexFiberBundle.Geometry.HarmonicMetrics

/-- Right-invariant vertical-valued forms of type (1,0) on the base. -/
structure InvariantHiggs where
  field : ∀ p : P, S.model →ₗ[ℂ] verticalSpace D p
  invariant : ∀ p g v, mfderiv J J (fun z => D.right z g) p (field p v).val =
    (field (D.right p g) v).val

abbrev AdForm := ∀ s : S.carrier, S.model →ₗ[ℂ] adFiber D s

def toAdForm (T : InvariantHiggs D) : AdForm D := fun s =>
  let p := based D s (D.charts s).some
  (qP D p).toLinearMap.comp (T.field p.val)

theorem qP_field (T : InvariantHiggs D) {s : S.carrier} (p : FiberPoint D s) (v : S.model) :
    qP D p (T.field p.val v) = toAdForm D T s v := by
  let q := based D s (D.charts s).some
  change _ = qP D q (T.field q.val v)
  refine (qP_eq_iff D p q _ _).mpr ?_
  obtain ⟨g,hg⟩ := move_surjective D p q
  refine ⟨g,hg,(T.invariant p.val g v).trans ?_⟩
  exact congrArg (fun x : FiberPoint D s => (T.field x.val v).val) hg

def ofAdForm (A : AdForm D) : InvariantHiggs D where
  field p := (qP D (s := D.proj p) ⟨p,rfl⟩).symm.toLinearMap.comp (A (D.proj p))
  invariant := by
    intro p g v
    let r : FiberPoint D (D.proj p) := ⟨p,rfl⟩
    let w := fun t : P => (qP D (s := D.proj t) ⟨t,rfl⟩).symm (A (D.proj t) v)
    have hw (s : S.carrier) (x : FiberPoint D s) : qP D x (w x.val) = A s v := by
      rcases x with ⟨x,rfl⟩
      exact LinearEquiv.apply_symm_apply _ _
    have e := (qP_eq_iff D r (move D r g) (w p) (w (D.right p g))).mp
      ((hw _ r).trans (hw _ (move D r g)).symm)
    obtain ⟨k,hk,h⟩ := e
    have : k = g := move_injective D r hk
    subst k
    exact h

def higgsDescent : InvariantHiggs D ≃ AdForm D where
  toFun := toAdForm D
  invFun := ofAdForm D
  left_inv T := by
    have h : (ofAdForm D (toAdForm D T)).field = T.field := by
      funext p
      apply LinearMap.ext
      intro v
      let r : FiberPoint D (D.proj p) := ⟨p,rfl⟩
      change (qP D r).symm (toAdForm D T (D.proj p) v) = T.field p v
      rw [← qP_field D T r,LinearEquiv.symm_apply_apply]
    exact (show ∀ a b : InvariantHiggs D, a.field = b.field → a = b by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ h
      change a = b at h
      subst b
      rfl) _ _ h
  right_inv A := by
    funext s
    apply LinearMap.ext
    intro v
    rw [← qP_field D _ (based D s (D.charts s).some)]
    have hw (s : S.carrier) (x : FiberPoint D s) :
        qP D x ((ofAdForm D A).field x.val v) = A s v := by
      rcases x with ⟨x,rfl⟩
      exact LinearEquiv.apply_symm_apply _ _
    exact hw _ _

theorem field_adjoint_formula (T : InvariantHiggs D) {s : S.carrier}
    (p : FiberPoint D s) (g : G.carrier) (v : S.model) :
    T.field (D.right p.val g) v =
      fundamentalEquiv D (D.right p.val g) (localAd G g⁻¹ ((toAdForm D T s v).val p)) := by
  apply Subtype.ext
  rw [← T.invariant,← qP_field D T p]
  obtain ⟨a,h⟩ := (fundamentalEquiv D p.val).surjective (T.field p.val v)
  rw [← h,qP_fundamental,adClass_at]
  exact right_fundamental D p.val g a

end NonlinearBKNMorphism.ClassicalBundles.Principal
