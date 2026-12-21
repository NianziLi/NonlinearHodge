import NonlinearBKNMorphism.Geometry.FlatBundles.CompleteBundleCategory

/-! # Principal monodromy on the original fibers of a complete connection -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory

namespace NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle

universe u

variable {B : ComplexManifold.{u}} (X : CompleteBundle B)
  {G : Type u} [Group G]

/-- A principal right action on a complete bundle, presented by its
actual holomorphic maps preserving the tangent splitting and by
identifications of the geometric fibers with the structure group. -/
structure PrincipalRightAction where
  right : G → (X ⟶ X)
  frame : ∀ s : B.carrier, G ≃ {x : X.total.carrier // X.projection.toFun x = s}
  action : ∀ s y g, ((right g).val.toFun (frame s y).val) = (frame s (y * g)).val

/-- The geometric fiber identified with the fiber of the horizontal
product coordinates. -/
def originalFiberFrame (s : B.carrier) :
    X.fiber.carrier ≃ {x : X.total.carrier // X.projection.toFun x = s} := by
  let A := X.horizontalProducts
  exact
    { toFun := fun y => ⟨A.originalEquiv ⟨s, y⟩, A.originalEquiv_proj _⟩
      invFun := fun p => (A.originalEquiv.symm p.val).2
      left_inv := fun y => congrArg (fun z => z.2) (A.originalEquiv.symm_apply_apply ⟨s, y⟩)
      right_inv := fun p => by
        apply Subtype.ext
        have h : (A.originalEquiv.symm p.val).1 = s := by
          rw [← A.originalEquiv_proj, A.originalEquiv.apply_symm_apply]
          exact p.property
        have eq : (⟨s, (A.originalEquiv.symm p.val).2⟩ : A.core.TotalSpace) = A.originalEquiv.symm p.val :=
          Bundle.TotalSpace.ext h.symm (heq_of_eq rfl)
        exact (congrArg A.originalEquiv eq).trans (A.originalEquiv.apply_symm_apply _) }

variable (R : X.PrincipalRightAction (G := G))

/-- Comparing the chosen principal frame with the horizontal product
coordinates at each point. -/
def principalFiberFrame (s : B.carrier) : G ≃ X.fiber.carrier :=
  (R.frame s).trans (X.originalFiberFrame s).symm

local notation "T" => ((monodromy (B := B)).obj X)
local notation "e" => X.principalFiberFrame R

private theorem right_in_frames (s : FundamentalGroupoid B.carrier) (y g : G) :
    (((monodromy (B := B)).map (R.right g)).app s).toFun (e s.as y) = e s.as (y * g) := by
  let A := X.horizontalProducts
  have hy : A.originalEquiv ⟨s.as, e s.as y⟩ = (R.frame s.as y).val :=
    congrArg Subtype.val ((X.originalFiberFrame s.as).apply_symm_apply (R.frame s.as y))
  change (A.originalEquiv.symm ((R.right g).val.toFun
    (A.originalEquiv ⟨s.as, e s.as y⟩))).2 = e s.as (y * g)
  rw [hy, R.action]
  rfl

/-- Parallel transport of the complete tangent splitting, expressed in
the original principal fibers. -/
def principalTransportValue {s t : FundamentalGroupoid B.carrier} (a : s ⟶ t)
    (y : G) : G :=
  (e t.as).symm (((T).map a).toFun (e s.as y))

/-- Functoriality for the actual splitting-preserving right translations
forces the original principal transport to commute with right multiplication. -/
theorem principalTransportValue_right {s t : FundamentalGroupoid B.carrier}
    (a : s ⟶ t) (y g : G) :
    X.principalTransportValue R a (y * g) = X.principalTransportValue R a y * g := by
  let N := (monodromy (B := B)).map (R.right g)
  have h := congrArg (fun k : (T).obj s ⟶ (T).obj t => k.toFun (e s.as y)) (N.naturality a).symm
  change ((T).map a).toFun ((N.app s).toFun (e s.as y)) =
    (N.app t).toFun (((T).map a).toFun (e s.as y)) at h
  have h₁ : (N.app s).toFun (e s.as y) = e s.as (y * g) := X.right_in_frames R s y g
  let z := X.principalTransportValue R a y
  have hz : e t.as z = ((T).map a).toFun (e s.as y) := (e t.as).apply_symm_apply _
  have h₂ : (N.app t).toFun (e t.as z) = e t.as (z * g) := X.right_in_frames R t z g
  rw [h₁, ← hz, h₂] at h
  change (e t.as).symm (((T).map a).toFun (e s.as (y * g))) = z * g
  rw [h, (e t.as).symm_apply_apply]

variable [LocallyPathConnectedSpace B.carrier]

/-- In the original fiber frames, transport is a functor with values in
the one-object category of the structure group. -/
def principalGroupTransport : FundamentalGroupoid B.carrier ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map a := X.principalTransportValue R a 1
  map_id s := by
    change (e s.as).symm (((T).map (𝟙 s)).toFun (e s.as 1)) = 1
    rw [(T).map_id]
    exact (e s.as).symm_apply_apply 1
  map_comp {x y z} a b := by
    change X.principalTransportValue R (a ≫ b) 1 =
      X.principalTransportValue R b 1 * X.principalTransportValue R a 1
    have eq : X.principalTransportValue R (a ≫ b) 1 =
        X.principalTransportValue R b (X.principalTransportValue R a 1) := by
      unfold principalTransportValue
      rw [(T).map_comp]
      exact congrArg (fun w => (e z.as).symm (((T).map b).toFun w))
        ((e y.as).apply_symm_apply (((T).map a).toFun (e x.as 1))).symm
    rw [eq]
    simpa only [one_mul] using X.principalTransportValue_right R b 1 (X.principalTransportValue R a 1)

/-- Actual principal monodromy of the complete tangent splitting,
based at a point and using the chosen frame of its original fiber. -/
def principalMonodromy (s : B.carrier) : FundamentalGroup B.carrier s →* G where
  toFun a := (X.principalGroupTransport R).map a.asHom
  map_one' := (X.principalGroupTransport R).map_id (.mk s)
  map_mul' a b := (X.principalGroupTransport R).map_comp b.asHom a.asHom

end NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle
