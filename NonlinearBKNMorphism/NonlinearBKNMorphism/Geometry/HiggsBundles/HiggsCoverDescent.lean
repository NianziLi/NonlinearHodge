import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsMorphisms
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Descent of Higgs morphisms through a holomorphic covering -/

noncomputable section
open CategoryTheory
open scoped Manifold Topology
namespace NonlinearHodge.PaperGeometry.HiggsMorphisms

universe u
local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)

theorem localSections_of_cover {U X : ComplexManifold.{u}} {q : U.carrier → X.carrier}
    (surj : Function.Surjective q) (hol : IsLocalDiffeomorph J(U) J(X) 1 q) :
    LocalSections U X q where
  sectionAt x := by
    obtain ⟨a,rfl⟩ := surj x
    exact ⟨(hol a).localInverse, (hol a).mdifferentiableAt_localInverse one_ne_zero,
      (hol a).localInverse_eventuallyEq_right⟩

/-- The derivative of a holomorphic local diffeomorphism is onto at
the chosen lift; the right inverse is the derivative of its local inverse. -/
theorem surjective_mfderiv_of_localDiffeomorph {X Y : ComplexManifold.{u}}
    {q : X.carrier → Y.carrier} {a : X.carrier} (h : IsLocalDiffeomorphAt J(X) J(Y) 1 q a) :
    Function.Surjective (mfderiv J(X) J(Y) q a) := by
  intro v
  let s := h.localInverse
  have hs : s (q a) = a := h.localInverse_left_inv h.localInverse_mem_target
  have hc : mfderiv J(Y) J(Y) (q ∘ s) (q a) = mfderiv J(Y) J(Y) id (q a) :=
    h.localInverse_eventuallyEq_right.mfderiv_eq
  refine ⟨mfderiv J(Y) J(X) s (q a) v, ?_⟩
  have hv := congrArg (fun L : Y.model →L[ℂ] Y.model => L v) hc
  rw [mfderiv_comp_of_eq (h.mdifferentiableAt one_ne_zero) (h.mdifferentiableAt_localInverse one_ne_zero) hs,
    mfderiv_id] at hv
  change (mfderiv J(X) J(Y) q (s (q a))) (mfderiv J(Y) J(X) s (q a) v) = v at hv
  rw [hs] at hv
  exact hv

variable {S T : ComplexManifold.{u}} {X Y : Object S} {X' Y' : Object T}

/-- A Higgs arrow on the covering space determines a Higgs arrow below
when the fields there are pullbacks through the total and base coverings. -/
theorem comparison_of_pullback (p : T.carrier → S.carrier)
    (baseCover : IsLocalDiffeomorph J(T) J(S) 1 p)
    (q : X'.total.carrier → X.total.carrier) (r : Y'.total.carrier → Y.total.carrier)
    (onto : Function.Surjective q) (sourceCover : IsLocalDiffeomorph J(X'.total) J(X.total) 1 q)
    (targetHol : MDifferentiable J(Y'.total) J(Y.total) r)
    (overX : ∀ a, X.projection (q a) = p (X'.projection a))
    (overY : ∀ c, Y.projection (r c) = p (Y'.projection c))
    (thetaX : ∀ a v, mfderiv J(X'.total) J(X.total) q a (X'.theta a v) =
      X.theta (q a) (mfderiv J(T) J(S) p (X'.projection a) v))
    (thetaY : ∀ c v, mfderiv J(Y'.total) J(Y.total) r c (Y'.theta c v) =
      Y.theta (r c) (mfderiv J(T) J(S) p (Y'.projection c) v))
    (F : X.total.carrier → Y.total.carrier) (F' : Hom X' Y')
    (square : F ∘ q = r ∘ F'.map) : LocalComparison X Y F := by
  refine ⟨X'.total, q, sourceCover.mdifferentiable one_ne_zero, localSections_of_cover onto sourceCover, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := onto x
    have ha : F (q a) = r (F'.map a) := congrFun square a
    rw [ha, overY, F'.over, overX]
  · rw [square]
    exact targetHol.comp F'.map.holomorphic
  · intro x b
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨v,hv⟩ := surjective_mfderiv_of_localDiffeomorph (baseCover (X'.projection a)) b
    refine ⟨a,X'.theta a v,rfl,(thetaX a v).trans (congrArg (X.theta (q a)) hv), ?_⟩
    have ha : F (q a) = r (F'.map a) := congrFun square a
    erw [square, mfderiv_comp_apply _ (targetHol _) (F'.map.holomorphic _),
      F'.intertwines, thetaY, F'.over, hv, ha]

end NonlinearHodge.PaperGeometry.HiggsMorphisms
