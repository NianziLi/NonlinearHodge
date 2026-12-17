import ComplexFiberBundle.Geometry.HiggsBundles.HiggsPullback

/-! # Descent of a Higgs field through a local biholomorphism -/

noncomputable section
open Filter Set Bundle VectorField
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HiggsMorphisms

universe u
local notation "J(" X ")" => 𝓘(ℂ,ComplexManifold.model X)
variable {S : ComplexManifold.{u}} (X : Object S) (M : ComplexManifold.{u})
variable (q : X.total.carrier → M.carrier)
variable (proj : ComplexManifold.HolomorphicMap M S)
variable (loc : IsLocalDiffeomorph J(X.total) J(M) ⊤ q) (surj : Function.Surjective q)
variable (over : ∀ a, proj (q a) = X.projection a)

variable (compatible : ∀ a b, q a = q b → ∀ v : S.model,
  mfderiv J(X.total) J(M) q a (X.theta a v) = mfderiv J(X.total) J(M) q b (X.theta b v))

/-- Descent of the vertical coefficient, using any lift of the point. -/
def descendedTheta (x : M.carrier) : S.model →L[ℂ] M.model :=
  (mfderiv J(X.total) J(M) q (surj x).choose).comp (X.theta (surj x).choose)

theorem descendedTheta_on_lift
    (compatible : ∀ a b, q a = q b → ∀ v : S.model,
      mfderiv J(X.total) J(M) q a (X.theta a v) = mfderiv J(X.total) J(M) q b (X.theta b v))
    (a : X.total.carrier) (v : S.model) :
    descendedTheta X M q surj (q a) v = mfderiv J(X.total) J(M) q a (X.theta a v) :=
  compatible (surj (q a)).choose a (surj (q a)).choose_spec v

private theorem descendedProjection_mfderiv
    (loc : IsLocalDiffeomorph J(X.total) J(M) ⊤ q)
    (over : ∀ a, proj (q a) = X.projection a) (a : X.total.carrier) :
    (mfderiv J(M) J(S) proj (q a)).comp (mfderiv J(X.total) J(M) q a) =
      mfderiv J(X.total) J(S) X.projection a := by
  calc
    _ = mfderiv J(X.total) J(S) (proj ∘ q) a :=
      (mfderiv_comp a (proj.holomorphic _) ((loc a).mdifferentiableAt (by simp))).symm
    _ = _ := by rw [show proj ∘ q = X.projection from funext over]

private theorem descendedField_holomorphicAt
    (loc : IsLocalDiffeomorph J(X.total) J(M) ⊤ q)
    (over : ∀ a, proj (q a) = X.projection a)
    (compatible : ∀ a b, q a = q b → ∀ v : S.model,
      mfderiv J(X.total) J(M) q a (X.theta a v) = mfderiv J(X.total) J(M) q b (X.theta b v))
    (O : Set S.carrier) (hO : IsOpen O) (v : Field S)
    (hv : MDifferentiableOn J(S) J(S).tangent (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) O)
    (x : M.carrier) (hx : proj x ∈ O) :
    MDifferentiableAt J(M) J(M).tangent
      (fun y => (⟨y,descendedTheta X M q surj y (v (proj y))⟩ : TangentBundle J(M) M.carrier)) x := by
  obtain ⟨a,rfl⟩ := surj x
  let s := (loc a).localInverse
  let V (z : X.total.carrier) := (⟨z,X.theta z (v (X.projection z))⟩ : TangentBundle J(X.total) X.total.carrier)
  have ha : X.projection a ∈ O := over a ▸ hx
  have hV : MDifferentiableAt J(X.total) J(X.total).tangent V a :=
    (X.holomorphic O hO v hv a ha).mdifferentiableAt
      ((hO.preimage X.projection.holomorphic.continuous).mem_nhds ha)
  have hs : s (q a) = a := (loc a).localInverse_left_inv (loc a).localInverse_mem_target
  have hd : MDifferentiableAt J(X.total) J(X.total).tangent V (s (q a)) := by rwa [hs]
  have H := ((loc.contMDiff.contMDiff_tangentMap (m := 1) le_top).mdifferentiableAt one_ne_zero).comp
    (q a) (hd.comp (q a) ((loc a).mdifferentiableAt_localInverse (by simp)))
  apply H.congr_of_eventuallyEq
  filter_upwards [s.open_source.mem_nhds (loc a).localInverse_mem_source] with y hy
  have e : q (s y) = y := (loc a).localInverse_right_inv hy
  have hbase := (over (s y)).symm.trans (congrArg proj e)
  apply Bundle.TotalSpace.ext
  · exact e.symm
  · apply heq_of_eq
    change descendedTheta X M q surj y (v (proj y)) =
      mfderiv J(X.total) J(M) q (s y) (X.theta (s y) (v (X.projection (s y))))
    have h := descendedTheta_on_lift X M q surj compatible (s y) (v (proj y))
    rw [e] at h
    change X.projection (s y) = proj y at hbase
    rw [hbase]
    exact h

/-- A compatible Higgs field above a surjective local biholomorphism
defines an actual nonlinear Higgs object downstairs. -/
def descendCover : Object S where
  total := M
  projection := proj
  surj := fun s => by obtain ⟨a,ha⟩ := X.surj s; exact ⟨q a,(over a).trans ha⟩
  submersive x := by
    obtain ⟨a,rfl⟩ := surj x
    intro b
    obtain ⟨u,hu⟩ := X.submersive a b
    exact ⟨mfderiv J(X.total) J(M) q a u,
      (congrArg (fun L : X.total.model →L[ℂ] S.model => L u)
        (descendedProjection_mfderiv X M q proj loc over a)).trans hu⟩
  theta := descendedTheta X M q surj
  vertical x b := by
    obtain ⟨a,rfl⟩ := surj x
    have h := descendedTheta_on_lift X M q surj compatible a (show S.model from b)
    exact (congrArg (fun t : M.model => mfderiv J(M) J(S) proj (q a) t) h).trans
      ((congrArg (fun L : X.total.model →L[ℂ] S.model => L (X.theta a b))
        (descendedProjection_mfderiv X M q proj loc over a)).trans (X.vertical a b))
  holomorphic O hO v hv x hx :=
    (descendedField_holomorphicAt X M q proj surj loc over compatible O hO v hv x hx).mdifferentiableWithinAt
  commutation O hO v w hv hw x hx := by
    let := FiniteDimensional.completeSpace ℂ M.model
    let := FiniteDimensional.completeSpace ℂ X.total.model
    obtain ⟨a,rfl⟩ := surj x
    let F (b : Field S) (y : M.carrier) : TangentSpace J(M) y := descendedTheta X M q surj y (b (proj y))
    let G (b : Field S) (z : X.total.carrier) := X.theta z (b (X.projection z))
    have equiv (b : Field S) : mpullback J(X.total) J(M) q (F b) = G b := by
      funext z
      rw [mpullback_apply]
      apply (mfderiv_invertible_of_localDiffeomorphAt (loc z)).inverse_apply_eq.mpr
      change descendedTheta X M q surj (q z) (b (proj (q z))) =
        mfderiv J(X.total) J(M) q z (X.theta z (b (X.projection z)))
      rw [over z]
      exact descendedTheta_on_lift X M q surj compatible z (b (X.projection z))
    have hV := descendedField_holomorphicAt X M q proj surj loc over compatible O hO v hv (q a) hx
    have hW := descendedField_holomorphicAt X M q proj surj loc over compatible O hO w hw (q a) hx
    have h := mpullback_mlieBracket hV hW (loc a).contMDiffAt le_top
    change mpullback J(X.total) J(M) q (mlieBracket J(M) (F v) (F w)) a =
      mlieBracket J(X.total) (mpullback J(X.total) J(M) q (F v)) (mpullback J(X.total) J(M) q (F w)) a at h
    rw [equiv v,equiv w,X.commutation O hO v w hv hw a (over a ▸ hx),mpullback_apply,
      (mfderiv_invertible_of_localDiffeomorphAt (loc a)).inverse_apply_eq,map_zero] at h
    exact h

end NonlinearHodge.PaperGeometry.HiggsMorphisms
