import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilPrincipalMonodromy

/-! # Independence of principal monodromy from the fiber frame -/

noncomputable section

open CategoryTheory

namespace NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle

universe u

variable {B : ComplexManifold.{u}} (X : CompleteBundle B)
  {G : Type u} [Group G] (R R' : X.PrincipalRightAction (G := G))

/-- The element relating the two choices of origin in a principal fiber. -/
def principalFrameDisplacement (s : B.carrier) : G :=
  (R.frame s).symm (R'.frame s 1)

private theorem principalFiberFrame_change (sameRight : R.right = R'.right)
    (s : B.carrier) (y : G) :
    X.principalFiberFrame R' s y =
      X.principalFiberFrame R s (X.principalFrameDisplacement R R' s * y) := by
  apply congrArg (X.originalFiberFrame s).symm
  have hk : R.frame s (X.principalFrameDisplacement R R' s) = R'.frame s 1 :=
    (R.frame s).apply_symm_apply _
  apply Subtype.ext
  calc
    (R'.frame s y).val = ((R'.right y).val.toFun (R'.frame s 1).val) := by
      simpa only [one_mul] using (R'.action s 1 y).symm
    _ = ((R.right y).val.toFun (R.frame s (X.principalFrameDisplacement R R' s)).val) := by
      rw [sameRight, hk]
    _ = _ := R.action s (X.principalFrameDisplacement R R' s) y

/-- Changing the origin in the base fiber conjugates the monodromy
of the same principal action. -/
theorem principalMonodromy_changeFrame (sameRight : R.right = R'.right)
    (s : B.carrier) (a : FundamentalGroup B.carrier s) :
    X.principalMonodromy R' s a =
      (X.principalFrameDisplacement R R' s)⁻¹ * X.principalMonodromy R s a *
        X.principalFrameDisplacement R R' s := by
  let k := X.principalFrameDisplacement R R' s
  let e := X.principalFiberFrame R s
  let e' := X.principalFiberFrame R' s
  let T := (monodromy (B := B)).obj X
  let v := X.principalMonodromy R s a
  let v' := X.principalMonodromy R' s a
  have frame (y : G) : e' y = e (k * y) :=
    X.principalFiberFrame_change R R' sameRight s y
  have start : e' 1 = e k := by simpa only [mul_one] using frame 1
  have target : e' v' = (T.map a.asHom).toFun (e' 1) := e'.apply_symm_apply _
  have transport : X.principalTransportValue R a.asHom k = v * k := by
    simpa only [one_mul] using! X.principalTransportValue_right R a.asHom 1 k
  have compare : k * v' = v * k := by
    apply e.injective
    rw [← frame, target, start, ← transport]
    exact (e.apply_symm_apply _).symm
  change v' = k⁻¹ * v * k
  simpa only [mul_assoc, inv_mul_cancel_left] using congrArg (fun y => k⁻¹ * y) compare

end NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle

namespace NonlinearHodge.PaperGeometry.Weil

open FlatCharts

variable {A L G : Type} [CommGroup A] [Group L] [Group G]
  [TopologicalSpace (A × L)] [IsTopologicalGroup (A × L)] [SimplyConnectedSpace (A × L)]
  [TopologicalSpace G]
  (p : A × L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  {B : ComplexManifold} [LocallyPathConnectedSpace B.carrier] (X : CompleteBundle B) (R R' : X.PrincipalRightAction (G := G))
  {genus : ℕ} {s : B.carrier} (presentation : FundamentalGroup B.carrier s ≃* SurfaceGroup genus)

/-- The surface class computed from principal parallel transport is independent
of the chosen origin in each principal fiber. Conjugation by a lift of the
change of frame fixes the lifted relator because the covering kernel is central. -/
theorem principalSurfaceClass_changeFrame (sameRight : R.right = R'.right) :
    principalSurfaceClass p cover onto X R presentation =
      principalSurfaceClass p cover onto X R' presentation := by
  let k := X.principalFrameDisplacement R R' s
  let u := (onto k).choose
  have hu : p u = k := (onto k).choose_spec
  let ρ := principalSurfaceRepresentation X R presentation
  let ρ' := principalSurfaceRepresentation X R' presentation
  let lift (j : Fin genus × Bool) := (onto (ρ (PresentedGroup.of j))).choose
  have hl (j : Fin genus × Bool) : p (lift j) = ρ (PresentedGroup.of j) :=
    (onto (ρ (PresentedGroup.of j))).choose_spec
  let conjugation := (MulAut.conj u⁻¹).toMonoidHom
  let lift' := conjugation ∘ lift
  have hl' (j : Fin genus × Bool) : p (lift' j) = ρ' (PresentedGroup.of j) := by
    have h := X.principalMonodromy_changeFrame R R' sameRight s
      (presentation.symm (PresentedGroup.of j))
    change p (u⁻¹ * lift j * (u⁻¹)⁻¹) = ρ' (PresentedGroup.of j)
    rw [inv_inv, map_mul, map_mul, map_inv, hu, hl]
    exact h.symm
  rw [principalSurfaceClass_eq p cover onto X R presentation lift hl,
    principalSurfaceClass_eq p cover onto X R' presentation lift' hl']
  unfold surfaceFundamentalClass
  apply congrArg (fundamentalGroupEquivCoverKernel p cover onto).symm
  apply Subtype.ext
  change handleWord lift (List.finRange genus) = handleWord (conjugation ∘ lift) (List.finRange genus)
  rw [← map_handleWord conjugation]
  let z := deckWord p ρ lift hl
  have central : z.val ∈ Subgroup.center (A × L) := covering_kernel_le_center p cover z.property
  change z.val = u⁻¹ * z.val * (u⁻¹)⁻¹
  rw [inv_inv, Subgroup.mem_center_iff.mp central u⁻¹, mul_assoc, inv_mul_cancel, mul_one]

end NonlinearHodge.PaperGeometry.Weil
