import ComplexFiberBundle.Geometry.PeriodMaps.RankOneHiggsQuotient
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinTwist

/-! # Both rank-one reconstruction identities with the quotient Higgs field -/

noncomputable section
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

universe u
variable {k : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)
local notation "C" => Coordinates R
local notation "W" => E × (Z × Z)
variable (π : E → MarkedPeriodMatrix k) (X : E → FamilyEnd k) (Y : E → (FamilyEnd k)ˣ)

private def periodA (y : R ≃ₗ[ℝ] R) : C →ₗ[ℝ] C where
  toFun := structureA y
  map_add' a b := by simp [structureA,map_add,neg_add,add_comm]
  map_smul' c a := by simp [structureA,map_smul,smul_neg]

private def periodB : C →ₗ[ℝ] C where
  toFun := structureB
  map_add' a b := by simp [structureB,neg_add,add_comm]
  map_smul' c a := by simp [structureB,smul_neg]

private theorem periodTwist_inverse (y : R ≃L[ℝ] R) (z : C) :
    HitchinTwist.twist (periodA y.toLinearEquiv) periodB (inversePeriodTwist y z) = z :=
  HitchinTwist.twist_inverse (periodA y.toLinearEquiv) periodB (structureA_sq _) structureB_sq
    (fun w => by
      simpa [periodA,periodB] using! (congrArg Neg.neg (structures_anticommute y.toLinearEquiv w)).symm) z

/-- The antiholomorphic part in cotangent coordinates of the lift obtained
by keeping the de Rham logarithmic periods fixed. -/
def cotangentAntiholomorphicGM (b u : E) (z : C) : Z × Z :=
  let P := fun t => periodMatrixParts (π t)
  let H := fun v : E => deriv (fun r : ℝ =>
    horizontalCoordinates (P (b + r • v)).1 (P (b + r • v)).2 z) 0
  let anti (f : C → R × R) (i : Fin k) :=
    star (holVariation (star (complexCoordinate (f (H u)) i))
      (star (complexCoordinate (f (H (Complex.I • u))) i)))
  (anti Prod.fst,anti Prod.snd)

/-- The (0,1) Gauss–Manin correction is the conjugate Higgs coefficient,
computed with the two relative complex structures. -/
theorem cotangentAntiholomorphicGM_eq (b u : E)
    (hπ : DifferentiableAt ℂ π b)
    (hY : (periodMatrixParts (π b)).2 = (Y b).val) (z : C) :
    cotangentAntiholomorphicGM π b u z =
      complexCotangentEquiv
        (structureB (structureA (familyYlin Y b)
          (pulledHiggs (periodMatrixParts (fderiv ℂ π b u)).1
            (periodMatrixParts (fderiv ℂ π b u)).2
            (horizontalCoordinates (periodMatrixParts (π b)).1 (periodMatrixParts (π b)).2 z).2))) := by
  apply Prod.ext
  · funext i
    let l := (LinearMap.proj i : R →ₗ[ℝ] ℝ)
    have h := (holomorphicFamily_conjugateHiggs π b u hπ (Y b) hY z l).1
    change holVariation _ _ = 0 at h
    have hz := congrArg (star : ℂ → ℂ) h
    have rhs : (complexCotangentEquiv
      (structureB (structureA (familyYlin Y b)
        (pulledHiggs (periodMatrixParts (fderiv ℂ π b u)).1
          (periodMatrixParts (fderiv ℂ π b u)).2
          (horizontalCoordinates (periodMatrixParts (π b)).1 (periodMatrixParts (π b)).2 z).2)))).1 i = 0 := by
      apply Complex.ext <;> simp [complexCotangentEquiv,complexPeriodCoordinates,complexCoordinate,
        pulledHiggs,realHiggs,structureA,structureB]
    rw [rhs]
    simpa only [star_zero] using! hz
  · funext i
    let l := (LinearMap.proj i : R →ₗ[ℝ] ℝ)
    have h := (holomorphicFamily_conjugateHiggs π b u hπ (Y b) hY z l).2
    exact h.symm

variable [FiniteDimensional ℂ E] [SecondCountableTopology E]
variable (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
variable (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val)
variable (hX : Continuous X) (hY : Continuous Y) (hπ : ContDiff ℂ ⊤ π)
local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

/-- The first twisted identity on the quotient. The inverse tangent
projection recovers the Higgs vector in the chosen cotangent sheet
before applying the two relative complex structures. -/
theorem dolbeaultGM_from_quotientHiggs (b u : E) (z : C) :
    let D := periodDolbeaultHiggs π X Y hx hy hX hY hπ
    let q : (vectorComplexManifold W).carrier → D.total.carrier := dolbeaultQuotientMap X Y
    let r := horizontalCoordinates (periodMatrixParts (π b)).1 (periodMatrixParts (π b)).2 z
    let a : W := (b,complexCotangentEquiv r)
    let L : W →L[ℂ] D.total.model := mfderiv J(vectorComplexManifold W) J(D.total) q a
    let h := L.inverse (D.theta (q a) u)
    L (0,cotangentAntiholomorphicGM π b u z) =
      L (0,complexCotangentEquiv
        (structureB (structureA (familyYlin Y b) (complexCotangentEquiv.symm h.2)))) := by
  intro D q r a L h
  have loc : IsLocalDiffeomorph J(vectorComplexManifold W) J(D.total) ⊤ q :=
    dolbeaultQuotientMap_localDiffeomorph π X Y hx hy hX hY hπ
  have inv : L.IsInvertible := HiggsMorphisms.mfderiv_invertible_of_localDiffeomorphAt (loc a)
  have ht : D.theta (q a) u = L (periodCotangentTheta π a u) :=
    periodDolbeaultHiggs_on_representative π X Y hx hy hX hY hπ a u
  have hh : h = periodCotangentTheta π a u := inv.inverse_apply_eq.mpr ht
  change h = periodCotangentTheta π (b,complexCotangentEquiv r) u at hh
  rw [periodCotangentTheta_real π b u r] at hh
  rw [hh]
  change L (0,cotangentAntiholomorphicGM π b u z) =
    L (0,complexCotangentEquiv (structureB (structureA (familyYlin Y b)
      (complexCotangentEquiv.symm (complexCotangentEquiv (pulledHiggs
        (periodMatrixParts (fderiv ℂ π b u)).1 (periodMatrixParts (fderiv ℂ π b u)).2 r.2))))))
  rw [LinearEquiv.symm_apply_apply,cotangentAntiholomorphicGM_eq π Y b u
    ((hπ.differentiable (by simp)) b) (hy b)]

/-- The actual Higgs field on the quotient is recovered by applying
the twist to the symplectic correction in the marked cotangent frame. -/
theorem dolbeaultHiggs_from_symplecticCorrection (b u : E) (z : C) :
    let D := periodDolbeaultHiggs π X Y hx hy hX hY hπ
    let q : (vectorComplexManifold W).carrier → D.total.carrier := dolbeaultQuotientMap X Y
    let y := ContinuousLinearEquiv.ofUnit (Y b)
    let s := -z.2.1
    let t := X b z.2.1 - y z.2.2
    let ξ := -ofPeriod y.toLinearEquiv (X b).toLinearMap (pulledSymplecticCorrection π b u y s t)
    D.theta (q (b,complexCotangentEquiv z)) u =
      mfderiv J(vectorComplexManifold W) J(D.total) q (b,complexCotangentEquiv z)
        (0,complexCotangentEquiv ((2 * Real.sqrt 2)⁻¹ •
          HitchinTwist.twist (periodA y.toLinearEquiv) periodB ξ)) := by
  intro D q y s t ξ
  let d := periodMatrixParts (fderiv ℂ π b u)
  let θ := pulledHiggs d.1 d.2 z.2
  have hm : (-s, -y.symm (t + X b s)) = z.2 := by
    apply Prod.ext
    · exact neg_neg _
    · change -y.symm (X b z.2.1 - y z.2.2 + X b (-z.2.1)) = z.2.2
      rw [map_neg,show X b z.2.1 - y z.2.2 + -(X b z.2.1) = -(y z.2.2) by abel,
        map_neg,ContinuousLinearEquiv.symm_apply_apply,neg_neg]
  have h := holomorphicFamily_reconstruction π b u ((hπ.differentiable (by simp)) b) y (hy b) s t
  dsimp only at h
  rw [hx b,hm] at h
  have hr : (2 * Real.sqrt 2)⁻¹ • HitchinTwist.twist (periodA y.toLinearEquiv) periodB ξ = θ := by
    change ξ = (2 * Real.sqrt 2) • inversePeriodTwist y θ at h
    rw [h,map_smul,periodTwist_inverse,inv_smul_smul₀ (by positivity : 2 * Real.sqrt 2 ≠ 0)]
  rw [hr]
  have hh := periodDolbeaultHiggs_on_representative π X Y hx hy hX hY hπ (b,complexCotangentEquiv z) u
  rw [periodCotangentTheta_real] at hh
  exact hh

end NonlinearHodge.PaperGeometry.PeriodCoordinates
