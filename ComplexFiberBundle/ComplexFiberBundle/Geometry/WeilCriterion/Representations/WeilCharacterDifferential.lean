import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalFormsTangent
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilTorusCharacters

/-! # The differential of a holomorphic character in principal charts -/

noncomputable section

open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

universe u

local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)
local notation "IC" => 𝓘(ℂ, ℂ)

open FlatCharts
open FlatCharts.PrincipalGeometry

variable {X B G : ComplexManifold.{u}} [Group G.carrier]

/-- The differential at the identity of a character with values in the complex units. -/
def characterDifferential (χ : G.carrier →* ℂˣ) : G.model →L[ℂ] ℂ :=
  mfderiv J(G) IC (fun g => (χ g : ℂ)) 1

/-- A character differential sends the principal logarithmic derivative to
the logarithmic derivative of the associated line transition. -/
theorem characterDifferential_rightLogDerivative (P : PrincipalGeometry X B G)
    (χ : G.carrier →* ℂˣ) (hol : MDifferentiable J(G) IC (fun g => (χ g : ℂ)))
    {t : B.carrier → G.carrier} {b : B.carrier} (ht : MDifferentiableAt J(B) J(G) t b)
    (v : B.model) :
    characterDifferential χ (rightLogDerivative G t b v) =
      ((χ (t b) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ)
        (mfderiv J(B) IC (fun s => (χ (t s) : ℂ)) b v) := by
  let f : G.carrier → ℂ := fun g => χ g
  let r : G.carrier → G.carrier := fun g => g * (t b)⁻¹
  let S : ℂ →L[ℂ] ℂ := (χ (t b) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have hr : MDifferentiable J(G) J(G) r := P.rightMultiplication_holomorphic _
  have hrt : r (t b) = 1 := mul_inv_cancel _
  have heq : (f ∘ r) ∘ t = S ∘ (f ∘ t) := by
    funext s
    simp [f, r, S, Function.comp_apply, mul_comm]
  have h := congrArg (fun k : B.carrier → ℂ => mfderiv J(B) IC k b v) heq
  rw [mfderiv_comp b ((hol (r (t b))).comp (t b) (hr (t b))) ht,
    mfderiv_comp (t b) (hol (r (t b))) (hr (t b)), hrt,
    mfderiv_comp b S.differentiableAt.mdifferentiableAt ((hol (t b)).comp b ht),
    mfderiv_eq_fderiv, S.fderiv] at h
  exact h

/-- The character differential is invariant under the adjoint action. -/
theorem characterDifferential_adjointTangent (P : PrincipalGeometry X B G)
    (χ : G.carrier →* ℂˣ) (hol : MDifferentiable J(G) IC (fun g => (χ g : ℂ)))
    (g : G.carrier) (v : G.model) :
    characterDifferential χ (adjointTangent G g v) = characterDifferential χ v := by
  let f : G.carrier → ℂ := fun h => χ h
  let c : G.carrier → G.carrier := fun h => MulAut.conj g h
  have lc : MDifferentiable J(G) J(G) (fun h : G.carrier => g * h) :=
    fun h => (P.mul_hol (g,h)).comp h (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hc : MDifferentiable J(G) J(G) c :=
    (P.rightMultiplication_holomorphic g⁻¹).comp lc
  have heq : f ∘ c = f := by
    funext h
    change (χ (g * h * g⁻¹) : ℂ) = (χ h : ℂ)
    rw [map_mul, map_mul, map_inv, mul_comm (χ g) (χ h), mul_assoc, mul_inv_cancel, mul_one]
  have h := congrArg (fun k : G.carrier → ℂ => mfderiv J(G) IC k 1 v) heq
  rw [mfderiv_comp (1 : G.carrier) (hol (c 1)) (hc 1),
    show c 1 = 1 from map_one (MulAut.conj g)] at h
  exact h

section Coefficients

variable {Γ : Type*} [Group Γ]

private def trivialCharacterAction : MonoidAlgebra ℂ Γ →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ Γ (1 : Γ →* ℂ)

/-- The scalar coefficient of a line connection has the trivial adjoint action. -/
def characterCoefficientModule : Module (MonoidAlgebra ℂ Γ) ℂ :=
  Module.compHom ℂ (trivialCharacterAction (Γ := Γ)).toRingHom

attribute [local instance] characterCoefficientModule

theorem characterCoefficientTower : IsScalarTower ℂ (MonoidAlgebra ℂ Γ) ℂ :=
  IsScalarTower.of_algebraMap_smul fun r z => by
    change trivialCharacterAction (algebraMap ℂ (MonoidAlgebra ℂ Γ) r) • z = r • z
    rw [AlgHom.commutes]
    rfl

theorem characterCoefficient_of (g : Γ) (z : ℂ) :
    MonoidAlgebra.of ℂ Γ g • z = z := by
  change trivialCharacterAction (MonoidAlgebra.of ℂ Γ g) • z = z
  rw [trivialCharacterAction, MonoidAlgebra.lift_of]
  exact one_smul ℂ z

attribute [local instance] characterCoefficientTower

open TopologicalSpace

variable {ι : Type*} {E L : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E B.carrier]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  [Module (MonoidAlgebra ℂ G.carrier) L] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) L]
  {O : ι → Opens B.carrier} {g : ι → ι → B.carrier → G.carrier}
  {J : ι → ι → B.carrier → E →L[ℂ] E} {shift : ι → ι → B.carrier → E → L}

/-- The identity differential of a holomorphic character, expressed in
the Lie algebra coordinates used by the connection forms. -/
def characterDifferentialInForms (P : PrincipalGeometry X B G)
    (frames : P.FormCoordinates (L := L) O g J shift) (χ : G.carrier →* ℂˣ)
    (hol : MDifferentiable J(G) IC (fun g => (χ g : ℂ))) :
    L →ₗ[MonoidAlgebra ℂ G.carrier] ℂ := by
  let D : L →ₗ[ℂ] ℂ := (characterDifferential χ).toLinearMap.comp frames.lieFrame.toLinearEquiv.toLinearMap
  refine { D with map_smul' := ?_ }
  intro a v
  change D (a • v) = a • D v
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    rw [characterCoefficient_of]
    change characterDifferential χ (frames.lieFrame (MonoidAlgebra.of ℂ G.carrier h • v)) = _
    rw [frames.adjoint]
    exact characterDifferential_adjointTangent P χ hol h (frames.lieFrame v)
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | smul r a ha => rw [smul_assoc, map_smul, ha, smul_assoc]

omit [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) L] [ChartedSpace E B.carrier] in
/-- The induced affine shift in actual principal charts is the logarithmic
derivative of the transition of the corresponding complex line. -/
theorem characterShift_eq_lineLogDerivative (P : PrincipalGeometry X B G)
    (frames : P.FormCoordinates (L := L) O g J shift) (χ : G.carrier →* ℂˣ)
    (hol : MDifferentiable J(G) IC (fun g => (χ g : ℂ)))
    {i j b : B.carrier} (hi : b ∈ (P.chart i).baseSet) (hj : b ∈ (P.chart j).baseSet)
    (v : B.model) :
    characterDifferential χ (frames.lieFrame (shift (frames.index i) (frames.index j) b
      (frames.baseFrame i b v))) =
      ((χ (P.frameTransition i j b) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ)
        (mfderiv J(B) IC (fun s => (χ (P.frameTransition i j s) : ℂ)) b v) := by
  rw [frames.logDerivative i j b hi hj]
  exact characterDifferential_rightLogDerivative P χ hol (P.frameTransition_holomorphic hi hj) v

end Coefficients

variable {ι H : Type*} [Fintype ι] [Group H]

/-- A finite quotient of a torus times a group supplies characters
detecting all directions in the image of the central exponential. -/
theorem torusQuotientCharacter_differential_separates_range
    (q : ((ι → ℂˣ) × H) →* G.carrier) (onto : Function.Surjective q) [Finite q.ker]
    (center : (ι → ℂ) →L[ℂ] G.model)
    (tangent : HasMFDerivAt 𝓘(ℂ, ι → ℂ) J(G)
      (fun z => q (centralExponential z)) 0 center)
    (hol : ∀ i, MDifferentiableAt J(G) IC
      (fun g => (torusQuotientCharacter q onto i g : ℂ)) 1)
    (v : G.model) (inCenter : v ∈ Set.range center)
    (vanishes : ∀ i, characterDifferential (torusQuotientCharacter q onto i) v = 0) :
    v = 0 := by
  obtain ⟨z,rfl⟩ := inCenter
  have hzero : q (centralExponential (0 : ι → ℂ)) = 1 := by
    rw [show centralExponential (0 : ι → ℂ) = (1 : (ι → ℂˣ) × H) by
      apply Prod.ext
      · funext i
        apply Units.ext
        simp [centralExponential]
      · rfl, map_one]
  have dz : z = 0 := torusQuotientCharacter_differentials_separate q onto z (fun i => by
    let χ := torusQuotientCharacter q onto i
    let f : G.carrier → ℂ := fun g => χ g
    have hh : MDifferentiableAt J(G) IC f (q (centralExponential (0 : ι → ℂ))) := by
      rw [hzero]
      exact hol i
    have hd := mvfderiv_comp 0 hh tangent.mdifferentiableAt
    rw [mvfderiv_eq_fderiv, tangent.mfderiv, hzero] at hd
    exact (DFunLike.congr_fun hd z).trans (vanishes i))
  rw [dz, map_zero]

end NonlinearHodge.PaperGeometry.Weil
