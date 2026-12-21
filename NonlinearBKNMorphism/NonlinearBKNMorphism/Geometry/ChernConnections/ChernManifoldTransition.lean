import NonlinearBKNMorphism.Geometry.ChernConnections.ChernTransitionDerivative
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Derivatives of fiber automorphisms on a complex manifold -/

noncomputable section

open Complex
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.ChernConnection

section Scalars

variable {X Y E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace V Y]

/-- The real manifold derivative of a holomorphic map in the same
charts is the restriction of scalars of its complex derivative. -/
theorem mfderiv_real_of_holomorphic {f : X → Y} {x : X}
    (h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,V) f x) :
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,V) f x ((show E →L[ℂ] V from mfderiv 𝓘(ℂ,E) 𝓘(ℂ,V) f x).restrictScalars ℝ) := by
  refine ⟨h.continuousAt, ?_⟩
  have hd : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,V) x f)
      (show E →L[ℂ] V from mfderiv 𝓘(ℂ,E) 𝓘(ℂ,V) f x) (extChartAt 𝓘(ℂ,E) x x) :=
    h.hasMFDerivAt.2.hasFDerivAt (by simp)
  exact (hd.restrictScalars ℝ).hasFDerivWithinAt

end Scalars

section Transition

variable {S B Y V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace Y] [ChartedSpace V Y]

/-- In the tangent presentation of the manifold, the holomorphic
push-forward differentiates at the inverse image of the target. -/
def manifoldFiberPushforward (g : Y ≃ Y) : (Y → V) →ₗ[ℂ] (Y → V) where
  toFun u z := mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) g (g.symm z) (u (g.symm z))
  map_add' u v := by
    funext z
    exact map_add _ _ _
  map_smul' c u := by
    funext z
    exact map_smul _ _ _

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
@[simp] theorem manifoldFiberPushforward_apply_image (g : Y ≃ Y) (u : Y → V) (z : Y) :
    manifoldFiberPushforward g u (g z) = mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) g z (u z) := by
  change (show V →L[ℂ] V from mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) g (g.symm (g z)))
    (u (g.symm (g z))) = (show V →L[ℂ] V from mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) g z) (u z)
  rw [Equiv.symm_apply_apply]

/-- Differentiate the family in the base with the inverse
automorphism at the center held fixed. -/
def manifoldFiberRightLogDerivative (g : S → Y ≃ Y) (s : S) : B →ₗ[ℝ] (Y → V) where
  toFun b z := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,V) (fun t => g t ((g s).symm z)) s b
  map_add' b c := by
    funext z
    exact map_add _ _ _
  map_smul' r b := by
    funext z
    exact map_smul _ _ _

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
@[simp] theorem manifoldFiberRightLogDerivative_apply_image
    (g : S → Y ≃ Y) (s : S) (b : B) (z : Y) :
    manifoldFiberRightLogDerivative g s b (g s z) =
      (show B →L[ℝ] V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,V) (fun t => g t z) s) b := by
  change (show B →L[ℝ] V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,V) (fun t => g t ((g s).symm (g s z))) s) b =
    (show B →L[ℝ] V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,V) (fun t => g t z) s) b
  rw [Equiv.symm_apply_apply]

/-- The vertical row of the real derivative of a smooth change of
trivialization has the holomorphic push-forward and the logarithmic
shift of Definition 4.11. -/
theorem manifoldFiber_transition_mfderiv (g : S → Y ≃ Y) (s : S) (z : Y)
    (smooth : MDifferentiableAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,V)
      (fun p : S × Y => g p.1 p.2) (s,z))
    (hol : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (g s) z) (b : B) (u : Y → V) :
    (show (B × V) →L[ℝ] V from mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,V)
      (fun p : S × Y => g p.1 p.2) (s,z)) (b,u z) =
      manifoldFiberPushforward (g s) u (g s z) +
        manifoldFiberRightLogDerivative g s b (g s z) := by
  have h := mfderiv_prod_eq_add_apply
    (v := (show TangentSpace (𝓘(ℝ,B).prod 𝓘(ℝ,V)) (s,z) from (b,u z))) smooth
  change _ = (show B →L[ℝ] V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,V) (fun t => g t z) s) b +
    (show V →L[ℝ] V from mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (g s) z) (u z) at h
  rw [(mfderiv_real_of_holomorphic hol).mfderiv] at h
  rw [manifoldFiberPushforward_apply_image, manifoldFiberRightLogDerivative_apply_image]
  exact h.trans (add_comm _ _)


/-- The full tangent map of a change of trivialization over the same
base. The fiber can be an arbitrary complex manifold. -/
theorem manifoldProduct_transition_mfderiv (g : S → Y ≃ Y) (s : S) (z : Y)
    (smooth : MDifferentiableAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,V)
      (fun p : S × Y => g p.1 p.2) (s,z))
    (hol : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (g s) z) (b : B) (v : V) :
    (show (B × V) →L[ℝ] (B × V) from mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V))
      (𝓘(ℝ,B).prod 𝓘(ℝ,V)) (fun p : S × Y => (p.1,g p.1 p.2)) (s,z)) (b,v) =
      (b, (show V →L[ℂ] V from mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) (g s) z) v +
        manifoldFiberRightLogDerivative g s b (g s z)) := by
  rw [mdifferentiableAt_fst.mfderiv_prod smooth, mfderiv_fst]
  exact Prod.ext rfl ((manifoldFiber_transition_mfderiv g s z smooth hol b (fun _ => v)).trans
    (by
      rw [manifoldFiberPushforward_apply_image]
      rfl))

section Chern

variable [NormedSpace ℂ B]
  {K : Submodule ℝ (Y → V)} (direct : ∀ a : K, I • a.val ∈ K → a = 0)

/-- The quotient Dolbeault graph in a product tangent space, pulled back
to a pair of real tangent vectors before complexification. -/
def productDolbeaultGraphAt (D : B → ComplexSpan K) (z : Y) : Set ((B × V) × (B × V)) :=
  {w | w.1.1 + I • w.2.1 = 0 ∧
    w.1.2 + I • w.2.2 = (D (w.1.1 - I • w.2.1)).val z}

/-- The actual change of product trivializations transforms a prescribed
Dolbeault graph by the affine rule. The graph is compared on the full
fiber, as in a smooth bundle trivialization. -/
theorem manifoldFiber_dolbeaultLaw (g : S → Y ≃ Y) (s : S)
    (smooth : ∀ z, MDifferentiableAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,V)
      (fun p : S × Y => g p.1 p.2) (s,z))
    (hol : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (g s))
    (logMem : ∀ b : B, manifoldFiberRightLogDerivative g s b ∈ K)
    (A C : B → ComplexSpan K)
    (same : ∀ z (u v : B × V),
      let d : (B × V) →L[ℝ] (B × V) := mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V)) (𝓘(ℝ,B).prod 𝓘(ℝ,V))
        (fun p : S × Y => (p.1,g p.1 p.2)) (s,z)
      (u,v) ∈ productDolbeaultGraphAt C z → (d u,d v) ∈ productDolbeaultGraphAt A (g s z))
    (b : B) :
    (A b).val = manifoldFiberPushforward (g s) (C b).val +
      (chartShift01 direct ((manifoldFiberRightLogDerivative g s).codRestrict K logMem) b).val := by
  funext y
  let z := (g s).symm y
  have hy : y = g s z := ((g s).apply_symm_apply y).symm
  rw [hy]
  let D : B →ₗ[ℝ] (Y → V) := manifoldFiberRightLogDerivative g s
  let u : V := (C b).val z
  let r : B × V := ((1/2 : ℝ) • b, (1/2 : ℝ) • u)
  let t : B × V := ((1/2 : ℝ) • (I • b), -((1/2 : ℝ) • (I • u)))
  have base : r.1 - I • t.1 = b := by
    change (1/2 : ℝ) • b - I • ((1/2 : ℝ) • (I • b)) = b
    rw [smul_comm I (1/2 : ℝ), smul_smul, I_mul_I, neg_one_smul]
    module
  have hmem : (r,t) ∈ productDolbeaultGraphAt C z := by
    change r.1 + I • t.1 = 0 ∧ r.2 + I • t.2 = (C (r.1 - I • t.1)).val z
    rw [base]
    constructor
    · change (1/2 : ℝ) • b + I • ((1/2 : ℝ) • (I • b)) = 0
      rw [smul_comm I (1/2 : ℝ), smul_smul, I_mul_I, neg_one_smul]
      module
    · change (1/2 : ℝ) • u + I • (-((1/2 : ℝ) • (I • u))) = u
      rw [smul_neg, smul_comm I (1/2 : ℝ), smul_smul, I_mul_I, neg_one_smul]
      module
  have h := same z r t hmem
  rw [show r = (r.1,r.2) from rfl, show t = (t.1,t.2) from rfl] at h
  rw [manifoldProduct_transition_mfderiv g s z (smooth z) (hol z),
    manifoldProduct_transition_mfderiv g s z (smooth z) (hol z)] at h
  let M : V →L[ℂ] V := mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) (g s) z
  change _ ∧ M r.2 + D r.1 (g s z) + I • (M t.2 + D t.1 (g s z)) =
    (A (r.1 - I • t.1)).val (g s z) at h
  rw [base] at h
  change (A b).val (g s z) = manifoldFiberPushforward (g s) (C b).val (g s z) +
    ((1/2 : ℝ) • D b (g s z) + I • ((1/2 : ℝ) • D (I • b) (g s z)))
  rw [manifoldFiberPushforward_apply_image, ← h.2]
  change M ((1/2 : ℝ) • u) + D ((1/2 : ℝ) • b) (g s z) +
    I • (M (-((1/2 : ℝ) • (I • u))) + D ((1/2 : ℝ) • (I • b)) (g s z)) = _
  have realMap (a : ℝ) (v : V) : M (a • v) = a • M v :=
    (M.restrictScalars ℝ).map_smul a v
  rw [M.map_neg, realMap, realMap, M.map_smul, D.map_smul, D.map_smul]
  change (1/2 : ℝ) • M u + (1/2 : ℝ) • D b (g s z) +
    I • (-((1/2 : ℝ) • (I • M u)) + (1/2 : ℝ) • D (I • b) (g s z)) =
    M u + ((1/2 : ℝ) • D b (g s z) + I • ((1/2 : ℝ) • D (I • b) (g s z)))
  rw [smul_add, smul_neg, smul_comm I (1/2 : ℝ) (I • M u), smul_smul, I_mul_I, neg_one_smul]
  module


/-- The real Chern lift is carried to the lift in the other
trivialization by the derivative of the actual coordinate change. -/
theorem manifoldFiber_chernTransition (g : S → Y ≃ Y) (s : S)
    (smooth : ∀ z, MDifferentiableAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,V)
      (fun p : S × Y => g p.1 p.2) (s,z))
    (hol : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (g s))
    (pres : ∀ a : K, manifoldFiberPushforward (g s) a.val ∈ K)
    (logMem : ∀ b : B, manifoldFiberRightLogDerivative g s b ∈ K)
    (A C : B → ComplexSpan K)
    (same : ∀ z (u v : B × V),
      let d : (B × V) →L[ℝ] (B × V) := mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V)) (𝓘(ℝ,B).prod 𝓘(ℝ,V))
        (fun p : S × Y => (p.1,g p.1 p.2)) (s,z)
      (u,v) ∈ productDolbeaultGraphAt C z → (d u,d v) ∈ productDolbeaultGraphAt A (g s z))
    (z : Y) (b : B) :
    (show (B × V) →L[ℝ] (B × V) from mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V))
      (𝓘(ℝ,B).prod 𝓘(ℝ,V)) (fun p : S × Y => (p.1,g p.1 p.2)) (s,z))
      (b, ((conjugate K direct (C b)).val + (C b).val) z) =
      (b, ((conjugate K direct (A b)).val + (A b).val) (g s z)) := by
  let log := (manifoldFiberRightLogDerivative g s).codRestrict K logMem
  have law : (A b).val = manifoldFiberPushforward (g s) (C b).val +
      (chartShift01 direct log b).val := manifoldFiber_dolbeaultLaw direct g s smooth hol logMem A C same b
  have coeff := chern_real_coefficient_transition direct (manifoldFiberPushforward (g s)) pres log b law
  rw [coeff, manifoldProduct_transition_mfderiv g s z (smooth z) (hol z)]
  refine Prod.ext rfl ?_
  change _ = manifoldFiberPushforward (g s) ((conjugate K direct (C b)).val + (C b).val) (g s z) +
    manifoldFiberRightLogDerivative g s b (g s z)
  rw [manifoldFiberPushforward_apply_image]
  rfl

end Chern

end Transition

end NonlinearHodge.PaperGeometry.ChernConnection
