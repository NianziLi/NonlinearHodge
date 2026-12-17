import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalHorizontalProducts

/-! # The differential of a principal change of trivialization -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "J(" M "," N ")" => (J(M).prod J(N))

variable {X B G : ComplexManifold.{u}} [Group G.carrier]

private def rightDerivative (G : ComplexManifold.{u}) [Group G.carrier] (g z : G.carrier) :
    G.model →L[ℂ] G.model :=
  mfderiv J(G) J(G) (fun h : G.carrier => h * g) z

private def leftDerivative (G : ComplexManifold.{u}) [Group G.carrier] (g z : G.carrier) :
    G.model →L[ℂ] G.model :=
  mfderiv J(G) J(G) (fun h : G.carrier => g * h) z

/-- The right translation of a tangent vector at the identity. -/
def rightTangent (G : ComplexManifold.{u}) [Group G.carrier] (g : G.carrier) :
    G.model →L[ℂ] G.model :=
  mfderiv J(G) J(G) (fun h : G.carrier => h * g) 1

/-- The adjoint action as the differential of conjugation at the identity. -/
def adjointTangent (G : ComplexManifold.{u}) [Group G.carrier] (g : G.carrier) :
    G.model →L[ℂ] G.model :=
  mfderiv J(G) J(G) (fun h : G.carrier => MulAut.conj g h) 1

/-- The derivative of a transition function expressed at the identity by
right translation. -/
def rightLogDerivative (G : ComplexManifold.{u}) [Group G.carrier]
    (t : B.carrier → G.carrier) (b : B.carrier) : B.model →L[ℂ] G.model :=
  (mfderiv J(G) J(G) (fun h : G.carrier => h * (t b)⁻¹) (t b)).comp
    (mfderiv J(B) J(G) t b)

variable (P : PrincipalGeometry X B G)

include P

theorem rightMultiplication_holomorphic (g : G.carrier) :
    MDifferentiable J(G) J(G) (fun h : G.carrier => h * g) :=
  fun h => (P.mul_hol (h, g)).comp h (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

private theorem leftMultiplication_holomorphic (g : G.carrier) :
    MDifferentiable J(G) J(G) (fun h : G.carrier => g * h) :=
  fun h => (P.mul_hol (g, h)).comp h (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

private theorem conjugation_holomorphic (g : G.carrier) :
    MDifferentiable J(G) J(G) (fun h : G.carrier => MulAut.conj g h) := by
  change MDifferentiable J(G) J(G) ((fun h : G.carrier => h * g⁻¹) ∘ (fun h => g * h))
  exact (P.rightMultiplication_holomorphic g⁻¹).comp (P.leftMultiplication_holomorphic g)

/-- Differentiating composition of right translations gives the natural
transformation of a right-translated tangent vector. -/
theorem rightTangent_right (g h : G.carrier) (w : G.model) :
    mfderiv J(G) J(G) (fun z : G.carrier => z * h) g (rightTangent G g w) =
      rightTangent G (g * h) w := by
  have eq : (fun z : G.carrier => z * (g * h)) =
        (fun z : G.carrier => z * h) ∘ (fun z => z * g) :=
    funext fun z => (mul_assoc z g h).symm
  unfold rightTangent
  rw [eq, mfderiv_comp (1 : G.carrier) (P.rightMultiplication_holomorphic h _)
    (P.rightMultiplication_holomorphic g _)]
  change rightDerivative G h g (rightTangent G g w) =
    rightDerivative G h (1 * g) (rightTangent G g w)
  rw [one_mul]

private theorem rightTangent_left (g h : G.carrier) (w : G.model) :
    mfderiv J(G) J(G) (fun z : G.carrier => g * z) h (rightTangent G h w) =
      rightTangent G (g * h) (adjointTangent G g w) := by
  have eq : (fun z : G.carrier => g * z) ∘ (fun z => z * h) =
        (fun z : G.carrier => z * (g * h)) ∘ (fun z => MulAut.conj g z) := by
    funext z
    change g * (z * h) = (g * z * g⁻¹) * (g * h)
    group
  have d := congrArg (fun f : G.carrier → G.carrier => mfderiv J(G) J(G) f 1 w) eq
  rw [mfderiv_comp (1 : G.carrier) (P.leftMultiplication_holomorphic g _)
    (P.rightMultiplication_holomorphic h _),
    mfderiv_comp (1 : G.carrier) (P.rightMultiplication_holomorphic (g * h) _)
      (P.conjugation_holomorphic g _)] at d
  change leftDerivative G g (1 * h) (rightTangent G h w) =
    rightDerivative G (g * h) (MulAut.conj g 1) (adjointTangent G g w) at d
  rw [one_mul, map_one] at d
  exact d

private theorem translated_rightLogDerivative {t : B.carrier → G.carrier} {b : B.carrier}
    (ht : MDifferentiableAt J(B) J(G) t b) (h : G.carrier) (v : B.model) :
    mfderiv J(B) J(G) (fun s => t s * h) b v =
      rightTangent G (t b * h) (rightLogDerivative G t b v) := by
  let a := t b
  have eq : (fun z : G.carrier => z * h) =
        (fun z : G.carrier => z * (a * h)) ∘ (fun z => z * a⁻¹) := by
    funext z
    change z * h = (z * a⁻¹) * (a * h)
    group
  have d := congrArg (fun f : G.carrier → G.carrier =>
    mfderiv J(G) J(G) f a (mfderiv J(B) J(G) t b v)) eq
  rw [mfderiv_comp a (P.rightMultiplication_holomorphic (a * h) _)
    (P.rightMultiplication_holomorphic a⁻¹ _)] at d
  change rightDerivative G h a (mfderiv J(B) J(G) t b v) =
    rightDerivative G (a * h) (a * a⁻¹) (rightLogDerivative G t b v) at d
  rw [mul_inv_cancel] at d
  change mfderiv J(B) J(G) ((fun z : G.carrier => z * h) ∘ t) b v = _
  rw [mfderiv_comp b (P.rightMultiplication_holomorphic h _) ht]
  exact d

omit P in
/-- The transition associated to a change of local principal frame by left
multiplication. -/
def changeFrame (t : B.carrier → G.carrier) (q : B.carrier × G.carrier) :
    B.carrier × G.carrier :=
  (q.1, t q.1 * q.2)

theorem changeFrame_holomorphic {t : B.carrier → G.carrier} {q : B.carrier × G.carrier}
    (ht : MDifferentiableAt J(B) J(G) t q.1) :
    MDifferentiableAt J(B,G) J(B,G) (changeFrame t) q :=
  mdifferentiableAt_fst.prodMk ((P.mul_hol _).comp q
    ((ht.comp q mdifferentiableAt_fst).prodMk mdifferentiableAt_snd))

/-- The derivative with the fiber coordinate held horizontal gives the
adjoint action on the vertical coefficient and the right logarithmic
derivative of the varying transition function. -/
theorem changeFrame_tangent {t : B.carrier → G.carrier} {b : B.carrier}
    (ht : MDifferentiableAt J(B) J(G) t b) (g : G.carrier)
    (v : B.model) (w : G.model) :
    mfderiv J(B,G) J(B,G) (changeFrame t) (b, g) (v, rightTangent G g w) =
      (v, rightTangent G (t b * g) (adjointTangent G (t b) w + rightLogDerivative G t b v)) := by
  let u : B.carrier → G.carrier := fun s => t s * g
  let l : G.carrier → G.carrier := fun h => t b * h
  have hu : MDifferentiableAt J(B) J(G) u b :=
    (P.rightMultiplication_holomorphic g (t b)).comp b ht
  have hl : MDifferentiableAt J(G) J(G) l g := P.leftMultiplication_holomorphic (t b) g
  have hId : MDifferentiableAt J(B) J(B) (id : B.carrier → B.carrier) b := mdifferentiableAt_id
  have hc : MDifferentiableAt J(G) J(B) (fun _ : G.carrier => b) g := mdifferentiableAt_const
  have hb := hId.mfderiv_prod hu
  have hg := hc.mfderiv_prod hl
  erw [mfderiv_prod_eq_add_apply (P.changeFrame_holomorphic (q := (b, g)) ht)]
  let db : B.model × G.model := mfderiv J(B) J(B,G) (fun s => (id s, u s)) b v
  let dg : B.model × G.model := mfderiv J(G) J(B,G) (fun h => (b, l h)) g (rightTangent G g w)
  change db + dg = _
  dsimp only [db, dg]
  rw [hb, hg, mfderiv_id, mfderiv_const]
  change (v + 0, mfderiv J(B) J(G) u b v +
      mfderiv J(G) J(G) l g (rightTangent G g w)) = _
  rw [add_zero, P.translated_rightLogDerivative ht g v, P.rightTangent_left (t b) g w]
  exact congrArg (fun z : G.model => (v, z))
    (((rightTangent G (t b * g)).map_add _ _).trans (add_comm _ _)).symm

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
