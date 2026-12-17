import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleLocalVariation

/-! # Quaternionic Hermitian structure on the vertical tangent

All statements are pointwise. In particular, the nondegeneracy of each
fundamental form requires no assumptions on derivatives of the metric.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1600000

universe u v

variable {S : ComplexManifold.{u}}

/-- The linear algebra of a Kähler form at a point. -/
structure IsKahlerTangentForm {U : Type*} [AddCommGroup U] [Module ℝ U]
    (ω : U → U → ℝ) : Prop where
  add_left : ∀ u v w, ω (u + v) w = ω u w + ω v w
  smul_left : ∀ (r : ℝ) v w, ω (r • v) w = r * ω v w
  add_right : ∀ u v w, ω u (v + w) = ω u v + ω u w
  smul_right : ∀ (r : ℝ) v w, ω v (r • w) = r * ω v w
  skew : ∀ v w, ω v w = -ω w v
  nondegenerate : ∀ v, (∀ w, ω v w = 0) → v = 0

/-- The quaternionic relations and metric on the native vertical tangent. -/
structure IsHyperkahlerTangent (D : HiggsMorphisms.Object S) (x : D.total.carrier)
    (A B : NativeVertical D x →ₗ[ℝ] NativeVertical D x)
    (g : NativeVertical D x → NativeVertical D x → ℝ) : Prop where
  add_left : ∀ u v w, g (u + v) w = g u w + g v w
  smul_left : ∀ (r : ℝ) v w, g (r • v) w = r * g v w
  add_right : ∀ u v w, g u (v + w) = g u v + g u w
  smul_right : ∀ (r : ℝ) v w, g v (r • w) = r * g v w
  symmetric : ∀ v w, g v w = g w v
  positive : ∀ v, v ≠ 0 → 0 < g v v
  A_square : ∀ v, A (A v) = -v
  B_square : ∀ v, B (B v) = -v
  anticommute : ∀ v, B (A v) = -(A (B v))
  A_orthogonal : ∀ v w, g (A v) (A w) = g v w
  B_orthogonal : ∀ v w, g (B v) (B w) = g v w

variable {D : HiggsMorphisms.Object S} {x : D.total.carrier}

namespace IsHyperkahlerTangent

variable {A B : NativeVertical D x →ₗ[ℝ] NativeVertical D x}
  {g : NativeVertical D x → NativeVertical D x → ℝ}
  (h : IsHyperkahlerTangent D x A B g)

include h

theorem AB_square (v : NativeVertical D x) : A (B (A (B v))) = -v := by
  rw [h.anticommute, map_neg, h.A_square, neg_neg, h.B_square]

theorem AB_orthogonal (v w : NativeVertical D x) : g (A (B v)) (A (B w)) = g v w := by
  rw [h.A_orthogonal, h.B_orthogonal]

/-- Pairing an orthogonal complex structure with the metric gives a
nondegenerate skew form. Test the radical at the image of the given vector. -/
theorem kahler_of_orthogonal (J : NativeVertical D x →ₗ[ℝ] NativeVertical D x)
    (square : ∀ v, J (J v) = -v) (orthogonal : ∀ v w, g (J v) (J w) = g v w) :
    IsKahlerTangentForm (fun v w => g (J v) w) where
  add_left u v w := by rw [map_add, h.add_left]
  smul_left r v w := by rw [map_smul, h.smul_left]
  add_right u v w := h.add_right (J u) v w
  smul_right r v w := h.smul_right r (J v) w
  skew v w := by
    rw [h.symmetric (J v) w, ← orthogonal w (J v), square, ← neg_one_smul ℝ v,
      h.smul_right, neg_one_mul]
  nondegenerate v hv := by
    by_contra hne
    exact (ne_of_gt (h.positive v hne)) ((orthogonal v v).symm.trans (hv (J v)))

theorem kahler_A : IsKahlerTangentForm (fun v w => g (A v) w) :=
  h.kahler_of_orthogonal A h.A_square h.A_orthogonal

theorem kahler_B : IsKahlerTangentForm (fun v w => g (B v) w) :=
  h.kahler_of_orthogonal B h.B_square h.B_orthogonal

theorem kahler_AB : IsKahlerTangentForm (fun v w => g (A (B v)) w) :=
  h.kahler_of_orthogonal (A.comp B) h.AB_square h.AB_orthogonal

end IsHyperkahlerTangent

/-- The reconstruction frame transports the two orthogonal complex
structures and the positive definite metric back to the vertical tangent. -/
theorem LocalVariation.hyperkahler_tangent (m : LocalVariation.{u,v} D x) :
    IsHyperkahlerTangent D x m.complexA m.complexB m.metric := by
  have eA (v : NativeVertical D x) : m.frame (m.complexA v) = m.model.A (m.frame v) :=
    transportEnd_map m.frame m.model.A.toLinearMap v
  have eB (v : NativeVertical D x) : m.frame (m.complexB v) = m.model.B (m.frame v) :=
    transportEnd_map m.frame m.model.B.toLinearMap v
  refine {
    add_left := fun u v w => by simp only [metric, map_add, inner_add_left]
    smul_left := fun r v w => by simp only [metric, map_smul, real_inner_smul_left]
    add_right := fun u v w => by simp only [metric, map_add, inner_add_right]
    smul_right := fun r v w => by simp only [metric, map_smul, real_inner_smul_right]
    symmetric := fun v w => real_inner_comm (m.frame w) (m.frame v)
    positive := fun v hv => real_inner_self_pos.mpr (fun hz =>
      hv (m.frame.injective (hz.trans (map_zero m.frame).symm)))
    A_square := ?_
    B_square := ?_
    anticommute := ?_
    A_orthogonal := ?_
    B_orthogonal := ?_ }
  · intro v
    apply m.frame.injective
    rw [eA, eA, m.model.A_square, map_neg]
  · intro v
    rw [m.complexB_apply, m.complexB_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  · intro v
    apply m.frame.injective
    rw [eB, eA, map_neg, eA, eB, m.model.anticommute]
  · intro v w
    unfold metric
    rw [eA, eA, m.model.A_orthogonal]
  · intro v w
    unfold metric
    rw [eB, eB, m.model.B_orthogonal]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
