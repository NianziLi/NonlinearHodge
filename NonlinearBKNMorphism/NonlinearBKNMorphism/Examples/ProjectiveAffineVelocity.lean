import NonlinearBKNMorphism.Examples.Projective537Gram

/-!
# Velocities of lines in an affine projective chart

Vertical derivatives exhaust the orthogonal complement of an affine
representative. For a connection in a unitary gauge the corresponding
representative of a general velocity is obtained by subtracting its
covariant component in the tautological line.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537.Affine

open scoped InnerProductSpace LinearAlgebra.Projectivization

variable {k : ℕ}

theorem tangent_smul (z u : Model k) (a : ℂ) : tangent z (a • u) = a • tangent z u := by
  have he : direction (a • u) = a • direction u := by
    apply WithLp.ofLp_injective
    change ((0 : ℂ),a • u) = (a • (0 : ℂ),a • u)
    rw [smul_zero]
  rw [tangent,tangent,he,inner_smul_right,smul_sub,smul_smul,mul_div_assoc]

theorem tangent_surjective (z : Model k) (w : Ambient k) (hw : ⟪representative z,w⟫_ℂ = 0) :
    ∃ u, tangent z u = w := by
  let a := w.ofLp.1
  let u := w.ofLp.2 - a • z
  have hd : direction u = w - a • representative z := by
    apply WithLp.ofLp_injective
    change ((0 : ℂ),u) = (a - a * 1,w.ofLp.2 - a • z)
    rw [mul_one,sub_self]
  have he : ⟪representative z, representative z⟫_ℂ = (scale z : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change (‖representative z‖ : ℂ)^2 = _
    rw [← Complex.ofReal_pow, norm_representative]
  refine ⟨u,?_⟩
  rw [tangent,← direction_pair,hd,inner_sub_right,hw,inner_smul_right,he,
    zero_sub,neg_div,mul_div_cancel_right₀ _ (scale_ne z),neg_smul,sub_neg_eq_add,sub_add_cancel]

variable {B G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (e : Ambient k ≃ₗᵢ[ℂ] G) (A : Gauge B G) {x : B}

theorem frame_ne_zero (z : Model k) : e (representative z) ≠ 0 :=
  (map_ne_zero_iff e e.injective).mpr (representative_ne_zero z)

/-- The coefficient of the covariant derivative along the line. -/
def lineComponent (x : B) (z : Model k) (b : B) (u : Model k) : ℂ :=
  ⟪e (representative z), e (direction u) + A x b (e (representative z))⟫_ℂ / scale z

def correctedVelocity (x : B) (z : Model k) (b : B) (u : Model k) : B × G :=
  (b,e (direction u)) - (0,lineComponent e A x z b u • e (representative z))

theorem corrected_fst (z : Model k) (b : B) (u : Model k) :
    (correctedVelocity e A x z b u).1 = b := sub_zero b

theorem corrected_normal (z : Model k) (b : B) (u : Model k) :
    let v := correctedVelocity e A x z b u
    ⟪e (representative z),v.2 + A x v.1 (e (representative z))⟫_ℂ = 0 := by
  have he : ⟪e (representative z), e (representative z)⟫_ℂ = (scale z : ℂ) := by
    rw [e.inner_map_map,inner_self_eq_norm_sq_to_K]
    change (‖representative z‖ : ℂ)^2 = _
    rw [← Complex.ofReal_pow, norm_representative]
  dsimp only
  rw [corrected_fst]
  change ⟪e (representative z), e (direction u) - _ • e (representative z) +
    A x b (e (representative z))⟫_ℂ = 0
  rw [sub_add_eq_add_sub,inner_sub_right,inner_smul_right,he,lineComponent,
    div_mul_cancel₀ _ (scale_ne z),sub_self]

theorem corrected_vertical (z u : Model k) :
    correctedVelocity e A x z 0 u = (0,e (tangent z u)) := by
  rw [correctedVelocity,lineComponent,map_zero,zero_apply,add_zero,e.inner_map_map,direction_pair]
  rw [tangent,map_sub,map_smul]
  exact Prod.ext (sub_zero _) rfl

theorem corrected_surjective (z : Model k) (v : G) (hv : ⟪e (representative z),v⟫_ℂ = 0) :
    ∃ u, correctedVelocity e A x z 0 u = (0,v) := by
  have he : ⟪representative z,e.symm v⟫_ℂ = 0 := by
    rw [← e.inner_map_map, e.apply_symm_apply,hv]
  obtain ⟨u,hu⟩ := tangent_surjective z _ he
  exact ⟨u,by rw [corrected_vertical,hu,e.apply_symm_apply]⟩

theorem corrected_horizontal (h : DifferentiableAt ℝ A x) (hu : unitaryAt A x)
    (z : Model k) (b : B) (u : Model k)
    (ho : ∀ v : Model k, chernForm ((-1 : ℝ) • coefficient A) (x,e (representative z))
      (correctedVelocity e A x z b u) (correctedVelocity e A x z 0 v) = 0) :
    correctedVelocity e A x z b u = lift A x (e (representative z)) b := by
  have hh := horizontal_unique A h (frame_ne_zero e z) hu _ (corrected_normal e A z b u (x := x))
  rw [corrected_fst] at hh
  apply hh
  intro v hv
  obtain ⟨w,hw⟩ := corrected_surjective e A (x := x) z v hv
  rw [← hw,ho]

theorem horizontal_value (h : DifferentiableAt ℝ A x) (z : Model k) (a b : B) :
    chernForm ((-1 : ℝ) • coefficient A) (x,e (representative z))
      (lift A x (e (representative z)) a) (lift A x (e (representative z)) b) =
        lineForm A x a b (point e z) := by
  rw [lineForm_eq A h, chernForm, extDeriv_smul,neg_smul,one_smul,
    ContinuousAlternatingMap.neg_apply,horizontal_curvature A h (frame_ne_zero e z),
    Complex.neg_im,neg_neg]
  rfl

end NonlinearBKNMorphism.Subbundles.Projective537.Affine
