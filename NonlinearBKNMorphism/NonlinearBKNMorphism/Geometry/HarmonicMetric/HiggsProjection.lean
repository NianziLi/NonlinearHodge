import NonlinearBKNMorphism.Geometry.HarmonicMetric.Harmonic

/-!
# The (0,1) projection of the horizontal equations

In the charts of Theorem 4.28, holomorphicity in the vertical variable
allows the two slots in the curvature to be projected independently.
The mixed equation uses a single projection onto the (0,1) base direction.
-/

noncomputable section

namespace NonlinearBKNMorphism.HarmonicMetric

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H T : FieldForm B E} {q : B × E}

private def proj (x y : E) : E := (2:ℂ)⁻¹ • (x + Complex.I • y)

private lemma proj_add (a b c d : E) :
    proj a b + proj c d = proj (a + c) (b + d) := by
  unfold proj
  rw [← smul_add, smul_add Complex.I]
  congr 1
  abel

private lemma proj_sub (a b c d : E) :
    proj a b - proj c d = proj (a - c) (b - d) := by
  unfold proj
  rw [← smul_sub, smul_sub Complex.I]
  congr 1
  abel

private lemma proj_swap (a b c d : E) :
    proj (proj a b) (proj c d) = proj (proj a c) (proj b d) := by
  have hm (x : E) : Complex.I • ((2:ℂ)⁻¹ • x) = (2:ℂ)⁻¹ • (Complex.I • x) :=
    smul_comm _ _ _
  unfold proj
  rw [hm, hm, ← smul_add, ← smul_add, smul_add Complex.I, smul_add Complex.I]
  congr 2
  abel

private lemma vertical_proj (L : (B × E) →L[ℝ] E)
    (hi : ∀ a, L (0,Complex.I • a) = Complex.I • L (0,a)) (a b : E) :
    L (0,proj a b) = proj (L (0,a)) (L (0,b)) := by
  have hr (x : E) : (2:ℂ)⁻¹ • x = (2:ℝ)⁻¹ • x := by
    rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hz : (0,proj a b) = (2:ℝ)⁻¹ • ((0,a) + (0,Complex.I • b) : B × E) := by
    apply Prod.ext
    · simp
    · exact hr _
  rw [hz, map_smul, map_add, hi, proj, hr]

private lemma deriv_proj (h : ∀ v, DifferentiableAt ℝ (H v) q) (v : B) (d : B × E) :
    fderiv ℝ (part01 H v) q d =
      proj (fderiv ℝ (H v) q d) (fderiv ℝ (H (Complex.I • v)) q d) := by
  have hi := (h (Complex.I • v)).const_smul Complex.I
  rw [part01, fderiv_const_smul ((h v).add hi), fderiv_add (h v) hi,
    fderiv_const_smul (h (Complex.I • v))]
  rfl

private def directional (H : FieldForm B E) (q : B × E) (v w : B) : E :=
  base (H w) v q + act (H v) (H w) q

private lemma projected_directional (h : ∀ v, DifferentiableAt ℝ (H v) q)
    (hi : ∀ v a, fderiv ℝ (H v) q (0,Complex.I • a) =
      Complex.I • fderiv ℝ (H v) q (0,a)) (v w : B) :
    dbar (part01 H w) v q + act (part01 H v) (part01 H w) q =
      proj (proj (directional H q v w) (directional H q v (Complex.I • w)))
        (proj (directional H q (Complex.I • v) w)
          (directional H q (Complex.I • v) (Complex.I • w))) := by
  have ha : act (part01 H v) (part01 H w) q =
      proj (proj (act (H v) (H w) q) (act (H (Complex.I • v)) (H w) q))
        (proj (act (H v) (H (Complex.I • w)) q)
          (act (H (Complex.I • v)) (H (Complex.I • w)) q)) := by
    unfold act
    rw [deriv_proj h]
    exact congrArg₂ proj (vertical_proj _ (hi w) _ _)
      (vertical_proj _ (hi (Complex.I • w)) _ _)
  rw [ha, proj_swap (act (H v) (H w) q)]
  change proj (base (part01 H w) v q) (base (part01 H w) (Complex.I • v) q) + _ = _
  unfold base
  rw [deriv_proj h, deriv_proj h, proj_add, proj_add, proj_add]
  rfl

/-- The (0,2) equation follows by projecting both arguments of zero curvature. -/
theorem curvature_part01 (h : ∀ v, DifferentiableAt ℝ (H v) q)
    (hi : ∀ v a, fderiv ℝ (H v) q (0,Complex.I • a) =
      Complex.I • fderiv ℝ (H v) q (0,a))
    (hz : ∀ v w, curvature H v w q = 0) (v w : B) :
    (dbar (part01 H w) v - dbar (part01 H v) w +
      vbracket (part01 H v) (part01 H w)) q = 0 := by
  have hs (a b : B) : directional H q a b = directional H q b a := by
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (hz a b)
    simp only [directional,curvature,vbracket,Pi.add_apply,Pi.sub_apply]
    abel
  suffices dbar (part01 H w) v q + act (part01 H v) (part01 H w) q =
      dbar (part01 H v) w q + act (part01 H w) (part01 H v) q by
    refine Eq.trans ?_ (sub_eq_zero.mpr this)
    simp only [vbracket,Pi.add_apply,Pi.sub_apply]
    abel
  rw [projected_directional h hi v w, projected_directional h hi w v,
    proj_swap (directional H q w v), hs v w, hs v (Complex.I • w),
    hs (Complex.I • v) w, hs (Complex.I • v) (Complex.I • w)]

/-- The mixed equation projects only the direction belonging to the
horizontal lift. The value of the other form is kept fixed. -/
theorem mixed_part01 (h : ∀ v, DifferentiableAt ℝ (H v) q)
    (ht : ∀ v a, fderiv ℝ (T v) q (0,Complex.I • a) =
      Complex.I • fderiv ℝ (T v) q (0,a))
    (hz : ∀ v w, (base (T w) v + vbracket (H v) (T w)) q +
      Complex.I • (base (T w) (Complex.I • v) + vbracket (H (Complex.I • v)) (T w)) q = 0)
    (v w : B) :
    (dbar (T w) v + vbracket (part01 H v) (T w)) q = 0 := by
  have ha : act (part01 H v) (T w) q =
      proj (act (H v) (T w) q) (act (H (Complex.I • v)) (T w) q) :=
    vertical_proj _ (ht w) _ _
  have hb : act (T w) (part01 H v) q =
      proj (act (T w) (H v) q) (act (T w) (H (Complex.I • v)) q) :=
    deriv_proj h v _
  change proj (base (T w) v q) (base (T w) (Complex.I • v) q) +
    (act (part01 H v) (T w) q - act (T w) (part01 H v) q) = 0
  rw [ha,hb,proj_sub,proj_add]
  exact (congrArg ((2:ℂ)⁻¹ • ·) (hz v w)).trans (smul_zero _)

end NonlinearBKNMorphism.HarmonicMetric
