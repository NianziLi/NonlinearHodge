import NonlinearBKNMorphism.Geometry.Linearization.Curvature

/-!
# Curvature as a second derivative of sections

All calculations are at an arbitrary point of an adapted chart. Only C² at
the base point and first-order conditions on coefficients at the graph
point are needed. The complex structure on the base and the fiber is encoded
by using their real differentials and the two Wirtinger projections.
-/

noncomputable section
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NonlinearBKNMorphism.Linearization

universe u
variable {B V : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

variable {F Γ Δ θ : B × V → V} {u : B → V} {x : B}
    {A : B × V → V →L[ℂ] V →L[ℂ] V}

omit [NormedSpace ℝ V] in
private theorem split_sub (p : Bool) (a b c d : V) :
    splitC p (a-b) (c-d) = splitC p a c - splitC p b d := by
  cases p <;> simp [splitC, coeff10, coeff01, smul_add, smul_sub] <;> abel

omit [NormedSpace ℝ V] in
private theorem split_interchange (p q : Bool) (a b c d : V) :
    splitC p (splitC q a b) (splitC q c d) =
      splitC q (splitC p a c) (splitC p b d) := by
  cases p <;> cases q <;> simp only [splitC, coeff10, coeff01, Bool.false_eq_true,
    ↓reduceIte, smul_add, smul_sub, smul_smul, mul_comm Complex.I ((2 : ℂ)⁻¹)] <;> abel

private theorem delta_sub {f g : B → V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (p : Bool) (v : B) :
    delta p (fun t => f t - g t) x v = delta p f x v - delta p g x v := by
  unfold delta
  rw [fderiv_fun_sub hf hg, sub_apply, sub_apply, split_sub]

variable [IsScalarTower ℝ ℂ V]

omit [NormedSpace ℂ B] in
private theorem pair_derivative (hF : DifferentiableAt ℝ F (x,u x))
    (hrel : DifferentiableAt ℂ (fun z => F (x,z)) (u x)) (v : B) (a : V) :
    fderiv ℝ F (x,u x) (v,a) = fderiv ℝ (fun s => F (s,u x)) x v +
      verticalD F (x,u x) a := by
  have di := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (u x) x)
  have dj := (hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk (hasFDerivAt_id (u x))
  have e₁ : fderiv ℝ F (x,u x) (v,0) = fderiv ℝ (fun s => F (s,u x)) x v :=
    DFunLike.congr_fun (hF.hasFDerivAt.comp x di).fderiv.symm v
  have e₂ : fderiv ℝ F (x,u x) (0,a) = verticalD F (x,u x) a :=
    DFunLike.congr_fun ((hF.hasFDerivAt.comp (u x) dj).fderiv.symm.trans
      (hrel.hasFDerivAt.restrictScalars ℝ).fderiv) a
  rw [← e₁, ← e₂, ← map_add]
  simp

/-- Chain rule in type p for a fiberwise holomorphic coefficient and a real
differentiable section. No holomorphy of the section is required. -/
theorem delta_graph (hF : DifferentiableAt ℝ F (x,u x))
    (hrel : DifferentiableAt ℂ (fun z => F (x,z)) (u x))
    (hu : DifferentiableAt ℝ u x) (p : Bool) (v : B) :
    delta p (fun t => F (t,u t)) x v =
      delta p (fun t => F (t,u x)) x v + verticalD F (x,u x) (delta p u x v) := by
  have d := hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)
  have e (w : B) : fderiv ℝ (fun t => F (t,u t)) x w =
      fderiv ℝ F (x,u x) (w,fderiv ℝ u x w) := DFunLike.congr_fun d.fderiv w
  unfold delta
  rw [e, e, pair_derivative hF hrel, pair_derivative hF hrel, splitC_add]
  exact congrArg (_ + ·) (splitC_map (verticalD F (x,u x)).toLinearMap p _ _)

/-- The pair of linear maps which differentiates `δ_q u(w)`. -/
private def project (q : Bool) : V × V →L[ℝ] V :=
  (if q then (2 : ℂ)⁻¹ •
      (ContinuousLinearMap.fst ℂ V V - Complex.I • ContinuousLinearMap.snd ℂ V V)
    else (2 : ℂ)⁻¹ •
      (ContinuousLinearMap.fst ℂ V V + Complex.I • ContinuousLinearMap.snd ℂ V V)).restrictScalars ℝ

private theorem projected_derivative (hu : ContDiffAt ℝ 2 u x) (q : Bool) (w : B) :
    DifferentiableAt ℝ (fun s => delta q u s w) x ∧
    ∀ v : B, fderiv ℝ (fun s => delta q u s w) x v =
      splitC q (fderiv ℝ (fderiv ℝ u) x v w)
        (fderiv ℝ (fderiv ℝ u) x v (Complex.I • w)) := by
  have d := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e (a : B) := d.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have H := (project (V := V) q).hasFDerivAt.comp x ((e w).prodMk (e (Complex.I • w)))
  have hp : (project q ∘ fun t => (fderiv ℝ u t w, fderiv ℝ u t (Complex.I • w))) =
      fun s => delta q u s w := by cases q <;> rfl
  rw [hp] at H
  refine ⟨H.differentiableAt, fun v => ?_⟩
  rw [H.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  cases q <;> rfl

/-- Equality of crossed Wirtinger derivatives, for all four type pairs. -/
theorem delta_commute (hu : ContDiffAt ℝ 2 u x) (p q : Bool) (v w : B) :
    delta p (fun s => delta q u s w) x v = delta q (fun s => delta p u s v) x w := by
  have h := hu.isSymmSndFDerivAt (by simp)
  unfold delta at *
  have a := (projected_derivative hu q w).2
  have b := (projected_derivative hu p v).2
  unfold delta at a b
  rw [a, a, b, b, h.eq v w, h.eq v (Complex.I • w), h.eq (Complex.I • v) w,
    h.eq (Complex.I • v) (Complex.I • w)]
  exact split_interchange _ _ _ _ _ _

private theorem delta_defect (hu : ContDiffAt ℝ 2 u x)
    (hΓ : DifferentiableAt ℝ Γ (x,u x))
    (hrel : DifferentiableAt ℂ (fun z => Γ (x,z)) (u x)) (p q : Bool) (v w : B) :
    delta p (defect q Γ u w) x v =
      delta p (fun s => delta q u s w) x v -
        (delta p (fun s => Γ (s,u x)) x v + verticalD Γ (x,u x) (delta p u x v)) := by
  have du := hu.differentiableAt two_ne_zero
  have d : DifferentiableAt ℝ (fun s => Γ (s,u s)) x :=
    (hΓ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk du.hasFDerivAt)).differentiableAt
  unfold defect
  rw [delta_sub (projected_derivative hu q w).1 d, delta_graph hΓ hrel du]

/-- Proposition `prop:curv_second_deriv`. Tags (true,true), (true,false),
and (false,false) give the (2,0), (1,1), and (0,2) identities respectively.
The torsion-free assumption appears only in the two Christoffel terms. -/
theorem curvature_second_derivative (hu : ContDiffAt ℝ 2 u x)
    (hΓ : DifferentiableAt ℝ Γ (x,u x)) (hΔ : DifferentiableAt ℝ Δ (x,u x))
    (rΓ : DifferentiableAt ℂ (fun z => Γ (x,z)) (u x))
    (rΔ : DifferentiableAt ℂ (fun z => Δ (x,z)) (u x))
    (hA : ∀ a b, A (x,u x) a b = A (x,u x) b a) (p q : Bool) (v w : B) :
    exteriorSecond p q A Γ Δ u v w x = -chartCurvature p q Γ Δ (x,u x) v w := by
  unfold exteriorSecond pullbackD
  rw [delta_defect hu hΔ rΔ, delta_defect hu hΓ rΓ, delta_commute hu p q v w,
    hA (defect p Γ u v x) (defect q Δ u w x)]
  simp only [defect, chartCurvature, verticalD, fieldBracket, map_sub]
  abel

/-- Proposition `prop:pseudo_curv_second_deriv`. The minus sign on the
first term is the wedge order: the pair is (holomorphic, antiholomorphic).
The mixed pseudo-curvature requires neither symmetry of A nor a (1,0) lift. -/
theorem pseudoCurvature11 (hu : DifferentiableAt ℝ u x)
    (hθ : DifferentiableAt ℝ θ (x,u x))
    (rθ : DifferentiableAt ℂ (fun z => θ (x,z)) (u x))
    (Γ : B × V → V) (A : B × V → V →L[ℂ] V →L[ℂ] V) (w : B) :
    -pullbackD false A Γ u w (fun t => θ (t,u t)) x +
      linearHiggs A θ u x (defect false Γ u w x) = mixedPseudo Γ θ (x,u x) w := by
  rw [pullbackD, delta_graph hθ rθ hu, linearHiggs_apply]
  simp only [defect, mixedPseudo, verticalD, fieldBracket, map_sub]
  abel

variable [IsScalarTower ℝ ℂ B]

/-- In holomorphic coordinates the (0,1) horizontal coefficients are zero.
For a holomorphic section, the covariant (0,1) derivative on the pullback is
the ordinary Dolbeault derivative, for any fiber (1,0) connection coefficients. -/
theorem pullback_dbar (hu : DifferentiableAt ℂ u x)
    (A : B × V → V →L[ℂ] V →L[ℂ] V) (σ : B → V) (w : B) :
    pullbackD false A (fun _ => 0) u w σ x = dbar σ x w := by
  have hz : delta false u x w = 0 := DFunLike.congr_fun (dbar_eq_zero_of_differentiableAt hu) w
  simp [pullbackD, defect, verticalD, hz]
  rfl

theorem mixed_on_holomorphic (hu : DifferentiableAt ℂ u x)
    (hθ : DifferentiableAt ℝ θ (x,u x))
    (rθ : DifferentiableAt ℂ (fun z => θ (x,z)) (u x)) (w : B) :
    -dbar (fun t => θ (t,u t)) x w = mixedPseudo (fun _ => 0) θ (x,u x) w := by
  have hz : delta false u x w = 0 := DFunLike.congr_fun (dbar_eq_zero_of_differentiableAt hu) w
  have e := pseudoCurvature11 (hu.restrictScalars ℝ) hθ rθ (fun _ => 0) (fun _ => 0) w
  rw [pullback_dbar hu] at e
  simpa [defect, hz] using e

/-- Corollary `cor:higgs_bundle_curv_vanish`, coefficientwise in holomorphic
submersion charts. The universal quantification over local holomorphic sections
can be checked on germs. Constant sections through every fiber point give the
converse without any global section-existence hypothesis. -/
theorem mixed_vanish_iff {z : V}
    (hθ : DifferentiableAt ℝ θ (x,z))
    (rθ : DifferentiableAt ℂ (fun t => θ (x,t)) z) :
    (∀ w, mixedPseudo (fun _ => 0) θ (x,z) w = 0) ↔
      ∀ u : B → V, u x = z → DifferentiableAt ℂ u x →
        DifferentiableAt ℂ (fun t => θ (t,u t)) x := by
  constructor
  · intro h u hu du
    subst z
    have d : DifferentiableAt ℝ (fun t => θ (t,u t)) x :=
      (hθ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk
        (du.restrictScalars ℝ).hasFDerivAt)).differentiableAt
    apply differentiableAt_of_dbar_eq_zero d
    ext w
    exact neg_eq_zero.mp ((mixed_on_holomorphic du hθ rθ w).trans (h w))
  · intro h w
    have du := differentiableAt_const (𝕜 := ℂ) (x := x) z
    have e := mixed_on_holomorphic du hθ rθ w
    have dz := dbar_eq_zero_of_differentiableAt (h (fun _ => z) rfl du)
    exact e.symm.trans (by rw [dz]; simp)

end NonlinearBKNMorphism.Linearization
