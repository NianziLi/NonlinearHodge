import NonlinearBKNMorphism.Geometry.AssociatedBundles.CurvatureActionCharts

/-!
# Vertical first derivatives of Higgs fields

We work in an arbitrary adapted chart, with the same Lie bracket of holomorphic
vector fields as in the first paper. A coefficient `F : B × V → V` is the
contraction of a field with one constant base vector. The connection contributes
`A a F`, in this order. The germ conditions below only use the given chart.
-/

noncomputable section
open Filter
open scoped Topology
open NzLean.DifferentialGeometry.Lemma232

namespace NonlinearBKNMorphism.Linearization

universe u
variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The vertical partial derivative in an adapted product chart. -/
def verticalD (F : B × V → V) (p : B × V) : V →L[ℂ] V :=
  fderiv ℂ (fun z => F (p.1,z)) p.2

/-- Definition `def:linearized_higgs` in the frame along `s ↦ (s,u s)`. -/
def linearHiggs (A : B × V → V →L[ℂ] V →L[ℂ] V) (F : B × V → V)
    (u : B → V) (x : B) : V →L[ℂ] V :=
  verticalD F (x,u x) + (A (x,u x)).flip (F (x,u x))

variable {A A' : B × V → V →L[ℂ] V →L[ℂ] V} {F G : B × V → V} {u : B → V} {x : B}

section
omit [NormedSpace ℂ B] [NormedAddCommGroup B]

theorem linearHiggs_apply (a : V) :
    linearHiggs A F u x a = verticalD F (x,u x) a + A (x,u x) a (F (x,u x)) := rfl

theorem linearHiggs_change (a : V) :
    (linearHiggs A' F u x - linearHiggs A F u x) a =
      (A' (x,u x) - A (x,u x)) a (F (x,u x)) := by
  simp [linearHiggs, ContinuousLinearMap.flip_apply]

theorem linearHiggs_at_zero (hF : F (x,u x) = 0) :
    linearHiggs A F u x = verticalD F (x,u x) := by
  simp [linearHiggs, hF]

theorem linearHiggs_independent (hF : F (x,u x) = 0) :
    linearHiggs A F u x = linearHiggs A' F u x := by
  rw [linearHiggs_at_zero hF, linearHiggs_at_zero hF]

/-- Proposition `prop:pseudo_curv_20`. The wedge is evaluated on two
holomorphic vectors whose contractions are `F` and `G`. The only condition
needed for the algebraic cancellation is the symmetry of A at this point. -/
theorem pseudoCurvature20 (hA : ∀ a b, A (x,u x) a b = A (x,u x) b a)
    (F G : B × V → V) :
    linearHiggs A F u x (G (x,u x)) - linearHiggs A G u x (F (x,u x)) =
      -fieldBracket (fun z => F (x,z)) (fun z => G (x,z)) (u x) := by
  rw [linearHiggs_apply, linearHiggs_apply, hA (G (x,u x)) (F (x,u x))]
  simp [verticalD, fieldBracket]

end

private theorem verticalD_of_differentiable {p : B × V}
    (hF : DifferentiableAt ℂ F p) :
    verticalD F p = (fderiv ℂ F p).comp (ContinuousLinearMap.inr ℂ B V) := by
  have di := (hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hF.hasFDerivAt.comp p.2 di).fderiv

/-- The vertical derivative of a holomorphic coefficient is holomorphic
along a holomorphic graph. This uses the differential of `fderiv` itself. -/
theorem holomorphic_verticalD (hF : ContDiffAt ℂ 2 F (x,u x))
    (hu : DifferentiableAt ℂ u x) :
    DifferentiableAt ℂ (fun s => verticalD F (s,u s)) x := by
  have dg := (hasFDerivAt_id (𝕜 := ℂ) x).prodMk hu.hasFDerivAt
  have dh := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d := (dh.hasFDerivAt.comp x dg).differentiableAt.clm_comp
    (differentiableAt_const (ContinuousLinearMap.inr ℂ B V))
  apply d.congr_of_eventuallyEq
  filter_upwards [dg.continuousAt.eventually (hF.eventually (by simp))] with s hs
  exact verticalD_of_differentiable (hs.differentiableAt two_ne_zero)

theorem holomorphic_linearHiggs (hF : ContDiffAt ℂ 2 F (x,u x))
    (hu : DifferentiableAt ℂ u x) (h0 : ∀ᶠ s in 𝓝 x, F (s,u s) = 0) :
    DifferentiableAt ℂ (linearHiggs A F u) x := by
  apply (holomorphic_verticalD hF hu).congr_of_eventuallyEq
  filter_upwards [h0] with s hs
  exact linearHiggs_at_zero hs

/-- Differentiation of the fiber Lie bracket at a common zero kills
both Hessian contributions. No derivative of the auxiliary connection is used. -/
theorem bracket_derivative_at_zero {f g : V → V} {z : V}
    (hf : ContDiffAt ℂ 2 f z) (hg : ContDiffAt ℂ 2 g z)
    (hf0 : f z = 0) (hg0 : g z = 0) :
    fderiv ℂ (fieldBracket f g) z =
      (fderiv ℂ g z).comp (fderiv ℂ f z) - (fderiv ℂ f z).comp (fderiv ℂ g z) := by
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d₁ := dg.hasFDerivAt.clm_apply (hf.differentiableAt two_ne_zero).hasFDerivAt
  have d₂ := df.hasFDerivAt.clm_apply (hg.differentiableAt two_ne_zero).hasFDerivAt
  unfold fieldBracket
  simpa only [hf0, hg0, map_zero, add_zero] using (d₁.fun_sub d₂).fderiv

private lemma vertical_smooth (hF : ContDiffAt ℂ 2 F (x,u x)) :
    ContDiffAt ℂ 2 (fun z => F (x,z)) (u x) :=
  hF.comp (u x) (contDiffAt_const.prodMk contDiffAt_id)

theorem commuting_linearHiggs (hF : ContDiffAt ℂ 2 F (x,u x))
    (hG : ContDiffAt ℂ 2 G (x,u x)) (hF0 : F (x,u x) = 0) (hG0 : G (x,u x) = 0)
    (hbr : ∀ᶠ z in 𝓝 (u x), fieldBracket (fun t => F (x,t)) (fun t => G (x,t)) z = 0) :
    (linearHiggs A F u x).comp (linearHiggs A G u x) =
      (linearHiggs A G u x).comp (linearHiggs A F u x) := by
  have hz : fieldBracket (fun t => F (x,t)) (fun t => G (x,t)) =ᶠ[𝓝 (u x)]
      fun _ => (0 : V) := hbr
  have e := hz.fderiv_eq (𝕜 := ℂ)
  rw [bracket_derivative_at_zero (vertical_smooth hF) (vertical_smooth hG) hF0 hG0,
    (hasFDerivAt_const (𝕜 := ℂ) (0 : V) (u x)).fderiv] at e
  rw [linearHiggs_at_zero hF0, linearHiggs_at_zero hG0]
  exact (sub_eq_zero.mp e).symm

/-- Proposition `prop:higgs_section_linearized_higgs`, evaluated at an arbitrary
point of an adapted holomorphic chart. The field acts linearly on the base
argument, its coefficients are holomorphic, and the endomorphisms commute. -/
theorem higgs_section (θ : B × V → B →L[ℂ] V)
    (hθ : ContDiffAt ℂ 2 θ (x,u x)) (hu : DifferentiableAt ℂ u x)
    (h0 : ∀ᶠ s in 𝓝 x, θ (s,u s) = 0)
    (hbr : ∀ v w : B, ∀ᶠ z in 𝓝 (u x),
      fieldBracket (fun t => θ (x,t) v) (fun t => θ (x,t) w) z = 0)
    (A A' : B × V → V →L[ℂ] V →L[ℂ] V) :
    let T := fun v : B => linearHiggs A (fun p => θ p v) u
    (∀ v, T v x = linearHiggs A' (fun p => θ p v) u x) ∧
    (∀ v, DifferentiableAt ℂ (T v) x) ∧
    (∀ v w, (T v x).comp (T w x) = (T w x).comp (T v x)) ∧
    (∀ v w, T (v+w) x = T v x + T w x) ∧
    (∀ (a : ℂ) v, T (a • v) x = a • T v x) := by
  have hs (v : B) : ContDiffAt ℂ 2 (fun p => θ p v) (x,u x) := hθ.clm_apply contDiffAt_const
  have hz (v : B) : ∀ᶠ s in 𝓝 x, θ (s,u s) v = 0 := by
    filter_upwards [h0] with s e
    rw [e]
    rfl
  have eq (v : B) : linearHiggs A (fun p => θ p v) u x =
      fderiv ℂ (fun z => θ (x,z) v) (u x) := linearHiggs_at_zero (hz v).self_of_nhds
  have ds (v : B) := (vertical_smooth (hs v)).differentiableAt two_ne_zero
  refine ⟨fun v => linearHiggs_independent (hz v).self_of_nhds,
    fun v => holomorphic_linearHiggs (hs v) hu (hz v),
    fun v w => commuting_linearHiggs (hs v) (hs w) (hz v).self_of_nhds
      (hz w).self_of_nhds (hbr v w), ?_, ?_⟩
  · intro v w
    simp only [eq]
    simp only [map_add]
    exact ((ds v).hasFDerivAt.fun_add (ds w).hasFDerivAt).fderiv
  · intro a v
    simp only [eq]
    simp only [map_smul]
    exact ((ds v).hasFDerivAt.const_smul a).fderiv

end NonlinearBKNMorphism.Linearization
