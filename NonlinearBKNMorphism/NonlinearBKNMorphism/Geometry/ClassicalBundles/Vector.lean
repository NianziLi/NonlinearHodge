import NonlinearBKNMorphism.Geometry.Linearization.SecondDerivative

/-!
# Specialization to vector bundles

Calculations in an arbitrary local frame, as in §2.4. The vertical tangent
is the kernel of the derivative of the first projection. We use the same
type components and Fréchet derivatives as in the nonlinear formulas.
-/

noncomputable section

open Filter
open scoped Topology
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

universe u

variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

section Vertical

private theorem dFst (s : B) (z : V) :
    fderiv ℂ (Prod.fst : B × V → B) (s,z) = ContinuousLinearMap.fst ℂ B V :=
  (ContinuousLinearMap.fst ℂ B V).hasFDerivAt.fderiv

/-- Identification of the model fiber with the vertical tangent at `(s,z)`. -/
def verticalIso (s : B) (z : V) :
    V ≃ₗ[ℂ] (fderiv ℂ (Prod.fst : B × V → B) (s,z)).ker where
  toFun w := ⟨(0,w), by
    change fderiv ℂ (Prod.fst : B × V → B) (s,z) (0,w) = 0
    rw [dFst]; rfl⟩
  invFun w := w.val.2
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · have h := w.property
      change fderiv ℂ (Prod.fst : B × V → B) (s,z) w.val = 0 at h
      exact h.symm.trans (DFunLike.congr_fun (dFst s z) w.val)
    · rfl
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- The fiber line differentiates to the vertical identification. -/
theorem verticalIso_deriv (s : B) (z w : V) :
    HasDerivAt (fun t : ℂ => (s, z + t • w)) (verticalIso s z w).val 0 := by
  have h : HasDerivAt (fun t : ℂ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const w).const_add z
  exact (hasDerivAt_const (0 : ℂ) s).prodMk h

/-- Lemma `lem:canonical_identification`. In frame coordinates every
basis vector is carried to the corresponding coordinate partial. -/
theorem canonicalIdentification {ι : Type u} [DecidableEq ι] [Fintype ι]
    (s : B) (z : ι → ℂ) (i : ι) :
    deriv (fun t : ℂ => (s, z + t • Pi.single i (1 : ℂ))) 0 =
      ((0 : B), Pi.single i 1) :=
  (verticalIso_deriv s z (Pi.single i 1)).deriv

/-- The vertical identification commutes with a varying change of frame. -/
theorem verticalIso_natural (s : B) (z w : V) (g : B → V ≃L[ℂ] V) :
    deriv (fun t : ℂ => (s, g s (z + t • w))) 0 =
      (verticalIso s (g s z) (g s w)).val := by
  simp only [map_add, map_smul]
  exact (verticalIso_deriv s (g s z) (g s w)).deriv

end Vertical

/-- The signed infinitesimal action in a frame, applied to the specified
coefficient of the connection or Higgs form. -/
def field (A : B → V →L[ℂ] V) (p : B × V) : V := -(A p.1 p.2)

section
omit [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem field_injective : Function.Injective (field (B := B) (V := V)) := by
  intro A A' e
  funext s
  ext v
  exact neg_inj.mp (congrFun e (s,v))

theorem field_holomorphic (A : B → V →L[ℂ] V) (s : B) :
    Differentiable ℂ (fun z => field A (s,z)) :=
  (A s).differentiable.neg

theorem verticalD_field (A : B → V →L[ℂ] V) (p : B × V) :
    verticalD (field A) p = -A p.1 :=
  (-(A p.1)).hasFDerivAt.fderiv

/-- Lemma `lem:vb_linearized_higgs` (i). The fiberwise connection is trivial. -/
theorem vectorLinearizedHiggs (T : B → V →L[ℂ] V) (u : B → V) (s : B) :
    linearHiggs 0 (field T) u s = -T s := by
  simp [linearHiggs, verticalD_field]

end

variable [NormedSpace ℝ B] [NormedSpace ℝ V]

/-- Subtract the Ehresmann horizontal lift of `v` from the derivative of the graph. -/
def derivativeReal (A : B → B →L[ℝ] V →L[ℂ] V) (u : B → V) (s v : B) : B × V :=
  fderiv ℝ (fun x => (x,u x)) s v - (v, field (fun x => A x v) (s,u s))

/-- The ordinary real covariant derivative in the local frame. -/
def classicalReal (A : B → B →L[ℝ] V →L[ℂ] V) (u : B → V) (s v : B) : V :=
  fderiv ℝ u s v + A s v (u s)

/-- Lemma `lem:vb_connection_compat`, real part. -/
theorem vectorConnectionReal (A : B → B →L[ℝ] V →L[ℂ] V)
    {u : B → V} {s : B} (hu : DifferentiableAt ℝ u s) (v : B) :
    derivativeReal A u s v = (verticalIso s (u s) (classicalReal A u s v)).val := by
  have hg : HasFDerivAt (fun x => (x,u x))
      ((ContinuousLinearMap.id ℝ B).prod (fderiv ℝ u s)) s :=
    (hasFDerivAt_id s).prodMk hu.hasFDerivAt
  unfold derivativeReal
  rw [hg.fderiv]
  change (v, fderiv ℝ u s v) - (v, -(A s v (u s))) = (0, _)
  simp [classicalReal]

/-- Coefficients evaluated on a vector of type `p` (`true` denotes (1,0)). -/
def component (p : Bool) (A : B → B →L[ℝ] V →L[ℂ] V) (v s : B) : V →L[ℂ] V :=
  splitC p (A s v) (A s (Complex.I • v))

def classical (p : Bool) (A : B → V →L[ℂ] V) (u : B → V) (s v : B) : V :=
  delta p u s v + A s (u s)

theorem derivative_eq_classical (p : Bool) (A : B → V →L[ℂ] V)
    (u : B → V) (s v : B) :
    defect p (field A) u v s = classical p A u s v :=
  sub_neg_eq_add _ _

/-- Lemma `lem:vb_connection_compat`. The Wirtinger components of the
real derivative are the two covariant derivatives in the linear frame. -/
theorem vectorConnection (p : Bool) (A : B → B →L[ℝ] V →L[ℂ] V)
    {u : B → V} {s : B} (hu : DifferentiableAt ℝ u s) (v : B) :
    splitC p (derivativeReal A u s v).2 (derivativeReal A u s (Complex.I • v)).2 =
      classical p (component p A v) u s v := by
  rw [vectorConnectionReal A hu, vectorConnectionReal A hu]
  change splitC p (classicalReal A u s v) (classicalReal A u s (Complex.I • v)) = _
  rw [classicalReal, classicalReal, splitC_add]
  unfold classical delta component
  cases p <;> simp [splitC, coeff01, coeff10]

/-- Lemma `lem:vb_pullback_conn_curv` (i). A fiberwise constant
extension has zero fiberwise connection term. -/
theorem vectorPullback (p : Bool) (A : B → V →L[ℂ] V) (u W : B → V) (s v : B) :
    pullbackD p 0 (field A) u v W s = classical p A W s v := by
  simp [pullbackD, verticalD_field, classical]

omit [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [NormedSpace ℝ V] in
/-- Lemma `lem:higgs_section_compat`, evaluation in the canonical frame. -/
theorem higgsAction (T : B → V →L[ℂ] V) (u : B → V) (s : B) :
    field T (s,u s) = -(T s (u s)) := rfl

/-- Both implications of the Higgs section test, on any frame domain. -/
theorem vectorHiggsSection_iff (A T : B → B → V →L[ℂ] V) (u : B → V) (U : Set B) :
    (∀ s ∈ U, ∀ v, defect false (field (A v)) u v s = 0 ∧ field (T v) (s,u s) = 0) ↔
    (∀ s ∈ U, ∀ v, classical false (A v) u s v = 0 ∧ T v s (u s) = 0) := by
  simp only [derivative_eq_classical, higgsAction, neg_eq_zero]


section Curvature

variable [IsScalarTower ℝ ℂ V]

/-- Differentiating a coefficient while holding the fiber point fixed. -/
theorem field_derivative (p : Bool) {A : B → V →L[ℂ] V} {s : B}
    (hA : DifferentiableAt ℝ A s) (v : B) (z : V) :
    delta p (fun t => field A (t,z)) s v = -(delta p A s v z) := by
  let e : (V →L[ℂ] V) →L[ℂ] V := -(ContinuousLinearMap.apply ℂ V z)
  have hd : HasFDerivAt (fun t => field A (t,z))
      ((e.restrictScalars ℝ).comp (fderiv ℝ A s)) s :=
    (e.restrictScalars ℝ).hasFDerivAt.comp s hA.hasFDerivAt
  unfold delta
  rw [hd.fderiv]
  exact splitC_map e.toLinearMap p _ _

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- The negative infinitesimal action preserves the bracket. -/
theorem field_bracket (A C : B → V →L[ℂ] V) (s : B) (z : V) :
    fieldBracket (fun y => field A (s,y)) (fun y => field C (s,y)) z =
      -(A s (C s z) - C s (A s z)) := by
  change verticalD (field C) (s,z) (field A (s,z)) -
    verticalD (field A) (s,z) (field C (s,z)) = _
  rw [verticalD_field, verticalD_field]
  simp [field, neg_sub]

/-- The classical curvature component, evaluated on constant base vectors. -/
def curvature (p q : Bool) (A C : B → V →L[ℂ] V) (s v w : B) : V →L[ℂ] V :=
  delta p C s v - delta q A s w + ((A s).comp (C s) - (C s).comp (A s))

/-- Lemma `lem:vb_pullback_conn_curv` (ii), for each of (2,0), (1,1)
and (0,2). In particular the sign is the negative of the classical one. -/
theorem vectorCurvature (p q : Bool) {A C : B → V →L[ℂ] V} {s : B}
    (hA : DifferentiableAt ℝ A s) (hC : DifferentiableAt ℝ C s) (u : B → V) (v w : B) :
    chartCurvature p q (field A) (field C) (s,u s) v w =
      -(curvature p q A C s v w (u s)) := by
  simp only [chartCurvature, field_derivative p hC, field_derivative q hA, field_bracket,
    curvature, add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  abel

/-- Mixed component of the classical pseudo-curvature,
evaluated in the order (holomorphic, antiholomorphic). -/
def pseudo11 (A T : B → V →L[ℂ] V) (s w : B) : V →L[ℂ] V :=
  -(delta false T s w) + ((T s).comp (A s) - (A s).comp (T s))

theorem vectorPseudo11 (A : B → V →L[ℂ] V)
    {T : B → V →L[ℂ] V} {s : B} (hT : DifferentiableAt ℝ T s) (u : B → V) (w : B) :
    mixedPseudo (field A) (field T) (s,u s) w = -(pseudo11 A T s w (u s)) := by
  simp only [mixedPseudo, field_derivative false hT, field_bracket, pseudo11, add_apply,
    sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
  abel

/-- Lemma `lem:vb_linearized_higgs` (ii), all three bidegrees.
`A` and `C` are the (0,1)-connection coefficients at the two
antiholomorphic arguments. `T` and `U` are the Higgs coefficients. -/
theorem vectorPseudoCurvature {A C T U : B → V →L[ℂ] V} {s : B}
    (hA : DifferentiableAt ℝ A s) (hC : DifferentiableAt ℝ C s)
    (hT : DifferentiableAt ℝ T s) (hU : DifferentiableAt ℝ U s)
    (u : B → V) (v w : B) :
    chartCurvature false false (field A) (field C) (s,u s) v w +
      mixedPseudo (field C) (field T) (s,u s) w -
      mixedPseudo (field A) (field U) (s,u s) v +
      fieldBracket (fun z => field T (s,z)) (fun z => field U (s,z)) (u s) =
      -(curvature false false (A+T) (C+U) s v w (u s)) := by
  have da {a b : B → V →L[ℂ] V} (ha : DifferentiableAt ℝ a s)
      (hb : DifferentiableAt ℝ b s) (x : B) :
      delta false (a+b) s x = delta false a s x + delta false b s x := by
    unfold delta
    rw [(ha.hasFDerivAt.add hb.hasFDerivAt).fderiv, add_apply, add_apply, splitC_add]
  rw [vectorCurvature _ _ hA hC, vectorPseudo11 C hT, vectorPseudo11 A hU, field_bracket]
  simp only [curvature, pseudo11, da hA hT, da hC hU, Pi.add_apply,
    add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply, map_add]
  abel

omit [NormedSpace ℂ B] in
theorem field_differentiable {A : B → V →L[ℂ] V} {s : B}
    (hA : DifferentiableAt ℝ A s) (z : V) :
    DifferentiableAt ℝ (field A) (s,z) := by
  have hr := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).differentiableAt.comp
    (s,z) (hA.comp (s,z) differentiableAt_fst)
  exact (hr.clm_apply differentiableAt_snd).neg

/-- The coefficient formula for the classical curvature is the square
of the covariant derivative, applied here to an arbitrary C² section.
The proof specializes the general second derivative formula of §2.3. -/
theorem connectionSquare (p q : Bool) {A C : B → V →L[ℂ] V} {u : B → V} {s : B}
    (hA : DifferentiableAt ℝ A s) (hC : DifferentiableAt ℝ C s)
    (hu : ContDiffAt ℝ 2 u s) (v w : B) :
    classical p A (fun t => classical q C u t w) s v -
      classical q C (fun t => classical p A u t v) s w = curvature p q A C s v w (u s) := by
  have e := curvature_second_derivative (A := 0) hu
    (field_differentiable hA (u s)) (field_differentiable hC (u s))
    (field_holomorphic A s (u s)) (field_holomorphic C s (u s))
    (by simp) p q v w
  rw [vectorCurvature _ _ hA hC, neg_neg, exteriorSecond, vectorPullback, vectorPullback,
    show defect q (field C) u w = _ from funext (fun t => derivative_eq_classical q C u t w),
    show defect p (field A) u v = _ from funext (fun t => derivative_eq_classical p A u t v)] at e
  exact e

/-- Leibniz rule for a moving endomorphism, without a holomorphicity
restriction on the frame change. -/
theorem delta_apply (p : Bool) {g : B → V →L[ℂ] V} {u : B → V} {s : B}
    (hg : DifferentiableAt ℝ g s) (hu : DifferentiableAt ℝ u s) (v : B) :
    delta p (fun t => g t (u t)) s v = delta p g s v (u s) + g s (delta p u s v) := by
  have e := delta_graph (field_differentiable hg (u s))
    (field_holomorphic g s (u s)) hu p v
  rw [field_derivative p hg, verticalD_field] at e
  have d : DifferentiableAt ℝ (fun t => g t (u t)) s :=
    (((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).differentiableAt.comp s hg).clm_apply hu)
  have en : delta p (fun t => field g (t,u t)) s v =
      -(delta p (fun t => g t (u t)) s v) := by
    have dn : HasFDerivAt (fun t => field g (t,u t))
        (-(fderiv ℝ (fun t => g t (u t)) s)) s := d.hasFDerivAt.neg
    unfold delta
    rw [dn.fderiv, neg_apply, neg_apply]
    cases p <;> simp [splitC, coeff10, coeff01, smul_add, smul_sub] <;> abel
  rw [en, neg_apply, ← neg_add] at e
  exact neg_inj.mp e

/-- In a new frame `u' = g u`, the connection law is
`A' g = g A - δg`. This proves that the identification in
`vectorPullback` is compatible with varying frame changes. -/
theorem changeOfFrame (p : Bool) {g : B → V →L[ℂ] V} {u : B → V} {s : B}
    (hg : DifferentiableAt ℝ g s) (hu : DifferentiableAt ℝ u s)
    (A A' : B → V →L[ℂ] V) (v : B)
    (h : (A' s).comp (g s) = (g s).comp (A s) - delta p g s v) :
    classical p A' (fun t => g t (u t)) s v = g s (classical p A u s v) := by
  have hv := DFunLike.congr_fun h (u s)
  simp only [ContinuousLinearMap.comp_apply, sub_apply] at hv
  rw [classical, classical, delta_apply p hg hu, hv, map_add]
  abel

/-- The mixed component of the square of `∂̄ + θ`, with arguments in
holomorphic-first order. The differential of `u` cancels by the Leibniz rule. -/
theorem higgsSquare11 (A : B → V →L[ℂ] V)
    {T : B → V →L[ℂ] V} {u : B → V} {s : B}
    (hT : DifferentiableAt ℝ T s) (hu : DifferentiableAt ℝ u s) (w : B) :
    T s (classical false A u s w) -
      classical false A (fun t => T t (u t)) s w = pseudo11 A T s w (u s) := by
  rw [classical, classical, delta_apply false hT hu]
  simp only [pseudo11, map_add, add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
  abel

/-- The preceding total pseudo-curvature is exactly the negative of
`D''_E ∘ D''_E` on the section. The two mixed terms come from evaluating
a (1,1)-form on a pair of real tangent vectors. -/
theorem vectorPseudoSquare {A C T U : B → V →L[ℂ] V} {u : B → V} {s : B}
    (hA : DifferentiableAt ℝ A s) (hC : DifferentiableAt ℝ C s)
    (hT : DifferentiableAt ℝ T s) (hU : DifferentiableAt ℝ U s)
    (hu : ContDiffAt ℝ 2 u s) (v w : B) :
    chartCurvature false false (field A) (field C) (s,u s) v w +
      mixedPseudo (field C) (field T) (s,u s) w -
      mixedPseudo (field A) (field U) (s,u s) v +
      fieldBracket (fun z => field T (s,z)) (fun z => field U (s,z)) (u s) =
      -(classical false (A+T) (fun t => classical false (C+U) u t w) s v -
        classical false (C+U) (fun t => classical false (A+T) u t v) s w) := by
  rw [vectorPseudoCurvature hA hC hT hU, connectionSquare _ _ (hA.add hT) (hC.add hU) hu]

omit [IsScalarTower ℝ ℂ V] in
private theorem classical_congr (p : Bool) (A : B → V →L[ℂ] V)
    {u u' : B → V} {s : B} (e : u =ᶠ[𝓝 s] u') (v : B) :
    classical p A u s v = classical p A u' s v := by
  unfold classical delta
  rw [e.fderiv_eq, e.eq_of_nhds]

private theorem covariant_twice (p q : Bool) {A A' C C' g : B → V →L[ℂ] V}
    {s v w : B} (hC : DifferentiableAt ℝ C s) (hg : ContDiffAt ℝ 2 g s)
    (ha : (A' s).comp (g s) = (g s).comp (A s) - delta p g s v)
    (hc : ∀ᶠ t in 𝓝 s, (C' t).comp (g t) = (g t).comp (C t) - delta q g t w)
    (z : V) :
    classical p A' (fun t => classical q C' (fun r => g r z) t w) s v =
      g s (classical p A (fun t => classical q C (fun _ => z) t w) s v) := by
  have eg : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono fun _ h => h.differentiableAt two_ne_zero
  have h : (fun t => classical q C' (fun r => g r z) t w) =ᶠ[𝓝 s]
      (fun t => g t (classical q C (fun _ => z) t w)) := by
    filter_upwards [hc, eg] with t ht dt
    exact changeOfFrame q dt (differentiableAt_const z) C C' w ht
  have d : DifferentiableAt ℝ (fun t => classical q C (fun _ => z) t w) s := by
    simp only [classical, delta_const, zero_add]
    exact ((ContinuousLinearMap.apply ℂ V z).restrictScalars ℝ).differentiableAt.comp s hC
  rw [classical_congr p A' h]
  exact changeOfFrame p (hg.differentiableAt two_ne_zero) d A A' v ha

/-- The nonlinear curvature comparison intertwines the change of vertical
frame. Only the connection's transformation law and C² regularity of the
transition map are used, on the germ of an overlap. -/
theorem curvature_changeOfFrame (p q : Bool) {A A' C C' g : B → V →L[ℂ] V}
    {s v w : B} (hA : DifferentiableAt ℝ A s) (hC : DifferentiableAt ℝ C s)
    (hA' : DifferentiableAt ℝ A' s) (hC' : DifferentiableAt ℝ C' s)
    (hg : ContDiffAt ℝ 2 g s)
    (ha : ∀ᶠ t in 𝓝 s, (A' t).comp (g t) = (g t).comp (A t) - delta p g t v)
    (hc : ∀ᶠ t in 𝓝 s, (C' t).comp (g t) = (g t).comp (C t) - delta q g t w)
    (z : V) :
    chartCurvature p q (field A') (field C') (s,g s z) v w =
      g s (chartCurvature p q (field A) (field C) (s,z) v w) := by
  have hz : ContDiffAt ℝ 2 (fun t => g t z) s :=
    ((ContinuousLinearMap.apply ℂ V z).restrictScalars ℝ).contDiff.contDiffAt.comp s hg
  rw [vectorCurvature p q hA' hC' (fun t => g t z),
    vectorCurvature p q hA hC (fun _ => z), map_neg,
    ← connectionSquare p q hA' hC' hz,
    ← connectionSquare p q hA hC (u := fun _ => z) contDiffAt_const,
    covariant_twice p q hC hg ha.self_of_nhds hc,
    covariant_twice q p hA hg hc.self_of_nhds ha, map_sub]

/-- The sum of a Dolbeault operator and a Higgs field transforms by the
inhomogeneous law because the Higgs term is tensorial. -/
private theorem sum_gauge {A A' T T' g : B → V →L[ℂ] V} {s v : B}
    (ha : ∀ᶠ t in 𝓝 s, (A' t).comp (g t) = (g t).comp (A t) - delta false g t v)
    (ht : ∀ᶠ t in 𝓝 s, (T' t).comp (g t) = (g t).comp (T t)) :
    ∀ᶠ t in 𝓝 s, ((A'+T') t).comp (g t) = (g t).comp ((A+T) t) - delta false g t v := by
  filter_upwards [ha,ht] with t ea et
  rw [Pi.add_apply, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ea, et]
  abel

/-- Frame compatibility for the total classical pseudo-curvature. -/
theorem pseudo_changeOfFrame {A A' C C' T T' U U' g : B → V →L[ℂ] V}
    {s v w : B} (hA : DifferentiableAt ℝ A s) (hC : DifferentiableAt ℝ C s)
    (hA' : DifferentiableAt ℝ A' s) (hC' : DifferentiableAt ℝ C' s)
    (hT : DifferentiableAt ℝ T s) (hU : DifferentiableAt ℝ U s)
    (hT' : DifferentiableAt ℝ T' s) (hU' : DifferentiableAt ℝ U' s)
    (hg : ContDiffAt ℝ 2 g s)
    (ha : ∀ᶠ t in 𝓝 s, (A' t).comp (g t) = (g t).comp (A t) - delta false g t v)
    (hc : ∀ᶠ t in 𝓝 s, (C' t).comp (g t) = (g t).comp (C t) - delta false g t w)
    (ht : ∀ᶠ t in 𝓝 s, (T' t).comp (g t) = (g t).comp (T t))
    (hu : ∀ᶠ t in 𝓝 s, (U' t).comp (g t) = (g t).comp (U t))
    (z : V) :
    curvature false false (A'+T') (C'+U') s v w (g s z) =
      g s (curvature false false (A+T) (C+U) s v w z) := by
  have e := curvature_changeOfFrame false false (hA.add hT) (hC.add hU)
    (hA'.add hT') (hC'.add hU') hg (sum_gauge ha ht) (sum_gauge hc hu) z
  rw [vectorCurvature false false (hA'.add hT') (hC'.add hU') (fun t => g t z),
    vectorCurvature false false (hA.add hT) (hC.add hU) (fun _ => z), map_neg] at e
  exact neg_inj.mp e

end Curvature

end NonlinearBKNMorphism.ClassicalBundles.Vector
