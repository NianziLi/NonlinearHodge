import NonlinearBKNMorphism.Geometry.Linearization.Curvature

/-!
# Principal bundles in the frame of a local section

The base section is the zero section in the translated exponential
coordinates of §2.5. In this frame right equivariance transports the
vertical vector at the section to the right-invariant field `fundamental`.
The factor 1/2 is derived by differentiating the one-parameter subgroup
law twice. No expansion of the differential of the exponential is needed.
-/

noncomputable section

open Filter VectorField
open scoped Topology
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Linearization

namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {L : Type u} [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- Properties of the coordinate expression of multiplication in an exponential
chart that are used in the calculation. They only concern germs at zero. -/
structure ExpChart (L : Type*) [NormedAddCommGroup L] [NormedSpace ℂ L] where
  mul : L × L → L
  smooth : ContDiffAt ℂ 2 mul (0, 0)
  left : (fun z => mul (0, z)) =ᶠ[𝓝 0] id
  right : (fun z => mul (z, 0)) =ᶠ[𝓝 0] id
  line : ∀ a : L, ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ s : ℂ in 𝓝 0,
    mul (s • a, t • a) = (s + t) • a

variable (c : ExpChart L)

/-- The local representative of a right-invariant vector field. -/
def invariant (a : L) (z : L) : L := fundamental c.mul z a

/-- The Lie bracket in the left-invariant convention of §2.5. -/
def bracket (a b : L) : L :=
  lieBracket ℂ (fun z => leftInvariant c.mul z a) (fun z => leftInvariant c.mul z b) 0

theorem invariant_smooth (a : L) :
    DifferentiableAt ℂ (invariant c a) 0 :=
  fundamental_fixed_differentiableAt c.mul 0 a c.smooth

@[simp] theorem invariant_origin (a : L) : invariant c a 0 = a := by
  have h : HasFDerivAt (fun u : L => (u, (0 : L)))
      ((ContinuousLinearMap.id ℂ L).prod (0 : L →L[ℂ] L)) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) _).prodMk (hasFDerivAt_const _ _)
  have he : HasFDerivAt (fun u => c.mul (u,0)) _ 0 :=
    (c.smooth.differentiableAt (by decide)).hasFDerivAt.comp (f := fun u : L => (u, (0 : L))) (0 : L) h
  have hr := DFunLike.congr_fun (he.fderiv.symm.trans c.right.fderiv_eq) a
  rw [fderiv_id] at hr
  exact hr

theorem invariant_on_line (a : L) :
    (fun t : ℂ => invariant c a (t • a)) =ᶠ[𝓝 0] fun _ => a := by
  have h : ∀ᶠ x in 𝓝 ((0 : L), (0 : L)), ContDiffAt ℂ 2 c.mul x :=
    c.smooth.eventually (by simp)
  have ht : Tendsto (fun t : ℂ => ((0 : L), t • a)) (𝓝 0) (𝓝 ((0 : L), (0 : L))) := by
    simpa using (continuous_const (y := (0 : L))).prodMk
      (continuous_id.smul (continuous_const (y := a))) |>.tendsto (0 : ℂ)
  filter_upwards [c.line a, ht.eventually h] with t he hm
  have hd : DifferentiableAt ℂ c.mul ((0 : ℂ) • a, t • a) := by
    rw [zero_smul]
    exact hm.differentiableAt (by decide)
  have hl : HasDerivAt (fun s : ℂ => (s • a, t • a)) (a, 0) 0 := by
    simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const a).prodMk
      (hasDerivAt_const (0 : ℂ) (t • a))
  have dr : HasDerivAt (fun s : ℂ => (s+t) • a) a 0 := by
    simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).add_const t).smul_const a
  have d := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hl
  have hh : (fun s : ℂ => c.mul (s • a, t • a)) =ᶠ[𝓝 0] fun s => (s+t) • a := he
  have h' := d.unique (dr.congr_of_eventuallyEq hh)
  rw [zero_smul] at h'
  exact h'

theorem diagonal (a : L) : fderiv ℂ (invariant c a) 0 a = 0 := by
  have h : HasDerivAt (fun t : ℂ => t • a) a 0 := by
    simpa using (hasDerivAt_id' (𝕜 := ℂ) 0).smul_const a
  have d : DifferentiableAt ℂ (invariant c a) ((0 : ℂ) • a) := by
    rw [zero_smul]
    exact invariant_smooth c a
  have he : HasDerivAt (fun t : ℂ => invariant c a (t • a)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) a).congr_of_eventuallyEq (invariant_on_line c a)
  have dc := d.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h
  have e := dc.unique he
  rw [zero_smul] at e
  exact e

theorem skew (a b : L) :
    fderiv ℂ (invariant c a) 0 b = -fderiv ℂ (invariant c b) 0 a := by
  have e : invariant c (a + b) = invariant c a + invariant c b := by
    funext z
    simp only [Pi.add_apply]
    unfold invariant fundamental
    rw [show (a+b,(0 : L)) = (a,(0 : L)) + (b,(0 : L)) by simp, map_add]
  have d := diagonal c (a+b)
  rw [e, ((invariant_smooth c a).hasFDerivAt.add
    (invariant_smooth c b).hasFDerivAt).fderiv, add_apply,
    map_add, map_add, diagonal c a, diagonal c b, zero_add, add_zero] at d
  exact eq_neg_of_add_eq_zero_left d

/-- The derivative of the invariant field is half the adjoint action.
This also computes the derivative of the negative connection coefficient. -/
theorem derivative_invariant (a b : L) :
    fderiv ℂ (invariant c a) 0 b = (2 : ℂ)⁻¹ • bracket c a b := by
  have e : actionBracket c.mul a b = -bracket c a b :=
    actionBracket_eq_neg_left c.mul c.smooth c.left c.right a b
  change lieBracket ℂ (invariant c a) (invariant c b) 0 = _ at e
  simp only [lieBracket_eq, invariant_origin] at e
  rw [skew c b a,
    sub_eq_add_neg, ← neg_add, ← two_smul ℂ] at e
  rw [← neg_inj.mp e, inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)]


/-- Right translation sends the value `-A` at the section to the vertical
part of the horizontal lift. Here `tau` uses the sign convention of paper I. -/
def horizontal (a : L) (z : L) : L :=
  NzLean.ComplexGeometry.AssociatedBundle.tau c.mul z a

theorem horizontal_eq (a : L) : horizontal c a = -invariant c a := by
  funext z
  rfl

theorem horizontal_derivative (a b : L) :
    fderiv ℂ (horizontal c a) 0 b = -((2 : ℂ)⁻¹ • bracket c a b) := by
  rw [horizontal_eq, (invariant_smooth c a).hasFDerivAt.neg.fderiv, neg_apply,
    derivative_invariant]

/-- Local formula for the Higgs field linearized in the fiberwise trivial
connection of the exponential frame. -/
def linearized (a : L) : L →L[ℂ] L := fderiv ℂ (invariant c a) 0

/-- Lemma `lem:pb_lin_higgs`, on one component of the Higgs form. -/
theorem principalLinearizedHiggs (θ V : L) :
    linearized c θ V = (2 : ℂ)⁻¹ • bracket c θ V :=
  derivative_invariant c θ V

/-- The two half-adjoint terms combine to the full bracket. -/
theorem alternated_linearization (a b : L) :
    linearized c a b - linearized c b a = bracket c a b := by
  unfold linearized
  rw [skew c b a, sub_neg_eq_add, ← two_smul ℂ, derivative_invariant,
    smul_inv_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)]

section Base

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedSpace ℝ L]

/-- In the chart defined by a section, its fiber coordinate is zero. -/
def derivativeAtSection (p : Bool) (a : L) (s v : B) : L :=
  defect p (fun y => horizontal c a y.2) (fun _ => 0) v s

/-- Lemma `lem:pb_first_order`. `A`, `B'` and `T` are the evaluations of
the three forms at the chosen base point and tangent direction. -/
theorem principalFirstOrder (A B' T : L) (s v : B) :
    derivativeAtSection c true A s v = A ∧
    derivativeAtSection c false B' s v = B' ∧
    invariant c T 0 = T := by
  simp [derivativeAtSection, defect, delta_const, horizontal_eq]

theorem principalHiggsSection_iff (B' T : B → B → L) (U : Set B) :
    (∀ s ∈ U, ∀ v, derivativeAtSection c false (B' s v) s v = 0 ∧
      invariant c (T s v) 0 = 0) ↔
    (∀ s ∈ U, ∀ v, B' s v = 0 ∧ T s v = 0) := by
  simp [derivativeAtSection, defect, delta_const, horizontal_eq]

/-- In the fiberwise trivial connection, the vertical covariant derivative
is the horizontal-lift bracket on an extension constant along each fiber. -/
def pullback (p : Bool) (a : L) (V : B → L) (s v : B) : L :=
  pullbackD p 0 (fun y => horizontal c a y.2) (fun _ => 0) v V s

/-- Lemma `lem:pb_pullback_conn_compat`, simultaneously for both types. -/
theorem principalPullback (p : Bool) (a : L) (V : B → L) (s v : B) :
    pullback c p a V s v = delta p V s v + (2 : ℂ)⁻¹ • bracket c a (V s) := by
  have e : pullback c p a V s v = delta p V s v - fderiv ℂ (horizontal c a) 0 (V s) := by
    simp [pullback, pullbackD, verticalD]
  rw [e, horizontal_derivative, sub_neg_eq_add]

/-- Alternating the connection on the principal form gives the usual
`dA + [A,A]/2` on each pair of type indices, including mixed types. -/
theorem principalCurvature (p q : Bool) (A B' : B → L) (s v w : B) :
    pullback c p (A s) B' s v - pullback c q (B' s) A s w =
      delta p B' s v - delta q A s w + bracket c (A s) (B' s) := by
  rw [← alternated_linearization, principalPullback, principalPullback,
    principalLinearizedHiggs, principalLinearizedHiggs]
  abel

/-- The mixed component of the principal pseudo-curvature, in the order
of an antiholomorphic and a holomorphic vector. -/
theorem principalPseudoCurvature (a : L) (T : B → L) (s v : B) :
    pullback c false a T s v - linearized c (T s) a =
      delta false T s v + bracket c a (T s) := by
  rw [← alternated_linearization, principalPullback,
    principalLinearizedHiggs, principalLinearizedHiggs]
  abel


/-- The actual field on the local product is obtained by right translation
of the holomorphic coefficient at the section. -/
def thetaField (T : B → L) (y : B × L) : L := invariant c (T y.1) y.2

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [NormedSpace ℝ L] in
/-- The statement in the common `linearHiggs` interface. The argument `T`
may vary with the base point. -/
theorem principalLinearization (T : B → L) (s : B) (a : L) :
    linearHiggs 0 (thetaField c T) (fun _ => 0) s a = (2 : ℂ)⁻¹ • bracket c (T s) a := by
  rw [linearHiggs_apply]
  simp only [Pi.zero_apply, zero_apply, add_zero]
  exact principalLinearizedHiggs c (T s) a

end Base

/-! ### Application to a principal bundle and its connection form -/

section PrincipalBundle

open scoped Manifold
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

variable {G S : ComplexManifold.{u}} [Group G.carrier]

/-- The chart at the identity of the group is an exponential chart if its
radial lines are local one-parameter subgroups. Only products inside the
chart domain are used. -/
def ofGroup (hg : LieGroupCharts G)
    (hline : ∀ a : G.model, ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ r : ℂ in 𝓝 0,
      (identityPatch G).back (r • a) * (identityPatch G).back (t • a) =
      (identityPatch G).back ((r + t) • a)) : ExpChart G.model where
  mul := multiplicationChart G
  smooth := by
    apply chart_regular hg.1 _ _ _ _ _ (identity_mem G) (identity_mem G)
    rw [identity_back, one_mul]
    exact mem_chart_source _ _
  left := by
    filter_upwards [(identityPatch G).window_open.mem_nhds (identity_mem G)] with z hz
    simp only [multiplicationChart, chartExpression, identity_back, one_mul, id_eq]
    exact (identityPatch G).read_back hz
  right := by
    filter_upwards [(identityPatch G).window_open.mem_nhds (identity_mem G)] with z hz
    simp only [multiplicationChart, chartExpression, identity_back, mul_one, id_eq]
    exact (identityPatch G).read_back hz
  line := by
    intro a
    have h : ∀ᶠ t : ℂ in 𝓝 0, t • a ∈ (identityPatch G).window := by
      exact (continuous_id.smul (continuous_const (y := a))).continuousAt.eventually
        ((identityPatch G).window_open.mem_nhds (by simpa using identity_mem G))
    filter_upwards [hline a, h] with t ht htw
    have ht' : ∀ᶠ r : ℂ in 𝓝 0, (r+t) • a ∈ (identityPatch G).window := by
      exact ((continuous_id.add continuous_const).smul (continuous_const (y := a))).continuousAt.eventually
        ((identityPatch G).window_open.mem_nhds (by simpa using htw))
    filter_upwards [ht,ht'] with r hr hrw
    simp only [multiplicationChart, chartExpression, hr]
    exact (identityPatch G).read_back hrw

variable {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)
  (A : PrincipalConnection D) (s : S.carrier) (f : Frame D s)

/-- In the fiber tangent space, the vertical difference along the actual
section is the fundamental vector of the pulled-back connection form. -/
theorem principalSectionDerivative (v : S.model) :
    mfderiv 𝓘(ℝ,S.model) 𝓘(ℝ,E) f.sec s v -
        chartVelocity D s f v (horizontalPart D A s f v).val =
      verticalVelocity D (f.sec s) (sectionForm D A s f v) := by
  have hn (a : G.model) :
      verticalVelocity D (f.sec s) (-a) = -verticalVelocity D (f.sec s) a := by
    have ct (p q : P) (e : p = q) (z : TangentSpace 𝓘(ℝ,E) p) :
        cast (congrArg (fun r : P => TangentSpace 𝓘(ℝ,E) r) e) (-z) =
          -(cast (congrArg (fun r : P => TangentSpace 𝓘(ℝ,E) r) e) z) := by
      subst q
      rfl
    unfold verticalVelocity
    exact (congrArg (cast _) (map_neg
      (mfderiv 𝓘(ℝ,G.model) 𝓘(ℝ,E) (D.right (f.sec s)) (1 : G.carrier)) a)).trans
      (ct _ _ (D.right_one (f.sec s)) _)
  rw [chartVelocity, (horizontal_iff D A s f v _).mp (horizontalPart D A s f v).property, hn]
  abel

/-- The connection form is the inverse of the orbit derivative on vertical
vectors. In this frame its two Wirtinger projections are precisely A¹⁰ and A⁰¹. -/
theorem principalSectionTypes (p : Bool) (v : S.model) :
    let du := fun w => mfderiv 𝓘(ℝ,S.model) 𝓘(ℝ,E) f.sec s w -
      chartVelocity D s f w (horizontalPart D A s f w).val
    splitC p (A.omega (f.sec s) (du v)) (A.omega (f.sec s) (du (Complex.I • v))) =
      splitC p (sectionForm D A s f v) (sectionForm D A s f (Complex.I • v)) := by
  dsimp only
  rw [principalSectionDerivative, principalSectionDerivative, A.reproduces, A.reproduces]

end PrincipalBundle

/-! ### A noncommutative check in a Heisenberg chart -/

namespace Heisenberg

abbrev Model := ℂ × ℂ × ℂ

/-- Heisenberg multiplication in exponential coordinates. -/
def product (p : Model × Model) : Model :=
  (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1,
    p.1.2.2 + p.2.2.2 + (p.1.1 * p.2.2.1 - p.1.2.1 * p.2.1) / 2)

theorem associative (a b d : Model) :
    product (product (a,b), d) = product (a, product (b,d)) := by
  ext <;> simp only [product] <;> ring

def chart : ExpChart Model where
  mul := product
  smooth := by unfold product; fun_prop
  left := by filter_upwards with z; simp [product]
  right := by filter_upwards with z; simp [product]
  line := by
    intro a
    filter_upwards with t
    filter_upwards with s
    ext <;> simp [product] <;> ring

def X : Model := (1,0,0)
def Y : Model := (0,1,0)
def Z : Model := (0,0,1)

theorem invariantX (z : Model) : invariant chart X z = (1,0,z.2.1 / 2) := by
  have d : DifferentiableAt ℂ product (0,z) := by unfold product; fun_prop
  have h : HasDerivAt (fun t : ℂ => ((t,0,0),z)) (X,0) 0 :=
    ((hasDerivAt_id' (𝕜 := ℂ) 0).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))).prodMk (hasDerivAt_const _ _)
  have he : HasDerivAt (fun t : ℂ => product ((t,0,0),z)) (1,0,z.2.1 / 2) 0 := by
    simp only [product, zero_add, zero_mul, sub_zero]
    exact ((hasDerivAt_id' (𝕜 := ℂ) 0).add_const _).prodMk
      ((hasDerivAt_const _ _).prodMk (by
        simpa using (((hasDerivAt_id' (𝕜 := ℂ) 0).mul_const z.2.1).div_const 2).const_add z.2.2))
  have d' : DifferentiableAt ℂ product (((0 : ℂ),0,0),z) := d
  have dc := d'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h
  exact dc.unique he

/-- A nonzero instance of the factor 1/2 in the linearized Higgs field. -/
theorem noncommutative_check :
    linearized chart X Y = (2 : ℂ)⁻¹ • Z ∧ bracket chart X Y = Z := by
  have h : HasDerivAt (fun t : ℂ => ((0 : ℂ),t,(0 : ℂ))) Y 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' (𝕜 := ℂ) 0).prodMk (hasDerivAt_const _ _))
  have d : DifferentiableAt ℂ (invariant chart X) ((0 : ℂ),0,0) := invariant_smooth chart X
  have dc := d.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h
  have hd : HasDerivAt (fun t : ℂ => invariant chart X (0,t,0)) ((2 : ℂ)⁻¹ • Z) 0 := by
    simp [invariantX, Z]
    exact (hasDerivAt_const (0 : ℂ) (1 : ℂ)).prodMk ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (by
      simpa using (hasDerivAt_id' (𝕜 := ℂ) 0).div_const 2))
  have e : linearized chart X Y = (2 : ℂ)⁻¹ • Z := dc.unique hd
  refine ⟨e, ?_⟩
  rw [principalLinearizedHiggs] at e
  have h₂ : (2 : ℂ) ≠ 0 := by norm_num
  rw [← smul_inv_smul₀ h₂ (bracket chart X Y), e, smul_inv_smul₀ h₂]

end Heisenberg

end NonlinearBKNMorphism.ClassicalBundles.Principal
