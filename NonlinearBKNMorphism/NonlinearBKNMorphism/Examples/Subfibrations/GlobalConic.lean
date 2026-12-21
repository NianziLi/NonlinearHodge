import NonlinearBKNMorphism.Examples.Subfibrations.ProjectiveMetric

/-!
# Global conic action and degree, Example 5.29

Exponentiation of the diagonal representation defines the action on the
projective plane. We differentiate it and identify its tangent component
along the embedded projective line. The two degrees are genuine integrals
over the product with the compact sphere, with a base of total volume one.
-/

noncomputable section
open scoped LinearAlgebra.Projectivization Manifold Topology ComplexConjugate ContDiff
open Set Filter Topology Projectivization MeasureTheory Complex

namespace NonlinearBKNMorphism.Subexamples.Conic.Projective

open DegreeChange OnePoint Measure
local notation "K" => 𝓘(ℂ, Patch)
local notation "J" => 𝓘(ℂ, ℂ)

def rescale (d : Weight) (t : ℂ) (v : Rep) : Rep :=
  fun k ↦ exp (t * d k) * v k

theorem rescale_ne (d : Weight) (t : ℂ) {v : Rep} (hv : v ≠ 0) : rescale d t v ≠ 0 := by
  intro h
  apply hv
  funext k
  exact (mul_eq_zero.mp (congrFun h k)).resolve_left (exp_ne_zero _)

def action (d : Weight) (t : ℂ) (p : Plane) :=
  Projectivization.mk ℂ (rescale d t p.rep) (rescale_ne d t p.rep_ne_zero)

theorem action_mk (d : Weight) (t : ℂ) (v : Rep) (hv : v ≠ 0) :
    action d t (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (rescale d t v) (rescale_ne _ _ hv) := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [action, Projectivization.mk_eq_mk_iff]
  refine ⟨a,?_⟩
  rw [← ha]
  funext j
  simp [rescale,Units.smul_def]
  ring

theorem action_zero (d : Weight) (p : Plane) : action d 0 p = p := by
  refine Eq.trans ?_ (mk_rep p)
  rw [action, Projectivization.mk_eq_mk_iff']
  exact ⟨1,by ext k; simp [rescale]⟩

theorem action_add (d : Weight) (s t : ℂ) (p : Plane) :
    action d s (action d t p) = action d (s+t) p := by
  change action d s (Projectivization.mk ℂ (rescale d t p.rep)
    (rescale_ne d t p.rep_ne_zero)) = _
  rw [action_mk,action,Projectivization.mk_eq_mk_iff']
  refine ⟨1,?_⟩
  funext k
  simp [rescale,add_mul,Complex.exp_add,mul_assoc]

theorem action_chart (d : Weight) (i : Order) (t : ℂ) (z : Patch) :
    coord i (action d t (point i z)) =
      (exp (t * relative d i 1) * z.1,exp (t * relative d i 2) * z.2) := by
  rw [point,action_mk,coord_mk]
  simp [ratio,rescale,relative,mul_sub,Complex.exp_sub]
  constructor <;> ring

def generator (d : Weight) (i : Order) (z : Patch) : Patch :=
  (relative d i 1 * z.1,relative d i 2 * z.2)

theorem generator_derivative (d : Weight) (i : Order) (z : Patch) :
    HasDerivAt (fun t ↦ coord i (action d t (point i z))) (generator d i z) 0 := by
  simp_rw [action_chart]
  have hd (a : ℝ) (x : ℂ) :
      HasDerivAt (fun t : ℂ ↦ exp (t * ↑a) * x) (↑a * x) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (a:ℂ)).cexp.mul_const x)
  exact (hd _ _).prodMk (hd _ _)

theorem rotation_generator (d : Weight) (i : Order) (z : Patch) :
    field d i z = I • generator d i z := rfl

def weights : Weight := ![0,1,2]

theorem conic_invariant (t : ℂ) (p : Plane) (hp : p ∈ locus) :
    action weights t p ∈ locus := by
  rw [action,mem_locus]
  have he : exp (t * (2 : ℂ)) = exp t ^ 2 := by
    rw [mul_two, Complex.exp_add, sq]
  simpa [rescale,weights,he] using preserved _ _ _ (exp t) hp

theorem action_mem (d : Weight) (i : Order) (t : ℂ) (z : Patch) :
    action d t (point i z) ∈ patch i := by
  rw [point,action_mk,mk_mem]
  simp [rescale,exp_ne_zero]

private theorem differentiate_change {f g : ℂ → Patch} {D : Patch → Patch}
    {v w z : Patch} (he : D ∘ f = g) (hz : f 0 = z) (hd : DifferentiableAt ℂ D z)
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) :
    fderiv ℂ D z v = w := by
  subst z
  have h := hd.hasFDerivAt.comp_hasDerivAt _ hf
  rw [he] at h
  exact h.unique hg

theorem generator_change (i j : Order) (z : Patch) (hz : point i z ∈ patch j)
    (d : Weight) :
    fderiv ℂ (changeCoord i j) z (generator d i z) =
      generator d j (changeCoord i j z) := by
  have he : changeCoord i j ∘ (fun t ↦ coord i (action d t (point i z))) =
      fun t ↦ coord j (action d t (point j (changeCoord i j z))) := by
    funext t
    simp only [changeCoord, Function.comp_apply,point_coord i _ (action_mem _ _ _ _),
      point_coord j _ hz]
  exact differentiate_change he (by rw [action_zero,coord_point])
    (overlap_differentiable i j z hz) (generator_derivative d i z)
    (generator_derivative d j (changeCoord i j z))

theorem field_change (i j : Order) (z : Patch) (hz : point i z ∈ patch j)
    (d : Weight) :
    fderiv ℂ (changeCoord i j) z (field d i z) =
      field d j (changeCoord i j z) := by
  rw [rotation_generator, map_smul, generator_change _ _ _ hz,rotation_generator]

/-- The line of weights used in this example acts faithfully as real vector fields.
Scalar matrices do not appear in this Lie algebra. -/
theorem faithful : Function.Injective (fun r : ℝ ↦ field (r • weights) front) := by
  intro a b h
  have he := congrArg (fun f : Patch → Patch ↦ (f (1,0)).1.im) h
  simpa [field,rotation,relative,front,weights] using he

def circleComoment : ℝ →ₗ[ℝ] (Plane → ℝ) :=
  comoment.comp (LinearMap.toSpanSingleton ℝ Weight weights)

theorem circle_hamiltonian (r : ℝ) (i : Order) (z : Patch) :
    Products.IsHamiltonian (omega z) (circleComoment r ∘ point i)
      (field (r • weights) i z) z :=
  moment_hamiltonian (r • weights) i z

def sign (p : Sphere) : ℂ := relative weights (orderAt (veronese p)) 1

theorem sign_finite (z : ℂ) : sign ↑z = 1 := by
  rw [sign,order_front]
  norm_num [relative,weights,front]

theorem sign_infty : sign ∞ = -1 := by
  rw [sign,order_back]
  change (↑((1:ℝ)-2) : ℂ) = -1
  norm_num

theorem weight_relation (p : Sphere) :
    (relative weights (orderAt (veronese p)) 2 : ℂ) = 2 * sign p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [sign_infty, order_back]
    change (↑((0:ℝ)-2) : ℂ) = 2 * -1
    norm_num
  | coe x =>
    rw [sign_finite, order_front]
    norm_num [relative,weights,front]

theorem conic_coordinate (p : Sphere) :
    coord (orderAt (veronese p)) (veronese p) = chart (parameter p) := by
  induction p using OnePoint.rec with
  | coe z =>
    rw [order_front]
    exact coord_point front (chart z)
  | infty =>
    rw [order_back]
    exact coord_point back (chart 0)

def theta (p : Plane) : Patch :=
  generator weights (orderAt p) (coord (orderAt p) p)

theorem theta_deriv (p : Plane) :
    HasDerivAt (fun t ↦ coord (orderAt p) (action weights t p)) (theta p) 0 := by
  have h := generator_derivative weights (orderAt p) (coord (orderAt p) p)
  rwa [point_coord _ p (cover p)] at h

theorem theta_formula (p : Sphere) :
    theta (veronese p) =
      (sign p * parameter p, sign p * (2*(parameter p)^2)) := by
  rw [theta, conic_coordinate, generator, weight_relation]
  change (sign p * parameter p, 2 * sign p * parameter p ^ 2) = _
  congr 1
  ring

theorem theta_tangent (p : Sphere) :
    theta (veronese p) = (mfderiv J K veronese p (sign p * parameter p) : Patch) := by
  rw [theta_formula,veronese_derivative]
  congr 1
  ring


/-- The compact infinitesimal generator at a point of the projective plane. -/
def compactField (p : Plane) : Patch :=
  field weights (orderAt p) (coord (orderAt p) p)

def realX (p : Plane) (s : ℂ) := s.im • compactField p
def realY (p : Plane) (s : ℂ) := (-s.re) • compactField p

theorem theta_split (p : Plane) (s : ℂ) :
    realX p s + I • realY p s = s • theta p ∧
    -realX p s + I • realY p s = conj s • theta p := by
  have he : compactField p = I • theta p := rfl
  rw [realX,realY,he, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul,
    smul_smul,smul_smul,← add_smul,← neg_smul,← add_smul]
  constructor <;> apply congrArg (fun a : ℂ ↦ a • theta p) <;> apply Complex.ext <;> simp

def toSpace (p : Sphere) (v : Patch) :=
  plucker (parameter p) v.1 v.2

def actualOperators (p : Sphere) (s a : ℂ) : Components Space :=
  let v : Patch := mfderiv J K veronese p a
  let X := realX (veronese p) s
  let Y := realY (veronese p) s
  ⟨toSpace p v,0,toSpace p (X + I • Y),toSpace p (-X + I • Y)⟩

theorem toSpace_theta (p : Sphere) (s : ℂ) :
    toSpace p (s • theta (veronese p)) =
      (s * (sign p * parameter p)) • tangent (parameter p) := by
  have he : s • theta (veronese p) = (s * (sign p * parameter p),
      2*parameter p*(s * (sign p * parameter p))) := by
    rw [theta_formula]
    apply Prod.ext <;> simp [smul_eq_mul]
    ring
  rw [he]
  exact tangent_multiple _ _

theorem operator_formula (p : Sphere) (s a : ℂ) :
    actualOperators p s a =
      ⟨a • tangent (parameter p),0,
        (s * (sign p * parameter p)) • tangent (parameter p),
        (conj s * (sign p * parameter p)) • tangent (parameter p)⟩ := by
  unfold actualOperators
  dsimp only
  rw [veronese_derivative, (theta_split _ _).1, (theta_split _ _).2, toSpace_theta, toSpace_theta]
  exact congrArg (fun v ↦ Components.mk v 0 _ _) (tangent_multiple _ _)

theorem multiple_mem (z a : ℂ) : a • tangent z ∈ line z :=
  (line z).smul_mem a (Submodule.subset_span (Set.mem_singleton _))

theorem higgs_flat (p : Sphere) (s a : ℂ) :
    ((actualOperators p s a).normal (line (parameter p))).IsHiggs ∧
    ((actualOperators p s a).normal (line (parameter p))).IsFlat := by
  rw [operator_formula, Components.normal_higgs_iff,Components.normal_flat_iff]
  exact ⟨⟨(line _).zero_mem, multiple_mem _ _⟩,
    (line _).sub_mem (multiple_mem _ _) (multiple_mem _ _),
    (line _).sub_mem (line _).zero_mem (multiple_mem _ _)⟩

def pullFS (p : Sphere) : ℂ → ℂ → ℝ :=
  Bochner.pull (omega (coord (orderAt (veronese p)) (veronese p)))
    (fun v : ℂ ↦ (mfderiv J K veronese p v : Patch))

theorem pullFS_metric (p : Sphere) (v : ℂ) :
    pullFS p v (I • v) = rho ‖parameter p‖ * ‖v‖^2 := by
  rw [pullFS, conic_coordinate]
  let D : ℂ →L[ℂ] Patch := mfderiv J K veronese p
  change omega _ (D v) (D (I • v)) = _
  rw [map_smul, omega_metric]
  exact fs_induced p v

def tangentMetric (p : Sphere) (v : ℂ) : ℝ :=
  ‖(line (parameter p)).starProjection (actualOperators p 0 v).p‖^2

theorem tangentMetric_eq (p : Sphere) (v : ℂ) :
    tangentMetric p v = pullFS p v (I • v) := by
  rw [tangentMetric,operator_formula,pullFS_metric]
  let z := parameter p
  change ‖(line z).starProjection (v • tangent z)‖^2 = rho ‖z‖ * ‖v‖^2
  rw [(line z).starProjection_eq_self_iff.mpr (multiple_mem z v),
    norm_smul, mul_pow,tangent_fs,fs_restriction]
  simp [mul_comm]

theorem ambient_sphere :
    Bochner.degree sphereVolume sphereFrame pullFS = 2 * Real.pi := by
  rw [Bochner.degree, sphereVolume, OnePoint.isOpenEmbedding_coe.measurableEmbedding.integral_map,
    fsVolume, integral_withDensity_eq_integral_toReal_smul
      fs_continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ Conic.area
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (fs_pos z).le, smul_eq_mul, Bochner.contraction,
    Fin.sum_univ_one, Nat.cast_one,div_one,pullFS_metric,fs_restriction]
  change DegreeChange.fs z * (rho ‖z‖ * ‖fsFrame z 0‖^2) = _
  rw [mul_left_comm,← DegreeChange.area_complex]
  rw [show DegreeChange.fs z *
      Bochner.ProductLine.area (fsFrame z 0) (I * fsFrame z 0) = 1 from fs_unit z 0]
  simp

theorem tangent_sphere :
    (∫ p, tangentMetric p (sphereFrame p 0) ∂sphereVolume) = 2 * Real.pi := by
  rw [← ambient_sphere,Bochner.degree]
  simp only [Bochner.contraction,Fin.sum_univ_one,Nat.cast_one,div_one,tangentMetric_eq]

theorem sphere_finite : IsFiniteMeasure sphereVolume := by
  have h := sphere_area
  rw [integral_const,smul_eq_mul,mul_one,Measure.real_def] at h
  rw [isFiniteMeasure_iff]
  exact lt_top_iff_ne_top.mpr fun ht ↦ by
    rw [ht,ENNReal.toReal_top] at h
    exact Real.pi_ne_zero h.symm

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

def globalAmbient : ℝ :=
  ∫ q : S × Sphere, Bochner.contraction (sphereFrame q.2) (pullFS q.2) ∂μ.prod sphereVolume

def globalTangent : ℝ :=
  ∫ q : S × Sphere, tangentMetric q.2 (sphereFrame q.2 0) ∂μ.prod sphereVolume

theorem global_degrees :
    globalAmbient μ = 2 * Real.pi ∧ globalTangent μ = 2 * Real.pi ∧
    globalAmbient μ - globalTangent μ = 0 := by
  have : IsFiniteMeasure sphereVolume := sphere_finite
  have he : globalAmbient μ = globalTangent μ := by
    simp only [globalAmbient, globalTangent, Bochner.contraction,
      Fin.sum_univ_one, tangentMetric_eq]
  have h := integral_prod_mul (μ := μ) (ν := sphereVolume)
    (fun _ ↦ (1:ℝ)) (fun p ↦ tangentMetric p (sphereFrame p 0))
  have ht : globalTangent μ = 2 * Real.pi := by simpa [globalTangent,tangent_sphere] using h
  simp [he,ht]

section Family

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]

def inclusion (B : Type*) : B × Sphere → B × Plane := Prod.map id veronese

theorem inclusion_holomorphic :
    MDifferentiable (ModelWithCorners.prod J J) (ModelWithCorners.prod J K) (inclusion B) :=
  mdifferentiable_id.prodMap veronese_holomorphic

omit [ChartedSpace ℂ B] in
theorem inclusion_embedding : IsClosedEmbedding (inclusion B) :=
  IsClosedEmbedding.id.prodMap veronese_embedding

omit [TopologicalSpace B] [ChartedSpace ℂ B] in
theorem projection (q : B × Sphere) : (inclusion B q).1 = q.1 := rfl

theorem inclusion_differential (q : B × Sphere) (v w : ℂ) :
    (mfderiv (ModelWithCorners.prod J J) (ModelWithCorners.prod J K) (inclusion B)
      q (v,w) : ℂ × Patch) = (v,(w,2*parameter q.2*w)) := by
  rw [inclusion, mfderiv_prodMap (mdifferentiable_id q.1) (veronese_holomorphic q.2),mfderiv_id]
  exact congrArg (Prod.mk v) (veronese_derivative q.2 w)

theorem projection_submersion (q : B × Sphere) :
    Function.Surjective (mfderiv (ModelWithCorners.prod J J) J Prod.fst q) := by
  rw [mfderiv_fst]
  intro v
  exact ⟨(v,0),rfl⟩

end Family

theorem other_zero (p : Sphere) (s a : ℂ) :
    ((actualOperators p s a).proj (line (parameter p))).q = 0 ∧
    ‖((actualOperators p s a).proj (line (parameter p))).t‖^2 -
      ‖((actualOperators p s a).proj (line (parameter p))).b‖^2 = 0 := by
  rw [operator_formula]
  simp only [Components.proj,map_zero]
  rw [(line _).starProjection_eq_self_iff.mpr (multiple_mem _ _),
    (line _).starProjection_eq_self_iff.mpr (multiple_mem _ _)]
  simp [norm_smul]

theorem example529_global :
    range veronese = locus ∧
    IsClosedEmbedding veronese ∧ MDifferentiable J K veronese ∧
    (∀ p, Function.Injective (mfderiv J K veronese p)) ∧
    (∀ t, MapsTo (action weights t) locus locus) ∧
    (∀ p s a, ((actualOperators p s a).normal (line (parameter p))).IsHiggs ∧
      ((actualOperators p s a).normal (line (parameter p))).IsFlat) ∧
    globalAmbient μ = 2 * Real.pi ∧ globalTangent μ = 2 * Real.pi ∧
    globalAmbient μ - globalTangent μ = 0 :=
  ⟨veronese_range,veronese_embedding,veronese_holomorphic,veronese_immersion,
    fun t _ hp ↦ conic_invariant t _ hp, higgs_flat, global_degrees μ⟩



/-- The trivial connection has zero real curvature for arbitrary base fields. -/
theorem curvature_zero (v w : ℂ → ℂ) (p : ℂ × Patch) :
    Linearization.RealChart.curvature (fun _ ↦ (0 : ℂ →L[ℝ] Patch)) v w p = 0 := by
  have hz (u : ℂ → ℂ) :
      Linearization.RealChart.lift (fun _ ↦ (0 : ℂ →L[ℝ] Patch)) u = fun _ ↦ 0 := rfl
  simp only [Linearization.RealChart.curvature,hz,(hasFDerivAt_const (0 : Patch) p).fderiv,
    zero_apply,sub_zero]

def totalPrimitive (q : ℂ × Patch) : (ℂ × Patch) [⋀^Fin 1]→L[ℝ] ℝ :=
  (primitiveFS q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℂ Patch)

def totalFS := extDeriv totalPrimitive

theorem total_closed : extDeriv totalFS = 0 := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) totalPrimitive :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ)
      (ContinuousLinearMap.snd ℝ ℂ Patch)).contDiff.comp (primitive_smooth.comp contDiff_snd)
  exact extDeriv_extDeriv h (by simp)

theorem totalFS_eval (q u v : ℂ × Patch) : totalFS q ![u,v] = omega q.2 u.2 v.2 := by
  have hg : ContDiffAt ℝ 2 (@Prod.snd ℂ Patch) q := contDiff_snd.contDiffAt
  have he := extDeriv_pullback
    (primitive_smooth.differentiable (by simp) q.2) hg (by simp)
  simp_rw [hasFDerivAt_snd.fderiv] at he
  change totalFS q = _ at he
  rw [he,← fs_exact]
  change (extDeriv primitiveFS q.2) (fun i ↦ (![u,v] i).2) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem horizontal (q u : ℂ × Patch) :
    (∀ w : Patch, totalFS q ![u,(0,w)] = 0) ↔ u.2 = 0 := by
  simp_rw [totalFS_eval]
  constructor
  · intro h
    by_contra hn
    exact (omega_positive q.2 u.2 hn).ne' (h (I • u.2))
  intro he w
  simp [he]

theorem zeta_zero (q : ℂ × Patch) (v w : ℂ) : totalFS q ![(v,0),(w,0)] = 0 := by
  rw [totalFS_eval]
  simp

theorem generator_holomorphic (d : Weight) (i : Order) :
    Differentiable ℂ (generator d i) := by
  unfold generator
  fun_prop

theorem theta_bar_coordinate (p : Plane) :
    realX p 1 + I • realY p 1 = theta p ∧ -realX p 1 + I • realY p 1 = theta p := by
  simpa using theta_split p 1

theorem theta_bar_bracket (i : Order) :
    VectorField.lieBracket ℂ (generator weights i) (generator weights i) = 0 := by
  funext z
  simp [VectorField.lieBracket]

theorem base_independent (i : Order) (z : Patch) (s : ℂ) :
    fderiv ℝ (fun _ : ℂ ↦ generator weights i z) s = 0 :=
  (hasFDerivAt_const _ s).fderiv

end NonlinearBKNMorphism.Subexamples.Conic.Projective
