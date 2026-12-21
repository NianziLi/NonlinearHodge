import NonlinearBKNMorphism.Geometry.Correspondence.VerticalChange

/-!
# Independence of the frame in Definition 6.9

Every coefficient is a real linear function of the argument. The entries
p and t are complex linear, while q and b are complex antilinear. This
makes the tangential correction the diagonal of a real bilinear pairing
whose diagonal is unchanged by J. The same argument applies to the anomaly
pairing. Both the source frame and the realization
of the target Hilbert spaces may change. There is no curvature condition.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open MeasureTheory

namespace NonlinearBKNMorphism.Graphs.GraphChart

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E E' : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
  (C : GraphChart F I E n) (C' : GraphChart F I E' n)
  {g : GraphMetric P Q I} (h : C.IsUnitaryFor g) (h' : C'.IsUnitaryFor g)


variable (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

def differentialMap (x : X) : RealT B V x →ₗ[ℝ] E x where
  toFun a := C.identify x (F.graphDu H G x a)
  map_add' a b := by
    rw [← map_add]
    apply congrArg (C.identify x)
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [SmoothMorphism.graphDu, Prod.fst_add, Prod.snd_add,
        Submodule.coe_add, map_add] <;> abel
  map_smul' r a := by
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg (C.identify x)
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [SmoothMorphism.graphDu, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower, map_smul, smul_sub]

def qMap (x : X) : RealT B V x →ₗ[ℝ] E x where
  toFun a := C.identify x (0, F.dbar I K x a)
  map_add' a b := by
    rw [← map_add]
    apply congrArg (C.identify x)
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp only [SmoothMorphism.dbar, Prod.snd_add, Submodule.coe_add, map_add, smul_add]
      abel
  map_smul' r a := by
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg (C.identify x)
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp only [SmoothMorphism.dbar, Prod.smul_snd, Submodule.coe_smul_of_tower,
        map_smul, ← smul_add]
      exact smul_comm _ _ _

def tMap (x : X) : RealT B V x →ₗ[ℝ] E x :=
  (C.identify x).toLinearMap.comp (((θ.theta x).prod (η.theta (F.map x))).comp
    (bundleD (B := B) (V := V) P.f x))

def pMap (x : X) : RealT B V x →ₗ[ℝ] E x :=
  let L := C.differentialMap H G x
  (2 : ℂ)⁻¹ • (L - Complex.I • L.comp (I.J x)) + C.tMap θ η x

def bMap (x : X) : RealT B V x →ₗ[ℝ] E x :=
  let L := C.differentialMap H G x
  C.qMap K x - (2 : ℂ)⁻¹ • (L + Complex.I • L.comp (I.J x))

theorem qMap_rotate (x : X) (a : RealT B V x) :
    C.qMap K x (I.J x a) = -(Complex.I • C.qMap K x a) := by
  change C.identify x (0, F.dbar I K x (I.J x a)) =
    -(Complex.I • C.identify x (0, F.dbar I K x a))
  rw [F.dbar_antilinear, ← C.complex, map_zero, ← map_neg (C.identify x)]
  apply congrArg (C.identify x)
  apply Prod.ext
  · simp
  · rfl

theorem tMap_rotate (x : X) (a : RealT B V x) :
    C.tMap θ η x (I.J x a) = Complex.I • C.tMap θ η x a := by
  simp only [tMap, LinearMap.comp_apply, LinearMap.prod_apply,
    LinearEquiv.coe_coe, Function.prod, I.base, θ.linear_I, η.linear_I, C.complex]

theorem pMap_rotate (x : X) (a : RealT B V x) :
    C.pMap θ η H G x (I.J x a) = Complex.I • C.pMap θ η H G x a := by
  simp only [pMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, I.square, map_neg, tMap_rotate, smul_neg, sub_neg_eq_add]
  rw [smul_add Complex.I, smul_comm Complex.I (2 : ℂ)⁻¹, smul_sub, smul_smul Complex.I Complex.I,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm (Complex.I • _)]

theorem bMap_rotate (x : X) (a : RealT B V x) :
    C.bMap K H G x (I.J x a) = -(Complex.I • C.bMap K H G x a) := by
  simp only [bMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, I.square, map_neg, qMap_rotate, smul_neg]
  rw [smul_sub Complex.I, smul_comm Complex.I (2 : ℂ)⁻¹, smul_add Complex.I,
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
  simp only [smul_add, smul_neg]
  abel

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

theorem correction_maps (x : X) (v : RealT B V x) :
    (C.atVector K θ η H G x v).correction (C.tangent x) =
      -‖(C.tangent x).starProjection (C.pMap θ η H G x v)‖ ^ 2 +
      ‖(C.tangent x).starProjection (C.qMap K x v)‖ ^ 2 +
      (‖(C.tangent x).starProjection (C.tMap θ η x v)‖ ^ 2 -
      ‖(C.tangent x).starProjection (C.bMap K H G x v)‖ ^ 2) := rfl

theorem correction_rotate (x : X) (v : RealT B V x) :
    (C.atVector K θ η H G x (I.J x v)).correction (C.tangent x) =
    (C.atVector K θ η H G x v).correction (C.tangent x) := by
  simp only [correction_maps, pMap_rotate, qMap_rotate, tMap_rotate, bMap_rotate,
    map_neg, map_smul, norm_neg, norm_smul, Complex.norm_I, one_mul]

def mixedForm (x : X) (L M : RealT B V x →ₗ[ℝ] E x) :
    RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ :=
  letI := InnerProductSpace.rclikeToReal ℂ (E x)
  let T := (((C.tangent x).starProjection.toLinearMap).restrictScalars ℝ).comp L
  let R := (((C.tangent x).starProjection.toLinearMap).restrictScalars ℝ).comp M
  LinearMap.mk₂ ℝ (fun a b => inner ℝ (T a) (R b))
    (by intros; rw [map_add, inner_add_left]) (by intros; rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (by intros; rw [map_add, inner_add_right]) (by intros; rw [map_smul, real_inner_smul_right, smul_eq_mul])

def projectionForm (x : X) (L : RealT B V x →ₗ[ℝ] E x) :
    RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ :=
  C.mixedForm x L L

theorem projectionForm_diag (x : X) (L : RealT B V x →ₗ[ℝ] E x) (v : RealT B V x) :
    C.projectionForm x L v v = ‖(C.tangent x).starProjection (L v)‖ ^ 2 :=
  by
    let _ := InnerProductSpace.rclikeToReal ℂ (E x)
    exact real_inner_self_eq_norm_sq ((C.tangent x).starProjection (L v))

def correctionForm (x : X) : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ :=
  -C.projectionForm x (C.pMap θ η H G x) + C.projectionForm x (C.qMap K x) +
    (C.projectionForm x (C.tMap θ η x) - C.projectionForm x (C.bMap K H G x))

theorem correctionForm_diag (x : X) (v : RealT B V x) :
    C.correctionForm K θ η H G x v v =
      (C.atVector K θ η H G x v).correction (C.tangent x) := by
  simp only [correctionForm, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.sub_apply, projectionForm_diag, correction_maps]

variable [∀ x, (C'.tangent x).HasOrthogonalProjection]

include h h' in
theorem tangentialTrace_independent :
    C.tangentialTrace K θ η H G = C'.tangentialTrace K θ η H G := by
  funext x
  have e := C.diagonal_trace_independent C' h h' x (C.correctionForm K θ η H G x)
    (fun v => by rw [correctionForm_diag, correctionForm_diag, correction_rotate])
  simp only [correctionForm_diag] at e
  simp only [tangentialTrace, coeff_atVector]
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact C.correction_change C' h h' K θ η H G x _

/-- The anomaly pairs entries of matching type. -/
def anomalyForm (x : X) : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ :=
  (4 : ℝ) • (C.mixedForm x (C.pMap θ η H G x) (C.tMap θ η x) +
    C.mixedForm x (C.qMap K x) (C.bMap K H G x))

theorem anomalyForm_diag (x : X) (v : RealT B V x) :
    C.anomalyForm K θ η H G x v v =
      ((C.atVector K θ η H G x v).proj (C.tangent x)).pairing := rfl

theorem anomalyForm_rotate (x : X) (v : RealT B V x) :
    C.anomalyForm K θ η H G x (I.J x v) (I.J x v) =
      C.anomalyForm K θ η H G x v v := by
  let T := (C.tangent x).starProjection
  have e (a : RealT B V x) : C.anomalyForm K θ η H G x a a =
      4 * ((inner ℂ (T (C.pMap θ η H G x a)) (T (C.tMap θ η x a))).re +
        (inner ℂ (T (C.qMap K x a)) (T (C.bMap K H G x a))).re) := rfl
  simp only [e, pMap_rotate, qMap_rotate, tMap_rotate, bMap_rotate, map_neg,
    map_smul, inner_neg_left, inner_neg_right, neg_neg, inner_smul_left,
    inner_smul_right, Complex.conj_I, ← mul_assoc, neg_mul, mul_neg, Complex.I_mul_I, one_mul]

include h h' in
theorem anomaly_change (x : X) (a : RealT B V x) :
    ((C.atVector K θ η H G x a).proj (C.tangent x)).pairing =
    ((C'.atVector K θ η H G x a).proj (C'.tangent x)).pairing := by
  simp only [Components.proj, Components.pairing, ← C.change_inner C' h h' x,
    ← C.change_projection C' h h' x]
  simp only [atVector, map_add, map_sub, change_half, change_I, change_identify]

include h h' in
theorem anomaly_independent :
    Frame.anomaly (C.coeff K θ η H G) C.tangent =
      Frame.anomaly (C'.coeff K θ η H G) C'.tangent := by
  funext x
  have e := C.diagonal_trace_independent C' h h' x (C.anomalyForm K θ η H G x)
    (C.anomalyForm_rotate K θ η H G x)
  simp only [anomalyForm_diag] at e
  simp only [Frame.anomaly, coeff_atVector]
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact C.anomaly_change C' h h' K θ η H G x _

include h h' in
/-- The anomaly integral in Definition 6.9 is intrinsic for fixed metric and measure. -/
theorem phi_independent [MeasurableSpace X] (μ : Measure X) :
    C.phi K θ η H G μ = C'.phi K θ η H G μ := by
  unfold phi
  rw [C.anomaly_independent C' h h']

variable (A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
  (D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
  (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
  [MeasurableSpace X] (μ : Measure X)

include h h' in
/-- Independence of all unitary choices in the four-integral expression
of Definition 6.9. The measure and geometric tensors remain fixed. -/
theorem pullbackDegree_independent (ha : ∀ x, (A x).IsAlt)
    (hd : ∀ z, (D z).IsAlt) (hz : ∀ s, (ζ₁ s + ζ₂ s).IsAlt) :
    C.pullbackDegree K θ η H G A D ζ₁ ζ₂ μ =
    C'.pullbackDegree K θ η H G A D ζ₁ ζ₂ μ := by
  unfold pullbackDegree
  rw [C.firstTrace_independent C' h h' A ha, C.secondTrace_independent C' h h' D hd,
    C.basicTrace_independent C' h h' ζ₁ ζ₂ hz, C.tangentialTrace_independent C' h h']

/-- The corresponding identity for the single combined integral. The
orthogonality conditions in ProductForms are used only in constructing
the two lift pairs. -/
theorem degree_independent
    (p : C.ProductForms K θ η H G A D g) (p' : C'.ProductForms K θ η H G A D g)
    (hz : ∀ s, (ζ₁ s + ζ₂ s).IsAlt) :
    C.degree K θ η H G (C.productPair K θ η H G A D p) (C.basicSum ζ₁ ζ₂) μ =
    C'.degree K θ η H G (C'.productPair K θ η H G A D p') (C'.basicSum ζ₁ ζ₂) μ := by
  unfold degree Frame.combinedDegree
  simp only [product_density, C.firstTrace_independent C' p.unitary p'.unitary A p.first_alt,
    C.secondTrace_independent C' p.unitary p'.unitary D p.second_alt,
    C.basicTrace_independent C' p.unitary p'.unitary ζ₁ ζ₂ hz,
    C.tangentialTrace_independent C' p.unitary p'.unitary]

end
end NonlinearBKNMorphism.Graphs.GraphChart
