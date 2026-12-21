import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultGraphComplexStructure
import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsMorphisms

/-! # Holomorphicity from real product frames and Dolbeault graphs -/

noncomputable section

open Complex Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry

section Graph

variable {B V W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

omit [NormedSpace ℝ B] in
/-- A product map whose vertical derivative is complex linear preserves
the graph complex structures when it carries their vertical
Dolbeault coefficients to one another. -/
theorem productDerivative_maps_dolbeaultGraph (M : V →L[ℂ] W) (c : B → V) (d : B → W)
    (rel : ∀ b, M (c b) = d b) (z : B × V) :
    ((dolbeaultGraphComplexStructure c z).1, M (dolbeaultGraphComplexStructure c z).2) =
      dolbeaultGraphComplexStructure d (z.1,M z.2) := by
  change (I • z.1, M (I • z.2 - (2 : ℝ) • (I • c z.1))) =
    (I • z.1,I • M z.2 - (2 : ℝ) • (I • d z.1))
  refine Prod.ext rfl ?_
  have hr (w : V) : M ((2 : ℝ) • w) = (2 : ℝ) • M w :=
    (M.restrictScalars ℝ).map_smul 2 w
  change M (I • z.2 - (2 : ℝ) • (I • c z.1)) = I • M z.2 - (2 : ℝ) • (I • d z.1)
  rw [map_sub,hr,map_smul,map_smul,rel]


/-- Pullback of the graph of the quotient operator to the real and
imaginary components of the complexified product tangent space. -/
def InDolbeaultGraph (c : B → V) (r t : B × V) : Prop :=
  r.1 + I • t.1 = 0 ∧ r.2 + I • t.2 = c (r.1 - I • t.1)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedSpace ℝ T]
  [IsScalarTower ℝ ℂ T]

/-- The graph of the quotient operator determines the two real
Jacobian identities used in the smooth-product comparison. -/
theorem graph_derivative_identities (A : (B × V) →L[ℝ] T) (c : B → V) (zero : c 0 = 0)
    (rep : ∀ r t, InDolbeaultGraph c r t → A r + I • A t = 0) :
    (∀ v, A (0,I • v) = I • A (0,v)) ∧
    (∀ b, A (b,0) + I • A (I • b,0) + (2 : ℝ) • A (0,c b) = 0) := by
  have vertical (v : V) : A (0,I • v) = I • A (0,v) := by
    have h := rep (0,v) (0,I • v) (by
      change (0 : B) + I • 0 = 0 ∧ v + I • (I • v) = c (0 - I • 0)
      simp [zero,smul_smul,Complex.I_mul_I])
    have eq := congrArg (fun w : T => I • w) h
    simp only [smul_add,smul_smul,I_mul_I,neg_one_smul,smul_zero] at eq
    exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using eq)).symm
  refine ⟨vertical,fun b => ?_⟩
  let u : B × V := (b,c b)
  let v : B × V := (I • b,-(I • c b))
  have h := rep ((1/2 : ℝ) • u) ((1/2 : ℝ) • v) (by
    have ib : I • ((1/2 : ℝ) • (I • b)) = -((1/2 : ℝ) • b) := by
      rw [smul_comm I (1/2 : ℝ),smul_smul,I_mul_I,neg_one_smul,smul_neg]
    have iv : I • ((1/2 : ℝ) • (-(I • c b))) = (1/2 : ℝ) • c b := by
      rw [smul_neg,smul_neg,smul_comm I (1/2 : ℝ),smul_smul,I_mul_I,neg_one_smul,smul_neg,neg_neg]
    change (1/2 : ℝ) • b + I • ((1/2 : ℝ) • (I • b)) = 0 ∧
      (1/2 : ℝ) • c b + I • ((1/2 : ℝ) • (-(I • c b))) =
        c ((1/2 : ℝ) • b - I • ((1/2 : ℝ) • (I • b)))
    have half : (1/2 : ℝ) • b + (1/2 : ℝ) • b = b := by
      rw [← add_smul]
      norm_num
    rw [ib,iv,add_neg_cancel,sub_neg_eq_add,half,← add_smul]
    norm_num)
  have hsum : A u = A (b,0) + A (0,c b) := by
    rw [← map_add]
    simp [u]
  have hanti : A v = A (I • b,0) - A (0,I • c b) := by
    rw [← map_sub]
    simp [v]
  simp only [map_smul,hsum,hanti,vertical] at h
  have h' := congrArg (fun w : T => (2 : ℝ) • w) h
  simp only [smul_sub,smul_add,smul_comm I (1/2 : ℝ),smul_smul,smul_zero,
    I_mul_I,neg_one_smul,sub_neg_eq_add] at h'
  norm_num at h'
  rw [two_smul]
  calc
    _ = A (b,0) + A (0,c b) + (I • A (I • b,0) + A (0,c b)) := by abel
    _ = 0 := h'

end Graph

namespace HiggsMorphisms

universe u

variable {S X Y : ComplexManifold.{u}} {V W : Type u}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local instance smoothProductRealModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model
local instance smoothProductTowerModel (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- A map in real product coordinates, together with the graphs of the
prescribed (0,1) operators in the two actual complex atlases. -/
structure SmoothProductMapAt (S : ComplexManifold.{u}) {X Y : ComplexManifold.{u}}
    (F : X.carrier → Y.carrier) (x : X.carrier) (V W : Type u)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] where
  sourceChart : X.model → S.model × V
  targetChart : S.model × W → Y.model
  fiber : V → W
  sourceDerivative : (S.model × V) ≃L[ℝ] X.model
  targetDerivative : (S.model × W) →L[ℝ] Y.model
  fiberDerivative : V →L[ℂ] W
  source_differentiates : HasFDerivAt sourceChart sourceDerivative.symm.toContinuousLinearMap
    (extChartAt J(X) x x)
  target_differentiates : HasFDerivAt targetChart targetDerivative
    ((sourceChart (extChartAt J(X) x x)).1,fiber (sourceChart (extChartAt J(X) x x)).2)
  fiber_differentiates : HasFDerivAt fiber fiberDerivative (sourceChart (extChartAt J(X) x x)).2
  represents : writtenInExtChartAt J(X) J(Y) x F =ᶠ[𝓝 (extChartAt J(X) x x)]
    targetChart ∘ (fun q : S.model × V => (q.1,fiber q.2)) ∘ sourceChart
  continuous : ContinuousAt F x
  sourceCoeff : S.model → V
  targetCoeff : S.model → W
  source_vertical (v : V) : sourceDerivative (0,I • v) = I • sourceDerivative (0,v)
  target_vertical (v : W) : targetDerivative (0,I • v) = I • targetDerivative (0,v)
  source_graph (b : S.model) :
    sourceDerivative (b,0) + I • sourceDerivative (I • b,0) +
      (2 : ℝ) • sourceDerivative (0,sourceCoeff b) = 0
  target_graph (b : S.model) :
    targetDerivative (b,0) + I • targetDerivative (I • b,0) +
      (2 : ℝ) • targetDerivative (0,targetCoeff b) = 0

variable {F : X.carrier → Y.carrier} {x : X.carrier} (C : SmoothProductMapAt S F x V W)

/-- The real derivative in product coordinates before entering the
target chart. -/
def SmoothProductMapAt.productDerivative : (S.model × V) →L[ℝ] (S.model × W) :=
  (ContinuousLinearMap.fst ℝ S.model V).prod
    ((C.fiberDerivative.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ S.model V))

private theorem SmoothProductMapAt.real_differentiates :
    HasFDerivAt (writtenInExtChartAt J(X) J(Y) x F)
      (C.targetDerivative.comp (C.productDerivative.comp C.sourceDerivative.symm.toContinuousLinearMap))
      (extChartAt J(X) x x) := by
  let p := C.sourceChart (extChartAt J(X) x x)
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ S.model V) p := hasFDerivAt_fst
  have h := hfst.prodMk ((C.fiber_differentiates.restrictScalars ℝ).comp p hasFDerivAt_snd)
  exact ((C.target_differentiates.comp p h).comp _ C.source_differentiates).congr_of_eventuallyEq C.represents

/-- Transporting the vertical coefficient of the Dolbeault graph through
the fiber derivative makes the map holomorphic. The common frames
themselves are only required to be real differentiable. -/
theorem SmoothProductMapAt.holomorphicAt
    (coeff : ∀ b, C.fiberDerivative (C.sourceCoeff b) = C.targetCoeff b) :
    MDifferentiableAt J(X) J(Y) F x := by
  apply mdifferentiableAt_of_complex_realChartDerivative C.continuous
    C.real_differentiates.differentiableAt
  intro v
  let u := C.sourceDerivative.symm v
  have h₁ := maps_dolbeaultGraphComplexStructure C.sourceDerivative.toContinuousLinearMap
    C.sourceCoeff C.source_vertical C.source_graph u
  have h₂ := maps_dolbeaultGraphComplexStructure C.targetDerivative
    C.targetCoeff C.target_vertical C.target_graph (C.productDerivative u)
  have h : C.sourceDerivative.symm (I • v) = dolbeaultGraphComplexStructure C.sourceCoeff u := by
    apply C.sourceDerivative.injective
    rw [C.sourceDerivative.apply_symm_apply]
    exact ((C.sourceDerivative.apply_symm_apply v) ▸ h₁).symm
  have hprod :
      C.productDerivative (dolbeaultGraphComplexStructure C.sourceCoeff u) =
        dolbeaultGraphComplexStructure C.targetCoeff (C.productDerivative u) :=
    productDerivative_maps_dolbeaultGraph C.fiberDerivative C.sourceCoeff C.targetCoeff coeff u
  rw [C.real_differentiates.fderiv]
  change C.targetDerivative (C.productDerivative (C.sourceDerivative.symm (I • v))) =
    I • C.targetDerivative (C.productDerivative u)
  rw [h,hprod,h₂]

/-- The derivative on the vertical directions in the original complex
tangent is the same derivative as in the differentiable product chart. -/
theorem SmoothProductMapAt.deriv_vertical
    (hol : MDifferentiableAt J(X) J(Y) F x) (v : V) :
    mfderiv J(X) J(Y) F x (C.sourceDerivative (0,v)) =
      C.targetDerivative (0,C.fiberDerivative v) := by
  have hd : HasFDerivAt (writtenInExtChartAt J(X) J(Y) x F)
      (show X.model →L[ℂ] Y.model from mfderiv J(X) J(Y) F x) (extChartAt J(X) x x) :=
    hol.hasMFDerivAt.2.hasFDerivAt (by simp)
  have he := (hd.restrictScalars ℝ).unique C.real_differentiates
  have hv := congrArg (fun d : X.model →L[ℝ] Y.model => d (C.sourceDerivative (0,v))) he
  change _ = C.targetDerivative (C.productDerivative (C.sourceDerivative.symm
    (C.sourceDerivative (0,v)))) at hv
  rw [C.sourceDerivative.symm_apply_apply] at hv
  exact hv

end HiggsMorphisms

end NonlinearHodge.PaperGeometry
