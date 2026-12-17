import ComplexFiberBundle.Geometry.ChernConnections.ChernTransitionDerivative
import ComplexFiberBundle.Geometry.ChernConnections.ChernUnitaryChart
import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultInvolutivity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # The real horizontal lift of the Chern connection in the tangent bundle -/

noncomputable section
open Filter Complex TopologicalSpace
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
    {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0)

def realProductLift (D : OperatorCoefficients B K) (p : B × V) : B →ₗ[ℝ] B × V where
  toFun b := (b, realHorizontalCoefficient K direct (fun s => spanValue D s b) p)
  map_add' a b := by
    refine Prod.ext (by rfl) ?_
    change chernCoefficient direct D p.1 (a + b) p.2 + D.field _ (toConj (a+b)) p.2 = _
    rw [map_add, show toConj (a+b) = toConj a + toConj b from rfl, map_add]
    simp only [Pi.add_apply]
    change _ = (chernCoefficient direct D p.1 a p.2 + D.field p.1 (toConj a) p.2) +
      (chernCoefficient direct D p.1 b p.2 + D.field p.1 (toConj b) p.2)
    abel
  map_smul' r b := by
    refine Prod.ext (by rfl) ?_
    change chernCoefficient direct D p.1 (r • b) p.2 + D.field _ (toConj (r • b)) p.2 = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r b, toConj_smul, map_smul, map_smul]
    have hr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [RingHom.id_apply, starRingEnd_apply, hr, Pi.smul_apply]
    change (r : ℂ) • chernCoefficient direct D p.1 b p.2 + (star (r : ℂ)) • D.field p.1 (toConj b) p.2 =
      r • (chernCoefficient direct D p.1 b p.2 + D.field p.1 (toConj b) p.2)
    rw [hr, ← smul_add]
    exact IsScalarTower.algebraMap_smul ℂ r _

/-- A unitary chart over a base chart, represented in real tangent models.
Both Jacobians are the derivatives of the specified coordinate maps. -/
structure RealProductChart (f : X → S) (E B V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace E X] [ChartedSpace B S] where
  chart : OpenPartialHomeomorph X (B × V)
  base : OpenPartialHomeomorph S B
  inBase : ∀ x ∈ chart.source, f x ∈ base.source
  adapted : ∀ x ∈ chart.source, (chart x).1 = base (f x)
  jac : (x : chart.source) → E ≃L[ℝ] B × V
  baseJac : (x : chart.source) → B ≃L[ℂ] B
  jac_spec : ∀ x, HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,B × V) chart x.val (jac x).toContinuousLinearMap
  base_spec : ∀ x, HasMFDerivAt 𝓘(ℝ,B) 𝓘(ℝ,B) base (f x.val)
    ((baseJac x).toContinuousLinearMap.restrictScalars ℝ)

variable {f : X → S} (C : RealProductChart f E B V)
local notation "df" => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem RealProductChart.base_block (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    (x : C.chart.source) (v : E) : (C.jac x v).1 = C.baseJac x (df x.val v) := by
  have eq : Prod.fst ∘ C.chart =ᶠ[𝓝 x.val] C.base ∘ f := by
    filter_upwards [C.chart.open_source.mem_nhds x.property] with y hy
    exact C.adapted y hy
  have he := eq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,B))
  have fst : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) Prod.fst (C.chart x.val) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  rw [mfderiv_comp _ (I' := 𝓘(ℝ,B × V)) fst (C.jac_spec x).mdifferentiableAt,
    (C.jac_spec x).mfderiv, mfderiv_eq_fderiv, fderiv_fst,
    mfderiv_comp _ (I' := 𝓘(ℝ,B)) (C.base_spec x).mdifferentiableAt (hf x.val),
    (C.base_spec x).mfderiv] at he
  exact congrArg (fun L : E →L[ℝ] B => L v) he

def RealProductChart.localHorizontal (D : OperatorCoefficients B K)
    (x : C.chart.source) :
    TangentSpace 𝓘(ℝ,B) (f x.val) →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) x.val :=
  (C.jac x).symm.toLinearMap.comp
    ((realProductLift direct D (C.chart x.val)).comp ((C.baseJac x).toLinearMap.restrictScalars ℝ))

theorem RealProductChart.localHorizontal_projects (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    (D : OperatorCoefficients B K) (x : C.chart.source) (b : B) :
    df x.val (C.localHorizontal direct D x b) = b := by
  apply (C.baseJac x).injective
  erw [← C.base_block hf x]
  exact congrArg Prod.fst ((C.jac x).apply_symm_apply _)

variable {C} in
omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The vertical row of the actual derivative of the transition
expresses one chart differential in terms of the other. -/
theorem RealProductChart.transition_vertical_derivative
    {A : RealProductChart f E B V} {x : X} (ha : x ∈ A.chart.source) (hc : x ∈ C.chart.source)
    {F : B × V → V}
    (coordinate : F ∘ C.chart =ᶠ[𝓝 x] Prod.snd ∘ A.chart)
    (smooth : DifferentiableAt ℝ F (C.chart x)) (u : E) :
    fderiv ℝ F (C.chart x) (C.jac ⟨x,hc⟩ u) = (A.jac ⟨x,ha⟩ u).2 := by
  have deriv := coordinate.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,V))
  have snd : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) Prod.snd (A.chart x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  rw [mfderiv_comp _ (I' := 𝓘(ℝ,B × V)) (mdifferentiableAt_iff_differentiableAt.mpr smooth)
    (C.jac_spec ⟨x,hc⟩).mdifferentiableAt, (C.jac_spec ⟨x,hc⟩).mfderiv, mfderiv_eq_fderiv,
    mfderiv_comp _ (I' := 𝓘(ℝ,B × V)) snd (A.jac_spec ⟨x,ha⟩).mdifferentiableAt,
    (A.jac_spec ⟨x,ha⟩).mfderiv, mfderiv_eq_fderiv, fderiv_snd] at deriv
  exact congrArg (fun L : E →L[ℝ] V => L u) deriv

/-- Raw unitary overlap data on an actual pair of charts. The fiber change
is a germ of the change of coordinates, and the affine (0,1) law is imposed
only on the given Dolbeault operator. -/
structure UnitaryOverlap (A C : RealProductChart f E B V)
    (Da Dc : OperatorCoefficients B K) (x : X)
    (ha : x ∈ A.chart.source) (hc : x ∈ C.chart.source) where
  fiberChange : B × V → V
  coordinate : fiberChange ∘ C.chart =ᶠ[𝓝 x] Prod.snd ∘ A.chart
  smooth : DifferentiableAt ℝ fiberChange (C.chart x)
  hol : DifferentiableAt ℂ (fun y => fiberChange ((C.chart x).1,y)) (C.chart x).2
  push : (V → V) →ₗ[ℂ] (V → V)
  preserves : ∀ a : K, push a.val ∈ K
  logarithmic : B →ₗ[ℝ] K
  fiberPush : ∀ a, push a (fiberChange (C.chart x)) =
    fderiv ℂ (fun y => fiberChange ((C.chart x).1,y)) (C.chart x).2 (a (C.chart x).2)
  baseShift : ∀ b, (logarithmic b).val (fiberChange (C.chart x)) =
    fderiv ℝ (fun s => fiberChange (s,(C.chart x).2)) (C.chart x).1 b
  operatorLaw : ∀ b, (spanValue Da (A.chart x).1 (A.baseJac ⟨x,ha⟩ b)).val =
    push (spanValue Dc (C.chart x).1 (C.baseJac ⟨x,hc⟩ b)).val +
      (chartShift01 direct logarithmic (C.baseJac ⟨x,hc⟩ b)).val

variable {A : RealProductChart f E B V} {Da Dc : OperatorCoefficients B K} {x : X}
  {ha : x ∈ A.chart.source} {hc : x ∈ C.chart.source}

theorem UnitaryOverlap.localHorizontal_agrees (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    (O : UnitaryOverlap direct A C Da Dc x ha hc) :
    A.localHorizontal direct Da ⟨x,ha⟩ = C.localHorizontal direct Dc ⟨x,hc⟩ := by
  apply LinearMap.ext
  intro b
  let v := C.localHorizontal direct Dc ⟨x,hc⟩ b
  apply (A.jac ⟨x,ha⟩).injective
  have hleft : A.jac ⟨x,ha⟩ (A.localHorizontal direct Da ⟨x,ha⟩ b) =
    realProductLift direct Da (A.chart x) (A.baseJac ⟨x,ha⟩ b) :=
    (A.jac ⟨x,ha⟩).apply_symm_apply _
  have hright : C.jac ⟨x,hc⟩ v =
    realProductLift direct Dc (C.chart x) (C.baseJac ⟨x,hc⟩ b) :=
    (C.jac ⟨x,hc⟩).apply_symm_apply _
  rw [hleft]
  apply Prod.ext
  · exact ((A.base_block hf ⟨x,ha⟩ v).trans (congrArg (A.baseJac ⟨x,ha⟩)
      (C.localHorizontal_projects direct hf Dc ⟨x,hc⟩ b))).symm
  · have he := RealProductChart.transition_vertical_derivative ha hc O.coordinate O.smooth v
    rw [hright] at he
    have shift := chern_real_horizontal_transition direct O.fiberChange (C.chart x)
      O.smooth O.hol O.push O.preserves O.logarithmic (C.baseJac ⟨x,hc⟩ b)
      O.fiberPush (O.baseShift _) (O.operatorLaw b)
    have hd := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk O.smooth.hasFDerivAt
    rw [hd.fderiv] at shift
    have hg := congrArg Prod.snd shift
    change fderiv ℝ O.fiberChange (C.chart x) (realProductLift direct Dc (C.chart x)
      (C.baseJac ⟨x,hc⟩ b)) = _ at hg
    have hval : O.fiberChange (C.chart x) = (A.chart x).2 := O.coordinate.eq_of_nhds
    rw [hval] at hg
    exact hg.symm.trans he

end NonlinearHodge.PaperGeometry.ChernConnection
