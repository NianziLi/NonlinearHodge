import ComplexFiberBundle.Geometry.ChernConnections.GlobalChernComponents
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! # The (0,1) overlap law from the common quotient operator -/

noncomputable section

open Complex Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S E B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {K : Submodule ℝ (V → V)} {f : X → S}

/-- The quotient of an intrinsic complexified tangent pair in an
adapted chart, by the conjugate vertical tangent. -/
def RealProductChart.quotientPair (A : RealProductChart f E B V) (x : A.chart.source)
    (v : E × E) : QuotientModel (B × V) B :=
  quotientProjection (LinearMap.fst ℂ B V) (complexifiedValue (A.jac x v.1) (A.jac x v.2))

/-- The chart operator recovers the intrinsic antiholomorphic subspace
as the inverse image of its graph in the quotient. -/
def RealProductChart.dolbeaultGraph (A : RealProductChart f E B V) (D : OperatorCoefficients B K)
    (x : A.chart.source) : Set (E × E) :=
  {v | A.quotientPair x v = (productDbar D (A.chart x.val)).val (A.quotientPair x v).2}

variable {A C : RealProductChart f E B V} {Da Dc : OperatorCoefficients B K} {x : X}
  (ha : x ∈ A.chart.source) (hc : x ∈ C.chart.source)

/-- The evaluated affine transformation of the Dolbeault coefficient
follows from equality of the actual (0,1) subspaces on the overlap. -/
theorem RealProductChart.dolbeault_eval_transition
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    {F : B × V → V}
    (coordinate : F ∘ C.chart =ᶠ[𝓝 x] Prod.snd ∘ A.chart)
    (smooth : DifferentiableAt ℝ F (C.chart x))
    (hol : DifferentiableAt ℂ (fun z => F ((C.chart x).1,z)) (C.chart x).2)
    (same : A.dolbeaultGraph Da ⟨x,ha⟩ = C.dolbeaultGraph Dc ⟨x,hc⟩) (b : B) :
    (spanValue Da (A.chart x).1 (A.baseJac ⟨x,ha⟩ b)).val (A.chart x).2 =
      fderiv ℂ (fun z => F ((C.chart x).1,z)) (C.chart x).2
        ((spanValue Dc (C.chart x).1 (C.baseJac ⟨x,hc⟩ b)).val (C.chart x).2) +
      (1/2 : ℝ) • fderiv ℝ (fun s => F (s,(C.chart x).2)) (C.chart x).1 (C.baseJac ⟨x,hc⟩ b) +
      I • ((1/2 : ℝ) • fderiv ℝ (fun s => F (s,(C.chart x).2)) (C.chart x).1
        (I • C.baseJac ⟨x,hc⟩ b)) := by
  let p := C.chart x
  let q := A.chart x
  let a : A.chart.source := ⟨x,ha⟩
  let c : C.chart.source := ⟨x,hc⟩
  let ba := A.baseJac a b
  let bc := C.baseJac c b
  let v := (spanValue Dc p.1 bc).val p.2
  let u₀ : B × V := (0,v)
  let w₀ : B × V := (bc,0)
  let r := (C.jac c).symm ((1/2 : ℝ) • (u₀ + w₀))
  let t := (C.jac c).symm (-((1/2 : ℝ) • (I • u₀ - I • w₀)))
  have hr : C.jac c r = (1/2 : ℝ) • (u₀ + w₀) := (C.jac c).apply_symm_apply _
  have ht : C.jac c t = -((1/2 : ℝ) • (I • u₀ - I • w₀)) := (C.jac c).apply_symm_apply _
  have splitC : complexifiedValue (C.jac c r) (C.jac c t) = (u₀,toConj w₀) := by
    rw [hr, ht, complexifiedValue_split_pair]
  have qC : C.quotientPair c (r,t) = (productDbar Dc p).val (toConj bc) := by
    unfold RealProductChart.quotientPair
    rw [splitC]
    rfl
  have memC : (r,t) ∈ C.dolbeaultGraph Dc c := by
    unfold RealProductChart.dolbeaultGraph
    change C.quotientPair c (r,t) = (productDbar Dc p).val (C.quotientPair c (r,t)).2
    rw [qC]
    rfl
  have memA : (r,t) ∈ A.dolbeaultGraph Da a := by
    rw [show A.dolbeaultGraph Da a = C.dolbeaultGraph Dc c from same]
    exact memC
  let baseChange := (A.baseJac a).toLinearMap.comp (C.baseJac c).symm.toLinearMap
  have base (u : E) : (A.jac a u).1 = baseChange (C.jac c u).1 := by
    rw [A.base_block hf, C.base_block hf]
    exact (congrArg (A.baseJac a) ((C.baseJac c).symm_apply_apply _)).symm
  have qA_base : (A.quotientPair a (r,t)).2 = toConj ba := by
    have e : (C.jac c r).1 - I • (C.jac c t).1 = bc := by
      exact congrArg (fun u : SplitComplexification (B × V) => (ofConj u.2).1) splitC
    change toConj ((A.jac a r).1 - I • (A.jac a t).1) = toConj ba
    rw [base r, base t, ← map_smul, ← map_sub, e]
    exact congrArg (toConj ∘ A.baseJac a) ((C.baseJac c).symm_apply_apply _)
  have qa : A.quotientPair a (r,t) = (productDbar Da q).val (toConj ba) := by
    have h : A.quotientPair a (r,t) = (productDbar Da q).val (A.quotientPair a (r,t)).2 := memA
    rwa [qA_base] at h
  let L := fderiv ℝ (fun s => F (s,p.2)) p.1
  let M := fderiv ℂ (fun z => F (p.1,z)) p.2
  have vertical (w : E) : (A.jac a w).2 = L (C.jac c w).1 + M (C.jac c w).2 := by
    rw [← RealProductChart.transition_vertical_derivative ha hc coordinate smooth]
    have h := product_transition_derivative F p smooth hol (C.jac c w).1 (C.jac c w).2
    have df := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk smooth.hasFDerivAt
    rw [df.fderiv] at h
    exact congrArg Prod.snd h
  have rb : (C.jac c r).1 = (1/2 : ℝ) • bc := by
    rw [hr]
    simp [u₀,w₀]
  have tb : (C.jac c t).1 = (1/2 : ℝ) • (I • bc) := by
    rw [ht]
    simp [u₀,w₀]
  have cv : (C.jac c r).2 + I • (C.jac c t).2 = v :=
    congrArg (fun u : SplitComplexification (B × V) => u.1.2) splitC
  have e := congrArg (fun u : QuotientModel (B × V) B => u.1.2) qa
  change (A.jac a r).2 + I • (A.jac a t).2 =
    (spanValue Da q.1 ba).val q.2 at e
  change (spanValue Da q.1 ba).val q.2 = M v + (1/2 : ℝ) • L bc +
    I • ((1/2 : ℝ) • L (I • bc))
  rw [← e, vertical r, vertical t, rb, tb, L.map_smul, L.map_smul, ← cv,
    M.map_add, M.map_smul, smul_add]
  abel

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The chosen base-chart derivative depends only on the point of the
base, including when it was recorded at a point of the total space. -/
theorem RealProductChart.baseJac_eq_of_same_fiber (A : RealProductChart f E B V)
    {u v : A.chart.source} (h : f u.val = f v.val) : A.baseJac u = A.baseJac v := by
  have eq := (A.base_spec u).mfderiv
  rw [h, (A.base_spec v).mfderiv] at eq
  apply ContinuousLinearEquiv.ext
  funext b
  exact congrArg (fun L : B →L[ℝ] B => L b) eq.symm

/-- The actual fiber component of one chart after the inverse of the other. -/
def RealProductChart.fiberChange (A C : RealProductChart f E B V) (p : B × V) : V :=
  (A.chart (C.chart.symm p)).2

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The actual coordinate change gives the required identity of germs
on the source; outside the chart it is immaterial. -/
theorem RealProductChart.fiberChange_coordinate (A C : RealProductChart f E B V)
    {y : X} (hy : y ∈ C.chart.source) :
    A.fiberChange C ∘ C.chart =ᶠ[𝓝 y] Prod.snd ∘ A.chart := by
  filter_upwards [C.chart.open_source.mem_nhds hy] with z hz
  change (A.chart (C.chart.symm (C.chart z))).2 = _
  rw [C.chart.left_inv hz]
  rfl

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- Differentiability of the fiber coordinate change is inherited from
the real chart and the inverse of the other chart. -/
theorem RealProductChart.fiberChange_differentiableAt (A C : RealProductChart f E B V)
    {y : X} (hyA : y ∈ A.chart.source) (hyC : y ∈ C.chart.source)
    (hinv : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,E) C.chart.symm (C.chart y)) :
    DifferentiableAt ℝ (A.fiberChange C) (C.chart y) := by
  have hA : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,B × V) A.chart (C.chart.symm (C.chart y)) := by
    rw [C.chart.left_inv hyC]
    exact (A.jac_spec ⟨y,hyA⟩).mdifferentiableAt
  have hs : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) Prod.snd (A.chart (C.chart.symm (C.chart y))) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have hAC : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V)
      (A.chart ∘ C.chart.symm) (C.chart y) := hA.comp (C.chart y) hinv
  have h : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) (A.fiberChange C) (C.chart y) :=
    hs.comp (C.chart y) hAC
  exact mdifferentiableAt_iff_differentiableAt.mp h

/-- The derivative data of a unitary transition at a point of a fixed
fiber. The two rows are specified by the complex push-forward and the
real logarithmic derivative of the transition. -/
structure UnitaryTransitionAt (A C : RealProductChart f E B V) (y : X)
    (F : B × V → V) (P : (V → V) →ₗ[ℂ] (V → V)) (g : B →ₗ[ℝ] K) : Prop where
  coordinate : F ∘ C.chart =ᶠ[𝓝 y] Prod.snd ∘ A.chart
  smooth : DifferentiableAt ℝ F (C.chart y)
  hol : DifferentiableAt ℂ (fun z => F ((C.chart y).1,z)) (C.chart y).2
  fiberPush : ∀ v : V → V, P v (F (C.chart y)) =
    fderiv ℂ (fun z => F ((C.chart y).1,z)) (C.chart y).2 (v (C.chart y).2)
  baseShift : ∀ b, (g b).val (F (C.chart y)) =
    fderiv ℝ (fun s => F (s,(C.chart y).2)) (C.chart y).1 b

/-- The unitary change along the fiber uses one holomorphic push-forward
and one real logarithmic derivative. The affine Dolbeault coefficient
law is derived separately from the common graph. -/
structure UnitaryFiberTransition (A C : RealProductChart f E B V) (x : X) where
  fiberChange : B × V → V
  push : (V → V) →ₗ[ℂ] (V → V)
  preserves : ∀ a : K, push a.val ∈ K
  logarithmic : B →ₗ[ℝ] K
  onFiber : ∀ y, y ∈ A.chart.source → y ∈ C.chart.source → f y = f x →
    UnitaryTransitionAt A C y fiberChange push logarithmic

/-- Build the transition from actual smooth chart maps. The
holomorphic fiber derivative and real logarithmic derivative provide
the compatibility data on the chosen fiber. -/
def UnitaryFiberTransition.of_coordinate_change (A C : RealProductChart f E B V) (x : X)
    (invSmooth : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ C.chart.symm C.chart.target)
    (P : (V → V) →ₗ[ℂ] (V → V)) (pres : ∀ a : K, P a.val ∈ K)
    (g : B →ₗ[ℝ] K)
    (hol : ∀ y, y ∈ A.chart.source → y ∈ C.chart.source → f y = f x →
      DifferentiableAt ℂ (fun z => A.fiberChange C ((C.chart y).1,z)) (C.chart y).2)
    (fiberPush : ∀ y, y ∈ A.chart.source → y ∈ C.chart.source → f y = f x →
      ∀ v : V → V, P v (A.chart y).2 =
        fderiv ℂ (fun z => A.fiberChange C ((C.chart y).1,z)) (C.chart y).2 (v (C.chart y).2))
    (baseShift : ∀ y, y ∈ A.chart.source → y ∈ C.chart.source → f y = f x →
      ∀ b, (g b).val (A.chart y).2 =
        fderiv ℝ (fun s => A.fiberChange C (s,(C.chart y).2)) (C.chart y).1 b) :
    UnitaryFiberTransition (K := K) A C x where
  fiberChange := A.fiberChange C
  push := P
  preserves := pres
  logarithmic := g
  onFiber y hyA hyC hy := by
    have eq : A.fiberChange C (C.chart y) = (A.chart y).2 :=
      (A.fiberChange_coordinate C hyC).eq_of_nhds
    have hinv := (invSmooth.contMDiffAt
      (C.chart.open_target.mem_nhds (C.chart.map_source hyC))).mdifferentiableAt (by simp)
    exact ⟨A.fiberChange_coordinate C hyC, A.fiberChange_differentiableAt C hyA hyC hinv,
      hol y hyA hyC hy, fun v => eq.symm ▸ fiberPush y hyA hyC hy v,
      fun b => eq.symm ▸ baseShift y hyA hyC hy b⟩

/-- On a compatible fiber, the common antiholomorphic graph implies the
affine (0,1) law as an equality of holomorphic vector fields. Equality
on an open piece of the overlap propagates by the identity principle. -/
theorem UnitaryFiberTransition.operatorLaw [FiniteDimensional ℂ V]
    (direct : ∀ b : K, I • b.val ∈ K → b = 0)
    (T : UnitaryFiberTransition (K := K) A C x)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (same : ∀ y (hyA : y ∈ A.chart.source) (hyC : y ∈ C.chart.source), f y = f x →
      A.dolbeaultGraph Da ⟨y,hyA⟩ = C.dolbeaultGraph Dc ⟨y,hyC⟩) (b : B) :
    (spanValue Da (A.chart x).1 (A.baseJac ⟨x,ha⟩ b)).val =
      T.push (spanValue Dc (C.chart x).1 (C.baseJac ⟨x,hc⟩ b)).val +
      (chartShift01 direct T.logarithmic (C.baseJac ⟨x,hc⟩ b)).val := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let q := A.chart x
  let a : A.chart.source := ⟨x,ha⟩
  let c : C.chart.source := ⟨x,hc⟩
  let bc := C.baseJac c b
  let ba := A.baseJac a b
  let Ba := spanValue Da q.1 ba
  let Bb := spanValue Dc (C.chart x).1 bc
  let Z := spanPush T.push T.preserves Bb + chartShift01 direct T.logarithmic bc
  have qtarget : q ∈ A.chart.target := A.chart.map_source ha
  have qinv : A.chart.symm q = x := A.chart.left_inv ha
  have near : ∀ᶠ z in 𝓝 q.2, (q.1,z) ∈ A.chart.target ∧ A.chart.symm (q.1,z) ∈ C.chart.source := by
    have hC : ∀ᶠ p in 𝓝 q, A.chart.symm p ∈ C.chart.source :=
      (A.chart.symm.continuousAt qtarget).tendsto (C.chart.open_source.mem_nhds (qinv.symm ▸ hc))
    have hp := inter_mem (A.chart.open_target.mem_nhds qtarget) hC
    exact (continuous_const.prodMk continuous_id : Continuous (fun z : V => (q.1,z))).continuousAt
      |>.tendsto hp
  have e : Ba.val =ᶠ[𝓝 q.2] Z.val := by
    filter_upwards [near] with z hz
    let y := A.chart.symm (q.1,z)
    have hyA : y ∈ A.chart.source := A.chart.map_target hz.1
    have hyC : y ∈ C.chart.source := hz.2
    have ay : A.chart y = (q.1,z) := A.chart.right_inv hz.1
    have fy : f y = f x := by
      apply A.base.injOn (A.inBase y hyA) (A.inBase x ha)
      rw [← A.adapted y hyA, ← A.adapted x ha, ay]
    have cy : (C.chart y).1 = (C.chart x).1 := by rw [C.adapted y hyC, C.adapted x hc, fy]
    have da : A.baseJac ⟨y,hyA⟩ = A.baseJac a := A.baseJac_eq_of_same_fiber fy
    have dc : C.baseJac ⟨y,hyC⟩ = C.baseJac c := C.baseJac_eq_of_same_fiber fy
    let d := T.onFiber y hyA hyC fy
    have val : T.fiberChange (C.chart y) = z :=
      d.coordinate.eq_of_nhds.trans (congrArg Prod.snd ay)
    have h := RealProductChart.dolbeault_eval_transition hyA hyC hf d.coordinate d.smooth d.hol
      (same y hyA hyC fy) b
    rw [da,dc,ay] at h
    change (spanValue Da q.1 ba).val z =
      fderiv ℂ (fun w => T.fiberChange ((C.chart y).1,w)) (C.chart y).2
        ((spanValue Dc (C.chart y).1 bc).val (C.chart y).2) +
      (1/2 : ℝ) • fderiv ℝ (fun s => T.fiberChange (s,(C.chart y).2)) (C.chart y).1 bc +
      I • ((1/2 : ℝ) • fderiv ℝ (fun s => T.fiberChange (s,(C.chart y).2)) (C.chart y).1 (I • bc)) at h
    have push : fderiv ℂ (fun w => T.fiberChange ((C.chart y).1,w)) (C.chart y).2
        ((spanValue Dc (C.chart y).1 bc).val (C.chart y).2) = T.push Bb.val z := by
      rw [cy]
      simpa only [cy] using (d.fiberPush Bb.val).symm.trans (congrArg (T.push Bb.val) val)
    rw [push, ← d.baseShift bc, ← d.baseShift (I • bc), val] at h
    change Ba.val z = T.push Bb.val z +
      ((1/2 : ℝ) • (T.logarithmic bc).val z + I • ((1/2 : ℝ) • (T.logarithmic (I • bc)).val z))
    rw [h]
    abel
  have hBa : AnalyticOnNhd ℂ Ba.val Set.univ :=
    MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ (span_holomorphic hol Ba).differentiableOn
  have hZ : AnalyticOnNhd ℂ Z.val Set.univ :=
    MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ (span_holomorphic hol Z).differentiableOn
  exact hBa.eq_of_eventuallyEq hZ e

/-- Build the overlap data consumed by the Chern connection from the
geometry of the transition and equality of the two quotient graphs. -/
def UnitaryFiberTransition.toOverlap [FiniteDimensional ℂ V]
    (direct : ∀ b : K, I • b.val ∈ K → b = 0)
    (T : UnitaryFiberTransition (K := K) A C x)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (same : ∀ y (hyA : y ∈ A.chart.source) (hyC : y ∈ C.chart.source), f y = f x →
      A.dolbeaultGraph Da ⟨y,hyA⟩ = C.dolbeaultGraph Dc ⟨y,hyC⟩) :
    UnitaryOverlap direct A C Da Dc x ha hc :=
  let D := T.onFiber x ha hc rfl
  { fiberChange := T.fiberChange
    coordinate := D.coordinate
    smooth := D.smooth
    hol := D.hol
    push := T.push
    preserves := T.preserves
    logarithmic := T.logarithmic
    fiberPush := D.fiberPush
    baseShift := D.baseShift
    operatorLaw := T.operatorLaw ha hc direct hf hol same }

section GlobalAtlas

variable {ι κ : Type*}
  (direct : ∀ b : K, I • b.val ∈ K → b = 0)

/-- Construct the compatible atlas from chartwise descriptions of the
same intrinsic Dolbeault graph and derivatives of the unitary changes. -/
def TangentUnitaryAtlas.of_global_dolbeault_graph [FiniteDimensional ℂ V]
    (charts : ι → RealProductChart f E B V)
    (chart_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,B × V) ∞ (charts i).chart (charts i).chart.source)
    (chart_inverse_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞
      (charts i).chart.symm (charts i).chart.target)
    (base_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (charts i).base (charts i).base.source)
    (base_inverse_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞
      (charts i).base.symm (charts i).base.target)
    (covers : ∀ x, ∃ i, x ∈ (charts i).chart.source)
    (coeff : ι → OperatorCoefficients B K)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (graph : X → Set (E × E))
    (rep : ∀ i (x : (charts i).chart.source),
      (charts i).dolbeaultGraph (coeff i) x = graph x.val)
    (changes : ∀ i j x, x ∈ (charts i).chart.source → x ∈ (charts j).chart.source →
      Nonempty (UnitaryFiberTransition (K := K) (charts i) (charts j) x)) :
    TangentUnitaryAtlas (E := E) (B := B) direct ι f where
  charts := charts
  chart_smooth := chart_smooth
  chart_inverse_smooth := chart_inverse_smooth
  base_smooth := base_smooth
  base_inverse_smooth := base_inverse_smooth
  covers := covers
  coeff := coeff
  differentiable := hf
  overlaps i j x hi hj := ⟨(changes i j x hi hj).some.toOverlap hi hj direct hf hol
    (fun y hyi hyj _ => (rep i ⟨y,hyi⟩).trans (rep j ⟨y,hyj⟩).symm)⟩

/-- Equivalent atlases representing the same intrinsic Dolbeault graph
give the same global horizontal lift. Only the geometric cross changes
are supplied here, with the coefficient law derived from the graph. -/
theorem TangentUnitaryAtlas.horizontal_eq_of_shared_graph [FiniteDimensional ℂ V]
    (A₁ : TangentUnitaryAtlas (E := E) (B := B) direct ι f)
    (A₂ : TangentUnitaryAtlas (E := E) (B := B) direct κ f)
    (graph : X → Set (E × E))
    (rep₁ : ∀ i (x : (A₁.charts i).chart.source),
      (A₁.charts i).dolbeaultGraph (A₁.coeff i) x = graph x.val)
    (rep₂ : ∀ j (x : (A₂.charts j).chart.source),
      (A₂.charts j).dolbeaultGraph (A₂.coeff j) x = graph x.val)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (changes : ∀ i j x, x ∈ (A₁.charts i).chart.source → x ∈ (A₂.charts j).chart.source →
      Nonempty (UnitaryFiberTransition (K := K) (A₁.charts i) (A₂.charts j) x)) :
    A₁.horizontal direct = A₂.horizontal direct := by
  apply A₁.horizontal_eq_of_cross_overlaps direct A₂
  intro i j x hi hj
  exact ⟨(changes i j x hi hj).some.toOverlap hi hj direct A₁.differentiable hol
    (fun y hyi hyj _ => (rep₁ i ⟨y,hyi⟩).trans (rep₂ j ⟨y,hyj⟩).symm)⟩

end GlobalAtlas

end NonlinearHodge.PaperGeometry.ChernConnection
