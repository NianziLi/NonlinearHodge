import ComplexFiberBundle.Geometry.KahlerFibrations.ConjugateMixedLieBracket
import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothAdaptedFrameCoefficients
import ComplexFiberBundle.Geometry.DolbeaultOperators.VerticalFrameAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Topology
open scoped Manifold ContDiff BigOperators
open Complex (I)
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.RelativeSymplectic
open NzLean.RelativelyKahlerFibrations.ConjugateMixedLieBracket
open NzLean.ComplexGeometry.AdaptedLifts (cast_smul)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CommutingFrame

attribute [local instance] Submersion.underlyingRealManifold

/- Li–Sheng, arXiv:2602.13838v3, §4, Example 4.16, around line 1650.
We use the real-pair manifold bracket of ConjugateMixedLieBracket and the
orthonormal frame coefficients of SmoothAdaptedFrameCoefficients. In a
centered holomorphic chart the two components of the mixed bracket are
expressed by the antilinear parts of the real coordinate derivatives. -/

local instance modelTower (X : ComplexManifold) : IsScalarTower ℝ ℂ X.model := by
  first
  | infer_instance
  | exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance scalarsCommute {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] :
    SMulCommClass ℝ ℂ E where
  smul_comm r c v := by
    rw [← cast_smul r (c • v), ← cast_smul r v]
    exact smul_comm (r : ℂ) c v

section Coordinates

variable {M E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]

private def representative (x : M) (v : M → E) (z : E) : E :=
  tangentChartLinear (E := E) x ((chartAt E x).symm z)
    (v ((chartAt E x).symm z))

private def fieldDifferential (x : M) (v : M → E) : E →L[ℝ] E :=
  fderiv ℝ (representative x v) (chartAt E x x)

private lemma centeredLinear (x : M) :
    tangentChartLinear (E := E) x x = ContinuousLinearMap.id ℂ E := by
  have h : (chartAt E x) ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)]
      (id : E → E) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x))] with z hz
    exact (chartAt E x).right_inv hz
  unfold tangentChartLinear
  rw [h.fderiv_eq, fderiv_id] <;> rfl

private lemma representative_center (x : M) (v : M → E) :
    representative x v (chartAt E x x) = v x := by
  unfold representative
  rw [(chartAt E x).left_inv (mem_chart_source E x), centeredLinear (E := E) x] <;> rfl

private lemma nearChart (U : Set M) (hU : IsOpen U) (x : U) :
    ∀ᶠ z in 𝓝 (chartAt E x.val x.val), (chartAt E x.val).symm z ∈ U := by
  let e := chartAt E x.val
  have hx : x.val ∈ e.source := mem_chart_source E x.val
  have hu : U ∈ 𝓝 (e.symm (e x.val)) := by
    rw [e.left_inv hx]
    exact hU.mem_nhds x.property
  exact (e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds hu

section ManifoldBracket

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/- The real differential of a holomorphic coordinate map is the scalar
restriction of the tangent transition used by SmoothOneZeroOn. -/
private lemma forwardChart (x y : M) (hy : y ∈ (chartAt E x).source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y ∧
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y) =
      (tangentChartLinear (E := E) x y).restrictScalars ℝ := by
  classical
  have hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) y := by
    first
    | apply mdifferentiableAt_chart <;> exact hy
    | have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x) y := by
        apply contMDiffAt_chart <;> exact hy
      exact h.mdifferentiableAt (by simp)
    | have h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x)
          (chartAt E x).source := by apply contMDiffOn_chart
      exact ((h y hy).contMDiffAt ((chartAt E x).open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
  have hf : DifferentiableWithinAt ℂ ((chartAt E x) ∘ (chartAt E y).symm)
      (Set.range (id : E → E)) (chartAt E y y) :=
    hc.hasMFDerivAt.2.differentiableWithinAt
  rw [Set.range_id] at hf
  have hd := (hf.differentiableAt Filter.univ_mem).hasFDerivAt.restrictScalars ℝ
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y
      ((tangentChartLinear (E := E) x y).restrictScalars ℝ) := by
    refine ⟨hc.hasMFDerivAt.1, ?_⟩
    exact hd.hasFDerivWithinAt
  exact ⟨hr.mdifferentiableAt, hr.mfderiv⟩

private lemma inverseChartDiff (x : M) (z : E) (hz : z ∈ (chartAt E x).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z := by
  have hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm z := by
    first
    | apply mdifferentiableAt_chart_symm <;> exact hz
    | have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x).symm z := by
        apply contMDiffAt_chart_symm <;> exact hz
      exact h.mdifferentiableAt (by simp)
    | have h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x).symm
          (chartAt E x).target := by apply contMDiffOn_chart_symm
      exact ((h z hz).contMDiffAt ((chartAt E x).open_target.mem_nhds hz)).mdifferentiableAt
        (by simp)
  let G : E → E := (chartAt E ((chartAt E x).symm z)) ∘ (chartAt E x).symm
  have hf : DifferentiableWithinAt ℂ G (Set.range (id : E → E)) z :=
    hc.hasMFDerivAt.2.differentiableWithinAt
  rw [Set.range_id] at hf
  have hd := (hf.differentiableAt Filter.univ_mem).hasFDerivAt.restrictScalars ℝ
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z
      ((fderiv ℂ G z).restrictScalars ℝ) := by
    refine ⟨hc.hasMFDerivAt.1, ?_⟩
    exact hd.hasFDerivWithinAt
  exact hr.mdifferentiableAt

private lemma inverseDifferential (x : M) (z : E) (hz : z ∈ (chartAt E x).target)
    (v : E) :
    (show E →L[ℝ] E from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z).inverse v =
      tangentChartLinear (E := E) x ((chartAt E x).symm z) v := by
  let e := chartAt E x
  have hf (y : M) (hy : y ∈ e.source) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e y :=
    (forwardChart (E := E) x y hy).1
  have hj (p : E) (hp : p ∈ e.target) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm p :=
    inverseChartDiff x p hp
  let j : e.symm.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨fun p hp => (hj p hp).mdifferentiableWithinAt,
      fun y hy => (hf y hy).mdifferentiableWithinAt⟩
  let D : E ≃L[ℝ] E := j.mfderiv hz
  let R : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z)
  have germ : e ∘ e.symm =ᶠ[𝓝 z] (id : E → E) := by
    filter_upwards [e.open_target.mem_nhds hz] with t ht
    exact e.right_inv ht
  have he := germ.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp z (hf _ (e.map_target hz)) (hj _ hz), mfderiv_id] at he
  have hleft (w : E) : R (D w) = w :=
    congrArg (fun L : E →L[ℝ] E => L w) he
  have hi : (D : E →L[ℝ] E).inverse v = R v := by
    rw [ContinuousLinearMap.inverse_equiv]
    exact (hleft (D.symm v)).symm.trans (congrArg R (D.apply_symm_apply v))
  exact hi.trans (congrArg (fun L : E →L[ℝ] E => L v)
    (forwardChart (E := E) x (e.symm z) (e.map_target hz)).2)

/- Unfold the manifold bracket at its center. The pullbacks along the
inverse chart agree near the center with the tangent representatives. -/
private lemma manifoldFormula (x : M) (u v : M → E) :
    (show E from VectorField.mlieBracket 𝓘(ℝ, E)
      (fun y : M => u y) (fun y : M => v y) x) =
      fieldDifferential x v (u x) - fieldDifferential x u (v x) := by
  let e := chartAt E x
  let p := e x
  let s := Set.range (id : E → E)
  let Q (w : M → E) (z : E) : E :=
    (show E →L[ℝ] E from mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm s z).inverse
      (w (e.symm z))
  have hQ (w : M → E) : Q w =ᶠ[𝓝 p] representative x w := by
    filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source E x))]
      with z hz
    dsimp only [Q, s]
    rw [Set.range_id, mfderivWithin_univ]
    exact inverseDifferential x z hz (w (e.symm z))
  have hv (w : M → E) : Q w p = w x :=
    (hQ w).eq_of_nhds.trans (representative_center x w)
  have hx : (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x) =
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    have hd := (forwardChart (E := E) x x (mem_chart_source E x)).2
    rw [centeredLinear (E := E) x] at hd
    refine hd.trans ?_
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hs : e.symm ⁻¹' (Set.univ : Set M) ∩ s = Set.univ := by simp [s]
  change (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x).inverse
    (fderivWithin ℝ (Q v) (e.symm ⁻¹' (Set.univ : Set M) ∩ s) p (Q u p) -
      fderivWithin ℝ (Q u) (e.symm ⁻¹' (Set.univ : Set M) ∩ s) p (Q v p)) = _
  rw [hx, ContinuousLinearMap.inverse_equiv, hs, fderivWithin_univ,
    fderivWithin_univ, (hQ v).fderiv_eq, (hQ u).fderiv_eq, hv u, hv v] <;> rfl

end ManifoldBracket

/- Twice the antilinear part of a real differential. Its kernel is a
complex subspace, which permits the passage from frame directions to
arbitrary directions in their complex span. -/
private def twiceDbar (L : E →L[ℝ] E) (v : E) : E := L v + I • L (I • v)

private lemma twiceDbar_add (L K : E →L[ℝ] E) (v : E) :
    twiceDbar (L + K) v = twiceDbar L v + twiceDbar K v := by
  simp only [twiceDbar, ContinuousLinearMap.add_apply, smul_add]
  abel

private lemma twiceDbar_smul (c : ℂ) (L : E →L[ℝ] E) (v : E) :
    twiceDbar (c • L) v = c • twiceDbar L v := by
  change c • L v + I • (c • L (I • v)) = c • (L v + I • L (I • v))
  rw [smul_comm I c, smul_add]

private lemma twiceDbar_zero (L : E →L[ℝ] E) (v : E) :
    twiceDbar L v = 0 ↔ L (I • v) = I • L v := by
  constructor
  · intro h
    have he : I • (L v + I • L (I • v)) = I • (0 : E) :=
      congrArg (fun z : E => I • z) h
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero,
      ← sub_eq_add_neg, sub_eq_zero] at he
    exact he.symm
  · intro h
    unfold twiceDbar
    rw [h, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

private lemma scalarSplit (c : ℂ) (v : E) :
    c • v = c.re • v + c.im • (I • v) := by
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * I) • v := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, cast_smul, cast_smul]

private lemma vanishOnSpan {ι : Type*} (V : ι → E) (L : E →L[ℝ] E) {w : E}
    (hw : w ∈ Submodule.span ℂ (Set.range V))
    (hz : ∀ i, twiceDbar L (V i) = 0) : twiceDbar L w = 0 := by
  rw [twiceDbar_zero]
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact (twiceDbar_zero L _).mp (hz i)
  | zero => simp
  | add u v _ _ hu hv =>
    rw [smul_add, map_add, map_add, hu, hv, smul_add]
  | smul c u _ hu =>
    have hlin (a : ℂ) : L (a • u) = a • L u := by
      rw [scalarSplit a u, map_add, L.map_smul, L.map_smul, hu, scalarSplit a (L u)]
    rw [smul_smul, hlin, hlin, smul_smul]

private lemma finiteDerivative {ι : Type*} (P : Submodule ℂ E) (p w : E)
    (Y : ι → E → E) (s : Finset ι)
    (hs : ∀ i, ∃ L : E →L[ℝ] E,
      HasFDerivAt (Y i) L p ∧ twiceDbar L w ∈ P) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (fun z => ∑ i ∈ s, Y i z) L p ∧
      twiceDbar L w ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · simp only [Finset.sum_empty]
      apply hasFDerivAt_const
    · simp [twiceDbar]
  | @insert i s hi ih =>
    obtain ⟨L, hL, hLP⟩ := hs i
    obtain ⟨K, hK, hKP⟩ := ih
    simp only [Finset.sum_insert hi]
    refine ⟨L + K, hL.add hK, ?_⟩
    rw [twiceDbar_add]
    exact P.add_mem hLP hKP

/- The derivative of a coefficient multiplies the corresponding frame
vector. The remaining Leibniz term vanishes by the mixed frame equations. -/
private lemma coefficientRule {ι : Type*} [Fintype ι] {U : Set M}
    (hU : IsOpen U) (x : U) (V : ι → M → E)
    (hV : ∀ i, SmoothOneZeroOn U (V i)) (W : M → E) (a : ι → U → ℂ)
    (ha : ∀ i, SmoothFrameScalar E U (a i))
    (he : ∀ y : U, W y.val = ∑ i, a i y • V i y.val)
    (P : Submodule ℂ E) (hm : ∀ i, V i x.val ∈ P) (w : E)
    (hz : ∀ i, twiceDbar (fieldDifferential x.val (V i)) w = 0) :
    twiceDbar (fieldDifferential x.val W) w ∈ P := by
  classical
  unfold SmoothFrameScalar at ha
  let g (i : ι) : M → ℂ := Classical.choose (ha i)
  let p := chartAt E x.val x.val
  let B (i : ι) (z : E) := g i ((chartAt E x.val).symm z)
  let T (i : ι) := representative x.val (V i)
  have hg (i : ι) (y : U) : g i y.val = a i y :=
    (Classical.choose_spec (ha i)).1 y
  have hb (i : ι) : DifferentiableAt ℝ (B i) p :=
    ((Classical.choose_spec (ha i)).2 x.val x.property).differentiableAt (by simp)
  have ht (i : ι) : DifferentiableAt ℝ (T i) p :=
    (hV i x.val x.property).differentiableAt (by simp)
  have germ : representative x.val W =ᶠ[𝓝 p] (fun z => ∑ i, B i z • T i z) := by
    filter_upwards [nearChart (E := E) U hU x] with z hz'
    let y : U := ⟨(chartAt E x.val).symm z, hz'⟩
    change tangentChartLinear (E := E) x.val y.val (W y.val) =
      ∑ i, g i y.val • tangentChartLinear (E := E) x.val y.val (V i y.val)
    rw [he y, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul, hg i y]
  have step (i : ι) : ∃ L : E →L[ℝ] E,
      HasFDerivAt (fun z => B i z • T i z) L p ∧ twiceDbar L w ∈ P := by
    have hd := (hb i).hasFDerivAt.smul (ht i).hasFDerivAt
    refine ⟨_, hd, ?_⟩
    have h₁ : twiceDbar (B i p • fderiv ℝ (T i) p) w ∈ P := by
      have hzero : twiceDbar (fderiv ℝ (T i) p) w = 0 := hz i
      rw [twiceDbar_smul, hzero, smul_zero]
      exact P.zero_mem
    have h₂ : twiceDbar ((fderiv ℝ (B i) p).smulRight (T i p)) w ∈ P := by
      have hp : T i p ∈ P := by
        change representative x.val (V i) (chartAt E x.val x.val) ∈ P
        rw [representative_center]
        exact hm i
      change fderiv ℝ (B i) p w • T i p +
        I • (fderiv ℝ (B i) p (I • w) • T i p) ∈ P
      exact P.add_mem (P.smul_mem _ hp) (P.smul_mem _ (P.smul_mem _ hp))
    rw [twiceDbar_add]
    first
    | exact P.add_mem h₁ h₂
    | exact P.add_mem h₂ h₁
  obtain ⟨L, hL, hLP⟩ := finiteDerivative P p w
    (fun i z => B i z • T i z) Finset.univ step
  have hd : fieldDifferential x.val W = L := by
    unfold fieldDifferential
    rw [germ.fderiv_eq]
    exact hL.fderiv
  rw [hd]
  exact hLP

private lemma conjugatedScalar {U : Set M} {c : U → ℂ}
    (h : SmoothFrameScalar E U c) :
    SmoothFrameScalar E U (fun y => starRingEnd ℂ (c y)) := by
  obtain ⟨g, hg, hd⟩ := h
  refine ⟨fun y => starRingEnd ℂ (g y), ?_, ?_⟩
  · intro y
    exact congrArg (starRingEnd ℂ) (hg y)
  · intro y hy
    have hstar : ContDiff ℝ ∞ (fun z : ℂ => starRingEnd ℂ z) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff
    exact hstar.contDiffAt.comp _ (hd y hy)

end Coordinates

private def halfC : ℂ := (2 : ℂ)⁻¹

section ComplexFields

variable (X : ComplexManifold) (U : Set X.carrier)

private def scaledField (c : ℂ) (v : X.carrier → X.model) : RealFieldOn X U :=
  fun x => (show X.model from (halfC * c) • v x.val)

/-- The real and imaginary components of the (1,0) vector represented by v.
The factor one half implements the usual projection to the +i eigenspace. -/
def oneZeroField (v : X.carrier → X.model) : ComplexFieldOn X U :=
  (scaledField X U 1 v, scaledField X U (-I) v)

/-- The two type components of a complexified real tangent vector. -/
def typeComponents (x : X.carrier) (z : ComplexTangentValue X x) :
    SplitComplexification X.model :=
  let r : X.model := z.1
  let s : X.model := z.2
  (r + I • s, toConj (r - I • s))

private lemma conjugate_pair (u : X.carrier → X.model) :
    conjugateField X U (oneZeroField X U u) =
      (scaledField X U 1 u, scaledField X U I u) := by
  refine Prod.ext rfl ?_
  funext y
  first
  | change (-1 : ℝ) • ((halfC * (-I)) • u y.val) = (halfC * I) • u y.val
    rw [neg_one_smul, mul_neg, neg_smul, neg_neg]
  | change -((halfC * (-I)) • u y.val) = (halfC * I) • u y.val
    rw [mul_neg, neg_smul, neg_neg]

private def ambientField (a : RealFieldOn X U) (y : X.carrier) : X.model :=
  extendLocal X U a y

private def realBracket (a b : RealFieldOn X U) (x : U) : X.model :=
  VectorField.mlieBracket 𝓘(ℝ, X.model) (extendLocal X U a) (extendLocal X U b) x.val

private lemma scaled_value (u : X.carrier → X.model) (c : ℂ) (x : U) :
    ambientField X U (scaledField X U c u) x.val = (halfC * c) • u x.val := by
  classical
  unfold ambientField extendLocal
  split
  · rfl
  · rename_i hx
    exact (hx x.property).elim

private lemma scaled_differential (hU : IsOpen U) (u : X.carrier → X.model)
    (hu : SmoothOneZeroOn U u) (c : ℂ) (x : U) :
    fieldDifferential x.val (ambientField X U (scaledField X U c u)) =
      (halfC * c) • fieldDifferential x.val u := by
  let p := chartAt X.model x.val x.val
  have germ : representative x.val (ambientField X U (scaledField X U c u))
      =ᶠ[𝓝 p] (fun z => (halfC * c) • representative x.val u z) := by
    filter_upwards [nearChart (E := X.model) U hU x] with z hz
    let y : U := ⟨(chartAt X.model x.val).symm z, hz⟩
    change tangentChartLinear (E := X.model) x.val y.val
      (ambientField X U (scaledField X U c u) y.val) =
      (halfC * c) • tangentChartLinear (E := X.model) x.val y.val (u y.val)
    rw [scaled_value X U u c y, map_smul]
  have hd : DifferentiableAt ℝ (representative x.val u) p :=
    (hu x.val x.property).differentiableAt (by simp)
  unfold fieldDifferential
  rw [germ.fderiv_eq]
  exact (hd.hasFDerivAt.const_smul (halfC * c)).fderiv

variable [IsManifold 𝓘(ℂ, X.model) ∞ X.carrier]

private lemma realBracket_eq (a b : RealFieldOn X U) (x : U) :
    realBracket X U a b x =
      fieldDifferential x.val (ambientField X U b) (ambientField X U a x.val) -
      fieldDifferential x.val (ambientField X U a) (ambientField X U b x.val) :=
  manifoldFormula x.val (ambientField X U a) (ambientField X U b)

private lemma realBracket_swap (a b : RealFieldOn X U) (x : U) :
    realBracket X U a b x = -realBracket X U b a x := by
  rw [realBracket_eq, realBracket_eq, neg_sub]

private lemma reverse_zero (A B : ComplexFieldOn X U) (x : U)
    (h : complexBracket X U A B x = 0) : complexBracket X U B A x = 0 := by
  have hr : realBracket X U A.1 B.1 x - realBracket X U A.2 B.2 x = 0 :=
    congrArg Prod.fst h
  have hi : realBracket X U A.1 B.2 x + realBracket X U A.2 B.1 x = 0 :=
    congrArg Prod.snd h
  apply Prod.ext
  · change realBracket X U B.1 A.1 x - realBracket X U B.2 A.2 x = 0
    rw [sub_eq_zero] at hr
    rw [realBracket_swap X U B.1 A.1 x, realBracket_swap X U B.2 A.2 x,
      hr, sub_self]
  · change realBracket X U B.1 A.2 x + realBracket X U B.2 A.1 x = 0
    calc
      _ = -(realBracket X U A.1 B.2 x + realBracket X U A.2 B.1 x) := by
        rw [realBracket_swap X U B.1 A.2 x, realBracket_swap X U B.2 A.1 x]
        abel
      _ = 0 := by rw [hi, neg_zero]

private lemma bracket_piece (hU : IsOpen U) (u v : X.carrier → X.model)
    (hu : SmoothOneZeroOn U u) (hv : SmoothOneZeroOn U v) (x : U) (c d : ℂ) :
    realBracket X U (scaledField X U c u) (scaledField X U d v) x =
      (halfC * halfC) •
        (d • fieldDifferential x.val v (c • u x.val) -
         c • fieldDifferential x.val u (d • v x.val)) := by
  have scale (L : X.model →L[ℝ] X.model) (z : X.model) (a b : ℂ) :
      ((halfC * b) • L) ((halfC * a) • z) =
        (halfC * halfC) • (b • L (a • z)) := by
    have hhalf (w : X.model) : L (halfC • w) = halfC • L w := by
      have he : halfC = (↑((2 : ℝ)⁻¹) : ℂ) := by simp [halfC]
      rw [he, cast_smul, L.map_smul, cast_smul]
    change (halfC * b) • L ((halfC * a) • z) = _
    rw [mul_smul halfC a z, hhalf, smul_smul, smul_smul,
      mul_right_comm halfC b halfC]
  rw [realBracket_eq, scaled_value X U u c x, scaled_value X U v d x,
    scaled_differential X U hU v hv d x, scaled_differential X U hU u hu c x,
    scale, scale, smul_sub]

/- In the splitting E × Conj E the mixed bracket has components
∂bar(v)(u) and the negative conjugate of ∂bar(u)(v). This calculation
also gives the two equations obtained by conjugating mixed commutation. -/
private lemma mixed_formula (hU : IsOpen U) (u v : X.carrier → X.model)
    (hu : SmoothOneZeroOn U u) (hv : SmoothOneZeroOn U v) (x : U) :
    let z := typeComponents X x.val
      (complexBracket X U (conjugateField X U (oneZeroField X U u))
        (oneZeroField X U v) x)
    z.1 = halfC • twiceDbar (fieldDifferential x.val v) (u x.val) ∧
      ofConj z.2 = -(halfC • twiceDbar (fieldDifferential x.val u) (v x.val)) := by
  let dv := twiceDbar (fieldDifferential x.val v) (u x.val)
  let du := twiceDbar (fieldDifferential x.val u) (v x.val)
  let r := realBracket X U (scaledField X U 1 u) (scaledField X U 1 v) x -
    realBracket X U (scaledField X U I u) (scaledField X U (-I) v) x
  let s := realBracket X U (scaledField X U 1 u) (scaledField X U (-I) v) x +
    realBracket X U (scaledField X U I u) (scaledField X U 1 v) x
  have hr : r = (halfC * halfC) • (dv - du) := by
    dsimp only [r]
    rw [bracket_piece X U hU u v hu hv x 1 1,
      bracket_piece X U hU u v hu hv x I (-I), ← smul_sub]
    refine congrArg (fun w : X.model => (halfC * halfC) • w) ?_
    simp only [dv, du, twiceDbar, one_smul, neg_smul, map_neg, smul_neg]
    abel
  have hs : I • s = (halfC * halfC) • (dv + du) := by
    dsimp only [s]
    rw [bracket_piece X U hU u v hu hv x 1 (-I),
      bracket_piece X U hU u v hu hv x I 1, ← smul_add,
      smul_comm I (halfC * halfC)]
    refine congrArg (fun w : X.model => (halfC * halfC) • w) ?_
    simp only [dv, du, twiceDbar, one_smul, neg_smul, map_neg, smul_neg,
      smul_add, smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_one_smul, neg_neg]
    abel
  have twice (w : X.model) : (halfC * halfC) • (w + w) = halfC • w := by
    have h2 : halfC * 2 = 1 := by norm_num [halfC]
    rw [← two_smul ℂ, smul_smul, mul_assoc, h2, mul_one]
  rw [conjugate_pair X U u]
  change r + I • s = halfC • dv ∧ r - I • s = -(halfC • du)
  constructor
  · rw [hr, hs, ← smul_add, show (dv - du) + (dv + du) = dv + dv by abel, twice]
  · rw [hr, hs, ← smul_sub, show (dv - du) - (dv + du) = -(du + du) by abel,
      smul_neg, twice]

private lemma frameEquations (hU : IsOpen U) (u v : X.carrier → X.model)
    (hu : SmoothOneZeroOn U u) (hv : SmoothOneZeroOn U v) (x : U)
    (h : complexBracket X U (oneZeroField X U u)
      (conjugateField X U (oneZeroField X U v)) x = 0) :
    twiceDbar (fieldDifferential x.val u) (v x.val) = 0 ∧
    twiceDbar (fieldDifferential x.val v) (u x.val) = 0 := by
  have hz := reverse_zero X U (oneZeroField X U u)
    (conjugateField X U (oneZeroField X U v)) x h
  obtain ⟨h₁, h₂⟩ := mixed_formula X U hU v u hv hu x
  have zr : (typeComponents X x.val 0).1 = 0 := by
    change (0 : X.model) + I • (0 : X.model) = 0
    simp
  have zi : ofConj (typeComponents X x.val 0).2 = 0 := by
    change (0 : X.model) - I • (0 : X.model) = 0
    simp
  rw [hz, zr] at h₁
  rw [hz, zi] at h₂
  have hn : halfC ≠ 0 := by norm_num [halfC]
  exact ⟨(smul_eq_zero.mp h₁.symm).resolve_left hn,
    (smul_eq_zero.mp (neg_eq_zero.mp h₂.symm)).resolve_left hn⟩

end ComplexFields

section Fibration

variable (X S : ComplexManifold)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local instance fiberReal : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F

variable [FiniteDimensional ℝ F]

private lemma positiveNondegenerate (f : X.carrier → S.carrier) (x : X.carrier)
    (formAt : Form X.model)
    (positive : ∀ u : X.model,
      realProjection (E := X.model) (B := S.model) f x u = 0 →
      u ≠ 0 → 0 < formAt u (I • u)) :
    VerticallyNondegenerate (realProjection (E := X.model) (B := S.model) f x) formAt := by
  intro u hu hz
  by_contra hn
  have hi : realProjection (E := X.model) (B := S.model) f x (I • u) =
      I • realProjection (E := X.model) (B := S.model) f x u :=
    (mfderiv 𝓘(ℂ, X.model) 𝓘(ℂ, S.model) f x).map_smul I u
  have hv : realProjection (E := X.model) (B := S.model) f x (I • u) = 0 := by
    rw [hi, hu, smul_zero]
  exact (ne_of_gt (positive u hu hn)) (hz _ hv)

/-- Projection of a (1,0) vector to the vertical summand along the actual
complex orthogonal lift of the fibration. -/
def verticalComponent {f : X.carrier → S.carrier} {x : X.carrier}
    (a : TangentSequence.AdaptedChart (E := X.model) (B := S.model) f F)
    (ha : x ∈ a.chart.source) (formAt : Form X.model)
    (positive : ∀ u : X.model,
      realProjection (E := X.model) (B := S.model) f x u = 0 →
      u ≠ 0 → 0 < formAt u (I • u))
    (type11 : ∀ u v : X.model, formAt (I • u) (I • v) = formAt u v)
    (v : X.model) : X.model :=
  let P : X.model →ₗ[ℂ] S.model :=
    TangentSequence.projection (E := X.model) (B := S.model) f x
  let L : S.model →ₗ[ℂ] X.model :=
    (nativeComplexHorizontalLift a ha formAt
      (positiveNondegenerate X S f x formAt positive) type11).val
  v - L (P v)

private lemma verticalComponent_horizontal {f : X.carrier → S.carrier} {x : X.carrier}
    (a : TangentSequence.AdaptedChart (E := X.model) (B := S.model) f F)
    (ha : x ∈ a.chart.source) (formAt : Form X.model)
    (positive : ∀ u : X.model,
      realProjection (E := X.model) (B := S.model) f x u = 0 →
      u ≠ 0 → 0 < formAt u (I • u))
    (type11 : ∀ u v : X.model, formAt (I • u) (I • v) = formAt u v) (v : X.model)
    (hv : v ∈ kahlerHorizontalSpace a ha formAt positive type11) :
    verticalComponent X S a ha formAt positive type11 v = 0 := by
  let L := nativeComplexHorizontalLift a ha formAt
    (positiveNondegenerate X S f x formAt positive) type11
  let i : S.model →ₗ[ℂ] X.model := L.val
  let P : X.model →ₗ[ℂ] S.model :=
    TangentSequence.projection (E := X.model) (B := S.model) f x
  have hr : v ∈ LinearMap.range i := hv
  obtain ⟨b, rfl⟩ := hr
  change i b - i (P (i b)) = 0
  have hb : P (i b) = b := by
    first
    | exact L.property b
    | exact LinearMap.congr_fun L.property b
    | exact congrArg (fun T : S.model →ₗ[ℂ] S.model => T b) L.property
    | exact congrFun L.property b
  rw [hb, sub_self]

/-- The mixed-bracket step of Example 4.16. The first block of the frame
spans the vertical tangent kernel and the second spans the Kähler horizontal
space. Membership of the two type components expresses membership in
H ⊕ conjugate(E). The last equality evaluates the vertical projection. -/
theorem mixedBracketVanishing
    [FiniteDimensional ℝ X.model] [FiniteDimensional ℂ S.model]
    [IsManifold 𝓘(ℂ, X.model) ∞ X.carrier]
    [IsManifold 𝓘(ℂ, S.model) ∞ S.carrier]
    {m n : ℕ} (hm : Module.finrank ℂ F = m) (hn : Module.finrank ℂ S.model = n)
    (f : X.carrier → S.carrier)
    (a : X.carrier → TangentSequence.AdaptedChart
      (E := X.model) (B := S.model) f F)
    (ha : ∀ x, x ∈ (a x).chart.source)
    (formX : X.carrier → Form X.model) (formS : S.carrier → Form S.model)
    (hω : SmoothClosedOneOneInCharts formX)
    (positive : ∀ (x : X.carrier) (u : X.model),
      realProjection (E := X.model) (B := S.model) f x u = 0 →
      u ≠ 0 → 0 < formX x u (I • u))
    (U : Set X.carrier) (hU : IsOpen U)
    (V : (Fin m ⊕ Fin n) → X.carrier → X.model)
    (hV : ∀ i, SmoothOneZeroOn U (V i))
    (g : X.carrier → Conj X.model →ₗ[ℂ] X.model →ₗ[ℂ] ℂ)
    (hunit : ∀ x ∈ U, ∀ i j,
      g x (toConj (V i x)) (V j x) = if i = j then 1 else 0)
    (hvertical : ∀ x ∈ U,
      Submodule.span ℂ (Set.range (fun j : Fin m => V (Sum.inl j) x)) =
        (TangentSequence.Vertical (E := X.model) (B := S.model) f x :
          Submodule ℂ X.model))
    (hhorizontal : ∀ x ∈ U,
      Submodule.span ℂ (Set.range (fun k : Fin n => V (Sum.inr k) x)) =
        kahlerHorizontalSpace (a x) (ha x) (formX x) (positive x) (hω.1 x))
    (_hcomm : ∀ (j : Fin m) (i : Fin m ⊕ Fin n) (x : U),
      complexBracket X U (oneZeroField X U (V (Sum.inl j)))
        (oneZeroField X U (V i)) x = 0)
    (hmixed : ∀ (j : Fin m) (i : Fin m ⊕ Fin n) (x : U),
      complexBracket X U (oneZeroField X U (V (Sum.inl j)))
        (conjugateField X U (oneZeroField X U (V i))) x = 0)
    (A : X.carrier → Conj X.model) (W : X.carrier → X.model)
    (hsA : SmoothOneZeroOn U (fun x => ofConj (A x)))
    (hsW : SmoothOneZeroOn U W)
    (hA : ∀ x ∈ U, ofConj (A x) ∈
      (TangentSequence.Vertical (E := X.model) (B := S.model) f x :
        Submodule ℂ X.model))
    (hW : ∀ x ∈ U, W x ∈
      kahlerHorizontalSpace (a x) (ha x) (formX x) (positive x) (hω.1 x)) :
    ∀ x : U,
      let z := typeComponents X x.val
        (complexBracket X U
          (conjugateField X U (oneZeroField X U (fun y => ofConj (A y))))
          (oneZeroField X U W) x)
      z.1 ∈ kahlerHorizontalSpace (a x.val) (ha x.val) (formX x.val)
        (positive x.val) (hω.1 x.val) ∧
      ofConj z.2 ∈ (TangentSequence.Vertical (E := X.model) (B := S.model)
        f x.val : Submodule ℂ X.model) ∧
      verticalComponent X S (a x.val) (ha x.val) (formX x.val)
        (positive x.val) (hω.1 x.val) z.1 = 0 := by
  obtain ⟨⟨c, hc, _⟩, ⟨b, hb, _⟩⟩ :=
    smoothAdaptedFrameCoefficients hm hn f a ha formX formS hω positive U hU
      V hV g hunit hvertical hhorizontal A W hsA hsW hA hW
  let u : X.carrier → X.model := fun y => ofConj (A y)
  let v (j : Fin m) := V (Sum.inl j)
  let w (k : Fin n) := V (Sum.inr k)
  let d (j : Fin m) (y : U) := starRingEnd ℂ (c j y)
  have hd (j : Fin m) : SmoothFrameScalar X.model U (d j) :=
    conjugatedScalar (E := X.model) (hc.1 j)
  have hexp (y : U) : u y.val = ∑ j, d j y • v j y.val := hc.2 y
  intro x
  let K : Submodule ℂ X.model :=
    TangentSequence.Vertical (E := X.model) (B := S.model) f x.val
  let H := kahlerHorizontalSpace (a x.val) (ha x.val) (formX x.val)
    (positive x.val) (hω.1 x.val)
  have hK : Submodule.span ℂ (Set.range (fun j => v j x.val)) = K :=
    hvertical x.val x.property
  have hH : Submodule.span ℂ (Set.range (fun k => w k x.val)) = H :=
    hhorizontal x.val x.property
  have hvK (j : Fin m) : v j x.val ∈ K := by
    rw [← hK]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hwH (k : Fin n) : w k x.val ∈ H := by
    rw [← hH]
    exact Submodule.subset_span ⟨k, rfl⟩
  have huK : u x.val ∈ Submodule.span ℂ (Set.range (fun j => v j x.val)) := by
    rw [hK]
    exact hA x.val x.property
  have hWH : W x.val ∈ Submodule.span ℂ (Set.range (fun k => w k x.val)) := by
    rw [hH]
    exact hW x.val x.property
  have hz (j : Fin m) (k : Fin n) :
      twiceDbar (fieldDifferential x.val (v j)) (w k x.val) = 0 ∧
      twiceDbar (fieldDifferential x.val (w k)) (v j x.val) = 0 :=
    frameEquations X U hU (v j) (w k) (hV (Sum.inl j)) (hV (Sum.inr k)) x
      (hmixed j (Sum.inr k) x)
  have hfirst : twiceDbar (fieldDifferential x.val W) (u x.val) ∈ H := by
    refine coefficientRule hU x w (fun k => hV (Sum.inr k)) W b hb.1 hb.2
      H hwH (u x.val) ?_
    intro k
    exact vanishOnSpan (fun j => v j x.val) (fieldDifferential x.val (w k))
      huK (fun j => (hz j k).2)
  have hsecond : twiceDbar (fieldDifferential x.val u) (W x.val) ∈ K := by
    refine coefficientRule hU x v (fun j => hV (Sum.inl j)) u d hd hexp
      K hvK (W x.val) ?_
    intro j
    exact vanishOnSpan (fun k => w k x.val) (fieldDifferential x.val (v j))
      hWH (fun k => (hz j k).1)
  let z := typeComponents X x.val
    (complexBracket X U (conjugateField X U (oneZeroField X U u))
      (oneZeroField X U W) x)
  have hzcomp : z.1 = halfC • twiceDbar (fieldDifferential x.val W) (u x.val) ∧
      ofConj z.2 = -(halfC • twiceDbar (fieldDifferential x.val u) (W x.val)) :=
    mixed_formula X U hU u W hsA hsW x
  have hzh : z.1 ∈ H := by
    rw [hzcomp.1]
    exact H.smul_mem _ hfirst
  have hzk : ofConj z.2 ∈ K := by
    rw [hzcomp.2]
    exact K.neg_mem (K.smul_mem _ hsecond)
  exact ⟨hzh, hzk, verticalComponent_horizontal X S (a x.val) (ha x.val)
    (formX x.val) (positive x.val) (hω.1 x.val) z.1 hzh⟩

end Fibration

end ComplexFiberBundle.Geometry.KahlerFibrations.CommutingFrame

end
