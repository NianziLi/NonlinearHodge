import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothKillingDecomposition
import ComplexFiberBundle.Geometry.ChernConnections.ChernUnitaryChart
import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryProduct
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, Proposition 4.10, local calculation at
line 1570 and equation eq:kah_al_conn_loc.

We pull the bundle and the operator back by the fixed unitary chart.
The projection is the first projection on the product. The fiber tangent
coordinates are those of Lemma66, with their chart changes given by
vectorIn. All smoothness and preservation assertions are restricted to U.
-/

noncomputable section

open scoped Manifold ContDiff
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open ComplexConnections
open NzLean.VariationNonabelianHodgeStructure.Lemma66

namespace ComplexFiberBundle.Geometry.KahlerFibrations

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y] {n : ℕ}

namespace UnitaryLift

abbrev Base (m : ℕ) := Fin m → ℂ

abbrev Coefficients (m : ℕ) (M V : Type*) := Fin m → Base m → M → V

/-- The prescribed operator in the quotient by conjugate vertical tangents.
Its two subtype conditions are the lifting conditions in the product. -/
abbrev Dbar (m : ℕ) (M V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Base m → M → DolbeaultOperator (LinearMap.fst ℂ (Base m) V)

def axis (j : Fin n) : Base n := Pi.single j 1

def barBlock (D : Dbar n Y E) (s : Base n) (y : Y) :
    Conj (Base n) →ₗ[ℂ] (Base n × E) :=
  (LinearMap.fst ℂ (Base n × E) (Conj (Base n))).comp (D s y).val

def barField (D : Dbar n Y E) (s : Base n) :
    Conj (Base n) →ₗ[ℂ] (Y → E) :=
  LinearMap.pi fun y => (LinearMap.snd ℂ (Base n) E).comp (barBlock D s y)

def barCoeff (D : Dbar n Y E) (j : Fin n) (s : Base n) : Y → E :=
  barField D s (toConj (axis j))

/-- The canonical product operator has zero vertical holomorphic component. -/
theorem barCoeff_sub (D : Dbar n Y E) (j : Fin n) (s : Base n) (y : Y) :
    barCoeff D j s y =
      (((D s y).val - (canonicalDolbeault (LinearMap.fst ℂ (Base n) E)).val)
        (toConj (axis j))).1.2 := by
  change barCoeff D j s y = barCoeff D j s y - (0 : E)
  exact (sub_zero _).symm

/-- The vertical base-type (1,0) correction. -/
def holField (a : Coefficients n Y E) (s : Base n) : Base n →ₗ[ℂ] (Y → E) where
  toFun t := ∑ j : Fin n, t j • a j s
  map_add' t r := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c t := by
    change (∑ j : Fin n, (c * t j) • a j s) =
      c • (∑ j : Fin n, t j • a j s)
    simp only [Finset.smul_sum, mul_smul]

def almost (a : Coefficients n Y E) (s : Base n) (y : Y) :
    Base n →ₗ[ℂ] (Base n × E) :=
  LinearMap.id.prod ((LinearMap.proj y).comp (holField a s))

theorem almost_apply (a : Coefficients n Y E) (s t : Base n) (y : Y) :
    almost a s y t = (t, ∑ j : Fin n, t j • a j s y) := by
  change (t, (∑ j : Fin n, t j • a j s) y) = _
  simp only [Finset.sum_apply, Pi.smul_apply]

/-- The two conjugate blocks of the complexified horizontal lift. -/
def lift10 (D : Dbar n Y E) (a : Coefficients n Y E) (s : Base n) (y : Y) :
    Base n →ₗ[ℂ] SplitComplexification (Base n × E) :=
  let twice : Base n →ₗ[ℂ] Conj (Conj (Base n)) :=
    { toFun := fun t => toConj (toConj t)
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro c t
        rw [toConj_smul, toConj_smul]
        simp }
  (almost a s y).prod ((conjMap (barBlock D s y)).comp twice)

def lift01 (D : Dbar n Y E) (a : Coefficients n Y E) (s : Base n) (y : Y) :
    Conj (Base n) →ₗ[ℂ] SplitComplexification (Base n × E) :=
  (barBlock D s y).prod (conjMap (almost a s y))

/-- The (1,0) component of the vertical part of the real lift. -/
def realVertical (D : Dbar n Y E) (a : Coefficients n Y E) (s t : Base n) : Y → E :=
  fun y => ((lift10 D a s y t).1 + (lift01 D a s y (toConj t)).1).2

/-- Under the convention Re(v) = v + bar(v), the whole real lift is
represented by the pair consisting of a vector and its conjugate. -/
theorem realLift_eq (D : Dbar n Y E) (a : Coefficients n Y E)
    (s t : Base n) (y : Y) :
    lift10 D a s y t + lift01 D a s y (toConj t) =
      ((t, realVertical D a s t y), toConj (t, realVertical D a s t y)) := by
  let P := almost a s y t
  let Q := barBlock D s y (toConj t)
  have hQ : Q.1 = 0 := (D s y).property.1 (toConj t)
  have h : P + Q = (t, realVertical D a s t y) := by
    refine Prod.ext ?_ rfl
    change t + Q.1 = t
    rw [hQ, add_zero]
  change (P + Q, toConj (Q + P)) = _
  rw [add_comm Q P, h]

private theorem expand_conj (t : Base n) :
    toConj t = ∑ j : Fin n, star (t j) • toConj (axis j) := by
  let C : Base n →+ Conj (Base n) :=
    { toFun := fun v => toConj v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have ht : (∑ j : Fin n, t j • axis j) = t := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [axis, smul_eq_mul]
    · intro j _ hj
      simp [axis, Pi.single_apply, hj, Ne.symm hj]
    · simp
  calc
    toConj t = C (∑ j : Fin n, t j • axis j) := congrArg C ht.symm
    _ = ∑ j : Fin n, C (t j • axis j) := map_sum C _ _
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro j _
      change toConj (t j • axis j) = star (t j) • toConj (axis j)
      rw [toConj_smul]
      rfl

theorem realVertical_eq (D : Dbar n Y E) (a : Coefficients n Y E) (s t : Base n) :
    realVertical D a s t =
      ∑ j : Fin n, (t j • a j s + star (t j) • barCoeff D j s) := by
  change (∑ j : Fin n, t j • a j s) + barField D s (toConj t) = _
  rw [expand_conj t, map_sum, ← Finset.sum_add_distrib]
  simp only [map_smul, barCoeff]

theorem realVertical_axis (D : Dbar n Y E) (a : Coefficients n Y E)
    (s : Base n) (j : Fin n) (c : ℂ) :
    realVertical D a s (c • axis j) = c • a j s + star c • barCoeff D j s := by
  rw [realVertical_eq, Finset.sum_eq_single j]
  · simp [axis, smul_eq_mul]
  · intro k _ hk
    simp [axis, Pi.single_apply, hk, Ne.symm hk, smul_eq_mul]
  · simp

private theorem splitScalar {L : Type*} [AddCommGroup L] [Module ℂ L] [Module ℝ L]
    [IsScalarTower ℝ ℂ L] (c : ℂ) (u : L) :
    c • u = c.re • u + c.im • (Complex.I • u) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul]
  exact congrArg₂ HAdd.hAdd (IsScalarTower.algebraMap_smul ℂ c.re u)
    (IsScalarTower.algebraMap_smul ℂ c.im (Complex.I • u))

private theorem combine (c : ℂ) (x y : Y → E) :
    c • x + star c • y = c.re • (x + y) + c.im • (Complex.I • (x - y)) := by
  have h : star c • y = c.re • y + (-c.im) • (Complex.I • y) :=
    splitScalar (star c) y
  rw [splitScalar c x, h]
  simp only [neg_smul, smul_add, smul_sub]
  abel

/-- Evaluation on the real coordinate axes suffices for any real
subspace of fields. The converse uses the full real coordinate expansion. -/
theorem real_mem_iff (K : Submodule ℝ (Y → E)) (D : Dbar n Y E)
    (a : Coefficients n Y E) (s : Base n) :
    (∀ t : Base n, realVertical D a s t ∈ K) ↔
      ∀ j : Fin n, a j s + barCoeff D j s ∈ K ∧
        Complex.I • (a j s - barCoeff D j s) ∈ K := by
  constructor
  · intro h j
    have hx := h ((1 : ℂ) • axis j)
    have hy := h (Complex.I • axis j)
    rw [realVertical_axis] at hx hy
    simp only [star_one, one_smul] at hx
    rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul] at hy
    refine ⟨hx, ?_⟩
    rw [smul_sub, sub_eq_add_neg]
    exact hy
  · intro h t
    rw [realVertical_eq]
    apply K.sum_mem
    intro j _
    rw [combine]
    exact K.add_mem (K.smul_mem _ (h j).1) (K.smul_mem _ (h j).2)

private theorem smooth_scale {S : Set (Base n × E)} {f : Base n × E → E}
    (c : ℂ) (h : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun q => c • f q) S := by
  let L : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hL : ContDiffOn ℝ ∞ (fun x : E => L x) Set.univ := L.contDiff.contDiffOn
  exact hL.comp h (fun _ _ => Set.mem_univ _)

private theorem real_smooth {U : Set (Base n)} (D : Dbar n Y E)
    (a : Coefficients n Y E) (hb : ∀ j, SmoothVerticalFamily U (barCoeff D j))
    (ha : ∀ j, SmoothVerticalFamily U (a j)) (t : Base n) :
    SmoothVerticalFamily U (fun s => realVertical D a s t) := by
  intro c
  let S := U ×ˢ (chartAt E c).target
  let term (j : Fin n) (q : Base n × E) :=
    t j • vectorIn (a j q.1) c q.2 +
      star (t j) • vectorIn (barCoeff D j q.1) c q.2
  have hterm (j : Fin n) : ContDiffOn ℝ ∞ (term j) S := by
    exact (smooth_scale (t j) (ha j c)).add (smooth_scale (star (t j)) (hb j c))
  have hsum (T : Finset (Fin n)) :
      ContDiffOn ℝ ∞ (fun q => ∑ j ∈ T, term j q) S := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffOn_const
    | @insert j T hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih
  apply (hsum Finset.univ).congr
  intro q _
  simp only [realVertical_eq, term, vectorIn, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, map_sum, map_add, map_smul]

/-- The fiber form in the chart at c, with the convention ω(u,w) = g(iu,w). -/
def fiberForm (G : Kahler E Y) (c : Y) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let P : E →L[ℝ] E := (fromChart c z).restrictScalars ℝ
  let g := G.g ((chartAt E c).symm z)
  ((g.comp (P.comp (baseJ (E := E)))).flip.comp P).flip

theorem fiberForm_apply (G : Kahler E Y) (c : Y) (z u w : E) :
    fiberForm G c z u w = fundamentalIn G.g (fun _ => baseJ) c u w z := by
  change G.g ((chartAt E c).symm z) (fromChart c z (Complex.I • u)) (fromChart c z w) =
    G.g ((chartAt E c).symm z) (Complex.I • fromChart c z u) (fromChart c z w)
  rw [map_smul]

/-- In a holomorphic fiber chart, the equation on a vertical input u
for the vanishing Lie derivative of J is dF(iu) = i dF(u). -/
def PreservesComplexAt (f : E → E) (z : E) : Prop :=
  ∀ u : E, fderiv ℝ f z (Complex.I • u) = Complex.I • fderiv ℝ f z u

/-- The actual vertical tensor equations for the product-chart horizontal
field (t,r). The form equation uses the Lie brackets of the lift with
vertical coordinate fields on the whole product. -/
def Preserves (G : Kahler E Y) (r : Base n → Y → E) (t s : Base n) : Prop :=
  ∀ (c : Y) (z : E), z ∈ (chartAt E c).target →
    PreservesComplexAt (vectorIn (r s) c) z ∧
    ∀ u w : E, UnitaryProduct.horizontalLieDerivative (fiberForm G c)
      (fun q : Base n × E => vectorIn (r q.1) c q.2) t (s,z) u w = 0

/-- Local Kähler connection equations for the lift built from a and D.
The quotient equation fixes the induced Dolbeault operator. Smoothness is
checked on the real lifts of base directions in every fiber chart. -/
structure IsAssociatedKahler (G : Kahler E Y) (U : Set (Base n))
    (D : Dbar n Y E) (a : Coefficients n Y E) : Prop where
  projects : ∀ s ∈ U, ∀ (y : Y) (t : Base n),
    projection (LinearMap.fst ℂ (Base n) E) (lift10 D a s y t) = (t, 0)
  projectsBar : ∀ s ∈ U, ∀ (y : Y) (t : Conj (Base n)),
    projection (LinearMap.fst ℂ (Base n) E) (lift01 D a s y t) = (0, t)
  induces : ∀ s ∈ U, ∀ y : Y,
    (quotientProjection (LinearMap.fst ℂ (Base n) E)).comp (lift01 D a s y) =
      (D s y).val
  smooth : ∀ t : Base n, SmoothVerticalFamily U (fun s => realVertical D a s t)
  preserves : ∀ s ∈ U, ∀ t : Base n, Preserves G (fun x => realVertical D a x t) t s

private theorem complex_iff {f : E → E} {z : E} (hd : DifferentiableAt ℝ f z) :
    PreservesComplexAt f z ↔ DifferentiableAt ℂ f z := by
  constructor
  · intro h
    let A := fderiv ℝ f z
    let C : E →L[ℂ] E :=
      { toFun := fun u => A u
        map_add' := fun u v => map_add A u v
        map_smul' := by
          intro c u
          change A (c • u) = c • A u
          rw [splitScalar c u, map_add, map_smul, map_smul, splitScalar c (A u)]
          exact congrArg (fun w : E => c.re • A u + c.im • w) (h u)
        cont := A.continuous }
    have he := hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt
    refine ⟨C, ?_⟩
    exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr he
  · intro h u
    have he := hasFDerivAt_iff_isLittleO_nhds_zero.mp h.hasFDerivAt
    have hr : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z :=
      hasFDerivAt_iff_isLittleO_nhds_zero.mpr he
    rw [hr.fderiv]
    exact map_smul (fderiv ℂ f z) Complex.I u

private theorem sliceDeriv {F : Base n × E → E} {s : Base n} {z : E}
    (hF : DifferentiableAt ℝ F (s,z)) :
    HasFDerivAt (fun x => F (s,x))
      ((fderiv ℝ F (s,z)).comp
        ((0 : E →L[ℝ] Base n).prod (ContinuousLinearMap.id ℝ E))) z := by
  have hc : HasFDerivAt (fun _ : E => s) (0 : E →L[ℝ] Base n) z := by
    apply hasFDerivAt_const
  have hi : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℝ E) z := by
    apply hasFDerivAt_id
  exact hF.hasFDerivAt.comp z (hc.prodMk hi)

/-- The product form has no base derivative. Each bracket with a vertical
coordinate field contributes the negative vertical derivative of F. -/
private theorem lie_on_slice {F : Base n × E → E} {s : Base n} {z : E}
    {formAt : E → E →L[ℝ] E →L[ℝ] ℝ} (t : Base n) (u w : E)
    (hF : DifferentiableAt ℝ F (s,z))
    (hω : DifferentiableAt ℝ (fun x => formAt x u w) z) :
    UnitaryProduct.horizontalLieDerivative formAt F t (s,z) u w =
      fderiv ℝ (fun x => formAt x u w) z (F (s,z)) +
      formAt z (fderiv ℝ (fun x => F (s,x)) z u) w +
      formAt z u (fderiv ℝ (fun x => F (s,x)) z w) := by
  let H : Base n × E → Base n × E := fun q => (t, F q)
  let C (v : E) : Base n × E → Base n × E := fun _ => (0, v)
  have hH : fderiv ℝ H (s,z) =
      (0 : (Base n × E) →L[ℝ] Base n).prod (fderiv ℝ F (s,z)) := by
    have hc : HasFDerivAt (fun _ : Base n × E => t)
        (0 : (Base n × E) →L[ℝ] Base n) (s,z) := by
      apply hasFDerivAt_const
    exact (hc.prodMk hF.hasFDerivAt).fderiv
  have bracket (v : E) :
      (fderiv ℝ (C v) (s,z) (H (s,z)) - fderiv ℝ H (s,z) (0,v)).2 =
        -(fderiv ℝ (fun x => F (s,x)) z v) := by
    have hc : HasFDerivAt (C v)
        (0 : (Base n × E) →L[ℝ] (Base n × E)) (s,z) := by
      unfold C
      apply hasFDerivAt_const
    rw [hc.fderiv, hH, (sliceDeriv hF).fderiv]
    exact zero_sub (fderiv ℝ F (s,z) (0,v))
  have hread : fderiv ℝ (fun q : Base n × E => formAt q.2 u w) (s,z) (H (s,z)) =
      fderiv ℝ (fun x => formAt x u w) z (F (s,z)) := by
    have hp : HasFDerivAt (fun q : Base n × E => q.2)
        (ContinuousLinearMap.snd ℝ (Base n) E) (s,z) :=
      (ContinuousLinearMap.snd ℝ (Base n) E).hasFDerivAt
    exact congrArg (fun L : (Base n × E) →L[ℝ] ℝ => L (H (s,z)))
      (hω.hasFDerivAt.comp (s,z) hp).fderiv
  change fderiv ℝ (fun q : Base n × E => formAt q.2 u w) (s,z) (H (s,z)) -
      formAt z (fderiv ℝ (C u) (s,z) (H (s,z)) - fderiv ℝ H (s,z) (0,u)).2 w -
      formAt z u (fderiv ℝ (C w) (s,z) (H (s,z)) - fderiv ℝ H (s,z) (0,w)).2 = _
  rw [hread, bracket u, bracket w]
  simp only [map_neg, ContinuousLinearMap.neg_apply, sub_neg_eq_add]

/-- For a smooth family, preserving J and ω is equivalent to being a
holomorphic Killing field on the fiber. The identity for the form below
is the metric Lie derivative evaluated at (iu,w). -/
theorem preserves_iff (G : Kahler E Y) {U : Set (Base n)} (hU : IsOpen U)
    {r : Base n → Y → E} (hr : SmoothVerticalFamily U r)
    (t : Base n) {s : Base n} (hs : s ∈ U) :
    Preserves G r t s ↔ r s ∈ kahlerKillingFields G := by
  have diff (c : Y) (z : E) (hz : z ∈ (chartAt E c).target) :
      DifferentiableAt ℝ (fun q : Base n × E => vectorIn (r q.1) c q.2) (s,z) := by
    have hp : (s,z) ∈ U ×ˢ (chartAt E c).target := ⟨hs,hz⟩
    exact ((hr c).contDiffAt ((hU.prod (chartAt E c).open_target).mem_nhds hp)).differentiableAt
      (by simp)
  have cr (c : Y) (z : E) (hz : z ∈ (chartAt E c).target) :
      PreservesComplexAt (vectorIn (r s) c) z ↔ DifferentiableAt ℂ (vectorIn (r s) c) z :=
    complex_iff (sliceDeriv (diff c z hz)).differentiableAt
  have pairing (c : Y) (z : E) (hz : z ∈ (chartAt E c).target)
      (hJ : PreservesComplexAt (vectorIn (r s) c) z) (u w : E) :
      UnitaryProduct.horizontalLieDerivative (fiberForm G c)
        (fun q : Base n × E => vectorIn (r q.1) c q.2) t (s,z) u w =
        fderiv ℝ (metricIn G.g c (Complex.I • u) w) z (vectorIn (r s) c z) +
        metricIn G.g c (fderiv ℝ (vectorIn (r s) c) z (Complex.I • u)) w z +
        metricIn G.g c (Complex.I • u) (fderiv ℝ (vectorIn (r s) c) z w) z := by
    have hω : DifferentiableAt ℝ (fun x => fiberForm G c x u w) z :=
      ((G.smooth c (Complex.I • u) w).contDiffAt
        ((chartAt E c).open_target.mem_nhds hz)).differentiableAt (by simp)
    rw [hJ u]
    exact lie_on_slice (formAt := fiberForm G c) t u w (diff c z hz) hω
  change Preserves G r t s ↔ HolomorphicField (r s) ∧ Killing G.g (r s)
  constructor
  · intro h
    constructor
    · intro c z hz
      exact ((cr c z hz).mp (h c z hz).1).differentiableWithinAt
    · intro c z hz u w
      have hv := (h c z hz).2 (-(Complex.I • u)) w
      rw [pairing c z hz (h c z hz).1] at hv
      have hinv : Complex.I • (-(Complex.I • u)) = u := by
        rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      rw [hinv] at hv
      exact hv
  · rintro ⟨hh,hk⟩ c z hz
    have hJ := (cr c z hz).mpr
      ((hh c z hz).differentiableAt ((chartAt E c).open_target.mem_nhds hz))
    refine ⟨hJ, ?_⟩
    intro u w
    rw [pairing c z hz hJ]
    exact hk c z hz (Complex.I • u) w

theorem associated_iff (G : Kahler E Y) {U : Set (Base n)} (hU : IsOpen U)
    (D : Dbar n Y E) (hb : ∀ j, SmoothVerticalFamily U (barCoeff D j))
    (a : Coefficients n Y E) (ha : ∀ j, SmoothVerticalFamily U (a j)) :
    IsAssociatedKahler G U D a ↔
      ∀ j : Fin n, ∀ s ∈ U, a j s + barCoeff D j s ∈ kahlerKillingFields G ∧
        Complex.I • (a j s - barCoeff D j s) ∈ kahlerKillingFields G := by
  constructor
  · intro h j s hs
    have hm (t : Base n) : realVertical D a s t ∈ kahlerKillingFields G :=
      (preserves_iff G hU (h.smooth t) t hs).mp (h.preserves s hs t)
    exact (real_mem_iff (kahlerKillingFields G) D a s).mp hm j
  · intro h
    have hsm := real_smooth D a hb ha
    refine ⟨?_, ?_, ?_, hsm, ?_⟩
    · intro s _ y t
      refine Prod.ext rfl ?_
      exact congrArg (fun v : Base n => toConj v) ((D s y).property.1 (toConj t))
    · intro s _ y t
      exact Prod.ext ((D s y).property.1 t) rfl
    · intro s _ y
      apply LinearMap.ext
      intro t
      exact Prod.ext rfl ((D s y).property.2 t).symm
    · intro s hs t
      apply (preserves_iff G hU (hsm t) t hs).mpr
      exact (real_mem_iff (kahlerKillingFields G) D a s).mpr (fun j => h j s hs) t

/-- The two real tests give a presentation of 2b in the real-linear
range defining the complex span. No directness of the sum is needed. -/
theorem span_of_tests (K : Submodule ℝ (Y → E)) {a b : Y → E}
    (hx : a + b ∈ K) (hy : Complex.I • (a - b) ∈ K) :
    b ∈ ChernConnection.ComplexSpan K := by
  have h₂ : (2 : ℝ) • b ∈ ChernConnection.ComplexSpan K := by
    refine ⟨(⟨a + b, hx⟩, ⟨Complex.I • (a - b), hy⟩), ?_⟩
    change a + b + Complex.I • (Complex.I • (a - b)) = (2 : ℝ) • b
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, two_smul]
    abel
  have h := (ChernConnection.ComplexSpan K).smul_mem ((2 : ℝ)⁻¹) h₂
  rw [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] at h
  exact h

/-- The local construction a = v - iw from the smooth decomposition
b = v + iw. Its real coordinate fields are twice v and twice w. -/
theorem smoothPartner (G : Kahler E Y) {U : Set (Base n)} (hU : IsOpen U)
    (b : Base n → Y → E) (hb : SmoothVerticalFamily U b)
    (hm : ∀ s ∈ U, b s ∈ ChernConnection.ComplexSpan (kahlerKillingFields G)) :
    ∃ a : Base n → Y → E, SmoothVerticalFamily U a ∧
      ∀ s ∈ U, a s + b s ∈ kahlerKillingFields G ∧
        Complex.I • (a s - b s) ∈ kahlerKillingFields G := by
  obtain ⟨v,w,hv,hw,hvw⟩ := smoothKillingDecomposition G hU b hb hm
  refine ⟨fun s => v s - Complex.I • w s, ?_, ?_⟩
  · intro c
    apply ((hv c).sub (smooth_scale Complex.I (hw c))).congr
    intro q _
    simp only [vectorIn, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
  · intro s hs
    obtain ⟨hv₀,hw₀,he⟩ := hvw s hs
    have hvs : v s ∈ kahlerKillingFields G := hv₀
    have hws : w s ∈ kahlerKillingFields G := hw₀
    have hb₀ : b s = v s + Complex.I • w s := funext he
    have hx : v s - Complex.I • w s + b s = v s + v s := by
      rw [hb₀]
      abel
    have hy : Complex.I • (v s - Complex.I • w s - b s) = w s + w s := by
      rw [hb₀]
      simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    change v s - Complex.I • w s + b s ∈ kahlerKillingFields G ∧
      Complex.I • (v s - Complex.I • w s - b s) ∈ kahlerKillingFields G
    rw [hx, hy]
    exact ⟨(kahlerKillingFields G).add_mem hvs hvs,
      (kahlerKillingFields G).add_mem hws hws⟩

end UnitaryLift

open UnitaryLift

/-- The unitary-chart criterion and existence assertion of the local step
of Proposition 4.10. The second equivalence includes recovery of the
complexified coefficients from any associated Kähler lift in this chart. -/
theorem unitaryChartKahlerCriterion (G : Kahler E Y) {U : Set (Base n)}
    (hU : IsOpen U) (D : Dbar n Y E)
    (hb : ∀ j : Fin n, SmoothVerticalFamily U (barCoeff D j)) :
    (∀ a : Coefficients n Y E, (∀ j, SmoothVerticalFamily U (a j)) →
      (IsAssociatedKahler G U D a ↔
        ∀ j : Fin n, ∀ s ∈ U,
          a j s + barCoeff D j s ∈ kahlerKillingFields G ∧
          Complex.I • (a j s - barCoeff D j s) ∈ kahlerKillingFields G)) ∧
    ((∃ a : Coefficients n Y E, (∀ j, SmoothVerticalFamily U (a j)) ∧
        IsAssociatedKahler G U D a) ↔
      ∀ j : Fin n, ∀ s ∈ U,
        barCoeff D j s ∈ ChernConnection.ComplexSpan (kahlerKillingFields G)) := by
  have criterion := associated_iff G hU D hb
  refine ⟨criterion, ?_⟩
  constructor
  · rintro ⟨a,ha,hK⟩ j s hs
    have ht := (criterion a ha).mp hK j s hs
    exact span_of_tests (kahlerKillingFields G) ht.1 ht.2
  · intro hm
    have sol (j : Fin n) := smoothPartner G hU (barCoeff D j) (hb j) (hm j)
    let a : Coefficients n Y E := fun j => Classical.choose (sol j)
    have ha : ∀ j, SmoothVerticalFamily U (a j) :=
      fun j => (Classical.choose_spec (sol j)).1
    refine ⟨a, ha, (criterion a ha).mpr ?_⟩
    exact fun j => (Classical.choose_spec (sol j)).2

end ComplexFiberBundle.Geometry.KahlerFibrations

end
