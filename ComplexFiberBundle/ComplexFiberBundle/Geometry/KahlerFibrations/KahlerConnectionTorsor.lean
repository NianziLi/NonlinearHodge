import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicAffineSpace
import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerMetricLeviCivita
import Mathlib.Algebra.AddTorsor.Defs
import Mathlib.Tactic.Abel

noncomputable section

open Filter
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.AffineRH218
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.KahlerParallel
open scoped Manifold ContDiff Topology

namespace NzLean.RelativelyKahlerFibrations.KahlerAffine49

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe v

/- Li–Sheng, arXiv:2602.13838v3, §4, Lemma 4.9,
   lem:space_Kah_conn, line 1558, and def:Kah_conn.

   We use the differentiable family of complex manifolds from
   NzLean.DifferentialGeometry.Lemma214, lines 509–652. In particular
   the total space is real smooth and the complex structures on the
   fibers may vary. The coordinate and eigenspace lemmas below expose
   the geometry of these imported definitions.

   The metric hypothesis is written using the cyclic derivative of
   the entries g(Iu,v) of the fundamental two-form. The equivalence
   with the input of the imported Koszul construction is proved below.
   Lemma 2.18 supplies the affine calculation for pure relatively
   holomorphic lifts. The imported Killing-pair criterion implements
   Kobayashi, Lemma III.1, on the actual fiber Levi-Civita connection.

   The parent Proposition 4.10 still requires constructing an initial
   connection from unitary charts and constructing suitable charts in
   its complete converse. -/

abbrev MetricTensor (W : Type v) [NormedAddCommGroup W]
    [NormedSpace ℝ W] := W →L[ℝ] W →L[ℝ] ℝ

section LocalCalculation

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [SMulCommClass ℝ ℂ V]

/-- Restriction of the vertical metric to a fixed coordinate fiber. -/
def sliceMetric (g : B × V → MetricTensor V) (s : B) (z : V) :
    MetricTensor V := g (s,z)

/-- The ordinary exterior derivative of ω(u,v) = m(Iu,v), evaluated
on three translation-invariant vector fields in a fiber chart. -/
def fiberExterior (m : V → MetricTensor V) (z a u v : V) : ℝ :=
  fderiv ℝ (fun y => m y (Complex.I • u) v) z a +
  fderiv ℝ (fun y => m y (Complex.I • v) a) z u +
  fderiv ℝ (fun y => m y (Complex.I • a) u) z v

/-- Smooth positive Hermitian metrics with closed fundamental form
in the fiber directions. All differential equations are explicit. -/
structure KahlerOn (g : B × V → MetricTensor V)
    (U : Set (B × V)) : Prop where
  smooth : ∀ p ∈ U, ContDiffAt ℝ ∞ g p
  symmetric : ∀ p ∈ U, ∀ u v : V, g p u v = g p v u
  positive : ∀ p ∈ U, ∀ u : V, u ≠ 0 → 0 < g p u u
  hermitian : ∀ p ∈ U, ∀ u v : V,
    g p (Complex.I • u) (Complex.I • v) = g p u v
  closed : ∀ p ∈ U, ∀ a u v : V,
    fiberExterior (sliceMetric g p.1) p.2 a u v = 0

private lemma twiceI (u : V) : Complex.I • (Complex.I • u) = -u := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private def evalTensor (u v : V) : MetricTensor V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).flip v).comp
    ((ContinuousLinearMap.id ℝ (MetricTensor V)).flip u)

private lemma eval_deriv {m : V → MetricTensor V} {z : V}
    (hm : DifferentiableAt ℝ m z) (u v : V) :
    HasFDerivAt (fun y => m y u v)
      ((evalTensor u v).comp (fderiv ℝ m z)) z :=
  HasFDerivAt.comp (𝕜 := ℝ) (f := m) (g := evalTensor u v) z
    (evalTensor u v).hasFDerivAt hm.hasFDerivAt

private lemma eval_fderiv {m : V → MetricTensor V} {z : V}
    (hm : DifferentiableAt ℝ m z) (a u v : V) :
    fderiv ℝ (fun y => m y u v) z a = fderiv ℝ m z a u v :=
  congrArg (fun L : V →L[ℝ] ℝ => L a) (eval_deriv hm u v).fderiv

/-- Expand the imported exterior derivative on an alternating tensor.
The skew relation also identifies the alternating-sum and cyclic-sum
expressions for this derivative. -/
private lemma exterior_cyclic {w : V → MetricTensor V} {z : V}
    (hw : DifferentiableAt ℝ w z)
    (ha : ∀ᶠ y in 𝓝 z, ∀ u v : V, w y u v = -w y v u)
    (a u v : V) :
    RelativeSymplectic.exterior w z a u v =
      fderiv ℝ w z a u v + fderiv ℝ w z u v a + fderiv ℝ w z v a u := by
  first
  | rfl
  | have skew (d b c : V) :
        fderiv ℝ w z d b c = -fderiv ℝ w z d c b := by
      have e : (fun y => w y b c) =ᶠ[𝓝 z] (fun y => -w y c b) :=
        ha.mono fun y hy => hy b c
      have h := (eval_deriv hw b c).unique
        ((eval_deriv hw c b).neg.congr_of_eventuallyEq e)
      exact congrArg (fun L : V →L[ℝ] ℝ => L d) h
    simp only [RelativeSymplectic.exterior, eval_fderiv hw,
      skew a v u, skew u a v, skew v u a] <;> abel

/-- The coordinate closedness equation is equivalent to the one used
by KahlerMetricAt.ofClosed. Moving J between the two arguments of a
Hermitian metric changes the sign, which cancels in the zero equation. -/
lemma closed_criterion {m : V → MetricTensor V} {z : V}
    (hm : DifferentiableAt ℝ m z)
    (hs : ∀ᶠ y in 𝓝 z, ∀ u v : V, m y u v = m y v u)
    (hj : ∀ᶠ y in 𝓝 z, ∀ u v : V,
      m y (Complex.I • u) (Complex.I • v) = m y u v) :
    (∀ a u v : V, RelativeSymplectic.exterior (kahlerForm m) z a u v = 0) ↔
      ∀ a u v : V, fiberExterior m z a u v = 0 := by
  have ha : ∀ᶠ y in 𝓝 z, ∀ u v : V,
      m y (Complex.I • u) v = -m y (Complex.I • v) u := by
    refine (hs.and hj).mono ?_
    intro y hy u v
    have h := hy.2 (Complex.I • u) v
    rw [twiceI, map_neg] at h
    change -(m y u (Complex.I • v)) = m y (Complex.I • u) v at h
    rw [hy.1 u (Complex.I • v)] at h
    exact h.symm
  have hor : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ y in 𝓝 z, ∀ u v : V,
        kahlerForm m y u v = ε * m y (Complex.I • u) v := by
    first
    | refine ⟨1,Or.inl rfl,?_⟩
      refine hs.mono ?_
      intro y hy u v
      refine Eq.trans ?_ (one_mul (m y (Complex.I • u) v)).symm
      first
      | rfl
      | exact hy v (Complex.I • u)
    | refine ⟨-1,Or.inr rfl,?_⟩
      refine (hs.and ha).mono ?_
      intro y hy u v
      refine Eq.trans ?_ (neg_one_mul (m y (Complex.I • u) v)).symm
      first
      | rfl
      | rw [hy.2 u v, neg_neg] <;> first | rfl | exact hy.1 u (Complex.I • v)
  obtain ⟨ε,hε,hω⟩ := hor
  have hne : ε ≠ 0 := by
    rcases hε with rfl | rfl <;> simp
  let J : V →L[ℝ] V :=
    (Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  let T : MetricTensor V →L[ℝ] MetricTensor V :=
    ε • (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ)).flip J
  have hK : HasFDerivAt (kahlerForm m) (T.comp (fderiv ℝ m z)) z := by
    have h := HasFDerivAt.comp (𝕜 := ℝ) (f := m) (g := T) z
      T.hasFDerivAt hm.hasFDerivAt
    refine h.congr_of_eventuallyEq ?_
    refine hω.mono ?_
    intro y hy
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact hy u v
  have halt : ∀ᶠ y in 𝓝 z, ∀ u v : V,
      kahlerForm m y u v = -kahlerForm m y v u := by
    refine (hω.and ha).mono ?_
    intro y hy u v
    rw [hy.1 u v, hy.1 v u, hy.2 u v, mul_neg]
  have d (a u v : V) : fderiv ℝ (kahlerForm m) z a u v =
      ε * fderiv ℝ (fun y => m y (Complex.I • u) v) z a := by
    rw [hK.fderiv, eval_fderiv hm] <;> rfl
  have e (a u v : V) :
      RelativeSymplectic.exterior (kahlerForm m) z a u v =
        ε * fiberExterior m z a u v := by
    rw [exterior_cyclic hK.differentiableAt halt a u v,
      d a u v, d u v a, d v a u]
    unfold fiberExterior
    rw [mul_add, mul_add]
  constructor
  · intro h a u v
    have h0 := h a u v
    rw [e a u v] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne
  · intro h a u v
    rw [e a u v, h a u v, mul_zero]

private lemma slice_derivative {g : B × V → MetricTensor V}
    {p : B × V} (hg : DifferentiableAt ℝ g p) :
    HasFDerivAt (sliceMetric g p.1)
      ((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ B V)) p.2 := by
  let j : V →L[ℝ] B × V := ContinuousLinearMap.inr ℝ B V
  have hj : HasFDerivAt (fun z : V => (p.1,z)) j p.2 := by
    have hj' : HasFDerivAt (j : V → B × V) j p.2 := j.hasFDerivAt
    have e : (fun z : V => (p.1,z)) =
        (fun z : V => (p.1,(0 : V)) + j z) := by
      funext z
      change (p.1,z) = (p.1 + 0,0 + z)
      rw [add_zero, zero_add]
    rw [e]
    exact hj'.const_add (p.1,(0 : V))
  exact HasFDerivAt.comp (𝕜 := ℝ) (f := fun z : V => (p.1,z))
    (g := g) p.2 hg.hasFDerivAt hj

/-- Relative metric Lie derivative of a projectable field with base
velocity b, vertical value w and vertical differential A. -/
def metricRate (g : B × V → MetricTensor V) (p : B × V)
    (b : B) (w : V) (A : V →L[ℝ] V) (u v : V) : ℝ :=
  fderiv ℝ g p (b,w) u v + g p (A u) v + g p u (A v)

def PreservesAt (g : B × V → MetricTensor V) (p : B × V)
    (b : B) (F : V → V) : Prop :=
  DifferentiableAt ℂ F p.2 ∧
    ∀ u v : V, metricRate g p b (F p.2) (fderiv ℝ F p.2) u v = 0

/-- In an adapted fiber coordinate, preservation of J is complex
linearity of the vertical differential. The second equation is the
relative Lie derivative of the fundamental form ω(u,v) = g(Iu,v). -/
def OmegaAndJAt (g : B × V → MetricTensor V) (p : B × V)
    (b : B) (F : V → V) : Prop :=
  DifferentiableAt ℂ F p.2 ∧
    ∀ u v : V,
      fderiv ℝ g p (b,F p.2) (Complex.I • u) v +
        g p (Complex.I • fderiv ℝ F p.2 u) v +
        g p (Complex.I • u) (fderiv ℝ F p.2 v) = 0

private lemma commutes_I {F : V → V} {z : V}
    (h : DifferentiableAt ℂ F z) (u : V) :
    fderiv ℝ F z (Complex.I • u) = Complex.I • fderiv ℝ F z u := by
  rw [h.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ F z).map_smul Complex.I u

lemma preserves_iff_omega {g : B × V → MetricTensor V}
    {p : B × V} {b : B} {F : V → V} :
    PreservesAt g p b F ↔ OmegaAndJAt g p b F := by
  constructor
  · rintro ⟨h,hM⟩
    refine ⟨h,?_⟩
    intro u v
    rw [← commutes_I h u]
    exact hM (Complex.I • u) v
  · rintro ⟨h,hM⟩
    refine ⟨h,?_⟩
    intro u v
    have h' := hM (-(Complex.I • u)) v
    have hi : Complex.I • (-(Complex.I • u)) = u := by
      rw [smul_neg, twiceI, neg_neg]
    rw [← commutes_I h (-(Complex.I • u)), hi] at h'
    exact h'

private lemma preserves_germ {g : B × V → MetricTensor V}
    {p : B × V} {b : B} {F H : V → V}
    (hF : PreservesAt g p b F) (e : H =ᶠ[𝓝 p.2] F) :
    PreservesAt g p b H := by
  have de : fderiv ℝ H p.2 = fderiv ℝ F p.2 := e.fderiv_eq
  refine ⟨(hF.1.hasFDerivAt.congr_of_eventuallyEq e).differentiableAt,?_⟩
  intro u v
  rw [e.eq_of_nhds, de]
  exact hF.2 u v

private lemma rate_add (g : B × V → MetricTensor V) (p : B × V)
    (b : B) (w t : V) (A C : V →L[ℝ] V) (u v : V) :
    metricRate g p b (w + t) (A + C) u v =
      metricRate g p b w A u v + metricRate g p 0 t C u v := by
  have pair : (b,w + t) = (b,w) + ((0 : B),t) :=
    Prod.ext (add_zero b).symm rfl
  simp only [metricRate, pair, map_add, ContinuousLinearMap.add_apply]
  abel

private lemma preserves_add {g : B × V → MetricTensor V}
    {p : B × V} {b : B} {F T : V → V}
    (hF : PreservesAt g p b F) (hT : PreservesAt g p 0 T) :
    PreservesAt g p b (F + T) := by
  have hF' : DifferentiableAt ℝ F p.2 := hF.1.restrictScalars ℝ
  have hT' : DifferentiableAt ℝ T p.2 := hT.1.restrictScalars ℝ
  have hd : HasFDerivAt (F + T)
      (fderiv ℝ F p.2 + fderiv ℝ T p.2) p.2 :=
    hF'.hasFDerivAt.add hT'.hasFDerivAt
  refine ⟨hF.1.add hT.1,?_⟩
  intro u v
  change metricRate g p b (F p.2 + T p.2) (fderiv ℝ (F + T) p.2) u v = 0
  rw [hd.fderiv, rate_add, hF.2 u v, hT.2 u v, zero_add]

private lemma preserves_sub {g : B × V → MetricTensor V}
    {p : B × V} {b : B} {F H : V → V}
    (hF : PreservesAt g p b F) (hH : PreservesAt g p b H) :
    PreservesAt g p 0 (F - H) := by
  have hF' : DifferentiableAt ℝ F p.2 := hF.1.restrictScalars ℝ
  have hH' : DifferentiableAt ℝ H p.2 := hH.1.restrictScalars ℝ
  have hd : HasFDerivAt (F - H)
      (fderiv ℝ F p.2 - fderiv ℝ H p.2) p.2 :=
    hF'.hasFDerivAt.sub hH'.hasFDerivAt
  refine ⟨hF.1.sub hH.1,?_⟩
  intro u v
  change metricRate g p 0 (F p.2 - H p.2) (fderiv ℝ (F - H) p.2) u v = 0
  rw [hd.fderiv]
  have e := rate_add g p b (H p.2) (F p.2 - H p.2)
    (fderiv ℝ H p.2) (fderiv ℝ F p.2 - fderiv ℝ H p.2) u v
  rw [show H p.2 + (F p.2 - H p.2) = F p.2 by abel,
    show fderiv ℝ H p.2 + (fderiv ℝ F p.2 - fderiv ℝ H p.2) =
      fderiv ℝ F p.2 by abel,
    hF.2 u v, hH.2 u v, zero_add] at e
  exact e.symm

/-- A parallel field for the fiber Levi-Civita connection.
Differentiability is included because fderiv is total in Mathlib. -/
def ParallelAt {m : V → MetricTensor V} {z : V}
    (K : KahlerMetricAt m z) (F : V → V) : Prop :=
  DifferentiableAt ℝ F z ∧ covariantDerivative K F = 0

private lemma parallel_germ {m : V → MetricTensor V} {z : V}
    {K : KahlerMetricAt m z} {F H : V → V}
    (hF : ParallelAt K F) (e : H =ᶠ[𝓝 z] F) : ParallelAt K H := by
  have de : fderiv ℝ H z = fderiv ℝ F z := e.fderiv_eq
  refine ⟨(hF.1.hasFDerivAt.congr_of_eventuallyEq e).differentiableAt,?_⟩
  unfold covariantDerivative
  rw [de, e.eq_of_nhds]
  exact hF.2

private lemma parallel_zero {m : V → MetricTensor V} {z : V}
    (K : KahlerMetricAt m z) : ParallelAt K 0 := by
  have h : HasFDerivAt (0 : V → V) (0 : V →L[ℝ] V) z :=
    (0 : V →L[ℝ] V).hasFDerivAt
  refine ⟨h.differentiableAt,?_⟩
  unfold covariantDerivative
  rw [h.fderiv]
  change (0 : V →L[ℝ] V) + K.christoffel.flip 0 = 0
  rw [map_zero, zero_add]

private lemma parallel_add {m : V → MetricTensor V} {z : V}
    {K : KahlerMetricAt m z} {F T : V → V}
    (hF : ParallelAt K F) (hT : ParallelAt K T) :
    ParallelAt K (F + T) := by
  have hd : HasFDerivAt (F + T) (fderiv ℝ F z + fderiv ℝ T z) z :=
    hF.1.hasFDerivAt.add hT.1.hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  calc
    covariantDerivative K (F + T) =
        covariantDerivative K F + covariantDerivative K T := by
      unfold covariantDerivative
      rw [hd.fderiv, Pi.add_apply, map_add]
      abel
    _ = 0 := by rw [hF.2, hT.2, zero_add]

/-- At zero base velocity the relative metric Lie derivative is the
fiber metric Lie derivative in the Killing-pair criterion. -/
private lemma vertical_rate {g : B × V → MetricTensor V} {p : B × V}
    (hg : DifferentiableAt ℝ g p)
    (K : KahlerMetricAt (sliceMetric g p.1) p.2)
    (F : V → V) (u v : V) :
    metricRate g p 0 (F p.2) (fderiv ℝ F p.2) u v =
      metricLie (sliceMetric g p.1) F p.2 u v := by
  have ds := slice_derivative hg
  have hc := K.metricCompatible (F p.2) u v
  rw [ds.fderiv, K.torsionFree (F p.2) u,
    K.torsionFree (F p.2) v] at hc
  change fderiv ℝ g p (0,F p.2) u v =
    g p (K.christoffel u (F p.2)) v +
      g p u (K.christoffel v (F p.2)) at hc
  unfold metricRate
  rw [hc, metricLie_eq_covariant K ds.differentiableAt]
  simp only [covariantDerivative, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, map_add, sliceMetric]
  abel

variable [FiniteDimensional ℂ V]

/-- The fiber Levi-Civita coefficients are constructed from the metric
and the explicit exterior derivative equation. -/
def fiberLC {g : B × V → MetricTensor V} {U : Set (B × V)}
    (hg : KahlerOn g U) (ho : IsOpen U) {p : B × V} (hp : p ∈ U) :
    KahlerMetricAt (sliceMetric g p.1) p.2 := by
  letI : FiniteDimensional ℝ V := by
    first
    | infer_instance
    | exact Module.Finite.trans ℂ V
    | exact Module.Finite.trans ℝ ℂ V
    | exact FiniteDimensional.trans ℝ ℂ V
  have dg : DifferentiableAt ℝ g p :=
    (hg.smooth p hp).differentiableAt (by simp)
  have hs : Continuous (fun z : V => (p.1,z)) :=
    continuous_const.prodMk continuous_id
  have op : IsOpen {z : V | (p.1,z) ∈ U} := ho.preimage hs
  have he : ∀ᶠ z in 𝓝 p.2, (p.1,z) ∈ U :=
    op.mem_nhds (show p.2 ∈ {z : V | (p.1,z) ∈ U} from hp)
  have hd := (slice_derivative dg).differentiableAt
  have hsym : ∀ᶠ z in 𝓝 p.2, ∀ u v : V,
      sliceMetric g p.1 z u v = sliceMetric g p.1 z v u :=
    he.mono fun z hz => hg.symmetric (p.1,z) hz
  have hI : ∀ᶠ z in 𝓝 p.2, ∀ u v : V,
      sliceMetric g p.1 z (Complex.I • u) (Complex.I • v) =
        sliceMetric g p.1 z u v :=
    he.mono fun z hz => hg.hermitian (p.1,z) hz
  exact KahlerMetricAt.ofClosed (g := sliceMetric g p.1) (p := p.2)
    hd hsym hI (hg.positive p hp)
    ((closed_criterion hd hsym hI).mpr (hg.closed p hp))

/-- Apply Kobayashi's criterion to the differences of real horizontal
lifts over a velocity and its J transform. -/
private lemma parallel_of_pair {g : B × V → MetricTensor V}
    {U : Set (B × V)} (hg : KahlerOn g U) (ho : IsOpen U)
    {p : B × V} (hp : p ∈ U) {T R : V → V}
    (hr : ∀ z : V, R z = Complex.I • T z)
    (hT : PreservesAt g p 0 T) (hR : PreservesAt g p 0 R) :
    ParallelAt (fiberLC hg ho hp) T := by
  let K := fiberLC hg ho hp
  have dg : DifferentiableAt ℝ g p :=
    (hg.smooth p hp).differentiableAt (by simp)
  have dt : DifferentiableAt ℝ T p.2 := hT.1.restrictScalars ℝ
  refine ⟨dt,?_⟩
  apply (parallel_iff_holomorphic_killing_pair K
    (slice_derivative dg).differentiableAt dt).mpr
  refine ⟨hT.1,?_⟩
  intro u v
  have kT := (vertical_rate dg K T u v).symm.trans (hT.2 u v)
  have kR := (vertical_rate dg K R u v).symm.trans (hR.2 u v)
  have er : R = (fun z : V => Complex.I • T z) := funext hr
  rw [er] at kR
  exact ⟨kT,kR⟩

private lemma preserves_of_parallel {g : B × V → MetricTensor V}
    {U : Set (B × V)} (hg : KahlerOn g U) (ho : IsOpen U)
    {p : B × V} (hp : p ∈ U) {T : V → V}
    (hT : ParallelAt (fiberLC hg ho hp) T) : PreservesAt g p 0 T := by
  let K := fiberLC hg ho hp
  have dg : DifferentiableAt ℝ g p :=
    (hg.smooth p hp).differentiableAt (by simp)
  have h := (parallel_iff_holomorphic_killing_pair K
    (slice_derivative dg).differentiableAt hT.1).mp hT.2
  refine ⟨h.1,?_⟩
  intro u v
  exact (vertical_rate dg K T u v).trans (h.2 u v).1

/-- The normalization of the complexification used by Lemma 2.14. -/
lemma coordinate_normalization {E : Type v} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] V) (u w : E) :
    readCoord L (vec u w) =
      (2 : ℂ)⁻¹ • (L u + Complex.I • L w) := rfl

/-- Conjugation fixes the real component and negates the imaginary one. -/
lemma conjugation_pair {E : Type v} [AddCommGroup E] [Module ℝ E]
    (u w : E) : barV (vec u w) = vec u (-w) := rfl

private lemma coord_sum {E : Type v} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] V) (z w : CVec E) :
    readCoord L (z + w) = readCoord L z + readCoord L w := by
  simp only [readCoord, vr_add, vi_add, map_add, smul_add]
  abel

private lemma read_I {E : Type v} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] V) (z : CVec E) :
    readCoord L (Complex.I • z) = Complex.I • readCoord L z := by
  have aux (u w : E) : readCoord L (Complex.I • vec u w) =
      Complex.I • readCoord L (vec u w) := by
    rw [(complexificationRules L u w Complex.I (0 : V)).2.1]
    simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul,
      zero_sub, zero_add]
    change (2 : ℂ)⁻¹ • (L (-w) + Complex.I • L u) =
      Complex.I • ((2 : ℂ)⁻¹ • (L u + Complex.I • L w))
    rw [map_neg, smul_comm Complex.I ((2 : ℂ)⁻¹), smul_add Complex.I,
      twiceI, add_comm (-(L w)) (Complex.I • L u)]
  rw [(complexificationRules L 0 0 Complex.I (0 : V)).1 z]
  exact aux _ _

end LocalCalculation

section Bundle

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]

/-- The imported adapted chart lies over the base chart. The vertical
space is the kernel of the real manifold differential, and the fiber
coordinate differential intertwines its complex structure with I.
Equality of first coordinates characterizes the actual fibers. -/
lemma adapted_differentials (c : Coord G) (x : X) (hx : x ∈ c.total.source) :
    (c.total x).1 = c.base (f x) ∧
    proj G x = (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f x).toLinearMap ∧
    baseD c.base (f x) =
      (mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B) c.base (f x)).toLinearMap ∧
    fiberD c.total x =
      (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, V) (fun y => (c.total y).2) x).toLinearMap ∧
    (∀ k : (proj G x).ker,
      fiberD c.total x (G.J x k).val = Complex.I • fiberD c.total x k.val) ∧
    ∀ y ∈ c.total.source, (c.total y).1 = (c.total x).1 ↔ f y = f x := by
  refine ⟨c.projection x hx,rfl,rfl,rfl,c.fiber_holomorphic x hx,?_⟩
  intro y hy
  rw [c.projection y hy, c.projection x hx]
  constructor
  · intro e
    exact (c.base.left_inv (c.lies_over y hy)).symm.trans
      ((congrArg (fun w : B => c.base.symm w) e).trans
        (c.base.left_inv (c.lies_over x hx)))
  · intro e
    rw [e]

/-- Every point of the open coordinate slice has an inverse in the
fiber over the inverse base coordinate. -/
lemma slice_inverse (c : Coord G) {s : B} {z : V}
    (hz : (s,z) ∈ c.total.target) :
    c.total.symm (s,z) ∈ c.total.source ∧
    c.total (c.total.symm (s,z)) = (s,z) ∧
    f (c.total.symm (s,z)) = c.base.symm s := by
  have hx := c.total.map_target hz
  have he := c.total.right_inv hz
  have hb : c.base (f (c.total.symm (s,z))) = s :=
    (c.projection _ hx).symm.trans (congrArg Prod.fst he)
  exact ⟨hx,he,(c.base.left_inv (c.lies_over _ hx)).symm.trans
    (congrArg (fun w : B => c.base.symm w) hb)⟩

/-- The graph used by antiVertical is exactly the negative-I
vertical eigenspace. Its conjugate is exactly the positive-I
vertical eigenspace. The complexified J acts componentwise on the
pair of real vertical tangent vectors. -/
lemma vertical_eigenspaces (x : X) (z : CVec (RealT B V x)) :
    (z ∈ vertical01 G x ↔
      ∃ r w : (proj G x).ker, z = vec r.val w.val ∧
        vec (G.J x r).val (G.J x w).val =
          (-Complex.I) • vec r.val w.val) ∧
    (barV z ∈ vertical01 G x ↔
      ∃ r w : (proj G x).ker, z = vec r.val w.val ∧
        vec (G.J x r).val (G.J x w).val =
          Complex.I • vec r.val w.val) := by
  have rot (r w : RealT B V x) :
      Complex.I • vec r w = vec (-w) r := by
    rw [(complexificationRules (proj G x) r w Complex.I (0 : B)).2.1]
    simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul,
      zero_sub, zero_add, add_zero]
  have nrot (r w : RealT B V x) :
      (-Complex.I) • vec r w = vec w (-r) := by
    rw [neg_smul, rot]
    change vec (-(-w)) (-r) = vec w (-r)
    rw [neg_neg]
  have invpair (r w : RealT B V x) :
      barV (barV (vec r w)) = vec r w := by
    change vec r (-(-w)) = vec r w
    rw [neg_neg]
  have hinv : barV (barV z) = z := by
    rw [(complexificationRules (proj G x) 0 0 Complex.I (0 : B)).1 z]
    exact invpair _ _
  constructor
  · constructor
    · intro hz
      obtain ⟨r,hr⟩ :=
        (mem_antiVertical (proj G x) (G.J x) (G.square x) z).mp hz
      refine ⟨r,G.J x r,hr,?_⟩
      rw [nrot, G.square x r] <;> rfl
    · rintro ⟨r,w,hz,he⟩
      rw [nrot] at he
      have h : G.J x r = w := Subtype.ext (congrArg vr he)
      refine (mem_antiVertical (proj G x) (G.J x) (G.square x) z).mpr ⟨r,?_⟩
      rw [hz,h]
  · constructor
    · intro hz
      obtain ⟨r,hr⟩ :=
        (mem_antiVertical (proj G x) (G.J x) (G.square x) (barV z)).mp hz
      refine ⟨r,-(G.J x r),?_,?_⟩
      · calc
          z = barV (barV z) := hinv.symm
          _ = barV (vec r.val (G.J x r).val) :=
            congrArg (fun w : CVec (RealT B V x) => barV w) hr
          _ = vec r.val (-(G.J x r)).val := conjugation_pair _ _
      · rw [rot, map_neg, G.square x r]
        change vec (G.J x r).val (-(-r.val)) =
          vec (-(-(G.J x r).val)) r.val
        simp only [neg_neg]
    · rintro ⟨r,w,hz,he⟩
      rw [rot] at he
      have h : G.J x r = -w := Subtype.ext (congrArg vr he)
      refine (mem_antiVertical (proj G x) (G.J x) (G.square x) (barV z)).mpr ⟨r,?_⟩
      rw [hz,h] <;> rfl

/-- One metric on the actual vertical tangent bundle. Its local
expressions are smooth positive Hermitian tensors with closed
fundamental forms. Agreement on vertical vectors is imposed in every
adapted chart. -/
structure FiberKahlerMetric where
  value : (x : X) → (proj G x).ker → (proj G x).ker → ℝ
  inCharts : ∀ c : Coord G, ∃ g : B × V → MetricTensor V,
    KahlerOn g c.total.target ∧
    ∀ x ∈ c.total.source, ∀ a b : (proj G x).ker,
      g (c.total x) (fiberD c.total x a.val) (fiberD c.total x b.val) =
        value x a b

def metricIn (M : FiberKahlerMetric G) (c : Coord G) : B × V → MetricTensor V :=
  Classical.choose (M.inCharts c)

lemma metricIn_spec (M : FiberKahlerMetric G) (c : Coord G) :
    KahlerOn (metricIn G M c) c.total.target ∧
    ∀ x ∈ c.total.source, ∀ a b : (proj G x).ker,
      metricIn G M c (c.total x) (fiberD c.total x a.val)
        (fiberD c.total x b.val) = M.value x a b :=
  Classical.choose_spec (M.inCharts c)

/-- The fundamental form used in the coordinate equations is the
coordinate expression of the global vertical form g(Ja,b). -/
lemma fundamental_in_chart (M : FiberKahlerMetric G) (c : Coord G)
    (x : X) (hx : x ∈ c.total.source) (a b : (proj G x).ker) :
    metricIn G M c (c.total x) (Complex.I • fiberD c.total x a.val)
      (fiberD c.total x b.val) = M.value x (G.J x a) b := by
  rw [← c.fiber_holomorphic x hx a]
  exact (metricIn_spec G M c).2 x hx (G.J x a) b

/-- The base tangent whose coordinate is u. Values outside the chart
source are immaterial to all the germs used below. -/
def chartInput (c : Coord G) (x : X) (u : B) : B := by
  classical
  exact if hx : x ∈ c.total.source then (baseFrame G c x hx).symm u else 0

lemma chartInput_read (c : Coord G) (x : X) (hx : x ∈ c.total.source) (u : B) :
    baseD c.base (f x) (chartInput G c x u) = u := by
  unfold chartInput
  rw [dif_pos hx]
  exact (baseJacobian G c x hx).2.2.1 u

lemma chartInput_base (c : Coord G) (x : X) (hx : x ∈ c.total.source) (b : B) :
    chartInput G c x (baseD c.base (f x) b) = b := by
  unfold chartInput
  rw [dif_pos hx]
  exact (baseJacobian G c x hx).2.2.2 b

/-- A coordinate coefficient of the quotient Dolbeault operator,
independent of the representative in the complexified tangent. -/
def DbarChart (d : DbarField G) (c : Coord G)
    (g : (B × V) × B → V) : Prop :=
  ∀ x ∈ c.total.source, ∀ (b : B) (z : CVec (RealT B V x)),
    (vertical01 G x).mkQ z = d x b →
    readCoord (fiberD c.total x) z = g (c.total x,baseD c.base (f x) b)

lemma dbar_coordinates (d : DbarField G) :
    IsDbar G d ↔
      (∀ x : X, ∀ b : B, ∃ z : CVec (RealT B V x),
        cMap (proj G x) z = incl01 b ∧ (vertical01 G x).mkQ z = d x b) ∧
      ∀ c : Coord G, ∃ g : (B × V) × B → V,
        ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧ DbarChart G d c g := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro c
    obtain ⟨g,hg,eg⟩ := h c
    exact ⟨g,hg,(quotientFrame_iff (G := G) c (fun x b => d x b) g).mpr eg⟩
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro c
    obtain ⟨g,hg,eg⟩ := h c
    exact ⟨g,hg,(quotientFrame_iff (G := G) c (fun x b => d x b) g).mp eg⟩

/-- The lifting condition of lem:LC_coordinates. A smooth (0,1)
splitting inducing d has fiberwise holomorphic unbarred coefficients. -/
def LiftingCondition (d : DbarField G) : Prop :=
  ∃ q : Lift01 G, IsLift01 G q ∧
    (∀ (x : X) (b : B), (vertical01 G x).mkQ (q x b) = d x b) ∧
    ∀ c : Coord G, ∃ a : (B × V) × B → V,
      FiberHolomorphic c.total.target a ∧
      ∀ x ∈ c.total.source, ∀ b : B,
        readCoord (fiberD c.total x) (q x b) =
          a (c.total x,baseD c.base (f x) b)

def HolomorphicDbar (d : DbarField G) : Prop :=
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    FiberHolomorphic c.total.target g ∧ DbarChart G d c g

lemma lifting_coordinates (d : DbarField G) (hd : IsDbar G d) :
    LiftingCondition G d ↔
      (∃ q : Lift01 G,
        (∀ (x : X) (b : B), cMap (proj G x) (q x b) = incl01 b) ∧
        SmoothBlock G (fun x b => q x b) ∧
        SmoothBlock G (fun x b => barV (q x b)) ∧
        (∀ (x : X) (b : B), (vertical01 G x).mkQ (q x b) = d x b)) ∧
      HolomorphicDbar G d := by
  constructor
  · rintro ⟨q,hq,hqd,hl⟩
    refine ⟨⟨q,hq.1,hq.2.1,hq.2.2,hqd⟩,?_⟩
    intro c
    obtain ⟨g,hg,eg⟩ := ((dbar_coordinates G d).mp hd).2 c
    obtain ⟨a,ha,ea⟩ := hl c
    refine ⟨g,hg,?_,eg⟩
    intro s u
    refine (ha s u).congr ?_
    intro z hz
    have ht : (s,z) ∈ c.total.target := hz
    let x := c.total.symm (s,z)
    have hx : x ∈ c.total.source := (slice_inverse G c ht).1
    have he : c.total x = (s,z) := (slice_inverse G c ht).2.1
    let b := chartInput G c x u
    have hb : baseD c.base (f x) b = u := chartInput_read G c x hx u
    have e := (eg x hx b (q x b) (hqd x b)).symm.trans (ea x hx b)
    rw [hb,he] at e
    exact e
  · rintro ⟨⟨q,hp,hs,hc,hqd⟩,hh⟩
    refine ⟨q,⟨hp,hs,hc⟩,hqd,?_⟩
    intro c
    obtain ⟨g,_,hg,eg⟩ := hh c
    exact ⟨g,hg,fun x hx b => eg x hx b (q x b) (hqd x b)⟩

/-- The coefficient along a fixed coordinate base tangent. The scalar
a permits evaluation on a velocity and its complex transform. -/
def unbarred (c : Coord G) (s : B) (t : Lift10 G) (u : B) (a : ℂ) : V → V :=
  fun z =>
    let x := c.total.symm (s,z)
    readCoord (fiberD c.total x) (t x (a • chartInput G c x u))

private lemma unbarred_add (c : Coord G) (s : B) (p t : Lift10 G)
    (u : B) (a : ℂ) :
    unbarred G c s (p + t) u a =
      unbarred G c s p u a + unbarred G c s t u a := by
  funext z
  let x := c.total.symm (s,z)
  let b := a • chartInput G c x u
  let L := fiberD c.total x
  change readCoord L (p x b + t x b) = readCoord L (p x b) + readCoord L (t x b)
  exact coord_sum L _ _

private lemma unbarred_zero (c : Coord G) (s u : B) (a : ℂ) :
    unbarred G c s 0 u a = 0 := by
  have e := unbarred_add G c s 0 0 u a
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

private lemma unbarred_smul (c : Coord G) (s : B)
    (r : ℂ) (t : Lift10 G) (u : B) (a : ℂ) :
    unbarred G c s (r • t) u a = unbarred G c s t u (r * a) := by
  funext z
  let x := c.total.symm (s,z)
  let b := chartInput G c x u
  change readCoord (fiberD c.total x) (r • t x (a • b)) =
    readCoord (fiberD c.total x) (t x ((r * a) • b))
  rw [mul_smul, map_smul (t x) r (a • b)]

private lemma unbarred_I (c : Coord G) (s : B) (t : Lift10 G)
    (u : B) (a : ℂ) (z : V) :
    unbarred G c s t u (Complex.I * a) z =
      Complex.I • unbarred G c s t u a z := by
  let x := c.total.symm (s,z)
  let b := chartInput G c x u
  change readCoord (fiberD c.total x) (t x ((Complex.I * a) • b)) =
    Complex.I • readCoord (fiberD c.total x) (t x (a • b))
  rw [mul_smul, map_smul (t x) Complex.I (a • b)]
  exact read_I _ _

/-- The real horizontal lift is the complex lift plus its conjugate. -/
def realBlock (c : Coord G) (s : B) (p : Lift10 G) (u : B) (a : ℂ) : V → V :=
  fun z =>
    let x := c.total.symm (s,z)
    let b := a • chartInput G c x u
    readCoord (fiberD c.total x) (p x b + barV (p x b))

lemma realBlock_formula (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (p : RH G d) (x : X) (hx : x ∈ c.total.source) (b : B) :
    cMap (proj G x) (p.val x b) = incl10 b ∧
    (vertical01 G x).mkQ (barV (p.val x b)) = d x b ∧
    readCoord (proj G x) (p.val x b + barV (p.val x b)) = b ∧
    realBlock G c (c.total x).1 p.val (baseD c.base (f x) b) 1 (c.total x).2 =
      readCoord (fiberD c.total x) (p.val x b + barV (p.val x b)) := by
  refine ⟨p.property.1.1 x b,p.property.2.2 x b,?_,?_⟩
  · rw [coord_sum, ((liftReads G d p).1 x b).1,
      (dbarReads G d hd x b (barV (p.val x b)) (p.property.2.2 x b)).1,
      add_zero]
  · let r : X → V := fun y =>
      let t := (1 : ℂ) • chartInput G c y (baseD c.base (f x) b)
      readCoord (fiberD c.total y) (p.val y t + barV (p.val y t))
    refine (congrArg r (c.total.left_inv hx)).trans ?_
    dsimp only [r]
    rw [one_smul, chartInput_base G c x hx b]

private lemma slice_near (c : Coord G) (x : X) (hx : x ∈ c.total.source) :
    ∀ᶠ z in 𝓝 (c.total x).2, ((c.total x).1,z) ∈ c.total.target := by
  have hs : Continuous (fun z : V => ((c.total x).1,z)) :=
    continuous_const.prodMk continuous_id
  have ho : IsOpen {z : V | ((c.total x).1,z) ∈ c.total.target} :=
    c.total.open_target.preimage hs
  exact ho.mem_nhds (show (c.total x).2 ∈
    {z : V | ((c.total x).1,z) ∈ c.total.target} from c.total.map_source hx)

/-- Pulling back a coefficient to the slice keeps its base-coordinate
input fixed throughout the neighborhood used for differentiation. -/
private lemma coefficient_germ (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (P : (y : X) → B → CVec (RealT B V y))
    (A : (B × V) × B → V)
    (e : ∀ y ∈ c.total.source, ∀ b : B,
      readCoord (fiberD c.total y) (P y b) = A (c.total y,baseD c.base (f y) b))
    (u : B) (a : ℂ) :
    (fun z : V =>
      let y := c.total.symm ((c.total x).1,z)
      readCoord (fiberD c.total y) (P y (a • chartInput G c y u))) =ᶠ[𝓝 (c.total x).2]
      (fun z => A (((c.total x).1,z),a • u)) := by
  refine (slice_near G c x hx).mono ?_
  intro z hz
  let s := (c.total x).1
  let y := c.total.symm (s,z)
  have hy : y ∈ c.total.source := (slice_inverse G c hz).1
  have ey : c.total y = (s,z) := (slice_inverse G c hz).2.1
  change readCoord (fiberD c.total y) (P y (a • chartInput G c y u)) = A ((s,z),a • u)
  rw [e y hy (a • chartInput G c y u), map_smul, chartInput_read G c y hy u, ey]

private lemma unbarred_coefficient (c : Coord G) (t : Lift10 G)
    (A : (B × V) × B → V)
    (e : ∀ y ∈ c.total.source, ∀ b : B,
      readCoord (fiberD c.total y) (t y b) = A (c.total y,baseD c.base (f y) b))
    (x : X) (hx : x ∈ c.total.source) (u : B) (a : ℂ) :
    unbarred G c (c.total x).1 t u a =ᶠ[𝓝 (c.total x).2]
      (fun z => A (((c.total x).1,z),a • u)) :=
  coefficient_germ G c x hx (fun y b => t y b) A e u a

private lemma realBlock_coefficient (c : Coord G) (p : Lift10 G)
    (A C : (B × V) × B → V)
    (e : ∀ y ∈ c.total.source, ∀ b : B,
      readCoord (fiberD c.total y) (p y b) = A (c.total y,baseD c.base (f y) b) ∧
      readCoord (fiberD c.total y) (barV (p y b)) = C (c.total y,baseD c.base (f y) b))
    (x : X) (hx : x ∈ c.total.source) (u : B) (a : ℂ) :
    realBlock G c (c.total x).1 p u a =ᶠ[𝓝 (c.total x).2]
      (fun z => A (((c.total x).1,z),a • u) + C (((c.total x).1,z),a • u)) := by
  refine coefficient_germ G c x hx
    (fun y b => p y b + barV (p y b)) (fun w => A w + C w) ?_ u a
  intro y hy b
  rw [coord_sum, (e y hy b).1, (e y hy b).2]

private lemma differentiable_on_slice (c : Coord G) (F : B → V → V)
    (h : ∀ x ∈ c.total.source,
      DifferentiableAt ℂ (F (c.total x).1) (c.total x).2) (s : B) :
    DifferentiableOn ℂ (F s) {z : V | (s,z) ∈ c.total.target} := by
  intro z hz
  have ht : (s,z) ∈ c.total.target := hz
  have hf := h (c.total.symm (s,z)) (slice_inverse G c ht).1
  rw [c.total.right_inv ht] at hf
  exact hf.differentiableWithinAt

/-- Fixing the Dolbeault quotient cancels the conjugate coefficient
on a whole fiber germ, so the equality may be differentiated. -/
private lemma realBlock_add (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (p t : Lift10 G) (hp : IsPureRH G d p)
    (hpt : IsPureRH G d (p + t)) (u : B) (a : ℂ) :
    realBlock G c (c.total x).1 (p + t) u a =ᶠ[𝓝 (c.total x).2]
      realBlock G c (c.total x).1 p u a + unbarred G c (c.total x).1 t u a := by
  obtain ⟨g,_,eg⟩ := ((dbar_coordinates G d).mp hd).2 c
  let s := (c.total x).1
  refine (slice_near G c x hx).mono ?_
  intro z hz
  let y := c.total.symm (s,z)
  have hy : y ∈ c.total.source := (slice_inverse G c hz).1
  let b := a • chartInput G c y u
  let L := fiberD c.total y
  have e : readCoord L (barV (p y b + t y b)) = readCoord L (barV (p y b)) :=
    (eg y hy b (barV ((p + t) y b)) (hpt.2.2 y b)).trans
      (eg y hy b (barV (p y b)) (hp.2.2 y b)).symm
  change readCoord L (p y b + t y b + barV (p y b + t y b)) =
    readCoord L (p y b + barV (p y b)) + readCoord L (t y b)
  rw [coord_sum L (p y b + t y b) (barV (p y b + t y b)),
    coord_sum L (p y b) (t y b), e,
    coord_sum L (p y b) (barV (p y b))]
  abel

/-- The coordinate definition of a Kähler connection associated to
M and d. The input of Lift10 is complex linear, the projection is the
(1,0) inclusion, and the conjugate lift induces d. Both coefficient
blocks are jointly smooth. Their sum is the vertical coefficient of
the real horizontal lift, which preserves ω and J. -/
def IsKahlerConnection (M : FiberKahlerMetric G) (d : DbarField G)
    (p : Lift10 G) : Prop :=
  (∀ (x : X) (b : B), cMap (proj G x) (p x b) = incl10 b) ∧
  (∀ (x : X) (b : B), (vertical01 G x).mkQ (barV (p x b)) = d x b) ∧
  ∀ c : Coord G, ∃ A C : (B × V) × B → V,
    ContDiffOn ℝ ∞ A (c.total.target ×ˢ Set.univ) ∧
    ContDiffOn ℝ ∞ C (c.total.target ×ˢ Set.univ) ∧
    (∀ x ∈ c.total.source, ∀ b : B,
      readCoord (fiberD c.total x) (p x b) = A (c.total x,baseD c.base (f x) b) ∧
      readCoord (fiberD c.total x) (barV (p x b)) = C (c.total x,baseD c.base (f x) b)) ∧
    ∀ x ∈ c.total.source, ∀ u : B,
      OmegaAndJAt (metricIn G M c) (c.total x) u
        (fun z => A (((c.total x).1,z),u) + C (((c.total x).1,z),u))

abbrev KahlerConnection (M : FiberKahlerMetric G) (d : DbarField G) :=
  {p : Lift10 G // IsKahlerConnection G M d p}

def MetricCompatible (M : FiberKahlerMetric G) (p : Lift10 G) : Prop :=
  ∀ c : Coord G, ∀ x ∈ c.total.source, ∀ (u : B) (a : ℂ),
    PreservesAt (metricIn G M c) (c.total x) (a • u)
      (realBlock G c (c.total x).1 p u a)

/-- Expand and reassemble the two SmoothBlock conditions in IsLift10.
This proves equivalence in both directions with the displayed chart
definition, including all smoothness and projection requirements. -/
lemma kahler_blocks_iff (M : FiberKahlerMetric G) (d : DbarField G)
    (p : Lift10 G) :
    IsKahlerConnection G M d p ↔
      IsLift10 G p ∧
      (∀ (x : X) (b : B), (vertical01 G x).mkQ (barV (p x b)) = d x b) ∧
      MetricCompatible G M p := by
  constructor
  · rintro ⟨hp,hq,hc⟩
    refine ⟨⟨hp,?_,?_⟩,hq,?_⟩
    · intro c
      obtain ⟨A,C,hA,_,e,_⟩ := hc c
      exact ⟨A,hA,fun x hx b => (e x hx b).1⟩
    · intro c
      obtain ⟨A,C,_,hC,e,_⟩ := hc c
      exact ⟨C,hC,fun x hx b => (e x hx b).2⟩
    · intro c x hx u a
      obtain ⟨A,C,_,_,e,h⟩ := hc c
      exact preserves_germ (preserves_iff_omega.mpr (h x hx (a • u)))
        (realBlock_coefficient G c p A C e x hx u a)
  · rintro ⟨⟨hp,hs,ht⟩,hq,hm⟩
    refine ⟨hp,hq,?_⟩
    intro c
    obtain ⟨A,hA,eA⟩ := hs c
    obtain ⟨C,hC,eC⟩ := ht c
    refine ⟨A,C,hA,hC,fun x hx b => ⟨eA x hx b,eC x hx b⟩,?_⟩
    intro x hx u
    have e := realBlock_coefficient G c p A C
      (fun y hy b => ⟨eA y hy b,eC y hy b⟩) x hx u 1
    have h := preserves_germ (hm c x hx u 1) e.symm
    simp only [one_smul] at h
    exact preserves_iff_omega.mp h

/-- Subtract the holomorphic mixed coefficient of d from the
holomorphic real horizontal coefficient to recover RelHol. -/
private lemma relHol_of_compatible (M : FiberKahlerMetric G)
    (d : DbarField G) (hd : HolomorphicDbar G d)
    (p : Lift10 G) (hs : IsLift10 G p)
    (hq : ∀ (x : X) (b : B), (vertical01 G x).mkQ (barV (p x b)) = d x b)
    (hm : MetricCompatible G M p) : RelHol G p := by
  intro c
  obtain ⟨g,hg,eg⟩ := hs.2.1 c
  obtain ⟨a,_,ha,ea⟩ := hd c
  refine ⟨g,hg,?_,eg⟩
  intro s u
  have hR := differentiable_on_slice G c
    (fun r => realBlock G c r p u 1)
    (fun x hx => (hm c x hx u 1).1) s
  refine (hR.sub (ha s u)).congr ?_
  intro z hz
  have ht : (s,z) ∈ c.total.target := hz
  let x := c.total.symm (s,z)
  have hx : x ∈ c.total.source := (slice_inverse G c ht).1
  have he : c.total x = (s,z) := (slice_inverse G c ht).2.1
  let b := chartInput G c x u
  have hb : baseD c.base (f x) b = u := chartInput_read G c x hx u
  change g ((s,z),u) =
    readCoord (fiberD c.total x)
      (p x ((1 : ℂ) • b) + barV (p x ((1 : ℂ) • b))) - a ((s,z),u)
  rw [one_smul, coord_sum, eg x hx b,
    ea x hx b (barV (p x b)) (hq x b), hb, he]
  abel

lemma kahler_iff (M : FiberKahlerMetric G) (d : DbarField G)
    (hd : IsDbar G d) (hl : LiftingCondition G d) (p : Lift10 G) :
    IsKahlerConnection G M d p ↔ IsPureRH G d p ∧ MetricCompatible G M p := by
  rw [kahler_blocks_iff G M d p]
  constructor
  · rintro ⟨hs,hq,hm⟩
    have hhol := ((lifting_coordinates G d hd).mp hl).2
    exact ⟨⟨hs,relHol_of_compatible G M d hhol p hs hq hm,hq⟩,hm⟩
  · rintro ⟨hr,hm⟩
    exact ⟨hr.1,hr.2.2,hm⟩

/-- Vanishing of the fiber Levi-Civita derivative in all adapted
coordinates, with the coordinate base tangent held fixed. -/
def ParallelAlongFibers (M : FiberKahlerMetric G) (t : Lift10 G) : Prop :=
  ∀ c : Coord G, ∀ (x : X) (hx : x ∈ c.total.source), ∀ (u : B) (a : ℂ),
    ParallelAt
      (fiberLC (metricIn_spec G M c).1 c.total.open_target (c.total.map_source hx))
      (unbarred G c (c.total x).1 t u a)

def IsVerticalParallel (M : FiberKahlerMetric G) (t : Lift10 G) : Prop :=
  (∀ (x : X) (b : B), cMap (proj G x) (t x b) = 0) ∧
  (∀ (x : X) (b : B), barV (t x b) ∈ vertical01 G x) ∧
  SmoothBlock G (fun x b => t x b) ∧ ParallelAlongFibers G M t

/-- Holomorphicity along the fibers follows from parallelism. -/
lemma relHol_of_parallel (M : FiberKahlerMetric G) (t : Lift10 G)
    (hs : SmoothBlock G (fun x b => t x b))
    (hp : ParallelAlongFibers G M t) : RelHol G t := by
  intro c
  obtain ⟨g,hg,eg⟩ := hs c
  refine ⟨g,hg,?_,eg⟩
  intro s u
  have hF := differentiable_on_slice G c
    (fun r => unbarred G c r t u 1)
    (fun x hx => (preserves_of_parallel (metricIn_spec G M c).1
      c.total.open_target (c.total.map_source hx) (hp c x hx u 1)).1) s
  refine hF.congr ?_
  intro z hz
  have ht : (s,z) ∈ c.total.target := hz
  let x := c.total.symm (s,z)
  have hx : x ∈ c.total.source := (slice_inverse G c ht).1
  have he : c.total x = (s,z) := (slice_inverse G c ht).2.1
  change g ((s,z),u) =
    readCoord (fiberD c.total x) (t x ((1 : ℂ) • chartInput G c x u))
  rw [one_smul, eg x hx (chartInput G c x u), chartInput_read G c x hx u, he]

lemma verticalParallel_iff (M : FiberKahlerMetric G) (t : Lift10 G) :
    IsVerticalParallel G M t ↔
      t ∈ relativeForms G ∧ ParallelAlongFibers G M t := by
  constructor
  · rintro ⟨hv,hb,hs,hp⟩
    have hr : IsRelativeForm G t :=
      ⟨hv,hb,relHol_of_parallel G M t hs hp⟩
    exact ⟨hr,hp⟩
  · rintro ⟨hr,hp⟩
    have h : IsRelativeForm G t := hr
    refine ⟨h.1,h.2.1,?_,hp⟩
    intro c
    obtain ⟨g,hg,_,eg⟩ := h.2.2 c
    exact ⟨g,hg,eg⟩

/-- The complex vector space A^{1,0}(S,𝔞_{X/S}). Multiplication
of a form by a complex scalar moves to the base tangent argument. -/
def parallelForms (M : FiberKahlerMetric G) : Submodule ℂ (Lift10 G) where
  carrier := {t | IsVerticalParallel G M t}
  zero_mem' := by
    change IsVerticalParallel G M (0 : Lift10 G)
    apply (verticalParallel_iff G M 0).mpr
    refine ⟨(relativeForms G).zero_mem,?_⟩
    intro c x hx u a
    rw [unbarred_zero]
    exact parallel_zero _
  add_mem' := by
    intro t w ht hw
    change IsVerticalParallel G M t at ht
    change IsVerticalParallel G M w at hw
    change IsVerticalParallel G M (t + w)
    have hT := (verticalParallel_iff G M t).mp ht
    have hW := (verticalParallel_iff G M w).mp hw
    apply (verticalParallel_iff G M (t + w)).mpr
    refine ⟨(relativeForms G).add_mem hT.1 hW.1,?_⟩
    intro c x hx u a
    rw [unbarred_add]
    exact parallel_add (hT.2 c x hx u a) (hW.2 c x hx u a)
  smul_mem' := by
    intro r t ht
    change IsVerticalParallel G M t at ht
    change IsVerticalParallel G M (r • t)
    have hT := (verticalParallel_iff G M t).mp ht
    apply (verticalParallel_iff G M (r • t)).mpr
    refine ⟨(relativeForms G).smul_mem r hT.1,?_⟩
    intro c x hx u a
    rw [unbarred_smul]
    exact hT.2 c x hx u (r * a)

/-- The conjugate coefficient of any vertical positive-I vector
vanishes by the fiber Cauchy–Riemann equation and I squared equals -1. -/
private lemma zero_bar_block (t : Lift10 G)
    (ht : ∀ (x : X) (b : B), barV (t x b) ∈ vertical01 G x)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source) (b : B) :
    readCoord (fiberD c.total x) (barV (t x b)) = 0 := by
  obtain ⟨k,hk⟩ :=
    (mem_antiVertical (proj G x) (G.J x) (G.square x) _).mp (ht x b)
  rw [hk, coordinate_normalization, c.fiber_holomorphic x hx k,
    twiceI, add_neg_cancel, smul_zero]

lemma smooth_conjugate (t : Lift10 G)
    (ht : ∀ (x : X) (b : B), barV (t x b) ∈ vertical01 G x) :
    SmoothBlock G (fun x b => barV (t x b)) := by
  intro c
  exact ⟨fun _ => 0,contDiffOn_const,zero_bar_block G t ht c⟩

/-- Full coordinate characterization of the model space. In particular
there is no extra relative holomorphicity hypothesis on the forms.
The parallel equation uses the field z ↦ A((s,z),u) on the actual
fiber and requires just one arbitrary base tangent u. -/
lemma parallelForms_iff (M : FiberKahlerMetric G) (t : Lift10 G) :
    t ∈ parallelForms G M ↔
      (∀ (x : X) (u v : B), t x (u + v) = t x u + t x v) ∧
      (∀ (x : X) (a : ℂ) (b : B), t x (a • b) = a • t x b) ∧
      (∀ (x : X) (b : B), cMap (proj G x) (t x b) = 0) ∧
      (∀ (x : X) (b : B), ∃ r w : (proj G x).ker,
        t x b = vec r.val w.val ∧
        vec (G.J x r).val (G.J x w).val = Complex.I • vec r.val w.val) ∧
      ∀ c : Coord G, ∃ A : (B × V) × B → V,
        ContDiffOn ℝ ∞ A (c.total.target ×ˢ Set.univ) ∧
        (∀ x ∈ c.total.source, ∀ b : B,
          readCoord (fiberD c.total x) (t x b) = A (c.total x,baseD c.base (f x) b) ∧
          readCoord (fiberD c.total x) (barV (t x b)) = 0) ∧
        ∀ (x : X) (hx : x ∈ c.total.source) (u : B),
          let F := fun z : V => A (((c.total x).1,z),u)
          DifferentiableAt ℝ F (c.total x).2 ∧
          covariantDerivative
            (fiberLC (metricIn_spec G M c).1 c.total.open_target
              (c.total.map_source hx)) F = 0 := by
  change IsVerticalParallel G M t ↔ _
  constructor
  · rintro ⟨hv,hb,hs,hp⟩
    refine ⟨fun x u v => map_add (t x) u v,
      fun x a b => map_smul (t x) a b,hv,
      fun x b => (vertical_eigenspaces G x (t x b)).2.mp (hb x b),?_⟩
    intro c
    obtain ⟨A,hA,eA⟩ := hs c
    refine ⟨A,hA,fun x hx b => ⟨eA x hx b,zero_bar_block G t hb c x hx b⟩,?_⟩
    intro x hx u
    have e := unbarred_coefficient G c t A eA x hx u 1
    simp only [one_smul] at e
    exact parallel_germ (hp c x hx u 1) e.symm
  · rintro ⟨_,_,hv,he,hc⟩
    refine ⟨hv,fun x b => (vertical_eigenspaces G x (t x b)).2.mpr (he x b),?_,?_⟩
    · intro c
      obtain ⟨A,hA,eA,_⟩ := hc c
      exact ⟨A,hA,fun x hx b => (eA x hx b).1⟩
    · intro c x hx u a
      obtain ⟨A,_,eA,hP⟩ := hc c
      have e := unbarred_coefficient G c t A
        (fun y hy b => (eA y hy b).1) x hx u a
      have hpar : ParallelAt
          (fiberLC (metricIn_spec G M c).1 c.total.open_target (c.total.map_source hx))
          (fun z => A (((c.total x).1,z),a • u)) := hP x hx (a • u)
      exact parallel_germ hpar e

/-- Lemma 2.18 supplies the pure relatively holomorphic difference.
The differences of real horizontal lifts over b and Ib form a Killing
pair. Conversely every parallel correction preserves the Kähler
structure and the prescribed Dolbeault quotient. -/
lemma translate_iff (M : FiberKahlerMetric G) (d : DbarField G)
    (hd : IsDbar G d) (hl : LiftingCondition G d)
    (p : KahlerConnection G M d) (t : Lift10 G) :
    IsKahlerConnection G M d (p.val + t) ↔ t ∈ parallelForms G M := by
  have hp := (kahler_iff G M d hd hl p.val).mp p.property
  let r : RH G d := ⟨p.val,hp.1⟩
  have hrel := (lemma218 G d hd).1 r (p.val + t)
  change IsPureRH G d (p.val + t) ↔ p.val + t - p.val ∈ relativeForms G at hrel
  rw [show p.val + t - p.val = t by abel] at hrel
  change IsKahlerConnection G M d (p.val + t) ↔ IsVerticalParallel G M t
  rw [kahler_iff G M d hd hl (p.val + t), verticalParallel_iff G M t]
  constructor
  · intro hq
    refine ⟨hrel.mp hq.1,?_⟩
    intro c x hx u a
    have hv (z : ℂ) : PreservesAt (metricIn G M c) (c.total x) 0
        (unbarred G c (c.total x).1 t u z) := by
      have he := realBlock_add G d hd c x hx p.val t hp.1 hq.1 u z
      have h := preserves_sub (preserves_germ (hq.2 c x hx u z) he.symm)
        (hp.2 c x hx u z)
      have hs (F T : V → V) : F + T - F = T := by abel
      rw [hs] at h
      exact h
    exact parallel_of_pair (metricIn_spec G M c).1 c.total.open_target
      (c.total.map_source hx) (unbarred_I G c (c.total x).1 t u a)
      (hv a) (hv (Complex.I * a))
  · rintro ⟨ht,hpar⟩
    have hq := hrel.mpr ht
    refine ⟨hq,?_⟩
    intro c x hx u a
    have h := preserves_add (hp.2 c x hx u a)
      (preserves_of_parallel (metricIn_spec G M c).1 c.total.open_target
        (c.total.map_source hx) (hpar c x hx u a))
    exact preserves_germ h (realBlock_add G d hd c x hx p.val t hp.1 hq u a)

lemma difference_iff (M : FiberKahlerMetric G) (d : DbarField G)
    (hd : IsDbar G d) (hl : LiftingCondition G d)
    (p : KahlerConnection G M d) (q : Lift10 G) :
    IsKahlerConnection G M d q ↔ q - p.val ∈ parallelForms G M := by
  have h := translate_iff G M d hd hl p (q - p.val)
  rw [show p.val + (q - p.val) = q by abel] at h
  exact h

/-- Restriction of addition and subtraction to an affine coset. -/
private theorem torsor_of_difference {W : Type*} [AddCommGroup W] [Module ℂ W]
    (P : W → Prop) (L : Submodule ℂ W)
    (h : ∀ p : Subtype P, ∀ q : W, P q ↔ q - p.val ∈ L)
    (hne : Nonempty (Subtype P)) :
    ∃ T : AddTorsor L (Subtype P),
      (∀ (t : L) (p : Subtype P),
        letI : VAdd L (Subtype P) := T.toVAdd
        (t +ᵥ p).val = p.val + t.val) ∧
      (∀ q p : Subtype P,
        letI : AddTorsor L (Subtype P) := T
        (q -ᵥ p : L).val = q.val - p.val) := by
  let act (t : L) (p : Subtype P) : Subtype P :=
    ⟨t.val + p.val,(h p (t.val + p.val)).mpr (by
      rw [show t.val + p.val - p.val = t.val by abel]
      exact t.property)⟩
  let diff (q p : Subtype P) : L :=
    ⟨q.val - p.val,(h p q.val).mp q.property⟩
  let T : AddTorsor L (Subtype P) := {
    vadd := act
    vsub := diff
    nonempty := hne
    zero_vadd := by
      intro p
      apply Subtype.ext
      change (0 : W) + p.val = p.val
      exact zero_add _
    add_vadd := by
      intro a b p
      apply Subtype.ext
      change (a.val + b.val) + p.val = a.val + (b.val + p.val)
      exact add_assoc _ _ _
    vsub_vadd' := by
      intro q p
      apply Subtype.ext
      change q.val - p.val + p.val = q.val
      exact sub_add_cancel _ _
    vadd_vsub' := by
      intro t p
      apply Subtype.ext
      change t.val + p.val - p.val = t.val
      abel }
  refine ⟨T,?_,?_⟩
  · intro t p
    exact add_comm t.val p.val
  · intro q p
    rfl

/-- Li–Sheng, Lemma 4.9. For a fixed fiberwise Kähler metric and a
Dolbeault operator satisfying the lifting condition, the nonempty
space of Kähler connections is a torsor over precisely the smooth
(1,0)-forms valued in vertical parallel positive-I vector fields.
The affine operations are addition and subtraction of tangent lifts. -/
theorem lemma49 (M : FiberKahlerMetric G) (d : DbarField G)
    (hd : IsDbar G d) (hl : LiftingCondition G d)
    (hne : Nonempty (KahlerConnection G M d)) :
    (∀ t : Lift10 G, t ∈ parallelForms G M ↔
      (∀ (x : X) (u v : B), t x (u + v) = t x u + t x v) ∧
      (∀ (x : X) (a : ℂ) (b : B), t x (a • b) = a • t x b) ∧
      (∀ (x : X) (b : B), cMap (proj G x) (t x b) = 0) ∧
      (∀ (x : X) (b : B), ∃ r w : (proj G x).ker,
        t x b = vec r.val w.val ∧
        vec (G.J x r).val (G.J x w).val = Complex.I • vec r.val w.val) ∧
      ∀ c : Coord G, ∃ A : (B × V) × B → V,
        ContDiffOn ℝ ∞ A (c.total.target ×ˢ Set.univ) ∧
        (∀ x ∈ c.total.source, ∀ b : B,
          readCoord (fiberD c.total x) (t x b) = A (c.total x,baseD c.base (f x) b) ∧
          readCoord (fiberD c.total x) (barV (t x b)) = 0) ∧
        ∀ (x : X) (hx : x ∈ c.total.source) (u : B),
          let F := fun z : V => A (((c.total x).1,z),u)
          DifferentiableAt ℝ F (c.total x).2 ∧
          covariantDerivative
            (fiberLC (metricIn_spec G M c).1 c.total.open_target
              (c.total.map_source hx)) F = 0) ∧
    (∀ (p : KahlerConnection G M d) (q : Lift10 G),
      IsKahlerConnection G M d q ↔ q - p.val ∈ parallelForms G M) ∧
    ∃ T : AddTorsor (parallelForms G M) (KahlerConnection G M d),
      (∀ (t : parallelForms G M) (p : KahlerConnection G M d),
        letI : VAdd (parallelForms G M) (KahlerConnection G M d) := T.toVAdd
        (t +ᵥ p).val = p.val + t.val) ∧
      (∀ q p : KahlerConnection G M d,
        letI : AddTorsor (parallelForms G M) (KahlerConnection G M d) := T
        (q -ᵥ p : parallelForms G M).val = q.val - p.val) := by
  have h := difference_iff G M d hd hl
  exact ⟨parallelForms_iff G M,h,
    torsor_of_difference (IsKahlerConnection G M d) (parallelForms G M) h hne⟩

end Bundle

end NzLean.RelativelyKahlerFibrations.KahlerAffine49

end
