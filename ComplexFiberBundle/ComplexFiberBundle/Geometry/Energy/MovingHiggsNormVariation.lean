import ComplexFiberBundle.Geometry.Energy.HiggsPairingDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Joint moduli spaces of stable Higgs bundles, Lemma 6.28, line 2815,
citing CTW25, Lemma 5.19. We prove the moving Higgs norm variation
used in the energy calculation.

All tangent vectors are real. A moving complex coordinate on a tangent
plane transports the project's compatible metric to the fixed real
plane. The coordinate itself need not vary smoothly. Smoothness is
imposed on the resulting geometric tensors in the fixed surface charts.
The Hermitian convention is h(a,b) = inner ℂ b a.
-/

noncomputable section

open Complex (I)
open Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology ComplexConjugate BigOperators
open ComplexFiberBundle.Geometry.Energy.HiggsPairingDensity

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Energy.MovingHiggsNormVariation

abbrev ChartPlane := ℝ × ℝ

def xAxis : ChartPlane := (1, 0)

def yAxis : ChartPlane := (0, 1)

/-- The Hermitian alternating density on two real vectors. -/
def mixed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b c d : V) : ℂ :=
  I * (inner ℂ d a - inner ℂ c b)

private theorem flipInner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (a b : V) :
    conj (inner ℂ a b) = inner ℂ b a :=
  @InnerProductSpace.conj_inner_symm ℂ V _ _ _ b a

/-- A complex structure on a real plane, given by a complex coordinate,
together with a positive compatible metric in that coordinate. -/
structure PlaneMetric (T : Type*) [AddCommGroup T] [Module ℝ T] where
  line : T ≃ₗ[ℝ] ℂ
  metric : CompatibleMetric ℂ

namespace PlaneMetric

variable {T : Type*} [AddCommGroup T] [Module ℝ T]
variable (m : PlaneMetric T)

def J : T →ₗ[ℝ] T where
  toFun u := m.line.symm (I * m.line u)
  map_add' u v := by rw [map_add, mul_add, map_add]
  map_smul' r u := by
    change m.line.symm (I * m.line (r • u)) = r • m.line.symm (I * m.line u)
    have h : I * (r • m.line u) = r • (I * m.line u) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [map_smul, h, map_smul]

theorem J_line (z : ℂ) : m.J (m.line.symm z) = m.line.symm (I * z) := by
  change m.line.symm (I * m.line (m.line.symm z)) = _
  rw [m.line.apply_symm_apply]

theorem J_sq (u : T) : m.J (m.J u) = -u := by
  change m.J (m.line.symm (I * m.line u)) = -u
  rw [m.J_line, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg,
    m.line.symm_apply_apply]

def g (u v : T) : ℝ := m.metric.val (m.line u) (m.line v)

def area (u v : T) : ℝ := m.metric.volume (m.line u) (m.line v)

def firstVector : T :=
  m.line.symm (m.metric.unitVector (LinearEquiv.refl ℂ ℂ))

/-- The frame used for the real metric trace has positive unit area. -/
theorem orthonormal :
    m.g m.firstVector m.firstVector = 1 ∧
    m.g (m.J m.firstVector) (m.J m.firstVector) = 1 ∧
    m.g (m.J m.firstVector) m.firstVector = 0 ∧
    m.area m.firstVector (m.J m.firstVector) = 1 := by
  let e := m.metric.unitVector (LinearEquiv.refl ℂ ℂ)
  have he : m.metric.val e e = 1 := m.metric.unitVector_spec _
  have h₁ : m.line m.firstVector = e := m.line.apply_symm_apply e
  have h₂ : m.line (m.J m.firstVector) = I • e := by
    change m.line (m.line.symm (I * m.line m.firstVector)) = I * e
    rw [m.line.apply_symm_apply, h₁]
  unfold g area
  rw [h₂, h₁]
  exact ⟨he, (m.metric.compatible e e).trans he,
    m.metric.orthogonal e, m.metric.volume_unit he⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The sum of the two Hermitian contractions in a real orthonormal frame. -/
def contraction (P B : T →ₗ[ℝ] V) : ℂ :=
  inner ℂ (B m.firstVector) (P m.firstVector) +
  inner ℂ (B (m.J m.firstVector)) (P (m.J m.firstVector))

private theorem commuteReal (a : ℂ) (r : ℝ) (w : V) :
    a • (r • w) = r • (a • w) := by
  rw [← algebraMap_smul ℂ r w, ← algebraMap_smul ℂ r (a • w)]
  exact smul_comm _ _ _

/-- Projection of a complexified real one-form to type (1,0). -/
def project (A : T →ₗ[ℝ] V) : T →ₗ[ℝ] V where
  toFun u := (2 : ℂ)⁻¹ • (A u - I • A (m.J u))
  map_add' u v := by
    simp only [map_add, smul_add, smul_sub]
    abel
  map_smul' r u := by
    change (2 : ℂ)⁻¹ • (A (r • u) - I • A (m.J (r • u))) =
      r • ((2 : ℂ)⁻¹ • (A u - I • A (m.J u)))
    rw [map_smul, map_smul, map_smul, commuteReal, ← smul_sub, commuteReal]

theorem project_type (A : T →ₗ[ℝ] V) (u : T) :
    m.project A (m.J u) = I • m.project A u := by
  change (2 : ℂ)⁻¹ • (A (m.J u) - I • A (m.J (m.J u))) =
    I • ((2 : ℂ)⁻¹ • (A u - I • A (m.J u)))
  rw [m.J_sq, map_neg, smul_neg, sub_neg_eq_add,
    smul_comm I ((2 : ℂ)⁻¹), smul_sub I, ← mul_smul I I,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

/-- Orthogonality of the opposite-type summand in the second entry. -/
theorem contraction_project (P A : T →ₗ[ℝ] V)
    (hP : ∀ u, P (m.J u) = I • P u) :
    m.contraction P (m.project A) = m.contraction P A := by
  have half (u : T) : inner ℂ (m.project A u) (P u) =
      (2 : ℂ)⁻¹ * (inner ℂ (A u) (P u) +
        inner ℂ (A (m.J u)) (P (m.J u))) := by
    change inner ℂ ((2 : ℂ)⁻¹ • (A u - I • A (m.J u))) (P u) = _
    have h₂ : conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [map_inv₀, ← one_add_one_eq_two, map_add, map_one]
    rw [inner_smul_left, inner_sub_left, inner_smul_left, h₂,
      Complex.conj_I, hP u, inner_smul_right]
    ring
  unfold contraction
  rw [half, half, m.J_sq]
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  ring

private theorem lineValue (P : T →ₗ[ℝ] V)
    (hP : ∀ u, P (m.J u) = I • P u) (z : ℂ) :
    P (m.line.symm z) = z • P (m.line.symm 1) := by
  have hi : P (m.line.symm I) = I • P (m.line.symm 1) := by
    simpa only [J_line, mul_one] using hP (m.line.symm 1)
  have hz : z.re • (1 : ℂ) + z.im • I = z := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    exact Complex.re_add_im z
  calc
    P (m.line.symm z) = P (m.line.symm (z.re • (1 : ℂ) + z.im • I)) := by
      rw [hz]
    _ = z • P (m.line.symm 1) := by
      simp only [map_add, map_smul, hi]
      rw [← algebraMap_smul ℂ z.re (P (m.line.symm 1)),
        ← algebraMap_smul ℂ z.im (I • P (m.line.symm 1)),
        ← mul_smul, ← add_smul]
      exact congrArg (fun c : ℂ => c • P (m.line.symm 1)) (Complex.re_add_im z)

private def scalarConjugation : ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun := starRingEnd ℂ
  map_add' z w := map_add (starRingEnd ℂ) z w
  map_smul' z w := map_mul (starRingEnd ℂ) z w

private def scalarTest (P B : T →ₗ[ℝ] V) : RealOneForm ℂ ℂ where
  val w := inner ℂ (P (m.line.symm 1)) (B (m.line.symm w))
  add u v := by rw [map_add, map_add, inner_add_right]
  real_smul r w := by
    change inner ℂ (P (m.line.symm 1))
      (B (m.line.symm (algebraMap ℝ ℂ r * w))) =
      algebraMap ℝ ℂ r * inner ℂ (P (m.line.symm 1)) (B (m.line.symm w))
    rw [← Algebra.smul_def, map_smul, map_smul,
      ← algebraMap_smul ℂ r (B (m.line.symm w)), inner_smul_right]

/-- Apply the project's density identity to the scalar coefficient of
P in a complex tangent coordinate and the corresponding Hermitian
functional of B. Scalar conjugation supplies the fixed involution in
this calculation. No derivative of a moving coordinate is involved. -/
theorem contraction_area (P B : T →ₗ[ℝ] V)
    (hP : ∀ u, P (m.J u) = I • P u) (u v : T) :
    m.contraction P B * (m.area u v : ℂ) = mixed (P u) (P v) (B u) (B v) := by
  let e := m.metric.unitVector (LinearEquiv.refl ℂ ℂ)
  let k (z w : ℂ) := z * conj (inner ℂ (P (m.line.symm 1)) (B (m.line.symm w)))
  have hk (z w : ℂ) : k z w = inner ℂ (B (m.line.symm w)) (P (m.line.symm z)) := by
    dsimp only [k]
    rw [m.lineValue P hP z, inner_smul_right, flipInner]
  have h := contraction_density m.metric (LinearEquiv.refl ℂ ℂ)
    (LinearMap.mul ℂ ℂ) scalarConjugation (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (m.scalarTest P B) (m.line u) (m.line v)
  change (k e e + k (I * e) (I * e)) * (m.area u v : ℂ) =
    I * (k (m.line u) (m.line v) - k (m.line v) (m.line u)) at h
  simp only [hk, LinearEquiv.symm_apply_apply] at h
  dsimp only [contraction, firstVector]
  rw [m.J_line]
  exact h

end PlaneMetric

/- A finite disjoint coordinate subdivision gives the usual integral
of a top degree density. We construct it from compactness, so no
partition, domination bound or integrability assumption is needed. -/

structure Division (X : Type*) [TopologicalSpace X] [ChartedSpace ChartPlane X] where
  n : ℕ
  center : Fin n → X
  cell : Fin n → Set ChartPlane
  measurable : ∀ k, MeasurableSet (cell k)
  compact : ∀ k, IsCompact (closure (cell k))
  inside : ∀ k, closure (cell k) ⊆ (chartAt ChartPlane (center k)).target
  partition : ∀ x : X, ∃! k, x ∈ (chartAt ChartPlane (center k)).source ∧
    chartAt ChartPlane (center k) x ∈ cell k

private theorem openPull {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {s : Set Y} {t : Set Z} {f : Y → Z} (hs : IsOpen s)
    (hf : ContinuousOn f s) (ht : IsOpen t) : IsOpen (s ∩ f ⁻¹' t) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  have h₁ := hs.mem_nhds hx.1
  have h₂ : Tendsto f (𝓝 x) (𝓝 (f x)) := (hf x hx.1).continuousAt h₁
  exact inter_mem h₁ (h₂ (ht.mem_nhds hx.2))

private theorem divisionExists (X : Type*) [TopologicalSpace X]
    [ChartedSpace ChartPlane X] [CompactSpace X] : Nonempty (Division X) := by
  classical
  let e (i : X) := chartAt ChartPlane i
  have radius (i : X) : ∃ r : ℝ, 0 < r ∧ closedBall (e i i) r ⊆ (e i).target :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((e i).open_target.mem_nhds ((e i).map_source (mem_chart_source ChartPlane i)))
  let r (i : X) := Classical.choose (radius i)
  have hr (i : X) : 0 < r i ∧ closedBall (e i i) (r i) ⊆ (e i).target :=
    Classical.choose_spec (radius i)
  let U (i : X) := (e i).source ∩ (e i) ⁻¹' ball (e i i) (r i)
  have ho (i : X) : IsOpen (U i) :=
    openPull (e i).open_source (e i).continuousOn Metric.isOpen_ball
  have hu : (univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    refine mem_iUnion.mpr ⟨x, mem_chart_source ChartPlane x, ?_⟩
    change e x x ∈ ball (e x x) (r x)
    exact mem_ball_self (hr x).1
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover U ho hu
  let n := Fintype.card {i : X // i ∈ s}
  let b : {i : X // i ∈ s} ≃ Fin n := Fintype.equivFin _
  let a (k : Fin n) : X := (b.symm k).val
  have cover (x : X) : ∃ k : Fin n, x ∈ U (a k) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨his, hx⟩ := mem_iUnion.mp hi
    refine ⟨b ⟨i, his⟩, ?_⟩
    simpa only [a, Equiv.symm_apply_apply] using hx
  let earlier (k : Fin n) : Set X := ⋃ j < k, U (a j)
  have hearlier (k : Fin n) : IsOpen (earlier k) :=
    isOpen_iUnion (fun j => isOpen_iUnion (fun _ => ho (a j)))
  let pull (k : Fin n) (V : Set X) :=
    (e (a k)).target ∩ (e (a k)).symm ⁻¹' V
  have hp (k : Fin n) (V : Set X) (hv : IsOpen V) : IsOpen (pull k V) :=
    openPull (e (a k)).open_target (e (a k)).continuousOn_symm hv
  let R (k : Fin n) := pull k (U (a k)) \ pull k (earlier k)
  have hcl (k : Fin n) : closure (R k) ⊆ closedBall (e (a k) (a k)) (r (a k)) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro z hz
    have ht : z ∈ (e (a k)).target := hz.1.1
    have hx : (e (a k)).symm z ∈ U (a k) := hz.1.2
    have hb : e (a k) ((e (a k)).symm z) ∈ ball (e (a k) (a k)) (r (a k)) := hx.2
    rw [(e (a k)).right_inv ht] at hb
    exact ball_subset_closedBall hb
  have hmem (k : Fin n) (x : X) (hx : x ∈ (e (a k)).source) (V : Set X) :
      e (a k) x ∈ pull k V ↔ x ∈ V := by
    change (e (a k) x ∈ (e (a k)).target ∧ (e (a k)).symm (e (a k) x) ∈ V) ↔ _
    rw [(e (a k)).left_inv hx]
    exact ⟨fun h => h.2, fun h => ⟨(e (a k)).map_source hx, h⟩⟩
  refine ⟨{ n := n
            center := a
            cell := R
            measurable := fun k => (hp k _ (ho (a k))).measurableSet.diff
              (hp k _ (hearlier k)).measurableSet
            compact := fun k => (isCompact_closedBall _ _).of_isClosed_subset
              isClosed_closure (hcl k)
            inside := fun k => (hcl k).trans (hr (a k)).2
            partition := ?_ }⟩
  intro x
  let ids := Finset.univ.filter (fun k : Fin n => x ∈ U (a k))
  have hne : ids.Nonempty := by
    obtain ⟨k, hk⟩ := cover x
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let m := ids.min' hne
  have hm : x ∈ U (a m) := (Finset.mem_filter.mp (ids.min'_mem hne)).2
  have hle (j : Fin n) (hj : x ∈ U (a j)) : m ≤ j :=
    ids.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨m, ?_, ?_⟩
  · have hx : x ∈ (e (a m)).source := hm.1
    refine ⟨hx, (hmem m x hx (U (a m))).mpr hm, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp ((hmem m x hx (earlier m)).mp h)
    obtain ⟨hlt, hu'⟩ := mem_iUnion.mp hj
    exact (not_lt_of_ge (hle j hu')) hlt
  · intro j hj
    have hu' := (hmem j x hj.1 (U (a j))).mp hj.2.1
    refine le_antisymm (le_of_not_gt ?_) (hle j hu')
    intro hlt
    exact hj.2.2 ((hmem j x hj.1 (earlier j)).mpr
      (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hlt, hm⟩⟩))

def division (X : Type*) [TopologicalSpace X] [ChartedSpace ChartPlane X]
    [CompactSpace X] : Division X := Classical.choice (divisionExists X)

/- Differentiation of the coordinate integrals. The continuous real
linear map twoRe commutes with Bochner integration and finite summation. -/

private def twoRe : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.reCLM + Complex.reCLM)

private theorem twoRe_eq (z : ℂ) : twoRe z = ((2 * z.re : ℝ) : ℂ) := by
  change ((z.re + z.re : ℝ) : ℂ) = _
  rw [two_mul]

private theorem twoRe_conj (z : ℂ) : twoRe z = z + conj z := by
  rw [twoRe_eq]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re, two_mul]
  · simp only [Complex.ofReal_im, Complex.add_im, Complex.conj_im, add_neg_cancel]

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def timeSlope (f : ℝ × ChartPlane → E) (p : ℝ × ChartPlane) : E :=
  fderiv ℝ f p ((1 : ℝ), (0 : ChartPlane))

private theorem timeSlope_cont {U : Set (ℝ × ChartPlane)}
    (ho : IsOpen U) {f : ℝ × ChartPlane → E} (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (timeSlope f) U := by
  intro p hp
  have h : ContinuousAt (fderiv ℝ f) p :=
    (hf.contDiffAt (ho.mem_nhds hp)).continuousAt_fderiv (by simp)
  have hc : ContinuousAt (fun _ : ℝ × ChartPlane => ((1 : ℝ), (0 : ChartPlane))) p :=
    continuousAt_const
  exact (h.clm_apply hc).continuousWithinAt

private theorem timeSlope_deriv {U : Set (ℝ × ChartPlane)}
    (ho : IsOpen U) {f : ℝ × ChartPlane → E} (hf : ContDiffOn ℝ ∞ f U)
    {t : ℝ} {z : ChartPlane} (hp : (t, z) ∈ U) :
    HasDerivAt (fun r : ℝ => f (r, z)) (timeSlope f (t, z)) t := by
  have hd : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : ChartPlane)) t := by
    simpa using ((hasDerivAt_id' t).hasFDerivAt.prodMk
      (hasDerivAt_const t z).hasFDerivAt).hasDerivAt
  have h := (hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  exact h.hasFDerivAt.comp_hasDerivAt t hd

variable [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]

private theorem mixed_cont {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {a b c d : Y → E} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hc : ContinuousOn c S) (hd : ContinuousOn d S) :
    ContinuousOn (fun p => mixed (a p) (b p) (c p) (d p)) S := by
  have hi : ContinuousOn (fun _ : Y => I) S := continuousOn_const
  exact hi.mul ((hd.inner (𝕜 := ℂ) ha).sub (hc.inner (𝕜 := ℂ) hb))

private theorem mixed_deriv {u v : ℝ → E} {a b : E} {t : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun r => mixed (u r) (v r) (u r) (v r))
      (twoRe (mixed (u t) (v t) a b)) t := by
  have h := ((hv.inner (𝕜 := ℂ) hu).sub (hu.inner (𝕜 := ℂ) hv)).const_mul I
  rw [twoRe_conj]
  unfold mixed
  rw [map_mul, Complex.conj_I, map_sub, flipInner, flipInner]
  convert h using 1 <;> ring

private theorem integral_mixed {s : Set ℝ} {U D : Set ChartPlane}
    (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s) (ho : IsOpen U)
    (hd : MeasurableSet D) (hk : IsCompact (closure D)) (hin : closure D ⊆ U)
    {f g : ℝ × ChartPlane → E}
    (hf : ContDiffOn ℝ ∞ f (s ×ˢ U)) (hg : ContDiffOn ℝ ∞ g (s ×ˢ U)) :
    HasDerivAt (fun t : ℝ => ∫ z in D,
      mixed (f (t, z)) (g (t, z)) (f (t, z)) (g (t, z)))
      (twoRe (∫ z in D, mixed (f (0, z)) (g (0, z))
        (timeSlope f (0, z)) (timeSlope g (0, z)))) 0 := by
  let N (p : ℝ × ChartPlane) := mixed (f p) (g p) (f p) (g p)
  let M (p : ℝ × ChartPlane) := mixed (f p) (g p) (timeSlope f p) (timeSlope g p)
  have hN : ContinuousOn N (s ×ˢ U) :=
    mixed_cont hf.continuousOn hg.continuousOn hf.continuousOn hg.continuousOn
  have hM : ContinuousOn M (s ×ˢ U) :=
    mixed_cont hf.continuousOn hg.continuousOn
      (timeSlope_cont (hs.prod ho) hf) (timeSlope_cont (hs.prod ho) hg)
  have hD : ContinuousOn (fun p => twoRe (M p)) (s ×ˢ U) :=
    twoRe.continuous.comp_continuousOn hM
  have hInt (L : ℝ × ChartPlane → ℂ) (hL : ContinuousOn L (s ×ˢ U))
      (t : ℝ) (ht : t ∈ s) : Integrable (fun z => L (t, z)) (volume.restrict D) := by
    have hp : Continuous (fun z : ChartPlane => (t, z)) :=
      continuous_const.prodMk continuous_id
    have hc : ContinuousOn (fun z => L (t, z)) (closure D) :=
      hL.comp hp.continuousOn (fun z hz => ⟨ht, hin hz⟩)
    have hi : IntegrableOn (fun z => L (t, z)) (closure D) volume :=
      hc.integrableOn_compact hk
    exact hi.mono_set subset_closure
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds h0)
  have hprod : closedBall (0 : ℝ) r ×ˢ closure D ⊆ s ×ˢ U :=
    fun _ h => ⟨hsub h.1, hin h.2⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) r).prod hk).exists_bound_of_continuousOn
    (hD.mono hprod)
  have hb : Integrable (fun _ : ChartPlane => C) (volume.restrict D) := by
    have hc : ContinuousOn (fun _ : ChartPlane => C) (closure D) := continuousOn_const
    have hi : IntegrableOn (fun _ : ChartPlane => C) (closure D) volume :=
      hc.integrableOn_compact hk
    exact hi.mono_set subset_closure
  change HasDerivAt (fun t : ℝ => ∫ z in D, N (t, z))
    (twoRe (∫ z in D, M (0, z))) 0
  rw [← ContinuousLinearMap.integral_comp_comm twoRe (hInt M hM 0 h0)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict D) (F := fun t z => N (t, z))
    (F' := fun t z => twoRe (M (t, z))) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds (0 : ℝ) hr)
    (eventually_of_mem (hs.mem_nhds h0) (fun t ht =>
      (hInt N hN t ht).aestronglyMeasurable))
    (hInt N hN 0 h0) (hInt _ hD 0 h0).aestronglyMeasurable ?_ hb ?_).2
  · exact (ae_restrict_mem hd).mono fun z hz t ht =>
      hC (t, z) ⟨ht, subset_closure hz⟩
  · refine (ae_restrict_mem hd).mono ?_
    intro z hz t ht
    have hp : (t, z) ∈ s ×ˢ U := ⟨hsub ht, hin (subset_closure hz)⟩
    exact mixed_deriv (timeSlope_deriv (hs.prod ho) hf hp)
      (timeSlope_deriv (hs.prod ho) hg hp)

end Analysis

private theorem sum_deriv {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (G : ι → ℂ) (h : ∀ i, HasDerivAt (F i) (twoRe (G i)) 0) :
    HasDerivAt (fun t => ∑ i ∈ s, F i t) (twoRe (∑ i ∈ s, G i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, map_add]
    exact (h i).add ih

section Charts

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ChartPlane X]

abbrev RealTangent (x : X) := TangentSpace 𝓘(ℝ, ChartPlane) x

def point (i : X) (z : ChartPlane) : X := (chartAt ChartPlane i).symm z

def chartVector (i : X) (z v : ChartPlane) : RealTangent (point i z) :=
  mfderiv 𝓘(ℝ, ChartPlane) 𝓘(ℝ, ChartPlane) (chartAt ChartPlane i).symm z v

def chartComponents (i x : X) (v : RealTangent x) : ChartPlane :=
  mfderiv 𝓘(ℝ, ChartPlane) 𝓘(ℝ, ChartPlane) (chartAt ChartPlane i) x v

abbrev Form (W : X → Type*) [∀ x, NormedAddCommGroup (W x)]
    [∀ x, NormedSpace ℝ (W x)] :=
  (x : X) → RealTangent x →ₗ[ℝ] W x

end Charts

/-- Smooth families of compatible metrics and complex structures on the
fixed real surface. The positivity condition selects the common orientation
in the oriented real charts. -/
structure SurfaceFamily (X : Type*) [TopologicalSpace X] [ChartedSpace ChartPlane X]
    (s : Set ℝ) where
  fiber : ℝ → (x : X) → PlaneMetric (RealTangent x)
  oriented : ∀ t ∈ s, ∀ (i : X) (z : ChartPlane), z ∈ (chartAt ChartPlane i).target →
    0 < (fiber t (point i z)).area (chartVector i z xAxis) (chartVector i z yAxis)
  smoothMetric : ∀ (i : X) (u v : ChartPlane), ContDiffOn ℝ ∞
    (fun p : ℝ × ChartPlane => (fiber p.1 (point i p.2)).g
      (chartVector i p.2 u) (chartVector i p.2 v))
    (s ×ˢ (chartAt ChartPlane i).target)
  smoothJ : ∀ (i : X) (u : ChartPlane), ContDiffOn ℝ ∞
    (fun p : ℝ × ChartPlane => chartComponents i (point i p.2)
      ((fiber p.1 (point i p.2)).J (chartVector i p.2 u)))
    (s ×ˢ (chartAt ChartPlane i).target)

/-- A fixed smooth Hermitian bundle in local unitary trivializations.
The transition functions are smooth on overlaps. Values of the frame
maps outside their chart domains are arbitrary fiberwise identifications. -/
structure UnitaryAtlas {X : Type*} [TopologicalSpace X] [ChartedSpace ChartPlane X]
    (W : X → Type*) [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℂ (W x)]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [FiniteDimensional ℂ E] where
  frame : (i x : X) → W x ≃L[ℂ] E
  unitary : ∀ (i x : X) (a b : W x),
    inner ℂ (frame i x a) (frame i x b) = inner ℂ a b
  transition : ∀ (i j : X) (w : E), ContDiffOn ℝ ∞
    (fun z : ChartPlane => frame j (point i z) ((frame i (point i z)).symm w))
    ((chartAt ChartPlane i).target ∩
      (chartAt ChartPlane i).symm ⁻¹' (chartAt ChartPlane j).source)

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ChartPlane X]
variable {W : X → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℂ (W x)] [∀ x, NormedSpace ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

def inFrame (H : UnitaryAtlas W E) (P : Form W) (i : X) (v z : ChartPlane) : E :=
  H.frame i (point i z) (P (point i z) (chartVector i z v))

/-- Joint smoothness of the coefficients in fixed real charts and fixed
unitary bundle frames. -/
def SmoothFamily (H : UnitaryAtlas W E) (s : Set ℝ) (Φ : ℝ → Form W) : Prop :=
  ∀ (i : X) (v : ChartPlane), ContDiffOn ℝ ∞
    (fun p : ℝ × ChartPlane => inFrame H (Φ p.1) i v p.2)
    (s ×ˢ (chartAt ChartPlane i).target)

def HasType10 (m : (x : X) → PlaneMetric (RealTangent x)) (P : Form W) : Prop :=
  ∀ (x : X) (u : RealTangent x), P x ((m x).J u) = I • P x u

def part10 (m : (x : X) → PlaneMetric (RealTangent x)) (A : Form W) : Form W :=
  fun x => (m x).project (A x)

/-- Pullback of the metric contraction times the Riemannian area form
to a fixed oriented chart. -/
def pairingCoefficient (m : (x : X) → PlaneMetric (RealTangent x))
    (P B : Form W) (i : X) (z : ChartPlane) : ℂ :=
  (m (point i z)).contraction (P (point i z)) (B (point i z)) *
    ((m (point i z)).area (chartVector i z xAxis) (chartVector i z yAxis) : ℂ)

/-- The integral of the real orthonormal frame sum against dV_g,
computed on the finite disjoint coordinate subdivision of the surface. -/
def pairing [CompactSpace X] (m : (x : X) → PlaneMetric (RealTangent x))
    (P B : Form W) : ℂ :=
  let d := division X
  ∑ k : Fin d.n, ∫ z in d.cell k, pairingCoefficient m P B (d.center k) z

private theorem coefficient_mixed (H : UnitaryAtlas W E)
    (m : (x : X) → PlaneMetric (RealTangent x)) (P B : Form W)
    (ht : HasType10 m P) (i : X) (z : ChartPlane) :
    pairingCoefficient m P B i z = mixed
      (inFrame H P i xAxis z) (inFrame H P i yAxis z)
      (inFrame H B i xAxis z) (inFrame H B i yAxis z) := by
  unfold pairingCoefficient
  rw [(m (point i z)).contraction_area (P (point i z)) (B (point i z)) (ht (point i z))]
  simp only [mixed, inFrame, H.unitary]

private theorem coefficient_project (m : (x : X) → PlaneMetric (RealTangent x))
    (P A : Form W) (ht : HasType10 m P) (i : X) (z : ChartPlane) :
    pairingCoefficient m P (part10 m A) i z = pairingCoefficient m P A i z := by
  unfold pairingCoefficient part10
  rw [(m (point i z)).contraction_project (P (point i z)) (A (point i z)) (ht (point i z))]

private theorem frame_velocity (H : UnitaryAtlas W E) (Φ : ℝ → Form W) (A : Form W)
    (hA : ∀ (x : X) (u : RealTangent x),
      HasDerivAt (fun t => Φ t x u) (A x u) 0)
    (i : X) (v z : ChartPlane) :
    HasDerivAt (fun t => inFrame H (Φ t) i v z) (inFrame H A i v z) 0 := by
  let L : W (point i z) →L[ℝ] E :=
    (H.frame i (point i z)).toContinuousLinearMap.restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hA (point i z) (chartVector i z v))

private theorem cell_variation {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    (g : SurfaceFamily X s) (H : UnitaryAtlas W E) (Φ : ℝ → Form W) (A : Form W)
    (hΦ : SmoothFamily H s Φ) (ht : ∀ t ∈ s, HasType10 (g.fiber t) (Φ t))
    (hA : ∀ (x : X) (u : RealTangent x), HasDerivAt (fun t => Φ t x u) (A x u) 0)
    (i : X) (D : Set ChartPlane) (hd : MeasurableSet D)
    (hk : IsCompact (closure D)) (hin : closure D ⊆ (chartAt ChartPlane i).target) :
    HasDerivAt (fun t => ∫ z in D, pairingCoefficient (g.fiber t) (Φ t) (Φ t) i z)
      (twoRe (∫ z in D, pairingCoefficient (g.fiber 0) (Φ 0)
        (part10 (g.fiber 0) A) i z)) 0 := by
  let f (v : ChartPlane) (p : ℝ × ChartPlane) := inFrame H (Φ p.1) i v p.2
  have hf (v : ChartPlane) : ContDiffOn ℝ ∞ (f v)
      (s ×ˢ (chartAt ChartPlane i).target) := hΦ i v
  have h := integral_mixed hs h0 (chartAt ChartPlane i).open_target
    hd hk hin (hf xAxis) (hf yAxis)
  have hv (v z : ChartPlane) (hz : z ∈ D) :
      timeSlope (f v) (0, z) = inFrame H A i v z := by
    have hp : ((0 : ℝ), z) ∈ s ×ˢ (chartAt ChartPlane i).target :=
      ⟨h0, hin (subset_closure hz)⟩
    exact (timeSlope_deriv (hs.prod (chartAt ChartPlane i).open_target) (hf v) hp).unique
      (frame_velocity H Φ A hA i v z)
  have hm : (∫ z in D, pairingCoefficient (g.fiber 0) (Φ 0)
      (part10 (g.fiber 0) A) i z) =
      ∫ z in D, mixed (f xAxis (0, z)) (f yAxis (0, z))
        (timeSlope (f xAxis) (0, z)) (timeSlope (f yAxis) (0, z)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hd] with z hz
    rw [coefficient_project _ _ _ (ht 0 h0), hv xAxis z hz, hv yAxis z hz]
    exact coefficient_mixed H _ _ _ (ht 0 h0) i z
  rw [hm]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds h0] with t ht'
  apply integral_congr_ae
  filter_upwards with z
  simp only [f, coefficient_mixed H _ _ _ (ht t ht')]

/-- First variation of the squared norm of a moving Higgs form.
The velocity is evaluated on fixed real tangent vectors before taking
its type (1,0) projection at time zero. The real answer is embedded in
ℂ because the integrated Hermitian pairing is complex valued. -/
theorem firstVariation [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ, ChartPlane) ∞ X]
    {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    (g : SurfaceFamily X s) (H : UnitaryAtlas W E)
    (Φ : ℝ → Form W) (A : Form W)
    (hΦ : SmoothFamily H s Φ)
    (ht : ∀ t ∈ s, HasType10 (g.fiber t) (Φ t))
    (hA : ∀ (x : X) (u : RealTangent x), HasDerivAt (fun t => Φ t x u) (A x u) 0) :
    HasDerivAt (fun t => pairing (g.fiber t) (Φ t) (Φ t))
      ((2 * (pairing (g.fiber 0) (Φ 0) (part10 (g.fiber 0) A)).re : ℝ) : ℂ) 0 := by
  let d := division X
  rw [← twoRe_eq]
  exact sum_deriv (Finset.univ : Finset (Fin d.n))
    (fun k t => ∫ z in d.cell k,
      pairingCoefficient (g.fiber t) (Φ t) (Φ t) (d.center k) z)
    (fun k => ∫ z in d.cell k,
      pairingCoefficient (g.fiber 0) (Φ 0) (part10 (g.fiber 0) A) (d.center k) z)
    (fun k => cell_variation hs h0 g H Φ A hΦ ht hA
      (d.center k) (d.cell k) (d.measurable k) (d.compact k) (d.inside k))

end Surface

end ComplexFiberBundle.Geometry.Energy.MovingHiggsNormVariation

end
