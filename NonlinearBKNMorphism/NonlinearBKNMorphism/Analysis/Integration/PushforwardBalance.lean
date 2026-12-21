import NonlinearBKNMorphism.Analysis.Integration.FiberColumns
import NonlinearBKNMorphism.Analysis.Integration.Vanishing

/-!
# Pushing forward the balanced form in Remark 5.36

On a product chart the coefficients of the horizontal block are fiber
densities. Integrate that block fiberwise. The source column equation
expresses the base divergence of the integrand as a vertical divergence
with the opposite sign. Stokes on the compact fiber therefore proves
closedness on the base before choosing a root of the positive form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Filter VolumeAtlas
open scoped Manifold Topology

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}

/-- An adapted product cover. The two blocks of a base column are
specified at order zero relative to the same fiber measure. The vertical
block represents a single vector field on the fixed model fiber. -/
structure FiberBlocks (g : Balanced T n) (A : VolumeAtlas σ τ) (C : VolumeAtlas δ dV)
    (π : X → S) where
  patch : Fin A.count → Fin C.count → Fin T.count
  index : (Fin A.dim ⊕ Fin C.dim) ≃ Fin T.dim
  base : ∀ j, T.basis (index (.inl j)) = (A.basis j,0)
  vertical : ∀ r, T.basis (index (.inr r)) = (0,C.basis r)
  fiber : ∀ i b, b ∈ (A.patch i).chart.target →
    F ≃ {x // π x = (A.patch i).chart.symm b}
  inside : ∀ i b hb a y, y ∈ (C.patch a).chart.source →
    (fiber i b hb y).val ∈ (T.patch (patch i a)).chart.source
  product : ∀ i b hb a y, y ∈ (C.patch a).chart.source →
    (T.patch (patch i a)).chart (fiber i b hb y).val = (b,(C.patch a).chart y)
  H : Fin A.count → Fin A.dim → Fin A.dim → B → F → ℝ
  Z : Fin A.count → Fin A.dim → B → (y : F) → TangentSpace 𝓘(ℝ,V) y
  horizontal_block : ∀ i j l b, b ∈ (A.patch i).chart.target →
    ∀ a y, y ∈ (C.patch a).chart.source →
    H i j l b y = (C.patch a).jac y *
      g.D (patch i a) (index (.inl j)) (index (.inl l)) (b,(C.patch a).chart y)
  vertical_block : ∀ i l b, b ∈ (A.patch i).chart.target →
    ∀ a r z, z ∈ (C.patch a).chart.target →
    C.weighted (Z i l b) a r z = g.D (patch i a) (index (.inr r)) (index (.inl l)) (b,z)

namespace FiberBlocks
variable (P : FiberBlocks g A C π)

theorem in_product (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (a : Fin C.count) (z : V) (hz : z ∈ (C.patch a).chart.target) :
    (b,z) ∈ (T.patch (P.patch i a)).chart.target := by
  have hy := (C.patch a).chart.map_target hz
  have h := (T.patch (P.patch i a)).chart.map_source (P.inside i b hb a _ hy)
  rw [P.product i b hb a _ hy, (C.patch a).chart.right_inv hz] at h
  exact h

def column (i : Fin A.count) (j l : Fin A.dim) : FiberColumn C (A.patch i).chart.target where
  value := P.H i j l
  coord a := g.D (P.patch i a) (P.index (.inl j)) (P.index (.inl l))
  smooth a b hb z hz := g.smooth _ _ _ _ (P.in_product i b hb a z hz)
  represents a b hb := P.horizontal_block i j l b hb a

/-- Coordinates of the pushforward of the balanced form. -/
def push (i : Fin A.count) (j l : Fin A.dim) (b : B) : ℝ := ∫ y, P.H i j l b y ∂δ

def horizontalDiv (i : Fin A.count) (l : Fin A.dim) (b : B) (y : F) : ℝ :=
  ∑ j, fderiv ℝ (fun c => P.H i j l c y) b (A.basis j)

private theorem vertical_germ (i : Fin A.count) (l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (a : Fin C.count) (r : Fin C.dim)
    (z : V) (hz : z ∈ (C.patch a).chart.target) :
    C.weighted (P.Z i l b) a r =ᶠ[𝓝 z] (fun w =>
      g.D (P.patch i a) (P.index (.inr r)) (P.index (.inl l)) (b,w)) :=
  ((C.patch a).chart.open_target.eventually_mem hz).mono (P.vertical_block i l b hb a r)

private theorem vertical_derivative (i : Fin A.count) (l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (a : Fin C.count) (r : Fin C.dim)
    (z : V) (hz : z ∈ (C.patch a).chart.target) :
    fderiv ℝ (C.weighted (P.Z i l b) a r) z (C.basis r) =
      fderiv ℝ (g.D (P.patch i a) (P.index (.inr r)) (P.index (.inl l))) (b,z)
        (0,C.basis r) := by
  have hd := ((g.smooth (P.patch i a) (P.index (.inr r)) (P.index (.inl l)) _
    (P.in_product i b hb a z hz)).differentiableAt one_ne_zero).hasFDerivAt.comp z
      ((hasFDerivAt_const b z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  rw [((hd.congr_of_eventuallyEq (P.vertical_germ i l b hb a r z hz))).fderiv]
  simp

/-- The base divergence of the horizontal block is the negative of
the divergence of the vertical block, before integrating. -/
theorem vertical_divergence (i : Fin A.count) (l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) :
    C.HasDivergence (P.Z i l b) (fun y => -P.horizontalDiv i l b y) := by
  constructor
  · intro a r z hz
    refine ContDiffAt.congr_of_eventuallyEq ?_ (P.vertical_germ i l b hb a r z hz)
    exact (g.smooth _ _ _ _ (P.in_product i b hb a z hz)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  intro a y hy
  let z := (C.patch a).chart y
  have hz : z ∈ (C.patch a).chart.target := (C.patch a).chart.map_source hy
  have h := g.closed (P.patch i a) (P.index (.inl l)) _ (P.in_product i b hb a z hz)
  rw [← P.index.sum_comp, Fintype.sum_sum_type] at h
  simp only [P.base, P.vertical] at h
  have hor (j : Fin A.dim) :
      fderiv ℝ (fun c => P.H i j l c y) b (A.basis j) = (C.patch a).jac y *
        fderiv ℝ (g.D (P.patch i a) (P.index (.inl j)) (P.index (.inl l))) (b,z) (A.basis j,0) :=
    (P.column i j l).coordinate_derivative (A.patch i).chart.open_target hb a y hy (A.basis j)
  unfold horizontalDiv divIn
  simp only [hor, ← Finset.mul_sum]
  rw [← mul_neg, neg_eq_iff_add_eq_zero.mpr h]
  exact congrArg ((C.patch a).jac y * ·) (Finset.sum_congr rfl fun j _ =>
    (P.vertical_derivative i l b hb a j z hz).symm)

variable [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV]

omit [FiniteDimensional ℝ V] in
theorem smooth (i : Fin A.count) (j l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) : ContDiffAt ℝ 1 (P.push i j l) b :=
  (P.column i j l).push_smooth (A.patch i).chart.open_target hb

/-- The column equation on the base. Differentiation and integrability
are obtained from compactly supported local representatives. -/
theorem closed (i : Fin A.count) (l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) :
    ∑ j, fderiv ℝ (P.push i j l) b (A.basis j) = 0 := by
  have hp (j : Fin A.dim) := (P.column i j l).push_derivative
    (A.patch i).chart.open_target hb (A.basis j)
  have eq : (∑ j, fderiv ℝ (P.push i j l) b (A.basis j)) =
      ∫ y, P.horizontalDiv i l b y ∂δ := by
    exact (Finset.sum_congr rfl (fun j _ => (hp j).2)).trans
      (integral_finsetSum _ (fun j _ => (hp j).1)).symm
  rw [eq]
  have hs := (P.vertical_divergence i l b hb).stokes.2
  rw [integral_neg, neg_eq_zero] at hs
  exact hs

section Positivity

/-- Evaluate a bilinear test in the projected source frame. -/
def test (q : B →L[ℝ] B →L[ℝ] ℝ) (p : Fin T.count) (x : X) : ℝ :=
  ∑ r, (q (g.v p x r).1 (g.w p x r).1 - q (g.w p x r).1 (g.v p x r).1)

def coefficient (i : Fin A.count) (b : B) (q : B →L[ℝ] B →L[ℝ] ℝ) (y : F) : ℝ :=
  ∑ j, ∑ l, P.H i j l b y * q (A.basis j) (A.basis l)

omit [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] in
theorem coefficient_integral (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (q : B →L[ℝ] B →L[ℝ] ℝ) :
    Integrable (P.coefficient i b q) δ ∧
    (∫ y, P.coefficient i b q y ∂δ) =
      ∑ j, ∑ l, P.push i j l b * q (A.basis j) (A.basis l) := by
  have h (j l : Fin A.dim) : Integrable (fun y => P.H i j l b y * q (A.basis j) (A.basis l)) δ :=
    ((P.column i j l).value_integral hb).1.mul_const _
  have hi (j : Fin A.dim) : Integrable (fun y => ∑ l,
      P.H i j l b y * q (A.basis j) (A.basis l)) δ :=
    integrable_finsetSum _ (fun l _ => h j l)
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  unfold coefficient
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun l _ => h j l)]
  simp only [integral_mul_const, push]

omit [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] in
theorem coefficient_test (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (q : B →L[ℝ] B →L[ℝ] ℝ) (a : Fin C.count) (y : F) (hy : y ∈ (C.patch a).chart.source) :
    let x := (P.fiber i b hb y).val
    (T.patch (P.patch i a)).jac x * P.coefficient i b q y =
      (C.patch a).jac y * test (g := g) q (P.patch i a) x := by
  let x := (P.fiber i b hb y).val
  let p := P.patch i a
  let z := (b,(C.patch a).chart y)
  let pr := ContinuousLinearMap.fst ℝ B V
  have h := g.inverse p x (P.inside i b hb a y hy) (q.bilinearComp pr pr)
  have proj (r : Fin T.dim) :
      (∑ l, g.D p r l z * q (T.basis r).1 (T.basis l).1) =
      ∑ l, g.D p r (P.index (.inl l)) z * q (T.basis r).1 (A.basis l) := by
    rw [← P.index.sum_comp, Fintype.sum_sum_type]
    simp [P.base, P.vertical]
  have sub : (T.patch p).chart x = z := P.product i b hb a y hy
  have fst (u : B × V) : pr u = u.1 := rfl
  simp only [sub, ContinuousLinearMap.bilinearComp_apply, fst, proj] at h
  rw [← P.index.sum_comp, Fintype.sum_sum_type] at h
  simp only [P.base, P.vertical, map_zero, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero] at h
  change (T.patch p).jac x * P.coefficient i b q y = (C.patch a).jac y * test (g := g) q p x
  unfold test
  rw [← h]
  simp only [coefficient, P.horizontal_block i _ _ b hb a y hy, mul_assoc,
    ← Finset.mul_sum, z, p]
  ring

/-- Strict positivity of a bilinear test survives fiber integration.
The input concerns only the original frame, projected to the base. -/
theorem push_positive [Nonempty F] (i : Fin A.count) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (q : B →L[ℝ] B →L[ℝ] ℝ)
    (hp : ∀ a y, y ∈ (C.patch a).chart.source →
      0 < test (g := g) q (P.patch i a) (P.fiber i b hb y).val) :
    0 < ∑ j, ∑ l, P.push i j l b * q (A.basis j) (A.basis l) := by
  have pos (y : F) : 0 < P.coefficient i b q y := by
    obtain ⟨a,ha⟩ := C.covers y
    have h := P.coefficient_test i b hb q a y ha
    have hm := mul_pos ((C.patch a).positive y ha) (hp a y ha)
    rw [← h] at hm
    exact pos_of_mul_pos_right hm ((T.patch _).positive _ (P.inside i b hb a y ha)).le
  obtain ⟨hi,he⟩ := P.coefficient_integral i b hb q
  rw [← he, integral_pos_iff_support_of_nonneg (fun y => (pos y).le) hi]
  have hu : Function.support (P.coefficient i b q) = Set.univ :=
    Set.eq_univ_of_forall fun y => (pos y).ne'
  rw [hu]
  let _ := C.openPos
  exact isOpen_univ.measure_pos δ Set.univ_nonempty

/-- Strict positivity on covectors. The hypotheses say that the source
frame projects to J-pairs spanning the base as a real vector space.
There is no positivity assumption on the integrals. -/
theorem push_covector_positive [Nonempty F] (i : Fin A.count) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (J : B →L[ℝ] B) (hJ : ∀ u, J (J u) = -u)
    (pair : ∀ a y, y ∈ (C.patch a).chart.source → ∀ r,
      let p := P.patch i a
      let x := (P.fiber i b hb y).val
      J (g.v p x r).1 = (g.w p x r).1)
    (spans : ∀ a y, y ∈ (C.patch a).chart.source →
      let p := P.patch i a
      let x := (P.fiber i b hb y).val
      Submodule.span ℝ (Set.range (fun r => (g.v p x r).1) ∪
        Set.range (fun r => (g.w p x r).1)) = ⊤)
    (c : B →L[ℝ] ℝ) (hc : c ≠ 0) :
    0 < ∑ j, ∑ l, P.push i j l b * (c (A.basis j) * -c (J (A.basis l))) := by
  let q := c.smulRight (-(c.comp J))
  apply P.push_positive i b hb q
  intro a y hy
  let p := P.patch i a
  let x := (P.fiber i b hb y).val
  let u (r : Fin n) := (g.v p x r).1
  let v (r : Fin n) := (g.w p x r).1
  have h (r) : q (u r) (v r) - q (v r) (u r) = c (u r) ^ 2 + c (v r) ^ 2 := by
    have e : J (u r) = v r := pair a y hy r
    have e' : J (v r) = -u r := by rw [← e, hJ]
    change c (u r) * -c (J (v r)) - c (v r) * -c (J (u r)) = _
    rw [e', e, map_neg]
    ring
  change 0 < ∑ r, (q (u r) (v r) - q (v r) (u r))
  simp_rw [h]
  have nn (r : Fin n) : 0 ≤ c (u r) ^ 2 + c (v r) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun r _ => nn r))
  intro hz
  have each (r) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => nn r)).mp hz.symm r (Finset.mem_univ _)
  have zero (r) : c (u r) = 0 ∧ c (v r) = 0 := by
    have e := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp (each r)
    exact ⟨sq_eq_zero_iff.mp e.1, sq_eq_zero_iff.mp e.2⟩
  have top : (⊤ : Submodule ℝ B) ≤ LinearMap.ker c.toLinearMap := by
    rw [← spans a y hy, Submodule.span_le]
    rintro _ (⟨r,rfl⟩ | ⟨r,rfl⟩)
    · exact (zero r).1
    · exact (zero r).2
  exact hc (ContinuousLinearMap.ext fun t => top (Submodule.mem_top (x := t)))

end Positivity

omit [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] in
/-- Skew symmetry of the pushforward is inherited from the original
balanced bivector. The formula is tested against arbitrary bilinear maps. -/
theorem push_skew (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (q : B →L[ℝ] B →L[ℝ] ℝ) :
    (∑ j, ∑ l, P.push i j l b * q (A.basis l) (A.basis j)) =
      -(∑ j, ∑ l, P.push i j l b * q (A.basis j) (A.basis l)) := by
  have eq : P.coefficient i b q.flip = -P.coefficient i b q := by
    funext y
    obtain ⟨a,ha⟩ := C.covers y
    have h := P.inside i b hb a y ha
    apply mul_left_cancel₀ ((T.patch _).positive _ h).ne'
    rw [Pi.neg_apply, mul_neg, P.coefficient_test i b hb q.flip a y ha,
      P.coefficient_test i b hb q a y ha, ← mul_neg]
    simp only [test, ContinuousLinearMap.flip_apply, ← Finset.sum_neg_distrib, neg_sub]
  have hp := (P.coefficient_integral i b hb q.flip).2
  simp only [eq, Pi.neg_apply, integral_neg, (P.coefficient_integral i b hb q).2] at hp
  exact hp.symm


omit [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] in
/-- The bivector obtained by fiber integration has type (1,1) if the two
projected vectors in each source pair differ by the base complex structure. -/
theorem push_invariant (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (J : B →L[ℝ] B) (hJ : ∀ u, J (J u) = -u)
    (pair : ∀ a y, y ∈ (C.patch a).chart.source → ∀ r,
      let p := P.patch i a
      let x := (P.fiber i b hb y).val
      J (g.v p x r).1 = (g.w p x r).1)
    (q : B →L[ℝ] B →L[ℝ] ℝ) :
    (∑ j, ∑ l, P.push i j l b * q (J (A.basis j)) (J (A.basis l))) =
      ∑ j, ∑ l, P.push i j l b * q (A.basis j) (A.basis l) := by
  have eq : P.coefficient i b (q.bilinearComp J J) = P.coefficient i b q := by
    funext y
    obtain ⟨a,ha⟩ := C.covers y
    let x := (P.fiber i b hb y).val
    let p := P.patch i a
    apply mul_left_cancel₀ ((T.patch p).positive x (P.inside i b hb a y ha)).ne'
    rw [P.coefficient_test i b hb _ a y ha, P.coefficient_test i b hb _ a y ha]
    apply congrArg ((C.patch a).jac y * ·)
    refine Finset.sum_congr rfl fun r _ => ?_
    let u := (g.v p x r).1
    let v := (g.w p x r).1
    have e : J u = v := pair a y ha r
    have e' : J v = -u := by rw [← e,hJ]
    change q (J u) (J v) - q (J v) (J u) = q u v - q v u
    rw [e', e, map_neg, map_neg, neg_apply]
    ring
  have h := (P.coefficient_integral i b hb (q.bilinearComp J J)).2
  rw [eq, (P.coefficient_integral i b hb q).2] at h
  exact h.symm

/-- Given an algebraic realization of the pushforward by pairs of
vectors, its differential equation is now the balanced condition. -/
def toBalanced {m : ℕ} (v w : Fin A.count → S → Fin m → B)
    (hinv : ∀ i s, s ∈ (A.patch i).chart.source → ∀ q : B →L[ℝ] B →L[ℝ] ℝ,
      (A.patch i).jac s *
        (∑ j, ∑ l, P.push i j l ((A.patch i).chart s) * q (A.basis j) (A.basis l)) =
        ∑ r, (q (v i s r) (w i s r) - q (w i s r) (v i s r))) :
    Balanced A m where
  D := P.push
  v := v
  w := w
  smooth := P.smooth
  closed := P.closed
  inverse := hinv

/-- A representation of the pushforward bivector by pairs of real
vectors. These pairs need not be a unitary frame. This realizes the
column equations for integration by parts without a metric root. -/
def columnBalance : Balanced A A.dim :=
  P.toBalanced (fun _ _ j => A.basis j)
    (fun i s j => ((A.patch i).jac s / 2) •
      ∑ l, P.push i j l ((A.patch i).chart s) • A.basis l) (by
    intro i s hs q
    have h := P.push_skew i _ ((A.patch i).chart.map_source hs) q
    simp only [map_smul, map_sum, sum_apply, smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [h]
    ring)

end FiberBlocks
end NonlinearBKNMorphism.Bochner
