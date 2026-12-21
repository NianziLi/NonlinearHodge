import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (Coord Bilinear axis Seg t0 t1)

namespace NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

/- Li–Sheng, arXiv:2602.13838v3, §5, Harmonic maps to (ℋ₀,g_{L²}),
   equations Mabuchi-metric, Christoffel-symbol and geodesic-eq.
   This is the smooth geodesic step in the proof of Proposition 5.28
   near line 2219.

   The main theorem imposes the subsection's compactness and
   connectedness conventions. We use the normalized potential slice
   I⁻¹(0). Embedded submanifolds are defined by smooth local straightening
   charts for the C-infinity topology on potentials. The ambient
   covariant derivative uses the paper's explicit Levi-Civita formula.
   Vanishing of the second fundamental form makes the acceleration
   tangent, so the induced geodesic equation tests against the
   acceleration itself. Finally the maximum principle and an affine
   correction give the prescribed representatives. The componentwise
   version also records the adjustment for disconnected manifolds. -/

variable {n : ℕ}

def rot (d : ℕ) : Coord d →L[ℝ] Coord d :=
  Complex.I • ContinuousLinearMap.id ℝ (Coord d)

private lemma twice (x : Coord n) :
    Complex.I • (Complex.I • x) = -x := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The real form i∂∂̄ of a potential, computed from its real Hessian.
    The convention for dᶜ is -df ∘ J / 2. -/
def levi (H : Bilinear n) : Bilinear n :=
  let S := H.comp (rot n)
  let T := H.flip.comp (rot n)
  (1/4 : ℝ) • ((T + S) - (T.flip + S.flip))

private lemma levi_apply (H : Bilinear n) (x y : Coord n) :
    levi H x y = (1/4 : ℝ) *
      ((H y (Complex.I • x) + H (Complex.I • x) y) -
       (H x (Complex.I • y) + H (Complex.I • y) x)) := rfl

private lemma levi_diag (H : Bilinear n) (x : Coord n) :
    levi H x (Complex.I • x) =
      (H x x + H (Complex.I • x) (Complex.I • x)) / 2 := by
  rw [levi_apply, twice]
  simp only [map_neg, ContinuousLinearMap.neg_apply]
  ring

private lemma levi_j (H : Bilinear n) (x y : Coord n) :
    levi H (Complex.I • x) (Complex.I • y) = levi H x y := by
  rw [levi_apply, levi_apply, twice, twice]
  simp only [map_neg, ContinuousLinearMap.neg_apply]
  ring

def Positive (A : Bilinear n) : Prop :=
  ∀ x : Coord n, x ≠ 0 → 0 < A x (Complex.I • x)

def JInvariant (A : Bilinear n) : Prop :=
  ∀ x y : Coord n, A (Complex.I • x) (Complex.I • y) = A x y

abbrev AxisIndex (d : ℕ) := Fin d × Bool

private lemma axis_expansion (w : AxisIndex n → ℝ) (k : Fin n) :
    (∑ i : AxisIndex n, w i • axis i) k =
      (w (k,false) : ℂ) + (w (k,true) : ℂ) * Complex.I := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [Fintype.sum_bool, axis, Complex.real_smul, add_comm]
  · intro i _ hi
    simp [Fintype.sum_bool, axis, hi, Ne.symm hi]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private def encode (p : Coord n →L[ℝ] ℝ) : Coord n :=
  fun i => ⟨p (axis (i,false)), p (axis (i,true))⟩

private lemma encode_injective : Function.Injective (encode (n := n)) := by
  intro p q h
  have hf : ∀ i : AxisIndex n, p (axis i) = q (axis i) := by
    rintro ⟨i,b⟩
    cases b with
    | false => exact congrArg Complex.re (congrFun h i)
    | true => exact congrArg Complex.im (congrFun h i)
  apply ContinuousLinearMap.ext
  intro v
  let w : AxisIndex n → ℝ := fun i =>
    if i.2 then (v i.1).im else (v i.1).re
  have hs : (∑ i, w i • axis i) = v := by
    funext k
    rw [axis_expansion]
    apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
  rw [← hs]
  simp only [map_sum, map_smul, hf]

private def flat (A : Bilinear n) : Coord n →ₗ[ℝ] Coord n where
  toFun x := encode ((A x).comp (rot n))
  map_add' := by
    intro x y
    funext i
    apply Complex.ext <;> simp [encode]
  map_smul' := by
    intro r x
    funext i
    apply Complex.ext <;> simp [encode, Complex.real_smul]

private lemma flat_injective {A : Bilinear n} (hA : Positive A) :
    Function.Injective (flat A) := by
  intro x y h
  have he : (A (x-y)).comp (rot n) = (A 0).comp (rot n) := by
    apply encode_injective
    change flat A (x-y) = flat A 0
    rw [map_sub, h, sub_self, map_zero]
  by_contra hn
  have hh := congrArg (fun L : Coord n →L[ℝ] ℝ => L (x-y)) he
  change A (x-y) (Complex.I • (x-y)) = A 0 (Complex.I • (x-y)) at hh
  rw [map_zero] at hh
  exact (hA (x-y) (sub_ne_zero.mpr hn)).ne' hh

/-- Raising a covector with the real metric g(x,y) = ω(x,Jy). -/
def gradient (A : Bilinear n) (p : Coord n →L[ℝ] ℝ) : Coord n :=
  Function.invFun (flat A) (encode p)

private lemma gradient_spec {A : Bilinear n} (hA : Positive A)
    (p : Coord n →L[ℝ] ℝ) :
    (A (gradient A p)).comp (rot n) = p := by
  have hs : Function.Surjective (flat A) := by
    first
    | exact (LinearMap.injective_iff_surjective (flat A)).mp (flat_injective hA)
    | exact LinearMap.injective_iff_surjective.mp (flat_injective hA)
  apply encode_injective
  exact Function.rightInverse_invFun hs (encode p)

private lemma gradient_rot {A : Bilinear n} (hA : Positive A)
    (hJ : JInvariant A) (p : Coord n →L[ℝ] ℝ) :
    gradient A (p.comp (rot n)) = -(Complex.I • gradient A p) := by
  apply flat_injective hA
  change encode ((A (gradient A (p.comp (rot n)))).comp (rot n)) =
    encode ((A (-(Complex.I • gradient A p))).comp (rot n))
  rw [gradient_spec hA]
  apply congrArg encode
  apply ContinuousLinearMap.ext
  intro y
  change p (Complex.I • y) = A (-(Complex.I • gradient A p)) (Complex.I • y)
  have he : A (gradient A p) (Complex.I • (Complex.I • y)) = p (Complex.I • y) :=
    congrArg (fun L : Coord n →L[ℝ] ℝ => L (Complex.I • y)) (gradient_spec hA p)
  rw [twice, map_neg] at he
  rw [map_neg, ContinuousLinearMap.neg_apply, hJ (gradient A p) y]
  exact he.symm

/-- The real and imaginary covectors of ∂f are df/2 and -(df ∘ J)/2.
    The squared Hermitian norm is the sum of their squared dual norms. -/
def partialNormSq (A : Bilinear n) (p : Coord n →L[ℝ] ℝ) : ℝ :=
  let q := p.comp (rot n)
  (A (gradient A p) (Complex.I • gradient A p) +
   A (gradient A q) (Complex.I • gradient A q)) / 4

private lemma partialNormSq_eq {A : Bilinear n} (hA : Positive A)
    (hJ : JInvariant A) (p : Coord n →L[ℝ] ℝ) :
    partialNormSq A p = A (gradient A p) (Complex.I • gradient A p) / 2 := by
  simp only [partialNormSq, gradient_rot hA hJ, smul_neg, map_neg,
    ContinuousLinearMap.neg_apply, neg_neg,
    hJ (gradient A p) (Complex.I • gradient A p)]
  ring

/-- The Christoffel-symbol formula in §5 in real coordinates. -/
def christoffel (A : Bilinear n) (p q : Coord n →L[ℝ] ℝ) : ℝ :=
  -(1/2 : ℝ) * A (gradient A p) (Complex.I • gradient A q)

private lemma diagonal_equation {A : Bilinear n} (hA : Positive A)
    (hJ : JInvariant A) (p : Coord n →L[ℝ] ℝ) (a : ℝ)
    (h : a + christoffel A p p = 0) : a - partialNormSq A p = 0 := by
  rw [partialNormSq_eq hA hJ]
  unfold christoffel at h
  linarith

def realGram (A : Bilinear n) : Matrix (AxisIndex n) (AxisIndex n) ℝ :=
  fun i j => A (axis i) (Complex.I • axis j)

def density (A : Bilinear n) : ℝ := Real.sqrt |(realGram A).det|

private lemma axes_independent (w : AxisIndex n → ℝ) (hw : w ≠ 0) :
    (∑ i, w i • axis i) ≠ (0 : Coord n) := by
  intro he
  apply hw
  funext i
  obtain ⟨k,b⟩ := i
  have hk := congrFun he k
  rw [axis_expansion] at hk
  cases b with
  | false => simpa using congrArg Complex.re hk
  | true => simpa using congrArg Complex.im hk

private lemma density_pos (A : Bilinear n) (hA : Positive A) :
    0 < density A := by
  unfold density
  apply Real.sqrt_pos.mpr
  apply abs_pos.mpr
  intro he
  rw [← Matrix.exists_mulVec_eq_zero_iff] at he
  obtain ⟨w,hw,he⟩ := he
  let u : Coord n := ∑ i, w i • axis i
  have hi : ∀ i : AxisIndex n, A (axis i) (Complex.I • u) = 0 := by
    intro i
    have h := congrFun he i
    change (∑ j, A (axis i) (Complex.I • axis j) * w j) = 0 at h
    dsimp only [u]
    rw [Finset.smul_sum, map_sum]
    simp_rw [smul_comm Complex.I, map_smul, smul_eq_mul]
    simpa only [mul_comm] using h
  have hz : A u (Complex.I • u) = 0 := by
    change A.flip (Complex.I • u) (∑ i, w i • axis i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    change w i • A (axis i) (Complex.I • u) = (0 : ℝ)
    rw [hi i, smul_zero]
  exact (ne_of_gt (hA u (axes_independent w hw))) hz

private lemma density_cont {X : Type*} [TopologicalSpace X]
    {x : X} {A : X → Bilinear n}
    (h : ∀ v w, ContinuousAt (fun z => A z v w) x) :
    ContinuousAt (fun z => density (A z)) x := by
  have hc : ContinuousAt (fun z => realGram (A z)) x := by
    change ContinuousAt (fun z (i j : AxisIndex n) =>
      A z (axis i) (Complex.I • axis j)) x
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact h (axis i) (Complex.I • axis j)
  have hi : Continuous (fun B : Matrix (AxisIndex n) (AxisIndex n) ℝ => B) :=
    continuous_id
  have hd : Continuous (fun B : Matrix (AxisIndex n) (AxisIndex n) ℝ =>
      Real.sqrt |B.det|) := hi.matrix_det.abs.sqrt
  exact hd.continuousAt.comp hc

private lemma near_continuous {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {x : X} {a b : X → Z}
    (he : a =ᶠ[𝓝 x] b) (hc : ContinuousAt b x) : ContinuousAt a x := by
  have hs : {y : X | a y = b y} ∈ 𝓝 x := he
  have hx : a x = b x := mem_of_mem_nhds hs
  intro U hU
  change U ∈ 𝓝 (a x) at hU
  rw [hx] at hU
  have hn : ∀ᶠ y in 𝓝 x, b y ∈ U := hc hU
  change ∀ᶠ y in 𝓝 x, a y ∈ U
  filter_upwards [he, hn] with y hy hyU
  change a y = b y at hy
  rw [hy]
  exact hyU

private lemma smooth_differential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x := by
  exact hf.fderiv_right (by simp)

section Charts

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord d) M]

abbrev chrt (p : M) := chartAt (Coord d) p

def Smooth (u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ p : M,
    ContDiffOn ℝ ∞ (u ∘ (chrt d p).symm) (chrt d p).target

/-- A smooth real closed positive (1,1)-form in holomorphic charts.
    The final field is the tensor transformation rule on overlaps. -/
structure KahlerReference (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coord d) M] where
  coeff : M → Coord d → Bilinear d
  smooth : ∀ p, ContDiffOn ℝ ∞ (coeff p) (chrt d p).target
  skew : ∀ p z, z ∈ (chrt d p).target → ∀ x y,
    coeff p z x y = -coeff p z y x
  invariant : ∀ p z, z ∈ (chrt d p).target → JInvariant (coeff p z)
  positive : ∀ p z, z ∈ (chrt d p).target → Positive (coeff p z)
  closed : ∀ p z, z ∈ (chrt d p).target → ∀ x y w,
    fderiv ℝ (coeff p) z x y w + fderiv ℝ (coeff p) z y w x +
      fderiv ℝ (coeff p) z w x y = 0
  overlap : ∀ p q z, z ∈ (chrt d p).target →
    (chrt d p).symm z ∈ (chrt d q).source → ∀ x y,
    let T := (chrt d q) ∘ (chrt d p).symm
    coeff p z x y = coeff q (T z) (fderiv ℝ T z x) (fderiv ℝ T z y)

end Charts

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]

def kahlerAt (K : KahlerReference n Y) (u : Y → ℝ) (p : Y) (z : Coord n) :
    Bilinear n :=
  K.coeff p z + levi (fderiv ℝ (fderiv ℝ (u ∘ (chrt n p).symm)) z)

def PositivePotential (K : KahlerReference n Y) (u : Y → ℝ) : Prop :=
  ∀ p z, z ∈ (chrt n p).target → Positive (kahlerAt K u p z)

private lemma kahler_invariant (K : KahlerReference n Y) (u : Y → ℝ)
    (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
    JInvariant (kahlerAt K u p z) := by
  intro x y
  simp only [kahlerAt, ContinuousLinearMap.add_apply, K.invariant p z hz x y, levi_j]

private lemma eval_continuous {X : Type*} [TopologicalSpace X]
    {x : X} {A : X → Bilinear n} (hA : ContinuousAt A x) (v w : Coord n) :
    ContinuousAt (fun z => A z v w) x := by
  have h : Continuous (fun B : Bilinear n => B v w) := by fun_prop
  exact h.continuousAt.comp hA

private lemma volume_continuous (K : KahlerReference n Y)
    {u : Y → ℝ} (hu : Smooth n u) (p : Y) (z : Coord n)
    (hz : z ∈ (chrt n p).target) :
    ContinuousAt (fun x => density (kahlerAt K u p x)) z := by
  have hn := (chrt n p).open_target.mem_nhds hz
  have hk := (K.smooth p).continuousOn.continuousAt hn
  have hf := (hu.2 p).contDiffAt hn
  have hh := (smooth_differential (smooth_differential hf)).continuousAt
  apply density_cont
  intro v w
  simp only [kahlerAt, ContinuousLinearMap.add_apply, levi_apply]
  exact (eval_continuous hk v w).add
    (continuousAt_const.mul
      (((eval_continuous hh w (Complex.I • v)).add
        (eval_continuous hh (Complex.I • v) w)).sub
       ((eval_continuous hh v (Complex.I • w)).add
        (eval_continuous hh (Complex.I • w) v))))

/- A finite partition subordinate to relatively compact chart disks.
   The common Haar normalization and the factor n! cancel in the
   normalized L² pairing and in the zero level of the energy. -/
section Partition

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord d) M]

private lemma cutoff_exists (p : M) :
    ∃ B : ContDiffBump (chrt d p p),
      Metric.closedBall (chrt d p p) B.rOut ⊆ (chrt d p).target := by
  have hp : p ∈ (chrt d p).source := mem_chart_source (Coord d) p
  have ht := (chrt d p).open_target.mem_nhds ((chrt d p).map_source hp)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ht
  let B : ContDiffBump (chrt d p p) := ⟨r/4,r/2,by linarith,by linarith⟩
  have hb : B.rOut < r := by
    change r/2 < r
    linarith
  exact ⟨B,(Metric.closedBall_subset_ball hb).trans hs⟩

private def cutoff (p : M) : ContDiffBump (chrt d p p) :=
  (cutoff_exists d p).choose

private lemma cutoff_continuous (p : M) : Continuous (cutoff d p) :=
  ((cutoff d p).contDiff (n := ⊤)).continuous

private def disk (p : M) : Set (Coord d) :=
  Metric.closedBall (chrt d p p) (cutoff d p).rOut

private lemma disk_compact (p : M) : IsCompact (disk d p) :=
  isCompact_closedBall _ _

private lemma disk_inside (p : M) : disk d p ⊆ (chrt d p).target :=
  (cutoff_exists d p).choose_spec

private lemma cutoff_zero (p : M) (z : Coord d) (hz : z ∉ disk d p) :
    cutoff d p z = 0 := by
  have hh : ¬ dist z (chrt d p p) ≤ (cutoff d p).rOut := hz
  exact (cutoff d p).zero_of_le_dist (not_le.mp hh).le

private def window (p y : M) : ℝ := by
  classical
  exact if y ∈ (chrt d p).source then cutoff d p (chrt d p y) else 0

private lemma window_nonneg (p y : M) : 0 ≤ window d p y := by
  classical
  unfold window
  split
  · exact (cutoff d p).nonneg
  · exact le_rfl

private lemma window_center (p : M) : window d p p = 1 := by
  classical
  have hp : p ∈ (chrt d p).source := mem_chart_source (Coord d) p
  simp only [window, ite_eq_left hp]
  exact (cutoff d p).one_of_mem_closedBall
    (Metric.mem_closedBall_self (cutoff d p).rIn_pos.le)

private lemma window_off (p y : M)
    (hy : y ∉ (chrt d p).symm '' disk d p) : window d p y = 0 := by
  classical
  unfold window
  split
  next hs =>
    apply cutoff_zero
    intro h
    exact hy ⟨_,h,(chrt d p).left_inv hs⟩
  next => rfl

private lemma window_continuous [T2Space M] (p : M) : Continuous (window d p) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ (chrt d p).source
  · have h : ContinuousAt (fun x => cutoff d p (chrt d p x)) y :=
      (cutoff_continuous d p).continuousAt.comp ((chrt d p).continuousAt hy)
    apply near_continuous _ h
    filter_upwards [(chrt d p).open_source.mem_nhds hy] with x hx
    simp only [window,ite_eq_left hx]
  · have hclosed : IsClosed ((chrt d p).symm '' disk d p) :=
      ((disk_compact d p).image_of_continuousOn
        ((chrt d p).symm.continuousOn.mono (disk_inside d p))).isClosed
    have hn : y ∉ (chrt d p).symm '' disk d p := by
      rintro ⟨z,hz,rfl⟩
      exact hy ((chrt d p).map_target (disk_inside d p hz))
    apply near_continuous (b := fun _ => (0 : ℝ)) _ continuousAt_const
    filter_upwards [hclosed.isOpen_compl.mem_nhds hn] with x hx
    exact window_off d p x hx

variable [CompactSpace M] [T2Space M]

private lemma finite_windows :
    ∃ S : Finset M, ∀ y : M, ∃ p ∈ S, 0 < window d p y := by
  classical
  let U := fun p : M => {y | 0 < window d p y}
  have hc : (Set.univ : Set M) ⊆ ⋃ p : M, U p := by
    intro y _
    apply Set.mem_iUnion.mpr
    refine ⟨y,?_⟩
    change 0 < window d y y
    rw [window_center]
    exact zero_lt_one
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U
    (fun p => isOpen_lt continuous_const (window_continuous d p)) hc
  refine ⟨S,?_⟩
  intro y
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ y))
  obtain ⟨hs,hp⟩ := Set.mem_iUnion.mp hp
  exact ⟨p,hs,hp⟩

private def centers : Finset M := (finite_windows d (M := M)).choose

private def mass (y : M) : ℝ := ∑ p ∈ centers d (M := M), window d p y

private lemma mass_pos (y : M) : 0 < mass d y := by
  unfold mass
  exact Finset.sum_pos' (fun p _ => window_nonneg d p y)
    ((finite_windows d (M := M)).choose_spec y)

private lemma mass_continuous (y : M) : ContinuousAt (mass d) y := by
  classical
  have h (S : Finset M) : ContinuousAt (fun x => ∑ p ∈ S, window d p x) y := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (window_continuous d i).continuousAt.add ih
  exact h (centers d)

private def weight (p : M) (z : Coord d) : ℝ :=
  cutoff d p z / mass d ((chrt d p).symm z)

private lemma partition_identity (y : M) :
    (∑ p ∈ centers d (M := M), window d p y / mass d y) = 1 := by
  rw [← Finset.sum_div]
  exact div_self (mass_pos d y).ne'

end Partition

section Pairing

variable [CompactSpace Y] [T2Space Y]

private def cell (K : KahlerReference n Y) (u X Z : Y → ℝ)
    (p : Y) (z : Coord n) : ℝ :=
  weight n p z * (density (kahlerAt K u p z) *
    (X ((chrt n p).symm z) * Z ((chrt n p).symm z)))

private lemma cell_off (K : KahlerReference n Y) (u X Z : Y → ℝ)
    (p : Y) (z : Coord n) (hz : z ∉ disk n p) : cell K u X Z p z = 0 := by
  simp only [cell,weight,cutoff_zero n p z hz,zero_div,zero_mul]

private lemma cell_continuous (K : KahlerReference n Y) {u X : Y → ℝ}
    (hu : Smooth n u) (hX : Continuous X) (p : Y) :
    Continuous (cell K u X X p) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ (chrt n p).target
  · have hc := (chrt n p).symm.continuousAt hz
    have hm := (mass_continuous n ((chrt n p).symm z)).comp hc
    have hw := (cutoff_continuous n p).continuousAt.div hm
      (mass_pos n ((chrt n p).symm z)).ne'
    have hx := hX.continuousAt.comp hc
    exact hw.mul ((volume_continuous K hu p z hz).mul (hx.mul hx))
  · have hn : z ∉ disk n p := fun h => hz (disk_inside n p h)
    apply near_continuous (b := fun _ => (0 : ℝ)) _ continuousAt_const
    filter_upwards [(disk_compact n p).isClosed.isOpen_compl.mem_nhds hn] with w hw
    exact cell_off K u X X p w hw

private lemma cell_nonneg (K : KahlerReference n Y) (u X : Y → ℝ)
    (p : Y) (z : Coord n) : 0 ≤ cell K u X X p z := by
  exact mul_nonneg (div_nonneg (cutoff n p).nonneg (mass_pos n _).le)
    (mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _))

private lemma cell_positive (K : KahlerReference n Y) {u X : Y → ℝ}
    (hu : Smooth n u) (hpos : PositivePotential K u) (hX : Continuous X)
    (p y : Y) (hy : X y ≠ 0) (hp : 0 < window n p y) :
    0 < ∫ z, cell K u X X p z ∂Measure.addHaar := by
  classical
  let F := cell K u X X p
  have hc : Continuous F := cell_continuous K hu hX p
  have hs : Function.support F ⊆ disk n p := by
    intro z hz
    by_contra hn
    exact hz (cell_off K u X X p z hn)
  have hcompact : HasCompactSupport F := by
    change IsCompact (closure (Function.support F))
    exact (disk_compact n p).of_isClosed_subset isClosed_closure
      (closure_minimal hs (disk_compact n p).isClosed)
  have hint : Integrable F (Measure.addHaar : Measure (Coord n)) :=
    hc.integrable_of_hasCompactSupport hcompact
  have hnn : ∀ z, 0 ≤ F z := cell_nonneg K u X p
  have hsrc : y ∈ (chrt n p).source := by
    by_contra hn
    simp [window,hn] at hp
  simp only [window,ite_eq_left hsrc] at hp
  have hypos : 0 < F (chrt n p y) := by
    dsimp only [F,cell,weight]
    rw [(chrt n p).left_inv hsrc]
    exact mul_pos (div_pos hp (mass_pos n y))
      (mul_pos (density_pos _ (hpos p _ ((chrt n p).map_source hsrc)))
        (mul_self_pos.mpr hy))
  have hnonneg : 0 ≤ ∫ z, F z ∂Measure.addHaar := integral_nonneg hnn
  apply lt_of_le_of_ne hnonneg
  intro he
  have hae : ∀ᵐ z ∂(Measure.addHaar : Measure (Coord n)), F z = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn) hint).mp he.symm
  have hop : IsOpen {z | 0 < F z} := isOpen_lt continuous_const hc
  have hnull : (Measure.addHaar : Measure (Coord n)) {z | 0 < F z} = 0 :=
    measure_mono_null (fun _ hz => ne_of_gt hz) (ae_iff.mp hae)
  exact (ne_of_gt (hop.measure_pos (Measure.addHaar : Measure (Coord n))
    ⟨chrt n p y,hypos⟩)) hnull

/-- Integration of X Z against ωᵤⁿ/n! using the finite partition. -/
def volumePair (K : KahlerReference n Y) (u X Z : Y → ℝ) : ℝ :=
  ∑ p ∈ centers n (M := Y), ∫ z, cell K u X Z p z ∂Measure.addHaar

/-- The normalized Mabuchi L² pairing. -/
def mabuchi (K : KahlerReference n Y) (u X Z : Y → ℝ) : ℝ :=
  volumePair K u X Z / volumePair K u (fun _ => 1) (fun _ => 1)

private lemma volumePair_positive (K : KahlerReference n Y) {u X : Y → ℝ}
    (hu : Smooth n u) (hpos : PositivePotential K u) (hX : Continuous X)
    (y : Y) (hy : X y ≠ 0) : 0 < volumePair K u X X := by
  unfold volumePair
  apply Finset.sum_pos'
  · intro p _
    exact integral_nonneg (cell_nonneg K u X p)
  · obtain ⟨p,hp,hw⟩ := (finite_windows n (M := Y)).choose_spec y
    exact ⟨p,hp,cell_positive K hu hpos hX p y hy hw⟩

private lemma mabuchi_definite (K : KahlerReference n Y) {u X : Y → ℝ}
    (hu : Smooth n u) (hpos : PositivePotential K u) (hX : Continuous X)
    (he : mabuchi K u X X = 0) : X = 0 := by
  funext y
  change X y = 0
  by_contra hy
  have hnum := volumePair_positive K hu hpos hX y hy
  have hden := volumePair_positive K hu hpos
    (show Continuous (fun _ : Y => (1 : ℝ)) from continuous_const) y one_ne_zero
  exact (div_pos hnum hden).ne' he

/-- Coefficient of ωᵏ ∧ ηⁿ⁻ᵏ/n! in the oriented real coordinate axes. -/
def mixedTop (A B : Bilinear n) (k : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (AxisIndex n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin n, (if i.val < k then A else B)
      (axis (σ (i,false))) (axis (σ (i,true)))) /
    ((2 : ℝ)^n * (n.factorial : ℝ))

/-- The numerator of the Monge–Ampère energy on a component.
    Its zero level is independent of the positive normalization factor. -/
def mongeNumerator (K : KahlerReference n Y) (u : Y → ℝ) (y : Y) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (n+1), ∑ p ∈ centers n (M := Y),
    ∫ z, weight n p z *
      (if (chrt n p).symm z ∈ connectedComponent y then
        u ((chrt n p).symm z) * mixedTop (K.coeff p z) (kahlerAt K u p z) k
       else 0) ∂Measure.addHaar

/-- On a connected manifold the component in this formula is all of Y,
    giving exactly the single zero level I⁻¹(0) used in the paper. -/
abbrev HZero (K : KahlerReference n Y) :=
  {u : Y → ℝ // Smooth n u ∧ PositivePotential K u ∧
    ∀ y : Y, mongeNumerator K u y = 0}

variable {K : KahlerReference n Y}

/-- A smooth representative of the same real (1,1)-form. -/
def Represents (q : HZero K) (a : Y → ℝ) : Prop :=
  Smooth n a ∧ ∀ p z, z ∈ (chrt n p).target →
    kahlerAt K a p z = kahlerAt K q.val p z

end Pairing

def LocallyScalar {M Z : Type*} [TopologicalSpace M] (f : M → Z) : Prop :=
  ∀ y, ∀ᶠ x in 𝓝 y, f x = f y

/- Maximum principle for the kernel of i∂∂̄. On a complex line,
   a nonnegative harmonic function vanishing at 1 cannot be positive
   at 0. Otherwise |z|²(g+ε) has an interior minimum in an annulus,
   contradicting its radial and angular second derivative tests. -/
section MaximumPrinciple

private def Jet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s) ∧
    HasDerivAt f a 0 ∧ HasDerivAt (deriv f) b 0

private lemma jet_const (c : ℝ) : Jet (fun _ => c) 0 0 := by
  refine ⟨Eventually.of_forall (fun t => (hasDerivAt_const t c).differentiableAt),
    hasDerivAt_const _ _,?_⟩
  apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => (hasDerivAt_const t c).deriv)

private lemma jet_id : Jet (fun t => t) 1 0 := by
  refine ⟨Eventually.of_forall (fun t => (hasDerivAt_id' t).differentiableAt),
    hasDerivAt_id' _,?_⟩
  apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => (hasDerivAt_id' t).deriv)

private lemma jet_add {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t + g t) (a+c) (b+d) := by
  refine ⟨?_,hf.2.1.add hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with t ht hu
    exact ht.add hu
  · apply (hf.2.2.add hg.2.2).congr_of_eventuallyEq
    filter_upwards [hf.1,hg.1] with t ht hu
    exact (ht.hasDerivAt.add hu.hasDerivAt).deriv

private lemma jet_sub {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t - g t) (a-c) (b-d) := by
  refine ⟨?_,hf.2.1.sub hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with t ht hu
    exact ht.sub hu
  · apply (hf.2.2.sub hg.2.2).congr_of_eventuallyEq
    filter_upwards [hf.1,hg.1] with t ht hu
    exact (ht.hasDerivAt.sub hu.hasDerivAt).deriv

private lemma jet_mul {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t * g t) (a*g 0 + f 0*c)
      ((b*g 0 + a*c) + (a*c + f 0*d)) := by
  refine ⟨?_,hf.2.1.mul hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with t ht hu
    exact ht.mul hu
  · have h := (hf.2.2.mul hg.2.1).add (hf.2.1.mul hg.2.2)
    rw [hf.2.1.deriv,hg.2.1.deriv] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hf.1,hg.1] with t ht hu
    exact (ht.hasDerivAt.mul hu.hasDerivAt).deriv

private lemma jet_change {f : ℝ → ℝ} {a b c d : ℝ}
    (h : Jet f a b) (ha : a = c) (hb : b = d) : Jet f c d := by
  rw [← ha, ← hb]
  exact h

private lemma min_first_derivative {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt f a 0) (hm : IsLocalMin f 0) : a = 0 := by
  have hm' : ∀ᶠ s in 𝓝 (0 : ℝ), f 0 ≤ f s := hm
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp h
  rcases lt_trichotomy a 0 with hn | he | hp
  · have ht : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        s⁻¹ • (f (0+s) - f 0) < 0 := hs (Iio_mem_nhds hn)
    have hu : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → s⁻¹ * (f s-f 0) < 0 := by
      filter_upwards [eventually_nhdsWithin_iff.mp ht] with s hst
      intro hs0
      simpa only [zero_add,smul_eq_mul] using hst hs0
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hm'.and hu)
    have hr' : 0 < r/2 := by linarith
    have hx : r/2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr']
      linarith
    have hinc : f 0 ≤ f (r/2) := (hball hx).1
    have hneg : (r/2)⁻¹ * (f (r/2)-f 0) < 0 := (hball hx).2 hr'.ne'
    exact ((not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hr'.le)
      (sub_nonneg.mpr hinc))) hneg).elim
  · exact he
  · have ht : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        0 < s⁻¹ • (f (0+s) - f 0) := hs (Ioi_mem_nhds hp)
    have hu : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → 0 < s⁻¹ * (f s-f 0) := by
      filter_upwards [eventually_nhdsWithin_iff.mp ht] with s hst
      intro hs0
      simpa only [zero_add,smul_eq_mul] using hst hs0
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hm'.and hu)
    have hr' : -(r/2) < 0 := by linarith
    have hx : -(r/2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg hr']
      linarith
    have hinc : f 0 ≤ f (-(r/2)) := (hball hx).1
    have hpos : 0 < (-(r/2))⁻¹ * (f (-(r/2))-f 0) := (hball hx).2 hr'.ne
    have hnonpos : (-(r/2))⁻¹ * (f (-(r/2))-f 0) ≤ 0 := by
      rw [inv_neg,neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (by linarith))
        (sub_nonneg.mpr hinc))
    exact ((not_lt_of_ge hnonpos) hpos).elim

private lemma jet_min {f : ℝ → ℝ} {a b : ℝ} (h : Jet f a b)
    (hm : IsLocalMin f 0) : a = 0 ∧ 0 ≤ b := by
  have ha : a = 0 := min_first_derivative h.2.1 hm
  refine ⟨ha,?_⟩
  by_contra hn
  have hb : b < 0 := lt_of_not_ge hn
  have ht : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      s⁻¹ • (deriv f (0+s) - deriv f 0) < 0 :=
    (hasDerivAt_iff_tendsto_slope_zero.mp h.2.2) (Iio_mem_nhds hb)
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → s⁻¹ * deriv f s < 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp ht] with s hs
    intro hs0
    simpa only [zero_add,h.2.1.deriv,ha,sub_zero,smul_eq_mul] using hs hs0
  have hm' : ∀ᶠ s in 𝓝 (0 : ℝ), f 0 ≤ f s := hm
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hp.and (hm'.and h.1))
  have good (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (r/2)) :
      (s ≠ 0 → s⁻¹ * deriv f s < 0) ∧ f 0 ≤ f s ∧ DifferentiableAt ℝ f s := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith [hs.2]
  have hr' : (0 : ℝ) < r/2 := by linarith
  have hc : ContinuousOn f (Set.Icc (0 : ℝ) (r/2)) := by
    intro s hs
    exact (good s hs).2.2.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) (r/2)) := by
    intro s hs
    exact (good s ⟨hs.1.le,hs.2.le⟩).2.2.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f hr' hc hd
  have hinc := (good (r/2) ⟨hr'.le,le_rfl⟩).2.1
  have hdn : 0 ≤ deriv f s := by
    rw [he]
    exact div_nonneg (sub_nonneg.mpr hinc) (by linarith)
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hs.1.le) hdn))
    ((good s ⟨hs.1.le,hs.2.le⟩).1 hs.1.ne')

private lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
  have h := (hasDerivAt_id' t).smul_const v
  rw [one_smul] at h
  exact h.const_add x

private lemma line_jet {D : Set (Coord n)} (hD : IsOpen D)
    {f : Coord n → ℝ} (hf : ContDiffOn ℝ ∞ f D)
    {x : Coord n} (hx : x ∈ D) (v : Coord n) :
    Jet (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v)
      (fderiv ℝ (fderiv ℝ f) x v v) := by
  let L := fun t : ℝ => x + t • v
  have h0 : L 0 = x := by simp [L]
  have hl : HasDerivAt L v 0 := line_deriv x v 0
  have ht : Tendsto L (𝓝 0) (𝓝 x) := by
    rw [← h0]
    exact hl.continuousAt
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), L t ∈ D := ht (hD.mem_nhds hx)
  have hd (t : ℝ) (h : L t ∈ D) :
      HasDerivAt (fun s => f (L s)) (fderiv ℝ f (L t) v) t :=
    ((hf.contDiffAt (hD.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (line_deriv x v t)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hn] with t h
    exact (hd t h).differentiableAt
  · have h := hd 0 (by rw [h0]; exact hx)
    rw [h0] at h
    exact h
  · have hdg : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (smooth_differential (hf.contDiffAt (hD.mem_nhds hx))).differentiableAt (by simp)
    have hbase : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (L 0) := by
      rw [h0]
      exact hdg.hasFDerivAt
    have hline := hbase.comp_hasDerivAt 0 hl
    let ev : (Coord n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hh : HasDerivAt (fun t => fderiv ℝ f (L t) v)
        (fderiv ℝ (fderiv ℝ f) x v v) 0 :=
      ev.hasFDerivAt.comp_hasDerivAt 0 hline
    apply hh.congr_of_eventuallyEq
    filter_upwards [hn] with t h
    exact (hd t h).deriv

private def CircleJet (g : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ a b c d : ℝ, Jet (fun t : ℝ => g (z + t • z)) a b ∧
    Jet (fun t : ℝ => g (z + t • (Complex.I*z))) c d ∧ b+d = 0

private lemma norm_coords (z : ℂ) :
    ‖z‖^2 = z.re*z.re + z.im*z.im :=
  (Complex.sq_norm z).trans (Complex.normSq_apply z)

private lemma radial_jet (z : ℂ) :
    Jet (fun t : ℝ => ‖z + t • z‖^2) (2*‖z‖^2) (2*‖z‖^2) := by
  have he : (fun t : ℝ => ‖z + t • z‖^2) =
      fun t => ((1+t)*(1+t))*‖z‖^2 := by
    funext t
    simp only [norm_coords,Complex.real_smul,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he]
  have h := jet_add (jet_const 1) jet_id
  exact jet_change (jet_mul (jet_mul h h) (jet_const (‖z‖^2))) (by ring) (by ring)

private lemma angular_jet (z : ℂ) :
    Jet (fun t : ℝ => ‖z + t • (Complex.I*z)‖^2) 0 (2*‖z‖^2) := by
  have he : (fun t : ℝ => ‖z + t • (Complex.I*z)‖^2) =
      fun t => (1+t*t)*‖z‖^2 := by
    funext t
    simp only [norm_coords,Complex.real_smul,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    ring
  rw [he]
  have h := jet_add (jet_const 1) (jet_mul jet_id jet_id)
  exact jet_change (jet_mul h (jet_const (‖z‖^2))) (by ring) (by ring)

private lemma no_annular_min {g : ℂ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hg : 0 < g z) (hj : CircleJet g z)
    (hm : IsLocalMin (fun w : ℂ => ‖w‖^2 * g w) z) : False := by
  obtain ⟨a,b,c,d,hr,hi,hs⟩ := hj
  have hline (v : ℂ) :
      IsLocalMin (fun t : ℝ => ‖z+t • v‖^2 * g (z+t • v)) 0 := by
    have ht : Tendsto (fun t : ℝ => z+t • v) (𝓝 0) (𝓝 z) := by
      simpa using (line_deriv z v 0).continuousAt.tendsto
    have h : ∀ᶠ w in 𝓝 z, ‖z‖^2 * g z ≤ ‖w‖^2 * g w := hm
    change ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖z+(0 : ℝ) • v‖^2 * g (z+(0 : ℝ) • v) ≤ ‖z+t • v‖^2 * g (z+t • v)
    simpa only [zero_smul,add_zero] using ht.eventually h
  obtain ⟨h1,h2⟩ := jet_min (jet_mul (radial_jet z) hr) (hline z)
  have h3 := (jet_min (jet_mul (angular_jet z) hi) (hline (Complex.I*z))).2
  have h4 : ‖z‖^2*b + ‖z‖^2*d = 0 := by rw [← mul_add,hs,mul_zero]
  have h5 : 0 < ‖z‖^2 * g z := mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hg
  simp only [zero_smul,add_zero,zero_mul,zero_add,mul_assoc] at h1 h2 h3
  linarith only [h1,h2,h3,h4,h5]

private lemma disk_principle (g : ℂ → ℝ)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 2 → ContinuousAt g z)
    (hn : ∀ z : ℂ, ‖z‖ ≤ 2 → 0 ≤ g z)
    (h1 : g 1 = 0) (hj : ∀ z : ℂ, ‖z‖ ≤ 2 → CircleJet g z) : g 0 = 0 := by
  by_contra he
  have h0 : 0 < g 0 := lt_of_le_of_ne (hn 0 (by norm_num)) (Ne.symm he)
  have hu : {z : ℂ | g 0/2 < g z} ∈ 𝓝 (0 : ℂ) :=
    hc 0 (by norm_num) (Ioi_mem_nhds (by linarith : g 0/2 < g 0))
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hu
  let d := min (r/2) (1/2 : ℝ)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hdr : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd1 : d ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  let ε := d^2 * (g 0/2)
  have hε : 0 < ε := mul_pos (pow_pos hd 2) (by linarith)
  let S := Metric.closedBall (0 : ℂ) 2 ∩ {z : ℂ | d ≤ ‖z‖}
  have hk : IsCompact (Metric.closedBall (0 : ℂ) 2) :=
    isCompact_closedBall (0 : ℂ) 2
  have hclosed : IsClosed {z : ℂ | d ≤ ‖z‖} :=
    isClosed_le continuous_const continuous_norm
  have hs : IsCompact S :=
    hk.of_isClosed_subset (hk.isClosed.inter hclosed) Set.inter_subset_left
  have hone : (1 : ℂ) ∈ S := by
    refine ⟨by norm_num [Metric.mem_closedBall],?_⟩
    change d ≤ ‖(1 : ℂ)‖
    simpa using hd1
  let F := fun z : ℂ => ‖z‖^2 * (g z + ε)
  have hF : ContinuousOn F S := by
    intro z hz
    have hb : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hz.1
    exact ((continuous_norm.pow 2).continuousAt.mul
      ((hc z hb).add continuousAt_const)).continuousWithinAt
  obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn ⟨1,hone⟩ hF
  have hbound : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hz.1
  have hzn := hn z hbound
  have hmin : ‖z‖^2 * (g z + ε) ≤ ε := by
    have h : F z ≤ F 1 := hm hone
    simpa [F,h1] using h
  have hout : ‖z‖ < 2 := by
    by_contra h
    have heq := le_antisymm hbound (le_of_not_gt h)
    rw [heq] at hmin
    linarith
  have hin : d < ‖z‖ := by
    by_contra h
    have heq : ‖z‖ = d := le_antisymm (le_of_not_gt h) hz.2
    rw [heq] at hmin
    have hzball : z ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball,heq] using hdr
    have hg : g 0/2 < g z := hrb hzball
    have hlt : ε < d^2 * (g z + ε) :=
      mul_lt_mul_of_pos_left (by linarith : g 0/2 < g z + ε) (pow_pos hd 2)
    exact (not_lt_of_ge hmin) hlt
  have hloc : IsLocalMin F z := by
    have hball : Metric.ball (0 : ℂ) 2 ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hout)
    have hinner : {w : ℂ | d < ‖w‖} ∈ 𝓝 z :=
      continuous_norm.continuousAt (Ioi_mem_nhds hin)
    change ∀ᶠ w in 𝓝 z, F z ≤ F w
    filter_upwards [hball,hinner] with w hw hi
    exact hm ⟨Metric.ball_subset_closedBall hw,(show d < ‖w‖ from hi).le⟩
  have hjet : CircleJet (fun w => g w + ε) z := by
    obtain ⟨a,b,c,e,hj1,hj2,hsum⟩ := hj z hbound
    exact ⟨_,_,_,_,jet_add hj1 (jet_const ε),jet_add hj2 (jet_const ε),by linarith⟩
  exact no_annular_min (norm_pos_iff.mp (lt_trans hd hin))
    (show 0 < g z + ε by linarith) hjet hloc

private def Hess (f : Coord n → ℝ) (z : Coord n) : Bilinear n :=
  fderiv ℝ (fderiv ℝ f) z

private def SameTrace (f g : Coord n → ℝ) (x : Coord n) : Prop :=
  ∀ v : Coord n, Hess f x v v + Hess f x (Complex.I • v) (Complex.I • v) =
    Hess g x v v + Hess g x (Complex.I • v) (Complex.I • v)

private lemma circle_jet {D : Set (Coord n)} (hD : IsOpen D)
    {f g : Coord n → ℝ} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (a v : Coord n) (z : ℂ) (m : ℝ) (hz : a+z • v ∈ D)
    (htrace : SameTrace f g (a+z • v)) :
    CircleJet (fun w : ℂ => m - (f (a+w • v) - g (a+w • v))) z := by
  have hl (F : Coord n → ℝ) (hF : ContDiffOn ℝ ∞ F D) (w : ℂ) :
      Jet (fun t : ℝ => F (a+(z+t • w) • v))
        (fderiv ℝ F (a+z • v) (w • v)) (Hess F (a+z • v) (w • v) (w • v)) := by
    have he : (fun t : ℝ => F (a+(z+t • w) • v)) =
        fun t : ℝ => F ((a+z • v)+t • (w • v)) := by
      funext t
      rw [add_smul,smul_assoc,add_assoc]
    rw [he]
    exact line_jet hD hF hz (w • v)
  refine ⟨_,_,_,_,jet_sub (jet_const m) (jet_sub (hl f hf z) (hl g hg z)),
    jet_sub (jet_const m) (jet_sub (hl f hf (Complex.I*z)) (hl g hg (Complex.I*z))),?_⟩
  simp only [mul_smul]
  linarith only [htrace (z • v)]

private lemma local_max_flat {D : Set (Coord n)} (hD : IsOpen D)
    {f g : Coord n → ℝ} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (htrace : ∀ z ∈ D, SameTrace f g z) (x : Coord n)
    (hm : ∀ᶠ z in 𝓝 x, z ∈ D ∧ f z - g z ≤ f x - g x) :
    ∀ᶠ a in 𝓝 x, f a - g a = f x - g x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hm
  filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < r/4)] with a ha
  have had : dist a x < r/4 := ha
  let L := fun z : ℂ => a + z • (x-a)
  have hc : Continuous L := by unfold L; fun_prop
  have hbound (z : ℂ) (hz : ‖z‖ ≤ 2) :
      L z ∈ D ∧ f (L z) - g (L z) ≤ f x - g x := by
    apply hsub
    rw [Metric.mem_ball]
    calc
      dist (L z) x ≤ dist (L z) a + dist a x := dist_triangle _ _ _
      _ = ‖z • (x-a)‖ + dist a x := by
        dsimp only [L]
        rw [dist_eq_norm (a + z • (x-a)) a,add_sub_cancel_left]
      _ ≤ 2 * dist a x + dist a x := by
        rw [norm_smul,← dist_eq_norm,dist_comm x a]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hz dist_nonneg) _
      _ < r := by linarith
  let G := fun z : ℂ => (f x-g x) - (f (L z)-g (L z))
  have hGc : ∀ z : ℂ, ‖z‖ ≤ 2 → ContinuousAt G z := by
    intro z hz
    have hn := hD.mem_nhds (hbound z hz).1
    exact continuousAt_const.sub
      (((hf.continuousOn.continuousAt hn).comp hc.continuousAt).sub
       ((hg.continuousOn.continuousAt hn).comp hc.continuousAt))
  have hGn : ∀ z : ℂ, ‖z‖ ≤ 2 → 0 ≤ G z :=
    fun z hz => sub_nonneg.mpr (hbound z hz).2
  have hL : L 1 = x := by
    dsimp only [L]
    rw [one_smul,add_comm,sub_add_cancel]
  have hG1 : G 1 = 0 := by simp only [G,hL,sub_self]
  have hGj : ∀ z : ℂ, ‖z‖ ≤ 2 → CircleJet G z := by
    intro z hz
    exact circle_jet hD hf hg a (x-a) z (f x-g x) (hbound z hz).1
      (htrace _ (hbound z hz).1)
  have he := disk_principle G hGc hGn hG1 hGj
  have he' : (f x-g x) - (f a-g a) = 0 := by simpa [G,L] using he
  exact (sub_eq_zero.mp he').symm

private lemma component_open (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coord d) M] (x : M) : IsOpen (connectedComponent x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let e := chrt d p
  have hs : p ∈ e.source := mem_chart_source (Coord d) p
  have ht := e.open_target.mem_nhds (e.map_source hs)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ht
  let B := Metric.ball (e p) r
  have hb : IsPreconnected (e.symm '' B) :=
    (convex_ball (e p) r).isPreconnected.image e.symm
      (e.symm.continuousOn.mono hsub)
  have hpB : p ∈ e.symm '' B := ⟨e p,Metric.mem_ball_self hr,e.left_inv hs⟩
  have hB : e.symm '' B ⊆ connectedComponent p := hb.subset_connectedComponent hpB
  have he : connectedComponent x = connectedComponent p := connectedComponent_eq hp
  rw [he]
  filter_upwards [e.open_source.mem_nhds hs,
    e.continuousAt hs (Metric.ball_mem_nhds (e p) hr)] with y hy hy'
  exact hB ⟨e y,hy',e.left_inv hy⟩

/-- On a compact manifold, potentials giving the same Kähler form
    differ by a locally constant real function. -/
private lemma same_form_local [CompactSpace Y] (K : KahlerReference n Y)
    {a b : Y → ℝ} (ha : Smooth n a) (hb : Smooth n b)
    (he : ∀ p z, z ∈ (chrt n p).target → kahlerAt K a p z = kahlerAt K b p z) :
    LocallyScalar (fun y => a y-b y) := by
  have htrace (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
      SameTrace (a ∘ (chrt n p).symm) (b ∘ (chrt n p).symm) z := by
    intro v
    have h := congrArg (fun A : Bilinear n => A v (Complex.I • v)) (he p z hz)
    change K.coeff p z v (Complex.I • v) +
      levi (Hess (a ∘ (chrt n p).symm) z) v (Complex.I • v) =
      K.coeff p z v (Complex.I • v) +
      levi (Hess (b ∘ (chrt n p).symm) z) v (Complex.I • v) at h
    rw [levi_diag,levi_diag] at h
    linarith only [h]
  intro x
  let C := connectedComponent x
  have hxo : x ∈ C := mem_connectedComponent
  have hco : IsOpen C := component_open n x
  have hck : IsCompact C := isClosed_connectedComponent.isCompact
  let g := fun y => a y-b y
  have hg : Continuous g := ha.1.sub hb.1
  obtain ⟨p,hp,hm⟩ := hck.exists_isMaxOn ⟨x,hxo⟩ hg.continuousOn
  let U := C ∩ {w | g w = g p}
  have hop : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hyc : y ∈ C := hy.1
    have hye : g y = g p := hy.2
    let e := chrt n y
    have hs : y ∈ e.source := mem_chart_source (Coord n) y
    have ht := e.map_source hs
    have hcn : C ∈ 𝓝 (e.symm (e y)) := by
      rw [e.left_inv hs]
      exact hco.mem_nhds hyc
    have hnear : ∀ᶠ z in 𝓝 (e y), z ∈ e.target ∧
        (a ∘ e.symm) z - (b ∘ e.symm) z ≤
          (a ∘ e.symm) (e y) - (b ∘ e.symm) (e y) := by
      filter_upwards [e.open_target.mem_nhds ht,e.symm.continuousAt ht hcn] with z hz hw
      refine ⟨hz,?_⟩
      change g (e.symm z) ≤ g (e.symm (e y))
      rw [e.left_inv hs,hye]
      exact hm hw
    have hflat := local_max_flat e.open_target (ha.2 y) (hb.2 y)
      (htrace y) (e y) hnear
    have hpre := (e.continuousAt hs).tendsto.eventually hflat
    filter_upwards [hco.mem_nhds hyc,e.open_source.mem_nhds hs,hpre] with w hw hws hwf
    refine ⟨hw,?_⟩
    change g w = g p
    change g (e.symm (e w)) = g (e.symm (e y)) at hwf
    rw [e.left_inv hws,e.left_inv hs] at hwf
    exact hwf.trans hye
  have hall : ∀ y ∈ C, g y = g p := by
    intro y hy
    by_contra hn
    let V := {w | g w ≠ g p}
    have hv : IsOpen V :=
      (isClosed_eq hg (show Continuous (fun _ : Y => g p) from continuous_const)).isOpen_compl
    have huv : C ⊆ U ∪ V := by
      intro w hw
      by_cases h : g w = g p
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr h
    have hconn : IsPreconnected C := isPreconnected_connectedComponent
    obtain ⟨w,hw⟩ := hconn U V hop hv huv ⟨p,hp,hp,rfl⟩ ⟨y,hy,hn⟩
    exact hw.2.2 hw.2.1.2
  filter_upwards [hco.mem_nhds hxo] with y hy
  exact (hall y hy).trans (hall x hxo).symm

end MaximumPrinciple

/- All time derivatives are taken within the closed segment.
   Values outside the segment are immaterial. -/

def times : Set ℝ := Set.Icc 0 1

private lemma times_unique : UniqueDiffOn ℝ times :=
  uniqueDiffOn_Icc zero_lt_one

def Joint (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coord d) M] (u : ℝ → M → ℝ) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞
    (fun x : ℝ × Coord d => u x.1 ((chrt d p).symm x.2))
    (times ×ˢ (chrt d p).target)

def dt {M : Type*} (u : ℝ → M → ℝ) (t : ℝ) (y : M) : ℝ :=
  derivWithin (fun s => u s y) times t

private lemma chart_time_derivative {D : Set (Coord n)}
    {F : ℝ × Coord n → ℝ} (hF : ContDiffOn ℝ ∞ F (times ×ˢ D))
    {t : ℝ} {z : Coord n} (ht : t ∈ times) (hz : z ∈ D) :
    HasDerivWithinAt (fun s => F (s,z))
      (fderivWithin ℝ F (times ×ˢ D) (t,z) (1,0)) times t := by
  let L : ℝ → ℝ × Coord n := fun s => (s,z)
  have hd : HasFDerivWithinAt F (fderivWithin ℝ F (times ×ˢ D) (t,z))
      (times ×ˢ D) (L t) :=
    ((hF.differentiableOn (by simp)) (t,z) ⟨ht,hz⟩).hasFDerivWithinAt
  have hline : HasDerivAt L ((1 : ℝ),(0 : Coord n)) t := by
    have h := line_deriv ((0 : ℝ),z) ((1 : ℝ),(0 : Coord n)) t
    have he : (fun s : ℝ => ((0 : ℝ),z) + s • ((1 : ℝ),(0 : Coord n))) = L := by
      funext s
      apply Prod.ext <;> simp [L]
    rw [he] at h
    exact h
  have hwithin : HasDerivWithinAt L ((1 : ℝ),(0 : Coord n)) times t :=
    hline.hasDerivWithinAt
  have hmap : Set.MapsTo L times (times ×ˢ D) := by
    intro s hs
    exact ⟨hs,hz⟩
  first
  | exact hd.comp_hasDerivWithinAt t hwithin hmap
  | have h := (hd.comp t hwithin.hasFDerivWithinAt hmap).hasDerivWithinAt
    change HasDerivWithinAt (fun s => F (s,z))
      (fderivWithin ℝ F (times ×ˢ D) (t,z)
        ((1 : ℝ) • ((1 : ℝ),(0 : Coord n)))) times t at h
    rw [one_smul] at h
    exact h

private lemma joint_dt {u : ℝ → Y → ℝ} (hu : Joint n u) : Joint n (dt u) := by
  intro p
  let D := (chrt n p).target
  let S := times ×ˢ D
  let F := fun x : ℝ × Coord n => u x.1 ((chrt n p).symm x.2)
  have hf : ContDiffOn ℝ ∞ F S := hu p
  have hs : UniqueDiffOn ℝ S := times_unique.prod (chrt n p).open_target.uniqueDiffOn
  have hdf : ContDiffOn ℝ ∞ (fderivWithin ℝ F S) S :=
    hf.fderivWithin hs (by simp)
  have he : ContDiffOn ℝ ∞
      (fun x => fderivWithin ℝ F S x ((1 : ℝ),(0 : Coord n))) S :=
    hdf.clm_apply contDiffOn_const
  apply he.congr
  intro x hx
  exact (chart_time_derivative (F := F) (D := D) hf hx.1 hx.2).derivWithin
    (times_unique x.1 hx.1)

private lemma time_derivative {u : ℝ → Y → ℝ} (hu : Joint n u)
    (t : Seg) (y : Y) :
    HasDerivWithinAt (fun s => u s y) (dt u t.val y) times t.val := by
  let e := chrt n y
  have hs : y ∈ e.source := mem_chart_source (Coord n) y
  have hh := chart_time_derivative (hu y) t.property (e.map_source hs)
  have hd : DifferentiableWithinAt ℝ (fun s => u s y) times t.val := by
    have he : (fun s => u s y) = fun s => u s (e.symm (e y)) := by
      rw [e.left_inv hs]
    rw [he]
    exact hh.differentiableWithinAt
  exact hd.hasDerivWithinAt

private lemma joint_slice {u : ℝ → Y → ℝ} (hu : Joint n u) (t : Seg) :
    Smooth n (u t.val) := by
  have hchart (p : Y) : ContDiffOn ℝ ∞ (u t.val ∘ (chrt n p).symm)
      (chrt n p).target := by
    have hm : ContDiff ℝ ∞ (fun z : Coord n => (t.val,z)) := by fun_prop
    exact (hu p).comp hm.contDiffOn (fun _ hz => ⟨t.property,hz⟩)
  refine ⟨?_,hchart⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  let e := chrt n y
  have hs : y ∈ e.source := mem_chart_source (Coord n) y
  have hc := (hchart y).continuousOn.continuousAt
    (e.open_target.mem_nhds (e.map_source hs))
  apply near_continuous _ (hc.comp (e.continuousAt hs))
  filter_upwards [e.open_source.mem_nhds hs] with z hz
  change u t.val z = u t.val (e.symm (e z))
  exact congrArg (u t.val) (e.left_inv hz).symm

private lemma joint_add_local {u : ℝ → Y → ℝ} (hu : Joint n u)
    (g : Y → ℝ → ℝ) (hl : LocallyScalar g) (hs : ∀ y, ContDiff ℝ ∞ (g y)) :
    Joint n (fun t y => u t y + g y t) := by
  intro p
  apply (hu p).add
  intro z hz
  have hc : ContDiffAt ℝ ∞
      (fun x : ℝ × Coord n => g ((chrt n p).symm z.2) x.1) z :=
    ((hs _).comp contDiff_fst).contDiffAt
  have ht : Tendsto (fun x : ℝ × Coord n => (chrt n p).symm x.2)
      (𝓝 z) (𝓝 ((chrt n p).symm z.2)) :=
    ((chrt n p).symm.continuousAt hz.2).tendsto.comp continuous_snd.continuousAt.tendsto
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [ht.eventually (hl _)] with x hx
  simp only [hx]

private lemma differential_add_local {u g : Y → ℝ} (hu : Smooth n u)
    (hg : LocallyScalar g) (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
    fderiv ℝ ((fun y => u y+g y) ∘ (chrt n p).symm) z =
      fderiv ℝ (u ∘ (chrt n p).symm) z := by
  have hd : DifferentiableAt ℝ (u ∘ (chrt n p).symm) z :=
    ((hu.2 p).contDiffAt ((chrt n p).open_target.mem_nhds hz)).differentiableAt
      (by simp)
  have ht := ((chrt n p).symm.continuousAt hz).tendsto
  apply HasFDerivAt.fderiv
  apply (hd.hasFDerivAt.add_const (g ((chrt n p).symm z))).congr_of_eventuallyEq
  filter_upwards [ht.eventually (hg _)] with x hx
  simp only [Function.comp_apply,hx]

private lemma form_add_local (K : KahlerReference n Y) {u g : Y → ℝ}
    (hu : Smooth n u) (hg : LocallyScalar g)
    (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
    kahlerAt K (fun y => u y+g y) p z = kahlerAt K u p z := by
  have he : fderiv ℝ ((fun y => u y+g y) ∘ (chrt n p).symm) =ᶠ[𝓝 z]
      fderiv ℝ (u ∘ (chrt n p).symm) := by
    filter_upwards [(chrt n p).open_target.mem_nhds hz] with x hx
    exact differential_add_local hu hg p x hx
  unfold kahlerAt
  rw [he.fderiv_eq]

/- Smooth embedded submanifolds of the normalized potential space.
   We give the topology explicitly, using the compact-open seminorms
   of the coordinate derivatives of every finite order. Smooth maps
   between open sets of smooth functions are expressed by preservation
   of jointly smooth finite-dimensional families. This is the smooth
   plot description of the convenient calculus on C-infinity spaces. -/

section SubmanifoldCharts

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord d) M]

/-- Relative openness for the compact-open C-infinity topology. -/
def SmoothOpen (B U : Set (M → ℝ)) : Prop :=
  U ⊆ B ∧ ∀ f : M → ℝ, f ∈ U →
    ∃ (S : Finset M) (C : M → Set (Coord d)) (k : ℕ) (ε : ℝ),
      0 < ε ∧
      (∀ p ∈ S, IsCompact (C p) ∧ C p ⊆ (chrt d p).target) ∧
      ∀ g : M → ℝ, g ∈ B →
        (∀ p ∈ S, ∀ z ∈ C p, ∀ j : ℕ, j ≤ k →
          dist (iteratedFDeriv ℝ j (g ∘ (chrt d p).symm) z)
            (iteratedFDeriv ℝ j (f ∘ (chrt d p).symm) z) < ε) → g ∈ U

/-- A Euclidean family of potentials is smooth exactly when its
    evaluation is jointly smooth in the parameters and on the fiber. -/
def SmoothFamily (k : ℕ) (D : Set (Fin k → ℝ))
    (P : (Fin k → ℝ) → M → ℝ) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞
    (fun x : (Fin k → ℝ) × Coord d => P x.1 ((chrt d p).symm x.2))
    (D ×ˢ (chrt d p).target)

/-- A continuous map preserving all smooth plots on its domain. -/
def SmoothChartMap (U V : Set (M → ℝ))
    (F : (M → ℝ) → (M → ℝ)) : Prop :=
  Set.MapsTo F U V ∧
  (∀ W : Set (M → ℝ), SmoothOpen d V W →
    SmoothOpen d U {f | f ∈ U ∧ F f ∈ W}) ∧
  ∀ (k : ℕ) (D : Set (Fin k → ℝ)), IsOpen D →
    ∀ P : (Fin k → ℝ) → M → ℝ, Set.MapsTo P D U →
      SmoothFamily d k D P → SmoothFamily d k D (fun x => F (P x))

end SubmanifoldCharts

variable [CompactSpace Y] [T2Space Y] {K : KahlerReference n Y}

/-- The fixed Fréchet model for potentials modulo constants, using
    zero reference mean on every connected component. On a connected
    Y this is the usual codimension-one space of mean-zero functions.
    Testing against locally constant functions implements the same
    convention on a disconnected Y. -/
def potentialModel (K : KahlerReference n Y) : Set (Y → ℝ) :=
  {X | Smooth n X ∧ ∀ a : Y → ℝ, LocallyScalar a →
    volumePair K (fun _ => 0) X a = 0}

/-- An embedded smooth submanifold of ℋ₀. Around each of its points
    an ambient smooth coordinate map with smooth inverse straightens
    the subset to a relatively open piece of a closed real linear
    subspace of the potential model. Both chart domains carry the
    indicated subspace C-infinity topologies. No dimension bound or
    condition on geodesics is included in this definition. -/
structure MabuchiSubmanifold (K : KahlerReference n Y) where
  carrier : Set (HZero K)
  charts : ∀ q : HZero K, q ∈ carrier →
    ∃ (U V : Set (Y → ℝ)) (F G : (Y → ℝ) → (Y → ℝ))
      (L : Submodule ℝ (Y → ℝ)),
      q.val ∈ U ∧
      SmoothOpen n (Set.range (fun r : HZero K => r.val)) U ∧
      SmoothOpen n (potentialModel K) V ∧
      (L : Set (Y → ℝ)) ⊆ potentialModel K ∧
      SmoothOpen n (potentialModel K) (potentialModel K \ (L : Set (Y → ℝ))) ∧
      SmoothChartMap n U V F ∧ SmoothChartMap n V U G ∧
      (∀ u ∈ U, G (F u) = u) ∧ (∀ v ∈ V, F (G v) = v) ∧
      F q.val = 0 ∧
      ∀ r : HZero K, r.val ∈ U → (r ∈ carrier ↔ F r.val ∈ L)

/-- Evaluation of the normalized potential coordinate on the segment. -/
def evaluation (c : Seg → HZero K) (t : ℝ) : Y → ℝ := by
  classical
  exact if h : t ∈ times then (c ⟨t,h⟩).val else 0

private lemma evaluation_eq (c : Seg → HZero K) (t : Seg) :
    evaluation c t.val = (c t).val := by
  classical
  unfold evaluation
  rw [dite_eq_left (show t.val ∈ times from t.property)]

def speed (c : Seg → HZero K) := dt (evaluation c)

def spatialD (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coord d) M] (f : M → ℝ) (y : M) : Coord d →L[ℝ] ℝ :=
  fderiv ℝ (f ∘ (chrt d y).symm) (chrt d y y)

/-- Ambient covariant differentiation in the normalized potential
    coordinates of the paper's totally geodesic slice. -/
def covariant (c : Seg → HZero K) (V : ℝ → Y → ℝ) (t : Seg) (y : Y) : ℝ :=
  dt V t.val y + christoffel (kahlerAt K (c t).val y (chrt n y y))
    (spatialD n (speed c t.val) y) (spatialD n (V t.val) y)

/-- Smooth curves in an embedded submanifold, in ambient coordinates. -/
def SmoothIn (N : MabuchiSubmanifold K) (c : Seg → HZero K) : Prop :=
  (∀ t, c t ∈ N.carrier) ∧ Joint n (evaluation c)

/-- Tangent vectors are velocities of smooth curves through the point. -/
def TangentIn (N : MabuchiSubmanifold K) (q : HZero K) (X : Y → ℝ) : Prop :=
  ∃ (γ : Seg → HZero K) (s : Seg),
    SmoothIn N γ ∧ γ s = q ∧ speed γ s.val = X

/-- Vanishing of the second fundamental form, expressed as preservation
    of tangent fields by ambient covariant differentiation. -/
def TotallyGeodesic (N : MabuchiSubmanifold K) : Prop :=
  ∀ γ : Seg → HZero K, SmoothIn N γ → ∀ V : ℝ → Y → ℝ,
    Joint n V → (∀ s : Seg, TangentIn N (γ s) (V s.val)) →
      ∀ s : Seg, TangentIn N (γ s) (covariant γ V s)

/-- Pairing the induced covariant derivative with a tangent vector.
    Orthogonal projection preserves its pairing with tangent vectors. -/
def inducedPairing (c : Seg → HZero K) (V : ℝ → Y → ℝ)
    (t : Seg) (Z : Y → ℝ) : ℝ :=
  mabuchi K (c t).val (covariant c V t) Z

/-- Parallel velocity for the induced Mabuchi metric, expressed through
    its pairing with all tangent vectors at each time. -/
def AffineGeodesic (N : MabuchiSubmanifold K) (c : Seg → HZero K) : Prop :=
  SmoothIn N c ∧ ∀ (t : Seg) (Z : Y → ℝ), TangentIn N (c t) Z →
    inducedPairing c (speed c) t Z = 0

private lemma ambient_parallel {N : MabuchiSubmanifold K} (hN : TotallyGeodesic N)
    {c : Seg → HZero K} (hc : AffineGeodesic N c) (t : Seg) :
    covariant c (speed c) t = 0 := by
  have hv : Joint n (speed c) := joint_dt hc.1.2
  have hvt : ∀ s : Seg, TangentIn N (c s) (speed c s.val) :=
    fun s => ⟨c,s,hc.1,rfl,rfl⟩
  have ht := hN c hc.1 (speed c) hv hvt t
  have he := hc.2 t (covariant c (speed c) t) ht
  have hcont : Continuous (covariant c (speed c) t) := by
    obtain ⟨γ,s,hγ,_,hX⟩ := ht
    rw [← hX]
    exact (joint_slice (joint_dt hγ.2) s).1
  exact mabuchi_definite K (c t).property.1 (c t).property.2.1 hcont he

/-- The componentwise form of the lifting construction. The two
    corrections are determined independently on each component by the
    prescribed endpoint forms. The lifted velocity and acceleration
    are smooth even at the endpoints of the closed time segment. -/
lemma liftByComponents [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (K : KahlerReference n Y) (N : MabuchiSubmanifold K) (hN : TotallyGeodesic N)
    (c : Seg → HZero K) (hc : AffineGeodesic N c)
    (a b : Y → ℝ) (ha : Represents (c t0) a) (hb : Represents (c t1) b) :
    ∃ u v w : ℝ → Y → ℝ,
      Joint n u ∧ Joint n v ∧ Joint n w ∧ u 0 = a ∧ u 1 = b ∧
      ∀ t : Seg,
        (∀ y, HasDerivWithinAt (fun s => u s y) (v t.val y) times t.val ∧
          HasDerivWithinAt (fun s => v s y) (w t.val y) times t.val) ∧
        Represents (c t) (u t.val) ∧ PositivePotential K (u t.val) ∧
        (∀ p z, z ∈ (chrt n p).target → kahlerAt K (c t).val p z =
          K.coeff p z + levi (fderiv ℝ (fderiv ℝ (u t.val ∘ (chrt n p).symm)) z)) ∧
        ∀ y, w t.val y - partialNormSq (kahlerAt K (u t.val) y (chrt n y y))
          (spatialD n (v t.val) y) = 0 := by
  have hq : Joint n (evaluation c) := hc.1.2
  have hspeed : Joint n (speed c) := joint_dt hq
  have hw : Joint n (dt (speed c)) := joint_dt hspeed
  let d0 : Y → ℝ := fun y => a y - evaluation c 0 y
  let d1 : Y → ℝ := fun y => b y - evaluation c 1 y
  have h0 : LocallyScalar d0 := by
    have he : evaluation c 0 = (c t0).val := evaluation_eq c t0
    dsimp only [d0]
    rw [he]
    exact same_form_local K ha.1 (c t0).property.1 ha.2
  have h1 : LocallyScalar d1 := by
    have he : evaluation c 1 = (c t1).val := evaluation_eq c t1
    dsimp only [d1]
    rw [he]
    exact same_form_local K hb.1 (c t1).property.1 hb.2
  let slope : Y → ℝ := fun y => d1 y-d0 y
  have hsl : LocallyScalar slope := by
    intro y
    filter_upwards [h0 y,h1 y] with x hx0 hx1
    dsimp only [slope]
    rw [hx0,hx1]
  let G : Y → ℝ → ℝ := fun y t => t * slope y + d0 y
  have hGl : LocallyScalar G := by
    intro y
    filter_upwards [h0 y,hsl y] with x hx0 hxs
    funext t
    dsimp only [G]
    rw [hx0,hxs]
  have hGs : ∀ y, ContDiff ℝ ∞ (G y) := by
    intro y
    change ContDiff ℝ ∞ (fun t : ℝ => t * slope y + d0 y)
    fun_prop
  have hGd : ∀ y t, HasDerivAt (G y) (slope y) t := by
    intro y t
    have hd := (hasDerivAt_id' t).mul_const (slope y)
    rw [one_mul] at hd
    exact hd.add_const (d0 y)
  let u : ℝ → Y → ℝ := fun t y => evaluation c t y + G y t
  let v : ℝ → Y → ℝ := fun t y => speed c t y + slope y
  have hu : Joint n u := joint_add_local hq G hGl hGs
  have hv : Joint n v := by
    apply joint_add_local hspeed (fun y _ => slope y)
    · intro y
      filter_upwards [hsl y] with x hx
      simp only [hx]
    · intro y
      exact contDiff_const
  refine ⟨u,v,dt (speed c),hu,hv,hw,?_,?_,?_⟩
  · funext y
    change evaluation c 0 y + G y 0 = a y
    dsimp only [G,d0]
    ring
  · funext y
    change evaluation c 1 y + G y 1 = b y
    dsimp only [G,slope,d0,d1]
    ring
  · intro t
    have hlocal : LocallyScalar (fun y => G y t.val) := by
      intro y
      filter_upwards [hGl y] with x hx
      exact congrFun hx t.val
    have hform : ∀ p z, z ∈ (chrt n p).target →
        kahlerAt K (u t.val) p z = kahlerAt K (c t).val p z := by
      intro p z hz
      change kahlerAt K (fun y => evaluation c t.val y + G y t.val) p z = _
      rw [form_add_local K (joint_slice hq t) hlocal p z hz,evaluation_eq c t]
    refine ⟨?_,⟨joint_slice hu t,hform⟩,?_,?_,?_⟩
    · intro y
      constructor
      · exact (time_derivative hq t y).add (hGd y t.val).hasDerivWithinAt
      · exact (time_derivative hspeed t y).add_const (slope y)
    · intro p z hz
      rw [hform p z hz]
      exact (c t).property.2.1 p z hz
    · intro p z hz
      exact (hform p z hz).symm
    · intro y
      have hz : chrt n y y ∈ (chrt n y).target :=
        (chrt n y).map_source (mem_chart_source (Coord n) y)
      have hd : spatialD n (v t.val) y = spatialD n (speed c t.val) y :=
        differential_add_local (joint_slice hspeed t) hsl y (chrt n y y) hz
      rw [hform y (chrt n y y) hz,hd]
      exact diagonal_equation ((c t).property.2.1 y _ hz)
        (kahler_invariant K (c t).val y _ hz) (spatialD n (speed c t.val) y)
        (dt (speed c) t.val y) (congrFun (ambient_parallel hN hc t) y)

/-- The potential equation for a smooth affinely parametrized geodesic
    of a totally geodesic Mabuchi submanifold, under the compact and
    connected convention of §5. The curve takes values in the actual
    embedded submanifold. Its ambient inclusion is used to evaluate
    the induced connection. The witnesses v and w are the first and
    second time derivatives of the lift u on the whole closed segment.
    The chart equality identifies ωᵤ with the given curve of forms. -/
theorem liftSmoothMabuchiGeodesic [ConnectedSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (K : KahlerReference n Y) (N : MabuchiSubmanifold K)
    (hN : TotallyGeodesic N)
    (c : Seg → {q : HZero K // q ∈ N.carrier})
    (hc : AffineGeodesic N (fun t => (c t).val))
    (a b : Y → ℝ) (ha : Represents (c t0).val a)
    (hb : Represents (c t1).val b) :
    ∃ u v w : ℝ → Y → ℝ,
      Joint n u ∧ Joint n v ∧ Joint n w ∧ u 0 = a ∧ u 1 = b ∧
      ∀ t : Seg,
        (∀ y, HasDerivWithinAt (fun s => u s y) (v t.val y) times t.val ∧
          HasDerivWithinAt (fun s => v s y) (w t.val y) times t.val) ∧
        Represents (c t).val (u t.val) ∧ PositivePotential K (u t.val) ∧
        (∀ p z, z ∈ (chrt n p).target → kahlerAt K (c t).val.val p z =
          K.coeff p z + levi (fderiv ℝ (fderiv ℝ (u t.val ∘ (chrt n p).symm)) z)) ∧
        ∀ y, w t.val y - partialNormSq (kahlerAt K (u t.val) y (chrt n y y))
          (spatialD n (v t.val) y) = 0 := by
  exact liftByComponents K N hN (fun t => (c t).val) hc a b ha hb

end NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

end