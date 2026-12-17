import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerParallelFields
import ComplexFiberBundle.Geometry.Twisting.ParallelTwistedHolomorphicField

/-
Li–Sheng, arXiv:2602.13838v3, §6.1, Lemma 6.8
(lem:twisted_affine_space, line 2330).

The paper refers to the analogous argument of Lemma 4.9
(lem:space_Kah_conn, line 1558). Its statement identifies the values
in the model bundle with vertical parallel (1,0)-vector fields. Its
proof invokes lem:RH_space and Kobayashi, Lemma III.1.

In TransgressionForm_eq in the proof of lem:RH_space, the common
Dolbeault operator fixes the conjugate coefficients of both lifts.
Their difference is therefore vertical and fiberwise holomorphic.
In Lemma 6.8 the common added field θ̃ cancels in this difference.
Evaluating the difference at b and ib gives Z and iZ. Subtracting the
real symplectic lift equations gives preservation of ω by the respective
real fields Z + bar Z and iZ + bar(iZ). The latter equals J(Z + bar Z),
as proved below. This module establishes the fiberwise equivalence
needed to identify these differences with parallel fields.

We use the actual tangent frames and metric coefficients of Lemma611.
The metric and fundamental-form entry identities below hold as
functions on the chart, including their germs at the center. The
Levi-Civita Killing-pair calculation is imported from
PaperGeometry.KahlerParallelFields.
-/

namespace NzLean.VariationNonabelianHodgeStructure.KahlerParallelFieldCriterion

noncomputable section

open NonlinearHodge NonlinearHodge.PaperGeometry
open RelativeSymplectic KahlerParallel
open NzLean.VariationNonabelianHodgeStructure.Lemma611
open Bundle FiberBundle
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The fundamental form ω(u,v) = g(Ju,v) in a holomorphic frame. -/
def omegaCoeffs (g : V → Form V) (z : V) : Form V :=
  (g z).comp (KahlerParallel.complexStructure (V := V))

variable {g : V → Form V} {p : V}

/-- Holomorphicity makes the derivative of X commute with J, so the
Lie derivative of ω is the Lie derivative of g with J in its first slot. -/
private theorem lie_omega_eq (hg : DifferentiableAt ℝ g p)
    {X : V → V} (hX : DifferentiableAt ℂ X p) (u v : V) :
    metricLie (omegaCoeffs g) X p u v =
      metricLie g X p (Complex.I • u) v := by
  let C : Form V →L[ℝ] Form V :=
    (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ)).flip
      (KahlerParallel.complexStructure (V := V))
  have hC : DifferentiableAt ℝ (C : Form V → Form V) (g p) :=
    C.differentiableAt
  have hw : DifferentiableAt ℝ (omegaCoeffs g) p := hC.comp p hg
  have dw : fderiv ℝ (omegaCoeffs g) p = C.comp (fderiv ℝ g p) := by
    change fderiv ℝ (C ∘ g) p = _
    rw [fderiv_comp p hC hg, ContinuousLinearMap.fderiv]
  have comm : fderiv ℝ X p (Complex.I • u) =
      Complex.I • fderiv ℝ X p u := by
    rw [hX.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ X p).map_smul Complex.I u
  unfold metricLie
  rw [RelativeSymplectic.lieDerivative_eq hw
        (differentiableAt_const u) (differentiableAt_const v),
      RelativeSymplectic.lieDerivative_eq hg
        (differentiableAt_const (Complex.I • u)) (differentiableAt_const v),
      dw, comm] <;> rfl

/-- The imported Killing-pair criterion uses torsion freeness, metric
compatibility and parallelity of J. For A = ∇X, holomorphicity gives
AJ = JA. The two Killing equations make A and JA skew-adjoint, while
commutation makes JA self-adjoint. Positivity then gives A = 0. -/
private theorem real_chart_criterion (G : KahlerMetricAt g p)
    (hg : DifferentiableAt ℝ g p) {X : V → V}
    (hX : DifferentiableAt ℝ X p) :
    covariantDerivative G X = 0 ↔
      DifferentiableAt ℂ X p ∧
      (∀ u v, metricLie (omegaCoeffs g) X p u v = 0) ∧
      (∀ u v, metricLie (omegaCoeffs g)
        (fun z => Complex.I • X z) p u v = 0) := by
  have rotate (h : DifferentiableAt ℂ X p) :
      DifferentiableAt ℂ (fun z => Complex.I • X z) p := by
    let C : V →L[ℂ] V := Complex.I • ContinuousLinearMap.id ℂ V
    have hC : DifferentiableAt ℂ (C : V → V) (X p) := C.differentiableAt
    exact hC.comp p h
  rw [parallel_iff_holomorphic_killing_pair G hg hX]
  constructor
  · rintro ⟨hol, kill⟩
    refine ⟨hol, ?_, ?_⟩
    · intro u v
      exact (lie_omega_eq hg hol u v).trans (kill (Complex.I • u) v).1
    · intro u v
      exact (lie_omega_eq hg (rotate hol) u v).trans
        (kill (Complex.I • u) v).2
  · rintro ⟨hol, hU, hJU⟩
    refine ⟨hol, ?_⟩
    intro u v
    have inv : Complex.I • (Complex.I • (-u)) = u := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have hu := hU (Complex.I • (-u)) v
    have hju := hJU (Complex.I • (-u)) v
    rw [lie_omega_eq hg hol, inv] at hu
    rw [lie_omega_eq hg (rotate hol), inv] at hju
    exact ⟨hu, hju⟩

/-- For Z = A + iB of type (1,0), JB = A. Its holomorphic coordinate
coefficient A + JB equals the coefficient 2A of Z + bar Z. The
complexified Levi-Civita connection acts separately on A and B. -/
private theorem complex_chart_criterion (G : KahlerMetricAt g p)
    (hg : DifferentiableAt ℝ g p) {A B : V → V}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p)
    (h10 : ∀ z, Complex.I • B z = A z) :
    (covariantDerivative G A = 0 ∧ covariantDerivative G B = 0) ↔
      DifferentiableAt ℂ (fun z => A z + Complex.I • B z) p ∧
      (∀ u v, metricLie (omegaCoeffs g) (fun z => A z + A z) p u v = 0) ∧
      (∀ u v, metricLie (omegaCoeffs g)
        (fun z => Complex.I • (A z + A z)) p u v = 0) := by
  have coeff : (fun z => A z + Complex.I • B z) =
      (fun z => A z + A z) := by
    funext z
    rw [h10 z]
  rw [coeff]
  refine Iff.trans ?_ (real_chart_criterion G hg
    (X := fun z => A z + A z) (hA.add hA))
  have twice (u : V) :
      covariantDerivative G (fun z => A z + A z) u =
        covariantDerivative G A u + covariantDerivative G A u := by
    have d : fderiv ℝ (fun z => A z + A z) p =
        fderiv ℝ A p + fderiv ℝ A p :=
      (hA.hasFDerivAt.add hA.hasFDerivAt).fderiv
    change fderiv ℝ (fun z => A z + A z) p u +
        G.christoffel u (A p + A p) =
      (fderiv ℝ A p u + G.christoffel u (A p)) +
      (fderiv ℝ A p u + G.christoffel u (A p))
    rw [d, ContinuousLinearMap.add_apply, map_add]
    exact add_add_add_comm _ _ _ _
  constructor
  · rintro ⟨ha, _⟩
    apply ContinuousLinearMap.ext
    intro u
    rw [twice u, ha, ContinuousLinearMap.zero_apply, zero_add]
  · intro hu
    have ha : covariantDerivative G A = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      have t : (2 : ℝ) • covariantDerivative G A u = 0 := by
        rw [two_smul, ← twice u, hu, ContinuousLinearMap.zero_apply]
      exact (smul_eq_zero.mp t).resolve_left two_ne_zero
    refine ⟨ha, ?_⟩
    apply ContinuousLinearMap.ext
    intro u
    have r := covariantDerivative_rotate G hB u
    have e : (fun z => Complex.I • B z) = A := funext h10
    rw [e, ha, ContinuousLinearMap.zero_apply] at r
    exact (smul_eq_zero.mp r.symm).resolve_left Complex.I_ne_zero

end Coordinates

/-- A Kähler metric on a complex fiber Y. The underlying real manifold
uses the same atlas. KahlerMetricAt records positivity, Hermitian
invariance, torsion freeness, metric compatibility and ∇J = 0 for the
Christoffel tensor of the given metric in each centered chart. -/
structure KahlerFiber (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,V) 1 Y] where
  g : ∀ y : Y, RTangent V y →ₗ[ℝ] RTangent V y →ₗ[ℝ] ℝ
  symmetric : ∀ (y : Y) (u v : RTangent V y), g y u v = g y v u
  smooth : ∀ x : Y, ContDiffAt ℝ ∞ (metricInChart V g x) (chartPoint V x)
  connection : ∀ x : Y, KahlerMetricAt (metricInChart V g x) (chartPoint V x)

/-- A section A + iB of the complexification of the real tangent bundle. -/
abbrev ComplexSection (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,V) 1 Y] :=
  ∀ y : Y, RTangent V y × RTangent V y

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,V) 1 Y]

/-- Lemma611 defines metricInChart by pulling the actual tangent metric
back along the inverse frame at the varying point y. This equality of
functions verifies the formula throughout the chart, hence also on the
neighborhood used to calculate the Levi-Civita coefficients. -/
theorem metric_chart_entry (K : KahlerFiber V Y) (x : Y) (u v : V) :
    (fun z : V => metricInChart V K.g x z u v) =
      (fun z : V =>
        let y := (chartAt V x).symm z
        let e := tangentFrame V x y
        K.g y (e.symm u) (e.symm v)) := by
  rfl

/-- The first derivative of each coordinate entry is the derivative of
the pullback of the same metric, including the variation of the frame. -/
theorem metric_chart_entry_derivative (K : KahlerFiber V Y) (x : Y)
    (u v : V) :
    fderiv ℝ (fun z : V => metricInChart V K.g x z u v) (chartPoint V x) =
      fderiv ℝ (fun z : V =>
        let y := (chartAt V x).symm z
        let e := tangentFrame V x y
        K.g y (e.symm u) (e.symm v)) (chartPoint V x) := by
  exact congrArg (fun f : V → ℝ => fderiv ℝ f (chartPoint V x))
    (metric_chart_entry K x u v)

/-- In the same frame the fundamental-form coefficients are obtained
from the actual metric by rotating the first coordinate direction. -/
theorem omega_chart_entry (K : KahlerFiber V Y) (x : Y) (u v : V) :
    (fun z : V => omegaCoeffs (metricInChart V K.g x) z u v) =
      (fun z : V =>
        let y := (chartAt V x).symm z
        let e := tangentFrame V x y
        K.g y (e.symm (Complex.I • u)) (e.symm v)) := by
  exact metric_chart_entry K x (Complex.I • u) v

def realInChart (Z : ComplexSection V Y) (x : Y) : V → V :=
  fieldInChart V (fun y => (Z y).1) x

def imagInChart (Z : ComplexSection V Y) (x : Y) : V → V :=
  fieldInChart V (fun y => (Z y).2) x

/-- The two real components of JZ = iZ in holomorphic frames.
Outside the chosen chart, tangentFrame uses the frame centered at y. -/
def IsType10 (Z : ComplexSection V Y) : Prop :=
  ∀ x y : Y,
    Complex.I • tangentFrame V x y (Z y).1 =
      -(tangentFrame V x y (Z y).2) ∧
    Complex.I • tangentFrame V x y (Z y).2 = tangentFrame V x y (Z y).1

/-- The paper's real field U = Z + bar Z. -/
def sumWithConjugate (Z : ComplexSection V Y) (y : Y) : RTangent V y :=
  (Z y).1 + (Z y).1

lemma sumWithConjugate_identity (Z : ComplexSection V Y) (y : Y) :
    Z y + ((Z y).1, -(Z y).2) = (sumWithConjugate Z y, 0) := by
  apply Prod.ext
  · rfl
  · exact add_neg_cancel (Z y).2

/-- Multiplication by i in the complexified real tangent bundle. -/
def timesI (Z : ComplexSection V Y) : ComplexSection V Y :=
  fun y => (-(Z y).2, (Z y).1)

/-- Apply the actual complex structure of the fiber to U. -/
def rotatedSum (Z : ComplexSection V Y) (y : Y) : RTangent V y :=
  firstComplexStructure V y (sumWithConjugate Z y)

private theorem real_i_in_frame (Z : ComplexSection V Y) (h10 : IsType10 Z)
    (x y : Y) :
    tangentFrame V x y (sumWithConjugate (timesI Z) y) =
      Complex.I • tangentFrame V x y (sumWithConjugate Z y) := by
  change tangentFrame V x y (-(Z y).2 + -(Z y).2) =
    Complex.I • tangentFrame V x y ((Z y).1 + (Z y).1)
  simp only [map_add, map_neg, smul_add, (h10 x y).1]

/-- The field obtained from the difference of lifts in the ib direction
is precisely JU, since iZ + bar(iZ) = -2 Im Z = JU. -/
lemma rotatedSum_eq_real_i (Z : ComplexSection V Y) (h10 : IsType10 Z)
    (y : Y) :
    rotatedSum Z y = sumWithConjugate (timesI Z) y := by
  let e := tangentFrame V y y
  have h : e (sumWithConjugate (timesI Z) y) =
      Complex.I • e (sumWithConjugate Z y) :=
    real_i_in_frame Z h10 y y
  change e.symm (Complex.I • e (sumWithConjugate Z y)) =
    sumWithConjugate (timesI Z) y
  rw [← h, e.symm_apply_apply]

lemma rotatedSum_in_chart (Z : ComplexSection V Y) (h10 : IsType10 Z)
    (x : Y) :
    fieldInChart V (rotatedSum Z) x =
      fun z => Complex.I • fieldInChart V (sumWithConjugate Z) x z := by
  funext z
  let y := (chartAt V x).symm z
  change tangentFrame V x y (rotatedSum Z y) =
    Complex.I • tangentFrame V x y (sumWithConjugate Z y)
  rw [rotatedSum_eq_real_i Z h10 y]
  exact real_i_in_frame Z h10 x y

/-- Vanishing of the complexified Levi-Civita derivative on real
tangent directions, which span the complexified tangent space. -/
def ComplexParallelAt (K : KahlerFiber V Y) (Z : ComplexSection V Y)
    (x : Y) : Prop :=
  covariantDerivative (K.connection x) (realInChart Z x) = 0 ∧
  covariantDerivative (K.connection x) (imagInChart Z x) = 0

/-- In holomorphic coordinates, vanishing of dbar on a smooth (1,0)
section is complex differentiability of its holomorphic coefficient. -/
def DbarZeroAt (Z : ComplexSection V Y) (x : Y) : Prop :=
  DifferentiableAt ℂ
    (fun z => realInChart Z x z + Complex.I • imagInChart Z x z)
    (chartPoint V x)

/-- The Lie derivative of the fundamental form, evaluated on every pair
of constant coordinate directions. By omega_chart_entry the form uses
the same tangent metric as the Levi-Civita connection. -/
def PreservesOmegaAt (K : KahlerFiber V Y)
    (X : ∀ y : Y, RTangent V y) (x : Y) : Prop :=
  ∀ u v : V,
    RelativeSymplectic.lieDerivative (omegaCoeffs (metricInChart V K.g x))
      (fieldInChart V X x) (fun _ => u) (fun _ => v) (chartPoint V x) = 0

private theorem criterion_at (K : KahlerFiber V Y) (Z : ComplexSection V Y)
    (h10 : IsType10 Z) (x : Y)
    (hZ : ContDiffAt ℝ ∞ (realInChart Z x) (chartPoint V x) ∧
      ContDiffAt ℝ ∞ (imagInChart Z x) (chartPoint V x)) :
    ComplexParallelAt K Z x ↔
      DbarZeroAt Z x ∧
      PreservesOmegaAt K (sumWithConjugate Z) x ∧
      PreservesOmegaAt K (rotatedSum Z) x := by
  have hB (z : V) : Complex.I • imagInChart Z x z = realInChart Z x z :=
    (h10 x ((chartAt V x).symm z)).2
  have hU : fieldInChart V (sumWithConjugate Z) x =
      fun z => realInChart Z x z + realInChart Z x z := by
    funext z
    let y := (chartAt V x).symm z
    exact map_add (tangentFrame V x y) (Z y).1 (Z y).1
  unfold ComplexParallelAt DbarZeroAt PreservesOmegaAt
  rw [rotatedSum_in_chart Z h10 x, hU]
  exact complex_chart_criterion (K.connection x)
    ((K.smooth x).differentiableAt (by simp))
    (hZ.1.differentiableAt (by simp))
    (hZ.2.differentiableAt (by simp)) hB

/-- The fiberwise criterion used in the proof of Li–Sheng, Lemma 6.8.
On any Kähler fiber a smooth (1,0) field Z is parallel if and only if
dbar Z vanishes and both U = Z + bar Z and JU preserve ω. -/
theorem parallel_iff_dbar_and_symplectic_pair
    (K : KahlerFiber V Y) (Z : ComplexSection V Y)
    (h10 : IsType10 Z)
    (hZ : ∀ x : Y, ContDiffAt ℝ ∞ (realInChart Z x) (chartPoint V x) ∧
      ContDiffAt ℝ ∞ (imagInChart Z x) (chartPoint V x)) :
    (∀ x : Y, ComplexParallelAt K Z x) ↔
      (∀ x : Y, DbarZeroAt Z x) ∧
      (∀ x : Y, PreservesOmegaAt K (sumWithConjugate Z) x) ∧
      (∀ x : Y, PreservesOmegaAt K (rotatedSum Z) x) := by
  constructor
  · intro hp
    have h (x : Y) := (criterion_at K Z h10 x (hZ x)).mp (hp x)
    exact ⟨fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2⟩
  · rintro ⟨hol, hu, hju⟩ x
    exact (criterion_at K Z h10 x (hZ x)).mpr ⟨hol x, hu x, hju x⟩

end

end NzLean.VariationNonabelianHodgeStructure.KahlerParallelFieldCriterion
