import NonlinearBKNMorphism.Cohomology.Sections.TwoFormDegree
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Harmonic (1,1)-forms have constant trace on a connected Kähler manifold

In real coordinates let A be the matrix of −Ω, P its inverse, and C
the matrix of the closed (1,1)-form. Since C has type (1,1), raising
both indices with P gives the usual metric bivector up to sign.
Coclosedness is the divergence equation for this bivector multiplied
by the volume density. We differentiate in arbitrary charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open Bundle Filter Set MeasureTheory Coupling Coupling.Global
open scoped Manifold Topology ContDiff Matrix

namespace HarmonicMatrix

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def Closed (A : E → Matrix ι ι ℝ) (b : ι → E) (x : E) : Prop :=
  ∀ i j k, fderiv ℝ (fun y => A y j k) x (b i) -
    fderiv ℝ (fun y => A y i k) x (b j) = fderiv ℝ (fun y => A y j i) x (b k)

def ratio (A C : E → Matrix ι ι ℝ) (x : E) := C x * (A x)⁻¹

/-- Coordinate expression of the weighted divergence. -/
def Coclosed (A C : E → Matrix ι ι ℝ) (b : ι → E) (x : E) : Prop :=
  ∀ k, ∑ i, fderiv ℝ (fun y => ∑ j, KahlerMatrix.weighted A 1 i j y *
    ratio A C y j k) x (b i) = 0

omit [DecidableEq ι] in
private theorem pair_closed (P : Matrix ι ι ℝ) (d : ι → ι → ι → ℝ)
    (hs : ∀ i j, P i j = -P j i) (hd : ∀ i j k, d i j k - d j i k = d k j i) (k : ι) :
    2 * (∑ i, ∑ j, P i j * d i j k) = ∑ i, ∑ j, P j i * d k i j := by
  rw [Finset.sum_comm (f := fun i j => P j i * d k i j)]
  have flip : (∑ i, ∑ j, P i j * d i j k) = ∑ i, ∑ j, -(P i j * d j i k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i, neg_mul]
  rw [two_mul]
  conv_lhs => rhs; rw [flip]
  simp only [← Finset.sum_add_distrib, ← sub_eq_add_neg, ← mul_sub, hd]

variable {x : E} {A C : E → Matrix ι ι ℝ} {b : ι → E}

def Smooth (A : E → Matrix ι ι ℝ) (x : E) : Prop :=
  ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x

variable (ha : Smooth A x) (hc : Smooth C x) (hn : (A x).det ≠ 0)

private def determinant : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := show Continuous (fun m : ι → ι → ℝ => (Matrix.of m).det) from
    (show Continuous (fun m : ι → ι → ℝ => Matrix.of m) from continuous_id).matrix_det

include ha in
private theorem smooth_det : ContDiffAt ℝ 1 (fun y => (A y).det) x :=
  (determinant (ι := ι)).contDiffAt.comp x
    (show ContDiffAt ℝ 1 (fun y i j => A y i j) x from
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (ha i))

include ha hn in
private theorem smooth_inv (i j : ι) : ContDiffAt ℝ 1 (fun y => (A y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((smooth_det ha).inv hn).mul
  apply smooth_det
  intro k l
  by_cases h : k = j
  · simp only [Matrix.updateRow_apply, h, ite_true]
    exact contDiffAt_const
  · simp [Matrix.updateRow_apply, h]
    exact ha k l

include ha hc hn in
private theorem smooth_ratio : Smooth (ratio A C) x := by
  intro i j
  simp only [ratio, Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hc _ _).mul (smooth_inv ha hn _ _)

variable (hs : ∀ i j, (A x)⁻¹ i j = -(A x)⁻¹ j i)
    (hsC : ∀ i j, C x i j = -C x j i)
    (hd : Closed A b x) (hdC : Closed C b x) (hδ : Coclosed A C b x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hs hsC in
private theorem skew_ratio (i j : ι) :
    ((A x)⁻¹ * ratio A C x) i j = -((A x)⁻¹ * ratio A C x) j i := by
  have h₁ : ((A x)⁻¹)ᵀ = -(A x)⁻¹ := by ext r s; exact hs _ _
  have h₂ : (C x)ᵀ = -C x := by ext r s; exact hsC _ _
  have h : ((A x)⁻¹ * ratio A C x)ᵀ = -((A x)⁻¹ * ratio A C x) := by
    simp [ratio,Matrix.transpose_mul,h₁,h₂,Matrix.mul_assoc]
  exact congrArg (fun M : Matrix ι ι ℝ => M j i) h

include ha hc hn hs hd hδ in
private theorem divergence (k : ι) :
    ∑ i, ∑ j, (A x)⁻¹ i j * fderiv ℝ (fun y => ratio A C y j k) x (b i) = 0 := by
  let R := ratio A C
  let W := KahlerMatrix.weighted A 1
  have hw (i j : ι) : DifferentiableAt ℝ (W i j) x :=
    (KahlerMatrix.smooth_weighted ha hn 1 i j).differentiableAt (by simp)
  have hr (j : ι) : DifferentiableAt ℝ (fun y => R y j k) x :=
    (smooth_ratio ha hc hn j k).differentiableAt (by simp)
  have h := hδ k
  change ∑ i, fderiv ℝ (fun y => ∑ j, W i j y * R y j k) x (b i) = 0 at h
  have eq (i : ι) : fderiv ℝ (fun y => ∑ j, W i j y * R y j k) x =
      ∑ j, fderiv ℝ (fun y => W i j y * R y j k) x :=
    fderiv_fun_sum (A := fun j y => W i j y * R y j k) (fun j _ => (hw i j).mul (hr j))
  simp only [eq, fderiv_fun_mul (hw _ _) (hr _), sum_apply, add_apply, smul_apply,
    smul_eq_mul, Finset.sum_add_distrib] at h
  have hz : ∑ i, ∑ j, R x j k * fderiv ℝ (W i j) x (b i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j _ => by
      rw [← Finset.mul_sum, KahlerMatrix.divergence_zero ha hn b 1 hs hd j, mul_zero])
  rw [hz,add_zero] at h
  simp only [W,KahlerMatrix.weighted,one_mul,mul_assoc,← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr (abs_pos.mpr hn)).ne'

def directional (A : E → Matrix ι ι ℝ) (x v : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun y => A y i j) x v

include ha hc hn in
private theorem differentiate (v : E) :
    directional C x v = directional (ratio A C) x v * A x +
      ratio A C x * directional A x v := by
  let R := ratio A C
  have hr (i j : ι) : DifferentiableAt ℝ (fun y => R y i j) x :=
    (smooth_ratio ha hc hn i j).differentiableAt (by simp)
  have hf (i j : ι) := (ha i j).differentiableAt (by simp)
  ext i j
  have e : (fun y => C y i j) =ᶠ[𝓝 x] (fun y => ∑ k, R y i k * A y k j) := by
    filter_upwards [(smooth_det ha).continuousAt.eventually_ne hn] with y hy
    change C y i j = (R y * A y) i j
    rw [show R y = C y * (A y)⁻¹ by rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy),Matrix.mul_one]
  simp only [directional, Matrix.of_apply, e.fderiv_eq, Matrix.add_apply, Matrix.mul_apply]
  rw [fderiv_fun_sum (A := fun k y => R y i k * A y k j) (fun k _ => (hr i k).mul (hf k j))]
  simp only [fderiv_fun_mul (hr _ _) (hf _ _), sum_apply, add_apply, smul_apply,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

include ha hc hn in
private theorem derivative_trace (v : E) :
    fderiv ℝ (fun y => (ratio A C y).trace) x v =
      (directional C x v * (A x)⁻¹).trace -
      (directional A x v * ((A x)⁻¹ * ratio A C x)).trace := by
  rw [differentiate ha hc hn v,add_mul,Matrix.mul_assoc _ (A x),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.mul_one,Matrix.trace_add,
    Matrix.trace_mul_cycle (ratio A C x) (directional A x v) (A x)⁻¹,
    Matrix.trace_mul_comm _ (directional A x v),add_sub_cancel_right]
  simp only [Matrix.trace, Matrix.diag_apply, directional, Matrix.of_apply]
  rw [fderiv_fun_sum (A := fun i y => ratio A C y i i)
    (fun i _ => (smooth_ratio ha hc hn i i).differentiableAt (by simp)),sum_apply]

include ha hc hn hs hsC hd hdC hδ in
theorem trace_zero (k : ι) :
    fderiv ℝ (fun y => (ratio A C y).trace) x (b k) = 0 := by
  let P := (A x)⁻¹
  let R := ratio A C
  let d (F : E → Matrix ι ι ℝ) (i a r : ι) := directional F x (b i) a r
  have he (F : E → Matrix ι ι ℝ) (M : Matrix ι ι ℝ) (hF : Closed F b x)
      (hM : ∀ i j, M i j = -M j i) :
      (directional F x (b k) * M).trace = 2 * ∑ i, ∑ j, M i j * d F i j k := by
    rw [pair_closed M (d F) hM hF k]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,d,directional,Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [derivative_trace ha hc hn,he C P hdC hs,he A (P * R x) hd (skew_ratio hs hsC)]
  have h₁ (i : ι) :
      (∑ j, P i j * d C i j k) =
      (∑ l, (∑ j, P i j * d R i j l) * A x l k) + (∑ j, (P * R x) i j * d A i j k) := by
    change (P * directional C x (b i)) i k = (P * directional R x (b i) * A x) i k +
      (P * R x * directional A x (b i)) i k
    rw [differentiate ha hc hn,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.add_apply]
  have h₂ : (∑ i, ∑ l, (∑ j, P i j * d R i j l) * A x l k) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    rw [← Finset.sum_mul]
    have hv : (∑ i, ∑ j, P i j * d R i j l) = 0 := divergence ha hc hn hs hd hδ l
    rw [hv,zero_mul]
  simp only [h₁,Finset.sum_add_distrib,h₂,zero_add,sub_self]

include ha hc hn hs hsC hd hdC hδ in
theorem trace_deriv {e : Module.Basis ι ℝ E} (he : ⇑e = b) :
    DifferentiableAt ℝ (fun y => (ratio A C y).trace) x ∧
    fderiv ℝ (fun y => (ratio A C y).trace) x = 0 := by
  constructor
  · simp only [Matrix.trace,Matrix.diag_apply]
    exact (ContDiffAt.sum fun i _ => smooth_ratio ha hc hn i i).differentiableAt (by simp)
  · apply ContinuousLinearMap.ext
    have h : (fderiv ℝ (fun y => (ratio A C y).trace) x).toLinearMap = 0 := by
      apply e.ext
      intro i
      rw [he]
      exact trace_zero ha hc hn hs hsC hd hdC hδ i
    exact fun v => DFunLike.congr_fun h v

end HarmonicMatrix

section Base

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

local instance harmonicTraceManifold : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance harmonicTraceDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Graphs.Hamiltonian
local notation "n" => Module.finrank ℂ B

/-- Covariant matrix of the negative of a two-form in the inverse
manifold chart, in the same sign convention as `MetricTensor.skewMatrix`. -/
def chartSkew (α : Subfibrations.TwoForm B S) (p : S) (y : B) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j => -(plot α (chartAt B p).symm y ![realReference B i,realReference B j])

/-- Harmonicity of a real (1,1)-form on a Kähler manifold, in the closed
and coclosed formulation. The reciprocal form is used to raise both
indices in the divergence test. -/
structure HarmonicTrace (Ω : Subfibrations.TwoForm B S)
    (_hΩ : Subfibrations.Hermitian (baseComplex B S) Ω) (α : Subfibrations.TwoForm B S) : Prop where
  kahler : Subfibrations.ClosedTwo Ω
  regular : Subfibrations.SmoothTwo α
  type : Subfibrations.TypeEleven (baseComplex B S) α
  closed : Subfibrations.ClosedTwo α
  coclosed : ∀ p y, y ∈ (chartAt B p).target →
    HarmonicMatrix.Coclosed (chartSkew Ω p) (chartSkew α p) (realReference B) y

namespace HarmonicTrace

variable {Ω : Subfibrations.TwoForm B S}
    {hΩ : Subfibrations.Hermitian (baseComplex B S) Ω}
    {α : Subfibrations.TwoForm B S}

omit [IsManifold 𝓘(ℂ,B) 1 S] in
private theorem skew (α : Subfibrations.TwoForm B S) (p : S) (y : B) (i j : Fin (2*n)) :
    chartSkew α p y i j = -chartSkew α p y j i := by
  simp only [chartSkew,Matrix.of_apply,neg_neg]
  rw [swap_two,neg_neg]

private theorem chart_regular (ha : Subfibrations.SmoothTwo α) (hd : Subfibrations.ClosedTwo α)
    (p : S) (y : B) (hy : y ∈ (chartAt B p).target) :
    HarmonicMatrix.Smooth (chartSkew α p) y ∧
    HarmonicMatrix.Closed (chartSkew α p) (realReference B) y := by
  let b := realReference B
  have hp := smooth_closed_plot ha hd (chartAt B p).open_target
    (p := (chartAt B p).symm) contMDiffOn_chart_symm
  have h := hp.1.contDiffAt ((chartAt B p).open_target.mem_nhds hy)
  constructor
  · intro i j
    have q := (ContinuousAlternatingMap.apply ℝ B ℝ ![b i,b j]).contDiff.contDiffAt.comp y h
    exact q.neg.of_le (by simp)
  · intro i j k
    have h₁ := extDeriv_constant_triple y (h.differentiableAt (by simp)) (b i) (b j) (b k)
    rw [hp.2 _ hy] at h₁
    have h₂ : (fun z => chartSkew α p z j i) =
        (fun z => plot α (chartAt B p).symm z ![b i,b j]) := by
      funext z
      exact (skew α p z j i).trans (neg_neg _)
    rw [h₂]
    simp only [chartSkew, Matrix.of_apply, fderiv_fun_neg, neg_apply]
    change (0 : ℝ) = _ at h₁
    dsimp [b] at h₁ ⊢
    linarith

local notation "f₀" => realReference B

private theorem chart_inverse (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (p : S) (y : B) (hy : y ∈ (chartAt B p).target) :
    (chartSkew Ω p y).det ≠ 0 ∧
    (∀ i j, (chartSkew Ω p y)⁻¹ i j = -(chartSkew Ω p y)⁻¹ j i) ∧
    (HarmonicMatrix.ratio (chartSkew Ω p) (chartSkew α p) y).trace =
      2 * contraction (unitaryFrame Ω hΩ ((chartAt B p).symm y))
        (fun v w => val α ((chartAt B p).symm y) ![v,w]) := by
  let s := (chartAt B p).symm y
  let e := unitaryFrame Ω hΩ s
  let r := realFrame e
  let g := (baseMetric Ω hΩ).form s
  let T := trivializationAt B (TangentSpace 𝓘(ℝ,B)) p
  let L : B →ₗ[ℝ] B := (T.continuousLinearMapAt ℝ s).toLinearMap
  let R : B →ₗ[ℝ] B := (T.symmL ℝ s).toLinearMap
  have hs : s ∈ (chartAt B p).source := (chartAt B p).map_target hy
  have hl : Function.LeftInverse R L := T.symmL_continuousLinearMapAt (R := ℝ) hs
  have hr : Function.LeftInverse L R := T.continuousLinearMapAt_symmL (R := ℝ) hs
  have hR : R = (D B B (chartAt B p).symm y).toLinearMap := by
    unfold R T
    rw [TangentBundle.symmL_trivializationAt hs]
    change (mfderivWithin 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B p).symm (range (id : B → B))
      (chartAt B p ((chartAt B p).symm y))).toLinearMap = _
    rw [Set.range_id, mfderivWithin_univ,(chartAt B p).right_inv hy]
  have entry (β : Subfibrations.TwoForm B S) (i j : Fin (2*n)) :
      chartSkew β p y i j = -bilinear (val β s) (R (f₀ i)) (R (f₀ j)) := by
    rw [hR]
    change -val β s (_ ∘ ![f₀ i,f₀ j]) = -val β s ![_,_]
    congr 2
    ext k
    fin_cases k <;> rfl
  let G := -(bilinear (val Ω s))
  have he (v : B) : ∑ i, G v (r i) • (Complex.I • r i) = v := by
    let J₀ := (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ
    have h := congrArg J₀ (unitary_expansion e g (unitaryFrame_spec Ω hΩ s) (-(Complex.I • v)))
    have hJ (u : B) : J₀ u = Complex.I • u := rfl
    rw [map_sum] at h
    simp only [map_smul] at h
    simp only [hJ,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg] at h
    have hv (w : B) : g (-(Complex.I • v)) w = G v w := by
      rw [map_neg,LinearMap.neg_apply]
      exact congrArg Neg.neg (baseMetric_form Ω hΩ s v w)
    simp only [hv] at h
    exact h
  let a := fun i => Complex.I • r i
  let N := Matrix.of fun j k => ∑ i, (f₀).coord j (L (r i)) * (f₀).coord k (L (a i))
  have hN : chartSkew Ω p y * N = 1 := by
    have hG : chartSkew Ω p y = Matrix.of fun i j => G (R (f₀ i)) (R (f₀ j)) := by
      ext i j
      exact entry Ω i j
    rw [hG]
    exact inverse_matrix f₀ L R hl hr r a G he
  have hi := Matrix.inv_eq_right_inv hN
  refine ⟨Matrix.det_ne_zero_of_right_inverse hN,?_,?_⟩
  · intro i j
    rw [hi]
    simp only [N,a,r,Matrix.of_apply,Fintype.sum_sum_type,realFrame,Sum.elim_inl,
      Sum.elim_inr,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,mul_neg,
      Finset.sum_neg_distrib]
    simp only [mul_comm,neg_add_rev,neg_neg]
  · let M := bilinear (val α s)
    have hq (v w : B) : M v w = -M w v := swap_two _ v w
    have htr : (chartSkew α p y * N).trace = ∑ i, M (r i) (a i) := by
      rw [expand_pair f₀ L R hl r a M]
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [skew α p y j i,entry α,neg_neg,mul_comm]
      rfl
    rw [HarmonicMatrix.ratio,hi,htr]
    simp only [a,r,Fintype.sum_sum_type,realFrame,Sum.elim_inl,Sum.elim_inr,
      smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
    have hs' (i : Fin n) : -M (Complex.I • e i) (e i) = M (e i) (Complex.I • e i) :=
      (hq _ _).symm
    simp only [hs',two_mul]
    rfl

variable (h : HarmonicTrace Ω hΩ α)

private theorem half_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t f : E → ℝ} {x : E} (hd : DifferentiableAt ℝ f x) (hz : fderiv ℝ f x = 0)
    (he : t =ᶠ[𝓝 x] fun z => f z / 2) : DifferentiableAt ℝ t x ∧ fderiv ℝ t x = 0 := by
  have he' : t =ᶠ[𝓝 x] fun z => f z * (2 : ℝ)⁻¹ := by
    simpa only [div_eq_mul_inv] using he
  have h := hd.hasFDerivAt.mul_const (2 : ℝ)⁻¹
  rw [he'.differentiableAt_iff,he'.fderiv_eq]
  exact ⟨h.differentiableAt,by rw [h.fderiv,hz]; simp⟩

include h in
theorem chart_deriv (p : S) (y : B) (hy : y ∈ (chartAt B p).target) :
    let t := fun z => contraction (unitaryFrame Ω hΩ ((chartAt B p).symm z))
      (fun v w => val α ((chartAt B p).symm z) ![v,w])
    DifferentiableAt ℝ t y ∧ fderiv ℝ t y = 0 := by
  let C := HarmonicMatrix.ratio (chartSkew Ω p) (chartSkew α p)
  let t := fun z => contraction (unitaryFrame Ω hΩ ((chartAt B p).symm z))
    (fun v w => val α ((chartAt B p).symm z) ![v,w])
  obtain ⟨ha,hd⟩ := chart_regular hΩ.1 h.kahler p y hy
  obtain ⟨hc,hc'⟩ := chart_regular h.regular h.closed p y hy
  obtain ⟨hn,hs,-⟩ := chart_inverse (α := α) hΩ p y hy
  obtain ⟨hd₁,hd₂⟩ := HarmonicMatrix.trace_deriv ha hc hn hs (skew α p y)
    hd hc' (h.coclosed p y hy) (e := f₀) rfl
  have he : t =ᶠ[𝓝 y] (fun z => (C z).trace / 2) := by
    filter_upwards [(chartAt B p).open_target.mem_nhds hy] with z hz
    change _ = (HarmonicMatrix.ratio (chartSkew Ω p) (chartSkew α p) z).trace / 2
    rw [(chart_inverse hΩ p z hz).2.2,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact half_trace (f := fun z => (C z).trace) (t := t) hd₁ hd₂ he

include h in
/-- No regularity of the chosen unitary frame is needed. -/
theorem locallyConstant :
    IsLocallyConstant (fun s => contraction (unitaryFrame Ω hΩ s)
      (fun a b => val α s ![a,b])) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  let c := chartAt B p
  have hp : p ∈ c.source := mem_chart_source _ _
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hp))
  let t := fun z => contraction (unitaryFrame Ω hΩ (c.symm z))
    (fun v w => val α (c.symm z) ![v,w])
  have hd : DifferentiableOn ℝ t (Metric.ball (c p) r) := fun y hy =>
    (h.chart_deriv p y (hu hy)).1.differentiableWithinAt
  have hz : EqOn (fderiv ℝ t) 0 (Metric.ball (c p) r) := fun y hy =>
    (h.chart_deriv p y (hu hy)).2
  filter_upwards [c.open_source.mem_nhds hp, (c.continuousAt hp).preimage_mem_nhds
    (Metric.ball_mem_nhds (c p) hr)] with q hq hq'
  have he := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (c p) r).isPreconnected hd hz hq' (Metric.mem_ball_self hr)
  simpa only [t,c.left_inv hq,c.left_inv hp] using he

include h in
theorem constant [PreconnectedSpace S] (s t : S) :
    contraction (unitaryFrame Ω hΩ s) (fun a b => val α s ![a,b]) =
      contraction (unitaryFrame Ω hΩ t) (fun a b => val α t ![a,b]) :=
  h.locallyConstant.apply_eq_of_preconnectedSpace s t

variable [PreconnectedSpace S] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S] [CompactSpace S]

include h in
/-- The constant trace is determined by the exterior degree and volume. -/
theorem degree_formula (hn : 0 < n) (s : S) :
    contraction (unitaryFrame Ω hΩ s) (fun a b => val α s ![a,b]) =
      (n : ℝ) * twoDegree Ω hΩ α / (wedgeVolume Ω hΩ).real univ := by
  let t := fun q => contraction (unitaryFrame Ω hΩ q) (fun a b => val α q ![a,b])
  have he : t = fun _ => t s := funext fun q => h.constant q s
  let μ := (baseMetric Ω hΩ).volume (Module.finBasis ℝ B) n
  have hm : μ.real univ ≠ 0 := by
    let : IsLocallyFiniteMeasure μ := (baseMetric Ω hΩ).locallyFinite _ _
    let : μ.IsOpenPosMeasure := (baseMetric Ω hΩ).openPos _ _
    exact (ENNReal.toReal_pos (isOpen_univ.measure_pos μ ⟨s,mem_univ _⟩).ne'
      (measure_ne_top _ _)).ne'
  rw [twoDegree_eq_integral Ω hΩ hn, wedgeVolume_eq_metric hΩ]
  change t s = (n : ℝ) * (∫ q, t q / (n : ℝ) ∂μ) / μ.real univ
  have hi : (∫ q, t q / (n : ℝ) ∂μ) = μ.real univ * (t s / (n : ℝ)) := by
    rw [he,integral_const,smul_eq_mul]
  rw [hi]
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end HarmonicTrace
end Base

end NonlinearBKNMorphism.Bochner
