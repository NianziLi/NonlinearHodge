import ComplexFiberBundle.Geometry.Energy.CompactReductionLog
import ComplexFiberBundle.Analysis.ODE.SmoothParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The logarithm of a family of positive changes of compact reduction is
smooth without choosing eigenframes in families. We integrate a rational
function of the change operator that is nonsingular for all real t.
The numerator is the derivative of (1-t)^2 I + t^2 Q.
-/

noncomputable section

open Filter MeasureTheory Metric Set LieAlgebra
open scoped Topology ComplexConjugate ContDiff Interval
open NzLean.Algebra.CompactFormPolarRetraction
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction.MetricJet
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section Resolvent

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def path (T : Op V) (t : ℝ) : Op V :=
  (1-t)^2 • ContinuousLinearMap.id ℝ V + t^2 • T

def pathRate (T : Op V) (t : ℝ) : Op V :=
  (2*(t-1)) • ContinuousLinearMap.id ℝ V + (2*t) • T

def kernel (T : Op V) (t : ℝ) : Op V :=
  (path T t).inverse.comp (pathRate T t)

def quad (a t : ℝ) := (1-t)^2 + t^2 * a
def quadRate (a t : ℝ) := 2*(t-1) + 2*t*a

theorem quad_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < quad a t := by
  unfold quad
  by_cases ht : t = 0
  · simp [ht]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero ht) ha)

theorem quad_integral {a : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, quadRate a t / quad a t) = Real.log a := by
  have hd (t : ℝ) : HasDerivAt (quad a) (quadRate a t) t := by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 2).add
      (((hasDerivAt_id' t).pow 2).mul_const a)
    unfold quad quadRate
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have hn : Continuous (quadRate a) := by unfold quadRate; fun_prop
  have hd' : Continuous (quad a) := by unfold quad; fun_prop
  have hc : Continuous (fun t => quadRate a t / quad a t) :=
    hn.div hd' (fun t => (quad_pos ha t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.log (quad a t)) (fun t _ => (hd t).log (quad_pos ha t).ne')
    (hc.intervalIntegrable _ _)]
  simp [quad]

theorem kernel_eigen (T : Op V) (t : ℝ) (ht : (path T t).IsInvertible)
    (x : V) (a : ℝ) (ha : 0 < a) (hx : T x = a • x) :
    kernel T t x = (quadRate a t / quad a t) • x := by
  have h : path T t ((quadRate a t / quad a t) • x) = pathRate T t x := by
    rw [map_smul]
    have e : path T t x = quad a t • x := by
      simp only [path, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, hx, quad, add_smul, mul_smul]
    rw [e, ← mul_smul, div_mul_cancel₀ _ (quad_pos ha t).ne']
    simp only [pathRate, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, hx, quadRate, add_smul, mul_smul]
  rw [kernel, ContinuousLinearMap.comp_apply, ← h]
  exact ht.inverse_apply_self _

variable [CompleteSpace V]

theorem kernel_smooth {T : ℂ → Op V} (hs : ContDiff ℝ ∞ T)
    (hi : ∀ z t, (path (T z) t).IsInvertible) :
    ContDiff ℝ ∞ (fun p : ℂ × ℝ => kernel (T p.1) p.2) := by
  have ht : ContDiff ℝ ∞ (fun p : ℂ × ℝ => p.2) := contDiff_snd
  have hz : ContDiff ℝ ∞ (fun p : ℂ × ℝ => T p.1) := hs.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ (fun _ : ℂ × ℝ => (1 : ℝ)) := contDiff_const
  have h2 : ContDiff ℝ ∞ (fun _ : ℂ × ℝ => (2 : ℝ)) := contDiff_const
  have e : ContDiff ℝ ∞ (fun _ : ℂ × ℝ => ContinuousLinearMap.id ℝ V) := contDiff_const
  have hp : ContDiff ℝ ∞ (fun p : ℂ × ℝ => path (T p.1) p.2) := by
    exact (((h1.sub ht).pow 2).smul e).add ((ht.pow 2).smul hz)
  have hr : ContDiff ℝ ∞ (fun p : ℂ × ℝ => pathRate (T p.1) p.2) := by
    exact ((h2.mul (ht.sub h1)).smul e).add ((h2.mul ht).smul hz)
  have hu : ContDiff ℝ ∞ (fun p : ℂ × ℝ => (path (T p.1) p.2).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (hi p.1 p.2).contDiffAt_map_inverse.comp p hp.contDiffAt
  exact hu.clm_comp hr

/-- A real-analytic formula with no singularity at Q = 1. -/
def smoothLog (T : Op V) : Op V := ∫ t in (0 : ℝ)..1, kernel T t

private theorem integral_apply (g : ℝ → Op V) (hc : Continuous g) (x : V) :
    (∫ t in (0 : ℝ)..1, g t) x = ∫ t in (0 : ℝ)..1, g t x := by
  let l : Op V →L[ℝ] V := ContinuousLinearMap.apply ℝ V x
  have hi : IntervalIntegrable g volume 0 1 := hc.intervalIntegrable _ _
  exact (l.intervalIntegral_comp_comm hi).symm

private theorem kernel_continuous (T : Op V) (hi : ∀ t, (path T t).IsInvertible) :
    Continuous (kernel T) := by
  have h1 : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have h2 : ContDiff ℝ ∞ (fun _ : ℝ => (2 : ℝ)) := contDiff_const
  have e : ContDiff ℝ ∞ (fun _ : ℝ => ContinuousLinearMap.id ℝ V) := contDiff_const
  have ht : ContDiff ℝ ∞ (fun _ : ℝ => T) := contDiff_const
  have hp : ContDiff ℝ ∞ (path T) :=
    (((h1.sub contDiff_id).pow 2).smul e).add ((contDiff_id.pow 2).smul ht)
  have hr : ContDiff ℝ ∞ (pathRate T) :=
    ((h2.mul (contDiff_id.sub h1)).smul e).add ((h2.mul contDiff_id).smul ht)
  have hu : ContDiff ℝ ∞ (fun t => (path T t).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (hi t).contDiffAt_map_inverse.comp t hp.contDiffAt
  exact (hu.clm_comp hr).continuous

private theorem quad_integral_smul {a : ℝ} (ha : 0 < a) (x : V) :
    (∫ t in (0 : ℝ)..1, (quadRate a t / quad a t) • x) = Real.log a • x := by
  have eq := congrArg (fun b : ℝ => b • x) (quad_integral ha)
  exact (intervalIntegral.integral_smul_const (fun t => quadRate a t / quad a t) x).trans eq

omit [CompleteSpace V] in
private theorem integrate_equal (f g : ℝ → V) (e : ∀ t, f t = g t) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, g t :=
  congrArg (fun h : ℝ → V => ∫ t in (0 : ℝ)..1, h t) (funext e)

theorem smoothLog_eigen (T : Op V) (hi : ∀ t, (path T t).IsInvertible)
    (x : V) (a : ℝ) (ha : 0 < a) (hx : T x = a • x) :
    smoothLog T x = Real.log a • x := by
  have h := integral_apply (kernel T) (kernel_continuous T hi) x
  have e := integrate_equal (fun t => kernel T t x) (fun t => (quadRate a t / quad a t) • x)
    (fun t => kernel_eigen T t (hi t) x a ha hx)
  exact h.trans (e.trans (quad_integral_smul ha x))

theorem smoothLog_smooth {T : ℂ → Op V} (hs : ContDiff ℝ ∞ T)
    (hi : ∀ z t, (path (T z) t).IsInvertible) :
    ContDiff ℝ ∞ (fun z => smoothLog (T z)) :=
  contDiff_parameterIntervalIntegral _ (kernel_smooth hs hi) 0 1

end Resolvent

theorem local_retraction {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ (∀ y, f y ∈ U) ∧ f =ᶠ[𝓝 z] id := by
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hU z hz
  let b : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun y => z + b y • (y - z),
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro y
    by_cases hy : b y = 0
    · simpa [hy] using hz
    have hm : y ∈ Function.support b := hy
    rw [b.support_eq] at hm
    apply hr'
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt
      (by rw [← dist_eq_norm]; exact hm)
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    simp [hy]


variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

abbrev Column (L : Type*) [LieRing L] [LieAlgebra ℂ L] := Index L → ℂ

section Transport

variable (e : L ≃ₗ[ℂ] Column L) (Q : Module.End ℂ L)

def coordinateMap : Op (Column L) :=
  ((e.toLinearMap.comp (Q.comp e.symm.toLinearMap)).restrictScalars ℝ).toContinuousLinearMap

omit [FiniteDimensional ℂ L] in
theorem coordinateMap_apply (x : L) : coordinateMap e Q (e x) = e (Q x) := by
  change e (Q (e.symm (e x))) = _
  rw [e.symm_apply_apply]

omit [FiniteDimensional ℂ L] in
theorem real_scalar (a : ℝ) (v : Column L) : (a : ℂ) • v = a • v :=
  IsScalarTower.algebraMap_smul ℂ a v

omit [FiniteDimensional ℂ L] in
theorem path_invertible (H : Herm L) (hp : ∀ x, x ≠ 0 → 0 < (H.pair (Q x) x).re)
    (t : ℝ) : (path (coordinateMap e Q) t).IsInvertible := by
  let T := path (coordinateMap e Q) t
  have hinj : Function.Injective T.toLinearMap := by
    apply (injective_iff_map_eq_zero T.toLinearMap).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    by_contra h
    have hx : x ≠ 0 := fun hx => h (by rw [hx,map_zero])
    have he : (((1-t)^2 : ℝ) : ℂ) • x + ((t^2 : ℝ) : ℂ) • Q x = 0 := by
      apply e.injective
      rw [map_add, map_smul, map_smul, map_zero, real_scalar, real_scalar, ← coordinateMap_apply]
      exact hy
    have hp' : 0 < (H.pair ((((1-t)^2 : ℝ) : ℂ) • x + ((t^2 : ℝ) : ℂ) • Q x) x).re := by
      rw [H.add, H.smul, H.smul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      by_cases ht : t = 0
      · simpa [ht] using H.pos x hx
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (H.nonneg _))
        (mul_pos (sq_pos_of_ne_zero ht) (hp x hx))
    rw [he,H.zero_left,Complex.zero_re] at hp'
    exact lt_irrefl _ hp'
  have hb : Function.Bijective T.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective.mp hinj)⟩
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

theorem smoothLog_formula (H : Herm L) (hQ : ∀ x y, H.pair (Q x) y = H.pair x (Q y))
    (hp : ∀ x, x ≠ 0 → 0 < (H.pair (Q x) x).re) {D : Module.End ℂ L}
    (hd : ReadsLog Q D) (x : L) :
    e (D x) = smoothLog (coordinateMap e Q) (e x) := by
  obtain ⟨b,r,hr,he⟩ := positive_frame H Q hQ hp
  have h (i : Index L) (v : L) (hv : Q v = (r i : ℂ) • v) :
      e (D v) = smoothLog (coordinateMap e Q) (e v) := by
    have h' : coordinateMap e Q (e v) = r i • e v := by
      rw [coordinateMap_apply, hv, map_smul, real_scalar]
    rw [hd _ _ (hr i) hv, map_smul, real_scalar,
      smoothLog_eigen _ (path_invertible e Q H hp) _ _ (hr i) h']
  rw [H.expand b x, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact h i _ (by rw [map_smul, he, smul_comm])

end Transport

section Smooth

/-- Weak smoothness in the same scalar coordinates as the compact reduction. -/
def SmoothAt (f : ℂ → L) (z : ℂ) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (f w)) z

omit [FiniteDimensional ℂ L] in
theorem SmoothAt.anti {z : ℂ} {f : ℂ → L} (h : SmoothAt f z)
    (A : L ≃ₛₗ[starRingEnd ℂ] L) :
    SmoothAt (fun w => -A (f w)) z := by
  intro l
  let b : L →ₗ[ℂ] ℂ := {
    toFun := fun x => starRingEnd ℂ (l (A x))
    map_add' := by intros; simp only [map_add]
    map_smul' := by intros; simp only [map_smulₛₗ,smul_eq_mul,map_mul,
      starRingEnd_self_apply,RingHom.id_apply] }
  have hh := Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z (h b)
  change ContDiffAt ℝ ∞ (fun w => starRingEnd ℂ (starRingEnd ℂ (l (A (f w))))) z at hh
  simpa only [map_neg,starRingEnd_self_apply] using hh.neg

theorem SmoothAt.apply {z : ℂ} {f : ℂ → L} (h : SmoothAt f z)
    (A : ℂ → (L ≃ₗ[ℂ] L)) (hA : ∀ x, SmoothAt (fun w => A w x) z) :
    SmoothAt (fun w => A w (f w)) z := by
  intro l
  let b := Module.finBasis ℂ L
  have exp (w : ℂ) : l (A w (f w)) = ∑ i, b.coord i (f w) * l (A w (b i)) := by
    conv_lhs => rw [← b.sum_repr (f w)]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [show (fun w => l (A w (f w))) = _ from funext exp]
  exact ContDiffAt.sum fun i _ => (h (b.coord i)).mul (hA (b i) l)

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {J : AdjointFrames j L} (P R : HiggsData J) (i : ι)

theorem SmoothAt.dag {z : ℂ} {f : ℂ → L} (h : SmoothAt f z) (hz : z ∈ (j.e i).target) :
    SmoothAt (fun w => P.dag i w (f w)) z := by
  let A := P.reduction
  exact ((h.apply (fun w => (A.frame i w).symm) (A.inverseSmooth i z hz)).anti A.cartan).apply
    (A.frame i) (A.frameSmooth i z hz)

theorem change_smooth {z : ℂ} (hz : z ∈ (j.e i).target) (u : L) :
    SmoothAt (fun w => changeOp P R i w u) z := by
  have h : SmoothAt (fun _ => u) z := fun _ => contDiffAt_const
  exact SmoothAt.dag R i (SmoothAt.dag P i h hz) hz

variable [IsKilling ℂ L] (hpair : R.reduction.pair = P.reduction.pair)

theorem generator_ad_smooth {z : ℂ} (hz : z ∈ (j.e i).target) (x : L) :
    SmoothAt (fun w => doubleAd (generator P R hpair i w) x) z := by
  obtain ⟨f,hf,hu,he⟩ := local_retraction (j.e i).open_target hz
  let e : L ≃ₗ[ℂ] Column L := (Module.finBasis ℂ L).equivFun
  let T (w : ℂ) := coordinateMap e (changeOp P R i (f w))
  have hs : ContDiff ℝ ∞ T := by
    apply contDiff_clm_apply_iff.mpr
    intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    unfold T
    simp_rw [coordinateMap_apply]
    apply contDiff_pi.mpr
    intro k
    rw [contDiff_iff_contDiffAt]
    intro w
    let l : Column L →ₗ[ℂ] ℂ := LinearMap.proj k
    exact (change_smooth P R i (hu w) v (l.comp e.toLinearMap)).comp w hf.contDiffAt
  have hinv (w : ℂ) (t : ℝ) : (path (T w) t).IsInvertible :=
    path_invertible e _ _ (change_positive P R i _ (hu w) hpair) t
  intro l
  let b := ((l.comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  have h : ContDiff ℝ ∞ (fun w => b (smoothLog (T w) (e x))) :=
    b.contDiff.comp ((smoothLog_smooth hs hinv).clm_apply contDiff_const)
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with w hw
  change f w = w at hw
  have hw' := hu w
  rw [hw] at hw'
  unfold T
  rw [hw, ← smoothLog_formula e _ _ (change_symmetric P R i _ hw' hpair)
    (change_positive P R i _ hw' hpair) (generator_spec P R i _ hw' hpair).2 x]
  change l _ = l (e.symm (e _))
  rw [e.symm_apply_apply]

theorem generator_smooth {z : ℂ} (hz : z ∈ (j.e i).target) :
    SmoothAt (generator P R hpair i) z := by
  let b := Module.finBasis ℂ L
  let basisTerm (k : Index L) : L →ₗ[ℂ] Module.End ℂ L := {
    toFun := fun x => (b.coord k).smulRight x
    map_add' := by intros; ext; simp [smul_add]
    map_smul' := by
      intro a x
      apply LinearMap.ext
      intro y
      change b.coord k y • a • x = a • b.coord k y • x
      exact smul_comm _ _ _ }
  have expand (A : Module.End ℂ L) : A = ∑ k, basisTerm k (A (b k)) := by
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,LinearMap.sum_apply]
    rfl
  have eq (x : L) : x = (-2 : ℂ)⁻¹ • ∑ k, recover L
      (basisTerm k (doubleAd x (b k))) := by
    rw [← map_sum, ← expand, doubleAd, map_smul, recover_ad,
      inv_smul_smul₀ (show (-2 : ℂ) ≠ 0 by norm_num)]
  intro l
  have e (w : ℂ) : l (generator P R hpair i w) =
      (-2 : ℂ)⁻¹ * ∑ k, l (recover L
        (basisTerm k (doubleAd (generator P R hpair i w) (b k)))) := by
    conv_lhs => rw [eq (generator P R hpair i w)]
    rw [map_smul, smul_eq_mul, map_sum]
  rw [show (fun w => l (generator P R hpair i w)) = _ from funext e]
  exact contDiffAt_const.mul (ContDiffAt.sum (fun k _ =>
    generator_ad_smooth P R i hpair hz (b k) (l.comp ((recover L).comp (basisTerm k)))))

theorem generator_section : generator P R hpair ∈ forms J (fun _ => 1) := by
  refine ⟨fun k z hz => generator_off P R k z hpair hz,
    fun k z hz => generator_smooth P R k hpair hz,?_⟩
  intro k m x hk hm
  rw [one_smul]
  exact generator_glue P R k hpair m x hk hm


include hpair in
/-- Every change of compact reduction with the same invariant pairing
has a unique global smooth Hermitian generator. The exponential is the
convergent exponential series of twice its left adjoint action. -/
theorem global_exponential :
    ∃! s : Sec J, ∀ i z, z ∈ (j.e i).target →
      P.dag i z (s.val i z) = s.val i z ∧
      ExpActs (doubleAd (s.val i z)) (changeOp P R i z) := by
  let s : Sec J := ⟨generator P R hpair, generator_section P R hpair⟩
  have hs (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target) :
      P.dag k z (s.val k z) = s.val k z ∧
      ExpActs (doubleAd (s.val k z)) (changeOp P R k z) :=
    ⟨(generator_spec P R k z hz hpair).1, generator_exponential P R k z hz hpair⟩
  refine ⟨s,hs,?_⟩
  intro u hu
  apply Subtype.ext
  funext k z
  by_cases hz : z ∈ (j.e k).target
  · exact (unique_hermitian_exponential P R k z hz hpair).unique (hu k z hz) (hs k z hz)
  · rw [u.property.1 k z hz,s.property.1 k z hz]

end Smooth

end ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
end
