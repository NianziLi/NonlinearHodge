import ComplexFiberBundle.Geometry.GaugeTheory.MovingHitchinPrimitive
import Mathlib.Algebra.Lie.Derivation.Killing

noncomputable section
open Complex LieAlgebra
open scoped ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
namespace ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
set_option maxHeartbeats 2400000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J}



open Filter
open scoped Topology
namespace MetricJet

section Weak
variable {M N O : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup O] [Module ℂ O]

def Rate (f : ℝ → M) (u : M) : Prop :=
  ∀ l : M →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (f t)) (l u) 0

variable {f : ℝ → M} {g : ℝ → N} {u v : M} {w : N}

theorem Rate.unique [FiniteDimensional ℂ M] (h : Rate f u) (e : Rate f v) : u = v := by
  let b := Module.finBasis ℂ M
  apply b.repr.injective
  ext k
  exact (h (b.coord k)).unique (e (b.coord k))

theorem Rate.const (x : M) : Rate (fun _ => x) 0 := by
  intro l
  rw [map_zero]
  exact hasDerivAt_const 0 _

theorem Rate.linear (h : Rate f u) (a : M →ₗ[ℂ] N) :
    Rate (fun t => a (f t)) (a u) := fun l => h (l.comp a)

theorem Rate.add {d : ℝ → M} (h : Rate f u) (k : Rate d v) :
    Rate (fun t => f t + d t) (u+v) := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem Rate.congr {d : ℝ → M} (h : Rate f u) (k : d =ᶠ[𝓝 0] f) : Rate d u := by
  intro l
  exact (h l).congr_of_eventuallyEq (k.mono fun t e => congrArg l e)

theorem Rate.anti (h : Rate f u) (a : M →ₛₗ[starRingEnd ℂ] N) :
    Rate (fun t => a (f t)) (a u) := by
  intro l
  let b : M →ₗ[ℂ] ℂ := {
    toFun := fun x => starRingEnd ℂ (l (a x))
    map_add' := by intros; simp only [map_add]
    map_smul' := by intros; simp only [map_smulₛₗ,smul_eq_mul,map_mul,
      starRingEnd_self_apply,RingHom.id_apply] }
  have e := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (h b)
  change HasDerivAt (fun t => starRingEnd ℂ (starRingEnd ℂ (l (a (f t)))))
    (starRingEnd ℂ (starRingEnd ℂ (l (a u)))) 0 at e
  simpa only [starRingEnd_self_apply] using e

theorem Rate.bilinear [FiniteDimensional ℂ M] (h : Rate f u) (k : Rate g w)
    (a : M →ₗ[ℂ] N →ₗ[ℂ] O) :
    Rate (fun t => a (f t) (g t)) (a u (g 0) + a (f 0) w) := by
  intro l
  let b := Module.finBasis ℂ M
  have ex (x : M) (y : N) :
      l (a x y) = ∑ i, b.coord i x * l (a (b i) y) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (h (b.coord i)).mul (k (l.comp (a (b i)))))
  rw [show (fun t => l (a (f t) (g t))) = _ from funext (fun t => ex (f t) (g t)),
    map_add,ex u,ex (f 0)]
  simpa only [Finset.sum_add_distrib,LinearMap.comp_apply,Pi.mul_apply] using H

end Weak

abbrev EndL (L : Type*) [LieRing L] [LieAlgebra ℂ L] := Module.End ℂ L
def rightAd (L : Type*) [LieRing L] [LieAlgebra ℂ L] : L →ₗ[ℂ] EndL L :=
  (bracketLin L).flip

variable {Q : ℝ → EndL L} {q : EndL L}

omit [FiniteDimensional ℂ L] in
theorem eval_rate (h : Rate Q q) (x : L) :
    Rate (fun t => Q t x) (q x) := h.linear (LinearMap.applyₗ x)

theorem eval_rate₂ {f : ℝ → L} {d : L} (h : Rate Q q) (k : Rate f d) :
    Rate (fun t => Q t (f t)) (q (f 0) + Q 0 d) :=
  h.bilinear k (LinearMap.id : EndL L →ₗ[ℂ] L →ₗ[ℂ] L)

theorem linearized (h : Rate Q q) (h₀ : Q 0 = 1)
    (ha : ∀ᶠ t in 𝓝 0, ∀ x y, Q t ⁅x,y⁆ = ⁅Q t x,Q t y⁆) :
    ∀ x y, q ⁅x,y⁆ = ⁅x,q y⁆ - ⁅y,q x⁆ := by
  intro x y
  have d := (eval_rate h x).bilinear (eval_rate h y) (bracketLin L)
  have e := (eval_rate h ⁅x,y⁆).unique (d.congr (ha.mono fun t ht => ht x y))
  rw [h₀] at e
  change q ⁅x,y⁆ = ⁅q x,y⁆ + ⁅x,q y⁆ at e
  rw [e,← lie_skew y (q x)]
  abel

theorem linearized_star (h : Rate Q q) (h₀ : Q 0 = 1)
    (g : L →ₛₗ[starRingEnd ℂ] L)
    (ha : ∀ᶠ t in 𝓝 0, ∀ x, Q t (g (Q t x)) = g x) (x : L) :
    q (g x) + g (q x) = 0 := by
  have d := eval_rate₂ h ((eval_rate h x).anti g)
  have e := (d.congr (d := fun _ => g x) (ha.mono fun t ht => (ht x).symm)).unique
    (Rate.const _)
  rw [h₀] at e
  exact e

variable [IsKilling ℂ L]

theorem rightAd_injective : Function.Injective (rightAd L) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (LieDerivation.IsKilling.ad_apply_eq_zero_iff ℂ L _).mp
  apply LieDerivation.ext
  intro z
  change -⁅z,x-y⁆ = 0
  rw [lie_sub]
  have he : ⁅z,x⁆ = ⁅z,y⁆ := LinearMap.congr_fun h z
  rw [he,sub_self,neg_zero]

def recover (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] : EndL L →ₗ[ℂ] L :=
  Classical.choose ((rightAd L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr rightAd_injective))

theorem recover_ad (x : L) : recover L (rightAd L x) = x :=
  LinearMap.congr_fun (Classical.choose_spec ((rightAd L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr rightAd_injective))) x

theorem ad_recover (h : Rate Q q) (h₀ : Q 0 = 1)
    (ha : ∀ᶠ t in 𝓝 0, ∀ x y, Q t ⁅x,y⁆ = ⁅Q t x,Q t y⁆) :
    q = rightAd L (recover L q) := by
  let D : LieDerivation ℂ L L := ⟨q,linearized h h₀ ha⟩
  obtain ⟨x,hx⟩ := LieDerivation.IsKilling.exists_eq_ad D
  have e : q = rightAd L (-x) := by
    ext y
    change D y = ⁅y,-x⁆
    rw [← hx,lie_neg]
    rfl
  rw [e,recover_ad]

section Scalar

private theorem partialTime (f : ℝ × ℂ → ℂ) (z : ℂ)
    (hf : DifferentiableAt ℝ f (0,z)) :
    HasDerivAt (fun t => f (t,z)) (fderiv ℝ f (0,z) (1,0)) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 z))

private theorem partialSpace (f : ℝ × ℂ → ℂ) (z : ℂ) (t : ℝ)
    (hf : DifferentiableAt ℝ f (t,z)) :
    HasFDerivAt (fun w => f (t,w))
      ((fderiv ℝ f (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z := by
  have hv : HasFDerivAt (fun w : ℂ => (t,w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact hf.hasFDerivAt.comp z hv

private theorem mixed (f : ℝ × ℂ → ℂ) (z : ℂ)
    (hf : ContDiffAt ℝ ∞ f (0,z)) (u : ℂ → ℂ)
    (ht : ∀ᶠ w in 𝓝 z, HasDerivAt (fun t => f (t,w)) (u w) 0)
    (v : ℝ → ℂ) (hv : ∀ᶠ t in 𝓝 0, ScalarBar (fun w => f (t,w)) z (v t))
    (d : ℂ) (hd : HasDerivAt v d 0) :
    ContDiffAt ℝ ∞ u z ∧ ScalarBar u z d := by
  let F := fderiv ℝ f
  let A := fderiv ℝ F (0,z)
  have e₁ : ∀ᶠ p in 𝓝 ((0:ℝ),z), DifferentiableAt ℝ f p :=
    ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have e₂ : u =ᶠ[𝓝 z] fun w => F (0,w) (1,0) := by
    have h : ContinuousAt (fun w : ℂ => ((0:ℝ),w)) z := continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [ht,h.eventually e₁] with w hw he
    exact hw.unique (partialTime f w he)
  have smooth : ContDiffAt ℝ ∞ F (0,z) := hf.fderiv_right (by simp)
  have hs : ContDiffAt ℝ ∞ (fun w => F (0,w)) z :=
    smooth.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hF : HasFDerivAt F A (0,z) := (smooth.differentiableAt (by simp)).hasFDerivAt
  have Hu : HasFDerivAt u
      ((A.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).flip (1,0)) z := by
    have H : HasFDerivAt (fun w : ℂ => ((0:ℝ),w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have g := (hF.comp z H).clm_apply (hasFDerivAt_const (1,0) z)
    apply HasFDerivAt.congr_of_eventuallyEq _ e₂
    simpa using g
  refine ⟨(hs.clm_apply contDiffAt_const).congr_of_eventuallyEq e₂,_,Hu,?_⟩
  have H (x : ℂ) : HasDerivAt (fun t => F (t,z) (0,x)) (A (1,0) (0,x)) 0 := by
    have g := (hF.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 z))).clm_apply
      (hasDerivAt_const (0:ℝ) ((0:ℝ),x))
    simpa using g
  have eq : (fun t => F (t,z) (0,I)) =ᶠ[𝓝 0]
      fun t => I * (F (t,z) (0,1) - 2 * v t) := by
    have h : ContinuousAt (fun t : ℝ => (t,z)) 0 := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hv,h.eventually e₁] with t ht he
    obtain ⟨D,hD,dD⟩ := ht
    rw [hD.unique (partialSpace f z t he)] at dD
    exact dD
  have e := (H I).unique ((((H 1).sub (hd.const_mul 2)).const_mul I).congr_of_eventuallyEq eq)
  have symm : IsSymmSndFDerivAt ℝ f (0,z) := hf.isSymmSndFDerivAt (by simp)
  change A (0,I) (1,0) = I * (A (0,1) (1,0) - 2*d)
  rw [show A (0,I) (1,0)=A (1,0) (0,I) from symm _ _,
    show A (0,1) (1,0)=A (1,0) (0,1) from symm _ _]
  exact e

end Scalar

/-- Compare two genuine adjoint involutions by Q(t) = *ₜ ∘ *₀.
The Chern coefficients are those of A(t)-A(0), in the splitting for
the central complex structure. In the central holomorphic frame,
metric compatibility is ∂̄Q(x)=[Q(x), b + Q(a*)]. -/
structure Germ (P : HiggsData J) where
  Q : ℝ → ι → ℂ → EndL L
  q : ι → ℂ → EndL L
  a : ℝ → ι → ℂ → L
  b : ℝ → ι → ℂ → L
  da : ι → ℂ → L
  db : ι → ℂ → L
  center : ∀ i z, z ∈ (j.e i).target → Q 0 i z = 1 ∧ a 0 i z = 0 ∧ b 0 i z = 0
  off : ∀ i z, z ∉ (j.e i).target → q i z = 0
  smooth : ∀ i z, z ∈ (j.e i).target → ∀ l : EndL L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => l (Q y.1 i y.2)) (0,z)
  rates : ∀ i z, z ∈ (j.e i).target →
    Rate (fun t => Q t i z) (q i z) ∧
    Rate (fun t => a t i z) (da i z) ∧ Rate (fun t => b t i z) (db i z)
  overlap : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ᶠ t in 𝓝 0, ∀ y, Q t i (j.e i x) (J.g i k x y) = J.g i k x (Q t k (j.e k x) y)
  lie : ∀ i z, z ∈ (j.e i).target → ∀ᶠ t in 𝓝 0, ∀ x y,
    Q t i z ⁅x,y⁆ = ⁅Q t i z x,Q t i z y⁆
  involutive : ∀ i z, z ∈ (j.e i).target → ∀ᶠ t in 𝓝 0, ∀ x,
    Q t i z (P.dag i z (Q t i z x)) = P.dag i z x
  compatible : ∀ i z, z ∈ (j.e i).target → ∀ᶠ t in 𝓝 0, ∀ l : EndL L →ₗ[ℂ] ℂ,
    ScalarBar (fun w => l (Q t i w)) z
      (l ((rightAd L (b t i z + Q t i z (P.dag i z (a t i z)))).comp (Q t i z)))

namespace Germ
variable (H : Germ P) {i : ι} {z : ℂ}

def symBar (i : ι) (z : ℂ) := H.db i z + P.dag i z (H.da i z)

omit [IsKilling ℂ L] in
theorem differentiated (hz : z ∈ (j.e i).target) (l : EndL L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (H.q i w)) z ∧
    ScalarBar (fun w => l (H.q i w)) z (l (rightAd L (H.symBar i z))) := by
  obtain ⟨h₀,ha,hb⟩ := H.center i z hz
  obtain ⟨hq,hd,he⟩ := H.rates i z hz
  have hw := (he.add (eval_rate₂ hq (hd.anti (P.dag i z)))).linear (rightAd L)
  have h := hw.bilinear hq
    (LinearMap.llcomp ℂ L L L : EndL L →ₗ[ℂ] EndL L →ₗ[ℂ] EndL L)
  simp only [h₀,ha,hb,map_zero,zero_add,add_zero,one_apply_eq_self,
    LinearMap.zero_apply] at h
  exact mixed (fun y => l (H.Q y.1 i y.2)) z (H.smooth i z hz l) _
    (((j.e i).open_target.eventually_mem hz).mono fun w hw => (H.rates i w hw).1 l)
    _ ((H.compatible i z hz).mono fun t ht => ht l) _ (h l)

theorem commutator (hz : z ∈ (j.e i).target) (x : L) :
    H.q i z x = ⁅x,recover L (H.q i z)⁆ :=
  LinearMap.congr_fun (ad_recover (H.rates i z hz).1 (H.center i z hz).1 (H.lie i z hz)) x

def speed : Sec J := by
  refine ⟨fun i z => recover L (H.q i z),?_,?_,?_⟩
  · intro i z hz
    dsimp only
    rw [H.off i z hz,map_zero]
  · intro i z hz l
    exact (H.differentiated hz (l.comp (recover L))).1
  · intro i k x hi hk
    rw [one_smul]
    apply rightAd_injective
    ext y
    obtain ⟨w,rfl⟩ := (J.g i k x).surjective y
    have hz := (j.e i).map_source hi
    have hu := (j.e k).map_source hk
    have h := (eval_rate (H.rates i _ hz).1 (J.g i k x w)).unique
      (((eval_rate (H.rates k _ hu).1 w).linear (J.g i k x).toLinearMap).congr
        ((H.overlap i k x hi hk).mono fun t ht => ht w))
    rw [H.commutator hz,H.commutator hu] at h
    change _ = J.g i k x _ at h
    rw [J.bracket i k x hi hk] at h
    exact h

theorem hermitian_speed : Hermitian P H.speed := by
  intro i z
  change P.dag i z (recover L (H.q i z)) = _
  by_cases hz : z ∈ (j.e i).target
  · apply rightAd_injective
    ext y
    have d := linearized_star (H.rates i z hz).1 (H.center i z hz).1
      (P.dag i z) (H.involutive i z hz) (P.dag i z y)
    change H.q i z (P.dag i z (P.dag i z y)) + P.dag i z (H.q i z (P.dag i z y)) = 0 at d
    rw [dag_square,H.commutator hz,H.commutator hz,dag_bracket P i z hz,
      dag_square,← lie_skew (P.dag i z (recover L (H.q i z))) y,← sub_eq_add_neg] at d
    exact (sub_eq_zero.mp d).symm
  · change _ = recover L (H.q i z)
    rw [H.off i z hz,map_zero,map_zero]

theorem speed_chern (hz : z ∈ (j.e i).target) :
    ChernAt P i (H.speed.val i) z (P.dag i z (H.symBar i z)) := by
  unfold ChernAt
  simp only [H.hermitian_speed i,dag_square]
  intro l
  have d := (H.differentiated hz (l.comp (recover L))).2
  rw [LinearMap.comp_apply,recover_ad] at d
  exact d


theorem metricVelocity : ∃! s : Sec J, Hermitian P s ∧
    ∀ i z, z ∈ (j.e i).target →
      (∀ x, H.q i z x = ⁅x,s.val i z⁆) ∧
      ChernAt P i (s.val i) z (P.dag i z (H.symBar i z)) := by
  refine ⟨H.speed,⟨H.hermitian_speed,fun _ _ hz => ⟨H.commutator hz,H.speed_chern hz⟩⟩,?_⟩
  intro s h
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · apply rightAd_injective
    ext x
    exact ((h.2 i z hz).1 x).symm.trans (H.commutator hz x)
  · rw [s.property.1 i z hz,H.speed.property.1 i z hz]

end Germ

end MetricJet
end ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
end