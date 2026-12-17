import ComplexFiberBundle.Algebra.LieGroups.HermitianFrameDiagonalization
import ComplexFiberBundle.Geometry.GaugeTheory.AdjointMetricVelocity

/-!
For two compact reductions on one adjoint bundle, the composition of
their negative Cartan conjugations has positive real spectrum.
We recover its logarithm as an inner derivation without putting a
norm on the Lie algebra or choosing differentiable eigenvectors.
-/

noncomputable section

open LieAlgebra
open scoped ComplexConjugate ContDiff
open NzLean.Algebra.CompactFormPolarRetraction
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction.MetricJet

namespace ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

section Spectral

variable (H : Herm L) (Q : Module.End ℂ L)
  (hQ : ∀ x y, H.pair (Q x) y = H.pair x (Q y))
  (hp : ∀ x, x ≠ 0 → 0 < (H.pair (Q x) x).re)

include hQ hp in
theorem positive_frame :
    ∃ b : Frame H, ∃ r : Index L → ℝ, (∀ i, 0 < r i) ∧
      ∀ i, Q (b.val i) = (r i : ℂ) • b.val i := by
  obtain ⟨b,r,he⟩ := H.diagonalize Q hQ
  refine ⟨b,r,?_,he⟩
  intro i
  have h := hp _ (H.frame_ne b i)
  rwa [he, H.smul, H.frame_unit, mul_one, Complex.ofReal_re] at h

/-- Characterize the logarithm on all eigenspaces, including multiple
eigenvalues. -/
def ReadsLog (Q D : Module.End ℂ L) : Prop :=
  ∀ x : L, ∀ a : ℝ, 0 < a → Q x = (a : ℂ) • x → D x = (Real.log a : ℂ) • x

include hQ hp in
theorem log_exists : ∃ D : Module.End ℂ L, ReadsLog Q D := by
  obtain ⟨b,r,_,he⟩ := positive_frame H Q hQ hp
  let D : Module.End ℂ L :=
    ∑ i, (Real.log (r i) : ℂ) • (H.lin (b.val i)).smulRight (b.val i)
  have eval (x : L) : D x =
      ∑ i, ((Real.log (r i) : ℂ) * H.pair x (b.val i)) • b.val i := by
    simp only [D, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      H.lin_apply, mul_smul]
  refine ⟨D,?_⟩
  intro x a _ ha
  apply H.test b
  intro i
  rw [eval, H.coeff_sum b (fun j => (Real.log (r j) : ℂ) * H.pair x (b.val j)), H.smul]
  by_cases h : H.pair x (b.val i) = 0
  · rw [h, mul_zero, mul_zero]
  have eq := hQ x (b.val i)
  rw [ha, he, H.smul, H.smul_right, Complex.conj_ofReal] at eq
  have e := Complex.ofReal_injective (mul_right_cancel₀ h eq)
  rw [e]

include hQ hp in
theorem log_derivation (D : Module.End ℂ L) (hd : ReadsLog Q D)
    (hm : ∀ x y, Q ⁅x,y⁆ = ⁅Q x,Q y⁆) (x y : L) :
    D ⁅x,y⁆ = ⁅x,D y⁆ - ⁅y,D x⁆ := by
  obtain ⟨b,r,hr,he⟩ := positive_frame H Q hQ hp
  have h (i j : Index L) :
      D ⁅b.val i,b.val j⁆ = ⁅b.val i,D (b.val j)⁆ + ⁅D (b.val i),b.val j⁆ := by
    have e : Q ⁅b.val i,b.val j⁆ = ((r i * r j : ℝ) : ℂ) • ⁅b.val i,b.val j⁆ := by
      rw [hm, he, he, smul_lie, lie_smul, Complex.ofReal_mul, mul_smul]
    rw [hd _ _ (mul_pos (hr i) (hr j)) e, hd _ _ (hr i) (he i), hd _ _ (hr j) (he j),
      Real.log_mul (hr i).ne' (hr j).ne', Complex.ofReal_add, add_smul, smul_lie, lie_smul,
      add_comm]
  rw [sub_eq_add_neg, lie_skew (D x) y]
  have first (i : Index L) :
      D ⁅b.val i,y⁆ = ⁅b.val i,D y⁆ + ⁅D (b.val i),y⁆ := by
    rw [H.expand b y]
    simp only [lie_sum, map_sum, lie_smul, map_smul, h, smul_add, Finset.sum_add_distrib]
  rw [H.expand b x]
  simp only [sum_lie, map_sum, smul_lie, map_smul, first, smul_add, Finset.sum_add_distrib]


include hQ hp in
theorem log_natural {D T Q' D' : Module.End ℂ L}
    (hd : ReadsLog Q D) (hd' : ReadsLog Q' D') (h : ∀ x, Q' (T x) = T (Q x)) (x : L) :
    D' (T x) = T (D x) := by
  obtain ⟨b,r,hr,he⟩ := positive_frame H Q hQ hp
  have eq (i : Index L) : D' (T (b.val i)) = T (D (b.val i)) := by
    have h' : Q' (T (b.val i)) = (r i : ℂ) • T (b.val i) := by rw [h, he, map_smul]
    rw [hd' _ _ (hr i) h', hd _ _ (hr i) (he i), map_smul]
  rw [H.expand b x]
  simp only [map_sum, map_smul, eq]

include hQ hp in
theorem log_anti {D : Module.End ℂ L} (hd : ReadsLog Q D)
    (τ : L ≃ₛₗ[starRingEnd ℂ] L) (h : ∀ x, Q (τ (Q x)) = τ x) (x : L) :
    D (τ x) = -τ (D x) := by
  obtain ⟨b,r,hr,he⟩ := positive_frame H Q hQ hp
  have eq (i : Index L) : D (τ (b.val i)) = -τ (D (b.val i)) := by
    have e := h (b.val i)
    rw [he, map_smulₛₗ, Complex.conj_ofReal, map_smul] at e
    have e' : Q (τ (b.val i)) = (((r i)⁻¹ : ℝ) : ℂ) • τ (b.val i) := by
      conv_rhs => rw [Complex.ofReal_inv, ← e, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hr i).ne')]
    rw [hd _ _ (inv_pos.mpr (hr i)) e', hd _ _ (hr i) (he i), map_smulₛₗ,
      Complex.conj_ofReal, Real.log_inv, Complex.ofReal_neg, neg_smul]
  rw [H.expand b x]
  simp only [map_sum, map_smulₛₗ, RingHom.id_apply, eq, smul_neg, Finset.sum_neg_distrib]

include hQ hp in
theorem log_exponential {D : Module.End ℂ L} (hd : ReadsLog Q D)
    (x : L) (a : ℝ) (hx : D x = (a : ℂ) • x) :
    Q x = (Real.exp a : ℂ) • x := by
  obtain ⟨b,r,hr,he⟩ := positive_frame H Q hQ hp
  have aux (x : L) : D x =
      ∑ i, (H.pair x (b.val i) * (Real.log (r i) : ℂ)) • b.val i := by
    conv_lhs => rw [H.expand b x]
    simp only [map_sum, map_smul, fun i => hd _ _ (hr i) (he i), mul_smul]
  apply H.test b
  intro i
  rw [hQ, he, H.smul_right, Complex.conj_ofReal, H.smul]
  by_cases h : H.pair x (b.val i) = 0
  · rw [h, mul_zero, mul_zero]
  have eq := congrArg (fun w => H.pair w (b.val i)) hx
  rw [aux, H.coeff_sum b (fun j => H.pair x (b.val j) * (Real.log (r j) : ℂ)),
    H.smul, mul_comm] at eq
  have e := Complex.ofReal_injective (mul_right_cancel₀ h eq)
  rw [← e, Real.exp_log (hr i)]

end Spectral

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {J : AdjointFrames j L} (P R : HiggsData J) (i : ι) (z : ℂ)

/-- Conjugation for the new reduction composed with the old one. -/
def changeOp : Module.End ℂ L where
  toFun x := R.dag i z (P.dag i z x)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by simp only [map_smulₛₗ, starRingEnd_self_apply, RingHom.id_apply]

theorem change_apply (x : L) : changeOp P R i z x = R.dag i z (P.dag i z x) := rfl

theorem change_bracket (hz : z ∈ (j.e i).target) (x y : L) :
    changeOp P R i z ⁅x,y⁆ = ⁅changeOp P R i z x, changeOp P R i z y⁆ := by
  rw [change_apply, dag_bracket P i z hz, dag_bracket R i z hz]
  rfl

theorem change_anti (x : L) :
    changeOp P R i z (P.dag i z (changeOp P R i z x)) = P.dag i z x := by
  rw [change_apply, change_apply, dag_square, dag_square]

def pairing (hz : z ∈ (j.e i).target) : Herm L where
  pair x y := fiberMetric P i z y x
  add x y z' := map_add (fiberMetric P i z z') x y
  smul a x y := map_smul (fiberMetric P i z y) a x
  symm x y := (fiberMetric_symm P i z hz x y).symm
  pos x hx := fiberMetric_pos P i z hz x hx

variable (hz : z ∈ (j.e i).target)
  (hpair : R.reduction.pair = P.reduction.pair)

include hpair in
theorem change_pair (x y : L) :
    (pairing P i z hz).pair (changeOp P R i z x) y =
      fiberMetric R i z (P.dag i z x) (P.dag i z y) := by
  change P.reduction.pair (P.dag i z y) (R.dag i z (P.dag i z x)) =
    R.reduction.pair (R.dag i z (P.dag i z x)) (P.dag i z y)
  rw [hpair, P.reduction.symmetric]

include hpair hz in
theorem change_symmetric (x y : L) :
    (pairing P i z hz).pair (changeOp P R i z x) y =
      (pairing P i z hz).pair x (changeOp P R i z y) := by
  rw [← (pairing P i z hz).symm (changeOp P R i z y) x,
    change_pair P R i z hz hpair, change_pair P R i z hz hpair]
  exact fiberMetric_symm R i z hz _ _

include hpair hz in
theorem change_positive (x : L) (hx : x ≠ 0) :
    0 < ((pairing P i z hz).pair (changeOp P R i z x) x).re := by
  rw [change_pair P R i z hz hpair]
  exact fiberMetric_pos R i z hz _ ((map_ne_zero_iff _ (P.dag i z).injective).mpr hx)



/-- Twice the left adjoint, using the sign opposite to MetricJet.rightAd. -/
def doubleAd (s : L) : Module.End ℂ L := (-2 : ℂ) • rightAd L s

omit [FiniteDimensional ℂ L] in
theorem doubleAd_apply (s x : L) : doubleAd s x = (2 : ℂ) • ⁅s,x⁆ := by
  change (-2 : ℂ) • ⁅x,s⁆ = _
  rw [neg_smul, ← smul_neg, lie_skew s x]

variable [IsKilling ℂ L]

theorem doubleAd_injective : Function.Injective (doubleAd (L := L)) := by
  intro s t h
  exact rightAd_injective (smul_right_injective (Module.End ℂ L)
    (show (-2 : ℂ) ≠ 0 by norm_num) h)

theorem inner_log {Q D : Module.End ℂ L}
    (hD : ∀ x y, D ⁅x,y⁆ = ⁅x,D y⁆ - ⁅y,D x⁆)
    (hd : ReadsLog Q D) :
    ReadsLog Q (doubleAd ((-2 : ℂ)⁻¹ • recover L D)) := by
  let A : LieDerivation ℂ L L := ⟨D, hD⟩
  obtain ⟨s,hs⟩ := LieDerivation.IsKilling.exists_eq_ad A
  have e : D = rightAd L (-s) := by
    ext y
    change A y = ⁅y,-s⁆
    rw [← hs,lie_neg]
    rfl
  rw [doubleAd, map_smul, smul_inv_smul₀ (show (-2 : ℂ) ≠ 0 by norm_num), e, recover_ad]
  rwa [e] at hd

include hpair hz in
theorem log_hermitian {s : L} (h : ReadsLog (changeOp P R i z) (doubleAd s)) :
    P.dag i z s = s := by
  apply rightAd_injective
  apply LinearMap.ext
  intro x
  change ⁅x,P.dag i z s⁆ = ⁅x,s⁆
  have he := log_anti (pairing P i z hz) (changeOp P R i z)
    (change_symmetric P R i z hz hpair) (change_positive P R i z hz hpair)
    h (P.dag i z) (change_anti P R i z) (P.dag i z x)
  rw [dag_square, doubleAd_apply, doubleAd_apply, map_smulₛₗ, map_ofNat,
    dag_bracket P i z hz, dag_square, ← smul_neg] at he
  have e := smul_right_injective L (show (2 : ℂ) ≠ 0 by norm_num) he
  rw [← lie_skew s x] at e
  exact (neg_injective e).symm

include hpair hz in
theorem log_unique {s t : L} (h : ReadsLog (changeOp P R i z) (doubleAd s))
    (k : ReadsLog (changeOp P R i z) (doubleAd t)) : s = t := by
  apply doubleAd_injective
  apply LinearMap.ext
  intro x
  exact log_natural (pairing P i z hz) (changeOp P R i z)
    (change_symmetric P R i z hz hpair) (change_positive P R i z hz hpair)
    (T := LinearMap.id) k h (fun _ => rfl) x

include hpair hz in
theorem unique_hermitian_log :
    ∃! s : L, P.dag i z s = s ∧ ReadsLog (changeOp P R i z) (doubleAd s) := by
  have symm := change_symmetric P R i z hz hpair
  have pos := change_positive P R i z hz hpair
  obtain ⟨D,hd⟩ := log_exists _ _ symm pos
  have h := inner_log (log_derivation _ _ symm pos D hd (change_bracket P R i z hz)) hd
  exact ⟨_,⟨log_hermitian P R i z hz hpair h,h⟩,
    fun _ ht => log_unique P R i z hz hpair ht.2 h⟩

omit [IsKilling ℂ L] in
include hpair hz in
theorem log_exp {s : L} (h : ReadsLog (changeOp P R i z) (doubleAd s))
    (x : L) (a : ℝ) (hx : ⁅s,x⁆ = (a : ℂ) • x) :
    R.dag i z (P.dag i z x) = (Real.exp (2*a) : ℂ) • x := by
  apply log_exponential (pairing P i z hz) (changeOp P R i z)
    (change_symmetric P R i z hz hpair) (change_positive P R i z hz hpair) h
  rw [doubleAd_apply, hx, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_smul]


/-- The Hermitian generator in each chart, extended by zero off the chart. -/
def generator (P R : HiggsData J) (hpair : R.reduction.pair = P.reduction.pair)
    (i : ι) (z : ℂ) : L := by
  classical
  exact if hz : z ∈ (j.e i).target then
    (unique_hermitian_log P R i z hz hpair).exists.choose else 0

theorem generator_off (h : z ∉ (j.e i).target) :
    generator P R hpair i z = 0 := by
  simp only [generator, dite_eq_right h]

include hz in
theorem generator_spec :
    P.dag i z (generator P R hpair i z) = generator P R hpair i z ∧
    ReadsLog (changeOp P R i z) (doubleAd (generator P R hpair i z)) := by
  rw [generator, dite_eq_left hz]
  exact (unique_hermitian_log P R i z hz hpair).exists.choose_spec

theorem generator_glue (k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    generator P R hpair i (j.e i x) =
      J.g i k x (generator P R hpair k (j.e k x)) := by
  have zi := (j.e i).map_source hi
  have zk := (j.e k).map_source hk
  have hd := (generator_spec P R k _ zk hpair).2
  have hd' := (generator_spec P R i _ zi hpair).2
  have he (u : L) :
      changeOp P R i (j.e i x) (J.g i k x u) =
      J.g i k x (changeOp P R k (j.e k x) u) := by
    rw [change_apply, dag_glue P i k x hi hk, dag_glue R i k x hi hk, change_apply]
  apply doubleAd_injective
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (J.g i k x).surjective v
  have h := log_natural _ _ (change_symmetric P R k _ zk hpair)
    (change_positive P R k _ zk hpair) hd (T := (J.g i k x).toLinearMap) hd' he w
  change doubleAd _ (J.g i k x w) = J.g i k x (doubleAd _ w) at h
  rw [h, doubleAd_apply, map_smul, J.bracket i k x hi hk, doubleAd_apply]

/-- The power series for the exponential in arbitrary linear coordinates.
In finite dimension these coordinates detect convergence and equality. -/
def ExpActs (A Q : Module.End ℂ L) : Prop :=
  ∀ (x : L) (l : L →ₗ[ℂ] ℂ), HasSum
    (fun n : ℕ => (n.factorial : ℂ)⁻¹ * l ((A ^ n) x)) (l (Q x))

section Exponential
variable {A Q : Module.End ℂ L}

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
private theorem exp_eigen (x : L) (a : ℝ) (hx : A x = (a : ℂ) • x)
    (l : L →ₗ[ℂ] ℂ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * l ((A ^ n) x))
      (l ((Real.exp a : ℂ) • x)) := by
  have eq (n : ℕ) : (A ^ n) x = (a : ℂ)^n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, ← mul_smul, pow_succ]
  simp only [eq, map_smul, smul_eq_mul, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (a : ℂ)).mul_right (l x)
  simpa only [smul_eq_mul, mul_assoc] using h

omit [IsKilling ℂ L] in
theorem ExpActs.eigen (h : ExpActs A Q) (x : L) (a : ℝ) (hx : A x = (a : ℂ) • x) :
    Q x = (Real.exp a : ℂ) • x := by
  let b := Module.finBasis ℂ L
  apply b.repr.injective
  ext k
  exact (h x (b.coord k)).unique (exp_eigen x a hx _)

omit [IsKilling ℂ L] in
theorem exp_of_log (H : Herm L) (hQ : ∀ x y, H.pair (Q x) y = H.pair x (Q y))
    (hp : ∀ x, x ≠ 0 → 0 < (H.pair (Q x) x).re) (hd : ReadsLog Q A) : ExpActs A Q := by
  obtain ⟨b,r,hr,he⟩ := positive_frame H Q hQ hp
  intro x l
  have h (i : Index L) : HasSum
      (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
        l ((A ^ n) (H.pair x (b.val i) • b.val i)))
      (l (Q (H.pair x (b.val i) • b.val i))) := by
    have e : A (H.pair x (b.val i) • b.val i) =
        (Real.log (r i) : ℂ) • H.pair x (b.val i) • b.val i := by
      rw [map_smul, hd _ _ (hr i) (he i), smul_comm]
    have t := exp_eigen _ _ e l
    rw [Real.exp_log (hr i), smul_comm] at t
    rw [map_smul Q, he]
    exact t
  have hh := hasSum_sum (s := Finset.univ) (fun i _ => h i)
  rw [H.expand b x]
  simpa only [map_sum, Finset.mul_sum] using hh

omit [IsKilling ℂ L] in
theorem log_of_exp (H : Herm L) (hA : ∀ x y, H.pair (A x) y = H.pair x (A y))
    (he : ExpActs A Q) : ReadsLog Q A := by
  obtain ⟨b,r,hr⟩ := H.diagonalize A hA
  intro x a ha hx
  have aux (x : L) : Q x =
      ∑ i, (H.pair x (b.val i) * (Real.exp (r i) : ℂ)) • b.val i := by
    conv_lhs => rw [H.expand b x]
    simp only [map_sum, map_smul, fun i => he.eigen _ _ (hr i), mul_smul]
  apply H.test b
  intro i
  rw [hA, hr, H.smul_right, Complex.conj_ofReal, H.smul]
  by_cases h : H.pair x (b.val i) = 0
  · rw [h, mul_zero, mul_zero]
  have eq := congrArg (fun w => H.pair w (b.val i)) hx
  rw [aux, H.coeff_sum b (fun j => H.pair x (b.val j) * (Real.exp (r j) : ℂ)),
    H.smul, mul_comm] at eq
  have e := Complex.ofReal_injective (mul_right_cancel₀ h eq)
  rw [← e, Real.log_exp]

end Exponential

omit [IsKilling ℂ L] in
include hz in
theorem doubleAd_symmetric (s : L) (hs : P.dag i z s = s) (x y : L) :
    (pairing P i z hz).pair (doubleAd s x) y = (pairing P i z hz).pair x (doubleAd s y) := by
  rw [doubleAd_apply, doubleAd_apply, Herm.smul, Herm.smul_right, map_ofNat]
  congr 1
  change P.reduction.pair (P.dag i z y) ⁅s,x⁆ = P.reduction.pair (P.dag i z ⁅s,y⁆) x
  rw [dag_bracket P i z hz, hs, ← lie_skew (P.dag i z y) s, map_neg,
    LinearMap.neg_apply]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact P.reduction.adInvariant _ _ _)

include hz in
theorem generator_exponential :
    ExpActs (doubleAd (generator P R hpair i z)) (changeOp P R i z) :=
  exp_of_log _ (change_symmetric P R i z hz hpair) (change_positive P R i z hz hpair)
    (generator_spec P R i z hz hpair).2

include hz hpair in
theorem unique_hermitian_exponential :
    ∃! s : L, P.dag i z s = s ∧ ExpActs (doubleAd s) (changeOp P R i z) := by
  refine ⟨generator P R hpair i z,
    ⟨(generator_spec P R i z hz hpair).1, generator_exponential P R i z hz hpair⟩,?_⟩
  intro s h
  exact log_unique P R i z hz hpair
    (log_of_exp _ (doubleAd_symmetric P i z hz s h.1) h.2) (generator_spec P R i z hz hpair).2

end ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
end
