import ComplexFiberBundle.Analysis.Elliptic.HitchinEllipticEstimates
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinReductionProperness
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Local dependence of the Hitchin reduction on the configuration -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section ImplicitParameter

variable {P N F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Allow the derivative of the equation in the parameter direction
to be nonzero. A linear change of the normal coordinate reduces this
to the implicit graph whose first derivative vanishes. -/
theorem exists_implicit_parameter_graph_with_uniqueness {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (residual : P × N → F) (atZero : residual (0,0) = 0)
    (smooth : ContDiffAt ℝ n residual (0,0))
    (A : P →L[ℝ] F) (B : N ≃L[ℝ] F)
    (derivative : HasFDerivAt residual (A.coprod B.toContinuousLinearMap) (0,0)) :
    ∃ correction : P → N, correction 0 = 0 ∧ ContDiffAt ℝ n correction 0 ∧
      HasFDerivAt correction (-(B.symm.toContinuousLinearMap.comp A)) 0 ∧
      (∀ᶠ u in 𝓝 (0 : P), residual (u,correction u) = 0) ∧
      (∀ᶠ p : P × N in 𝓝 (0,0), residual p = 0 ↔ p.2 = correction p.1) := by
  let L := B.symm.toContinuousLinearMap.comp A
  let shift : (P × N) →L[ℝ] P × N :=
    (ContinuousLinearMap.fst ℝ P N).prod
      (ContinuousLinearMap.snd ℝ P N - L.comp (ContinuousLinearMap.fst ℝ P N))
  have shiftAt : shift (0,0) = (0,0) := shift.map_zero
  have dR : HasFDerivAt residual (A.coprod B.toContinuousLinearMap) (shift (0,0)) := shiftAt.symm ▸ derivative
  have d : HasFDerivAt (residual ∘ shift)
      (B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P N)) (0,0) := by
    refine (dR.comp (0,0) shift.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change A u + B (v - B.symm (A u)) = B v
    rw [map_sub,B.apply_symm_apply]
    abel
  have hs : ContDiffAt ℝ n (residual ∘ shift) (0,0) :=
    (shiftAt.symm ▸ smooth : ContDiffAt ℝ n residual (shift (0,0))).comp _ shift.contDiff.contDiffAt
  obtain ⟨φ,φzero,φsmooth,dφ,solved,unique⟩ :=
    exists_implicit_graph hn (residual ∘ shift) B (by change residual (shift (0,0)) = 0; rw [shiftAt,atZero]) hs d
  refine ⟨fun u => φ u - L u, by simp only [φzero,L.map_zero,sub_zero],
    φsmooth.sub L.contDiff.contDiffAt, ?_, solved, ?_⟩
  · simpa only [zero_sub] using! dφ.sub L.hasFDerivAt
  · let unshift : (P × N) →L[ℝ] P × N :=
      (ContinuousLinearMap.fst ℝ P N).prod
        (ContinuousLinearMap.snd ℝ P N + L.comp (ContinuousLinearMap.fst ℝ P N))
    have tendsto : Tendsto unshift (𝓝 (0,0)) (𝓝 (0,0)) := by
      simpa only [unshift.map_zero] using! (unshift.continuous.continuousAt (x := 0)).tendsto
    filter_upwards [tendsto.eventually unique] with p hp
    change residual (p.1,p.2 + L p.1 - L p.1) = 0 ↔ p.2 + L p.1 = φ p.1 at hp
    simpa only [add_sub_cancel_right,eq_sub_iff_add_eq] using hp

/-- An implicit correction with its first derivative and solution property. -/
theorem exists_implicit_parameter_graph {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (residual : P × N → F) (atZero : residual (0,0) = 0)
    (smooth : ContDiffAt ℝ n residual (0,0))
    (A : P →L[ℝ] F) (B : N ≃L[ℝ] F)
    (derivative : HasFDerivAt residual (A.coprod B.toContinuousLinearMap) (0,0)) :
    ∃ correction : P → N, correction 0 = 0 ∧ ContDiffAt ℝ n correction 0 ∧
      HasFDerivAt correction (-(B.symm.toContinuousLinearMap.comp A)) 0 ∧
      (∀ᶠ u in 𝓝 (0 : P), residual (u,correction u) = 0) := by
  obtain ⟨correction,h0,hs,hd,solved,_⟩ :=
    exists_implicit_parameter_graph_with_uniqueness hn residual atZero smooth A B derivative
  exact ⟨correction,h0,hs,hd,solved⟩

end ImplicitParameter

section Coercivity

variable {N W R : Type*}
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The weak energy form of an injective first-order operator is
coercive once an elliptic estimate with compact remainder is available. -/
theorem isCoercive_of_elliptic_energy
    (D : N →L[ℝ] W) (J : N →L[ℝ] R) (injective : Function.Injective D)
    (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ z, ‖z‖ ≤ C * (‖D z‖ + ‖J z‖))
    (form : N →L[ℝ] N →L[ℝ] ℝ) (energy : ∀ z, form z z = ‖D z‖ ^ 2) :
    IsCoercive form := by
  obtain ⟨B,bound⟩ := exists_lowerBound_of_compactRemainder D J injective compact estimate
  let b : ℝ := (B : ℝ) + 1
  have positive : 0 < b := by dsimp [b]; positivity
  refine ⟨b⁻¹ * b⁻¹, mul_pos (inv_pos.mpr positive) (inv_pos.mpr positive), ?_⟩
  intro z
  have bnd : ‖z‖ ≤ b * ‖D z‖ := (bound z).trans
    (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith : (B : ℝ) ≤ b) (norm_nonneg _))
  have slope : b⁻¹ * ‖z‖ ≤ ‖D z‖ := (inv_mul_le_iff₀ positive).2 bnd
  rw [energy]
  calc
    b⁻¹ * b⁻¹ * ‖z‖ * ‖z‖ = (b⁻¹ * ‖z‖) ^ 2 := by ring
    _ ≤ ‖D z‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr positive.le) (norm_nonneg _)) slope _

/-- The Riesz representative of the weak reduction linearization is a
continuous linear equivalence by Lax–Milgram. -/
theorem exists_weakMetricEquiv_of_elliptic_energy
    (D : N →L[ℝ] W) (J : N →L[ℝ] R) (injective : Function.Injective D)
    (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ z, ‖z‖ ≤ C * (‖D z‖ + ‖J z‖))
    (form : N →L[ℝ] N →L[ℝ] ℝ) (energy : ∀ z, form z z = ‖D z‖ ^ 2)
    (M : N →L[ℝ] N) (weak : ∀ v w, @inner ℝ N _ (M v) w = form v w) :
    ∃ B : N ≃L[ℝ] N, B.toContinuousLinearMap = M := by
  have coercive := isCoercive_of_elliptic_energy D J injective compact estimate form energy
  refine ⟨coercive.continuousLinearEquivOfBilin, ContinuousLinearMap.ext fun v => ?_⟩
  exact (coercive.unique_continuousLinearEquivOfBilin (weak v)).symm

end Coercivity

section Reductions

variable {G X R P N : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace R]
  [MulAction G X] [MulAction G R]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]

/-- A local equation in coordinates centered at a configuration and one
of its reductions. The soundness condition identifies an implicit solution
of the coordinate equation with a reduction in the original topology. -/
structure ReductionEquationAt (solves : X → R → Prop) (x : X)
    (P N : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N] where
  encode : X → P
  encode_zero : encode x = 0
  encode_continuous : ContinuousAt encode x
  decode : N → R
  decode_continuous : ContinuousAt decode 0
  residual : P × N → N
  residual_zero : residual (0,0) = 0
  sound : ∀ᶠ (p : X × N) in 𝓝 (x,0),
    residual (encode p.1,p.2) = 0 → solves p.1 (decode p.2)
  smooth : ContDiffAt ℝ 1 residual (0,0)
  A : P →L[ℝ] N
  M : N →L[ℝ] N
  derivative : HasFDerivAt residual (A.coprod M) (0,0)

/-- Normalize a Banach-valued equation by its invertible vertical
derivative. This lets a strong equation with a different target norm
supply the local reduction chart. -/
def ReductionEquationAt.ofBanachEquation
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {solves : X → R → Prop} {x : X}
    (encode : X → P) (encode_zero : encode x = 0) (encode_continuous : ContinuousAt encode x)
    (decode : N → R) (decode_continuous : ContinuousAt decode 0)
    (residual : P × N → F) (atZero : residual (0,0) = 0)
    (sound : ∀ᶠ p : X × N in 𝓝 (x,0), residual (encode p.1,p.2) = 0 → solves p.1 (decode p.2))
    (smooth : ContDiffAt ℝ 1 residual (0,0)) (A : P →L[ℝ] F) (B : N ≃L[ℝ] F)
    (derivative : HasFDerivAt residual (A.coprod B.toContinuousLinearMap) (0,0)) :
    ReductionEquationAt solves x P N where
  encode := encode
  encode_zero := encode_zero
  encode_continuous := encode_continuous
  decode := decode
  decode_continuous := decode_continuous
  residual := B.symm ∘ residual
  residual_zero := by
    change B.symm (residual (0,0)) = 0
    rw [atZero,map_zero]
  sound := sound.mono fun p hp hz => hp (B.symm.injective (hz.trans (B.symm.map_zero).symm))
  smooth := B.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (0,0) smooth
  A := B.symm.toContinuousLinearMap.comp A
  M := ContinuousLinearMap.id ℝ N
  derivative := by
    refine (B.symm.toContinuousLinearMap.hasFDerivAt.comp (0,0) derivative).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change B.symm (A u + B v) = B.symm (A u) + v
    rw [map_add, B.symm_apply_apply]

/-- Local solutions supplied by an invertible reduction equation agree
with the global choice by uniqueness. Invariance of the equation then
gives equivariance of that choice. -/
theorem exists_continuous_equivariant_reduction_of_implicit
    (solves : X → R → Prop)
    (unique : ∀ x, ∃! r, solves x r)
    (compatible : ∀ (g : G) x r, solves x r → solves (g • x) (g • r))
    (equation : ∀ x, ∃ eqn : ReductionEquationAt solves x P N,
      ∃ B : N ≃L[ℝ] N, B.toContinuousLinearMap = eqn.M) :
    ∃ r : X → R, (∀ x, solves x (r x)) ∧ Continuous r ∧
      (∀ (g : G) x, r (g • x) = g • r x) := by
  let r : X → R := fun x => Classical.choose (unique x)
  have reduces (x : X) : solves x (r x) := (Classical.choose_spec (unique x)).1
  have equal_choice {x : X} {a : R} (ha : solves x a) : a = r x :=
    (Classical.choose_spec (unique x)).2 a ha
  refine ⟨r,reduces,continuous_iff_continuousAt.mpr fun x => ?_,?_⟩
  · obtain ⟨eqn,B,hB⟩ := equation x
    obtain ⟨φ,φzero,φsmooth,_,solved⟩ :=
      exists_implicit_parameter_graph le_rfl eqn.residual eqn.residual_zero eqn.smooth
        eqn.A B (by rw [hB]; exact eqn.derivative)
    have enc : Tendsto eqn.encode (𝓝 x) (𝓝 0) := eqn.encode_zero ▸ eqn.encode_continuous
    have cor : Tendsto (fun y => φ (eqn.encode y)) (𝓝 x) (𝓝 0) :=
      φzero ▸ φsmooth.continuousAt.tendsto.comp enc
    have pair : Tendsto (fun y => (y,φ (eqn.encode y))) (𝓝 x) (𝓝 (x,0)) :=
      tendsto_id.prodMk_nhds cor
    have localSolves : ∀ᶠ y in 𝓝 x, solves y (eqn.decode (φ (eqn.encode y))) := by
      filter_upwards [enc.eventually solved,pair.eventually eqn.sound] with y hy hs
      exact hs hy
    have hlocal : ContinuousAt (fun y => eqn.decode (φ (eqn.encode y))) x := by
      change Tendsto _ (𝓝 x) (𝓝 (eqn.decode (φ (eqn.encode x))))
      rw [eqn.encode_zero,φzero]
      exact eqn.decode_continuous.tendsto.comp cor
    exact hlocal.congr_of_eventuallyEq (localSolves.mono fun _ h => (equal_choice h).symm)
  · intro g x
    exact (equal_choice (compatible g x (r x) (reduces x))).symm

/-- Continuous dependence from the local reduction equation provides the
equivariant map needed to transfer properness from the compact gauge. -/
theorem properSMul_of_unique_implicit_reductions
    [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
    (solves : X → R → Prop)
    (unique : ∀ x, ∃! r, solves x r)
    (compatible : ∀ (g : G) x r, solves x r → solves (g • x) (g • r))
    (equation : ∀ x, ∃ eqn : ReductionEquationAt solves x P N,
      ∃ B : N ≃L[ℝ] N, B.toContinuousLinearMap = eqn.M)
    (r₀ : R) (sections : ∀ a : R, ∃ s : R → G, ContinuousAt s a ∧ ∀ᶠ b in 𝓝 a, s b • r₀ = b)
    [ProperSMul (MulAction.stabilizer G r₀) X] : ProperSMul G X := by
  obtain ⟨r,_,hc,he⟩ := exists_continuous_equivariant_reduction_of_implicit solves unique compatible equation
  exact properSMul_of_equivariant_reduction r hc he r₀ sections

end Reductions

section WeakReductions

variable {G X R P N : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace R]
  [MulAction G X] [MulAction G R]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]

/-- The weak energy identity and compact-remainder estimate provide
the local invertibility needed for the continuous equivariant reduction. -/
theorem exists_continuous_equivariant_reduction_of_elliptic_energy
    {W S : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (solves : X → R → Prop)
    (unique : ∀ x, ∃! r, solves x r)
    (compatible : ∀ (g : G) x r, solves x r → solves (g • x) (g • r))
    (equation : ∀ x, ReductionEquationAt solves x P N)
    (linearization : ∀ x, ∃ (D : N →L[ℝ] W) (J : N →L[ℝ] S) (C : NNReal)
        (form : N →L[ℝ] N →L[ℝ] ℝ),
      Function.Injective D ∧ IsCompactOperator J ∧
      (∀ z, ‖z‖ ≤ C * (‖D z‖ + ‖J z‖)) ∧
      (∀ z, form z z = ‖D z‖ ^ 2) ∧
      (∀ v w, @inner ℝ N _ ((equation x).M v) w = form v w)) :
    ∃ r : X → R, (∀ x, solves x (r x)) ∧ Continuous r ∧
      (∀ (g : G) x, r (g • x) = g • r x) := by
  apply exists_continuous_equivariant_reduction_of_implicit (P := P) (N := N) solves unique compatible
  intro x
  obtain ⟨D,J,C,form,injective,compact,estimate,energy,weak⟩ := linearization x
  exact ⟨equation x, exists_weakMetricEquiv_of_elliptic_energy D J injective compact
    estimate form energy (equation x).M weak⟩

end WeakReductions

end NonlinearHodge.PaperGeometry.HitchinSlice
