import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import NonlinearBKNMorphism.Geometry.Energy.QuadraticHiggsIntegralVariation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.24,
line 2749, citing CTW25 Proposition 7.4.

We calculate the insertion on genuine solution curves, allowing a
change of parameter and equality of the projected curve germs. The
formula determines the same scalar for every such presentation.
The final section also proves the full Fréchet formula in arbitrary smooth
solution coordinates on the quotient, including coordinate transitions.
The CTW25 slice construction itself is outside the scope of this module.
-/

noncomputable section

open Complex LieAlgebra MeasureTheory Filter
open scoped Topology BigOperators

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

universe w

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}

/-- The integral of the two wedge terms with first argument
((2i)⁻¹ Φμ, 0), using dz ∧ dż = −2i dx ∧ dy. -/
def thetaInsertion (H : FixedPair P) (m : BeltramiRep j)
    {A : Type w} (U : AtlasPartition j A) (u : cycles (asField H)) : ℂ :=
  I * ((-2 * I) * ∑' a : A, ∫ z in (j.e (U.p a).i).target,
    ((U.p a).w ((j.e (U.p a).i).symm z) : ℂ) *
      (killingForm ℂ L (u.val.2 (U.p a).i z)
          ((1 / (2 * I) : ℂ) • (m.v (U.p a).i z • H.phi (U.p a).i z)) -
        killingForm ℂ L (0 : L) (u.val.1 (U.p a).i z)))

private theorem wedgeCoefficient (b t : ℂ) (x y a : L) :
    b * (killingForm ℂ L x ((1 / (2 * I) : ℂ) • (t • y)) -
      killingForm ℂ L (0 : L) a) =
      (1 / (2 * I) : ℂ) * (b * (killingForm ℂ L x y * t)) := by
  simp only [map_smul, smul_eq_mul, map_zero, LinearMap.zero_apply, sub_zero]
  ring

private theorem normalization : I * (1 / (2 * I)) = (1 / 2 : ℂ) := by
  rw [← mul_div_assoc, mul_one]
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) I_ne_zero) (by norm_num)).2
  ring

variable [CompactSpace X] [T2Space X]

/-- The wedge calculation on every representative of the vertical class. -/
theorem thetaInsertion_eq (ξ : RealTangent j) (H : FixedPair P)
    (m : BeltramiRep j) (hm : classOf m = ξ)
    {A : Type w} (U : AtlasPartition j A) (u : cycles (asField H)) :
    thetaInsertion H m U u =
      differential ξ H ((gauges (asField H)).mkQ u) := by
  have h := ((fiberwiseDifferential ξ H).2.2 m hm A U).2.2 u
  rw [h]
  simp only [thetaInsertion, wedgeCoefficient, integral_const_mul, tsum_mul_left]
  rw [mul_left_comm (-2 * I) (1 / (2 * I)), ← mul_assoc I, normalization]

/-- At any parameter with a centered solution lift, the derivative on
the quotient curve is characterized by the wedge integral. The speed
may vanish. Equality of curve germs suffices, so the characterization
also compares different choices of lifts and parametrizations. -/
theorem liftedCurveInsertion (ξ : RealTangent j) (H : FixedPair P)
    (m : BeltramiRep j) (hm : classOf m = ξ)
    {A : Type w} (U : AtlasPartition j A)
    (c : ℝ → SolutionClass P) (s : ℝ) (p : SmoothFamily H)
    (r : ℝ → ℝ) (a : ℝ) (hr : HasDerivAt r a s) (hzero : r s = 0)
    (hc : c =ᶠ[𝓝 s] familyPoint p ∘ r) :
    (∃ u : cycles (asField H), Velocity p ((gauges (asField H)).mkQ u)) ∧
    ∀ u : cycles (asField H), Velocity p ((gauges (asField H)).mkQ u) →
      ∀ d : ℂ, HasDerivAt (fun t => phiMu P ξ (c t)) d s ↔
        d = a • thetaInsertion H m U u := by
  constructor
  · obtain ⟨v, hv, _⟩ := velocity_unique p
    obtain ⟨u, hu⟩ := (gauges (asField H)).mkQ_surjective v
    exact ⟨u, hu.symm ▸ hv⟩
  · intro u hu d
    have hj := fiberwiseDifferential ξ H
    have hi := ((hj.2.2 m hm A U).2.2 u)
    have hp := ((hj.1 ((gauges (asField H)).mkQ u)).2.2.2 p hu).2
    have hp' : HasDerivAt (fun t => phiMu P ξ (familyPoint p t))
        (thetaInsertion H m U u) (r s) := by
      rw [hzero, thetaInsertion_eq ξ H m hm U u]
      exact hp
    have hd : HasDerivAt (fun t => phiMu P ξ (c t))
        (a • thetaInsertion H m U u) s := by
      apply (hp'.scomp s hr).congr_of_eventuallyEq
      filter_upwards [hc] with t ht
      exact congrArg (phiMu P ξ) ht
    constructor
    · intro h
      exact h.unique hd
    · intro h
      rw [h]
      exact hd

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex LieAlgebra MeasureTheory
open scoped ContDiff BigOperators

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

variable {L X ι : Type*} [LieRing L] [LieAlgebra ℂ L] [TopologicalSpace X]
  {j : CurveAtlas X ι} {J : AdjointFrames j L}

/-- Contracting a Higgs field with a coefficient having the indicated
transition law gives an adjoint-valued form of weight r. -/
private theorem contractionForm (F : HiggsField J) (v : ι → ℂ → ℂ)
    (r : ℂ → ℂ)
    (hs : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (v i) z)
    (hl : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      j.jac i k x * v i (j.e i x) = r (j.jac i k x) * v k (j.e k x)) :
    (fun i z => v i z • F.a i z) ∈ forms J r := by
  refine ⟨?_, ?_, ?_⟩
  · intro i z hz
    change v i z • F.a i z = 0
    rw [F.off i z hz, smul_zero]
  · intro i z hz l
    simp only [map_smul, smul_eq_mul]
    have hd : DifferentiableOn ℂ (fun w => l (F.a i w)) (j.e i).target :=
      fun w hw => (F.hol i w hw l).differentiableWithinAt
    have ha : AnalyticAt ℂ (fun w => l (F.a i w)) z :=
      hd.analyticOnNhd (j.e i).open_target z hz
    have hh : ContDiffAt ℂ ∞ (fun w => l (F.a i w)) z := ha.contDiffAt
    exact (hs i z hz).mul (hh.restrict_scalars ℝ)
  · intro i k x hi hk
    change v i (j.e i x) • F.a i (j.e i x) =
      r (j.jac i k x) • J.g i k x (v k (j.e k x) • F.a k (j.e k x))
    rw [F.glue i k x hi hk, map_smul, smul_smul, smul_smul,
      mul_comm (v i (j.e i x)), hl i k x hi hk]

/-- The representative of Θ from Li–Sheng, immediately before Lemma 6.24.
The linearized Higgs equation holds because [Φ,Φ] vanishes pointwise. -/
def thetaCycle (F : HiggsField J) (m : BeltramiRep j) : cycles F where
  val := (higgsFactor • (fun i z => m.v i z • F.a i z), 0)
  property := by
    refine ⟨(forms J star).smul_mem higgsFactor
      (contractionForm F m.v star m.smooth m.law), (forms J id).zero_mem, ?_⟩
    intro i z hz
    change DbarAt (fun _ => (0 : L)) z
      (higgsFactor • ⁅F.a i z, higgsFactor • (m.v i z • F.a i z)⁆)
    simp only [lie_smul, lie_self, smul_zero]
    exact DbarAt.zero z

private theorem contractionDbar (F : HiggsField J) (V : TangentField j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt (fun w => V.v i w • F.a i w) z ((exactRep V).v i z • F.a i z) := by
  have hv : ScalarBar (V.v i) z ((exactRep V).v i z) := by
    refine ⟨fderiv ℝ (V.v i) z,
      ((V.smooth i z hz).differentiableAt (by simp)).hasFDerivAt, ?_⟩
    change fderiv ℝ (V.v i) z I =
      I * (fderiv ℝ (V.v i) z 1 - 2 * delBar (V.v i) z)
    unfold delBar
    calc
      _ = -(I * I) * fderiv ℝ (V.v i) z I := by
        rw [I_mul_I, neg_neg, one_mul]
      _ = _ := by ring
  intro l
  have hh : ScalarBar (fun w => l (F.a i w)) z 0 := by
    have h := F.hol i z hz l
    refine ⟨_, h.hasFDerivAt.restrictScalars ℝ, ?_⟩
    change fderiv ℂ (fun w => l (F.a i w)) z I =
      I * (fderiv ℂ (fun w => l (F.a i w)) z 1 - 2 * 0)
    simpa only [smul_eq_mul, mul_one, mul_zero, sub_zero] using
      (fderiv ℂ (fun w => l (F.a i w)) z).map_smul I (1 : ℂ)
  simpa only [map_smul, smul_eq_mul, mul_zero, zero_add] using hv.mul hh

/-- Changing μ by ∂̄V changes the representative by the infinitesimal
complex gauge transformation with parameter (2i)⁻¹ ΦV. -/
theorem thetaChange (F : HiggsField J) {m n : BeltramiRep j}
    (h : RepChange m n) :
    (gauges F).mkQ (thetaCycle F m) = (gauges F).mkQ (thetaCycle F n) := by
  obtain ⟨V, hV⟩ := h
  have hw : (fun i z => V.v i z • F.a i z) ∈ forms J (fun _ => 1) := by
    apply contractionForm F V.v (fun _ => 1) V.smooth
    intro i k x hi hk
    rw [one_mul]
    exact V.law i k x hi hk
  symm
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  refine ⟨higgsFactor • (fun i z => V.v i z • F.a i z),
    (forms J (fun _ => 1)).smul_mem higgsFactor hw, ?_, ?_⟩
  · intro i z hz
    change DbarAt (fun w => higgsFactor • (V.v i w • F.a i w)) z
      (higgsFactor • (n.v i z • F.a i z) - higgsFactor • (m.v i z • F.a i z))
    rw [hV i z hz, add_smul, smul_add, add_sub_cancel_left]
    exact (contractionDbar F V i z hz).scale higgsFactor
  · intro i z
    change (0 : L) - 0 = higgsFactor • ⁅F.a i z, higgsFactor • (V.v i z • F.a i z)⁆
    simp only [sub_zero, lie_smul, lie_self, smul_zero]

variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {C : GroupFrame G L n} {P : Principal C j Y}

/-- Θ takes a Beltrami class to an actual vertical Dolbeault class. -/
def thetaClass (H : FixedPair P) (ξ : RealTangent j) : Vertical H :=
  Quot.lift (fun m : BeltramiRep j =>
    (gauges (asField H)).mkQ (thetaCycle (asField H) m))
    (fun _ _ h => thetaChange (asField H) h) ξ

/-- The two-term representative formula for Ωᴮ in Lemma 6.24. -/
def omegaOnCycles (H : FixedPair P) {A : Type*} (U : AtlasPartition j A)
    (v u : cycles (asField H)) : ℂ :=
  I * ((-2 * I) * ∑' a : A, ∫ z in (j.e (U.p a).i).target,
    ((U.p a).w ((j.e (U.p a).i).symm z) : ℂ) *
      (killingForm ℂ L (u.val.2 (U.p a).i z) (v.val.1 (U.p a).i z) -
        killingForm ℂ L (v.val.2 (U.p a).i z) (u.val.1 (U.p a).i z)))

/-- The specified representative of Θ induces the same vertical class
for every representative of ξ. Its insertion in the displayed wedge
formula descends in the test vector to the first-jet differential.
The comparison with smooth moduli-space coordinates in the parent
Theorem 1.16 remains separate. -/
theorem thetaClass_insertion [CompactSpace X] [T2Space X]
    (ξ : RealTangent j) (H : FixedPair P) (m : BeltramiRep j)
    (hm : classOf m = ξ) {A : Type*} (U : AtlasPartition j A) :
    thetaClass H ξ = (gauges (asField H)).mkQ (thetaCycle (asField H) m) ∧
    ∀ u : cycles (asField H),
      omegaOnCycles H U (thetaCycle (asField H) m) u =
        differential ξ H ((gauges (asField H)).mkQ u) := by
  constructor
  · subst ξ
    rfl
  · intro u
    exact thetaInsertion_eq ξ H m hm U u

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  [CompactSpace X] [T2Space X]

/-- The integrated Killing contraction with the Higgs component of a
vertical tangent class. The outer factor is the prefactor of Ωᴮ and
the inner factor is the coefficient of Φμ in Θ. -/
def iotaTheta (H : FixedPair P) (ξ : RealTangent j) : Vertical H →ₗ[ℂ] ℂ :=
  I • (functional ξ).comp ((1 / (2 * I) : ℂ) • mixed H)

/-- The integral defining the insertion agrees with the two wedge terms
on every representative. In particular it is independent of the atlas
partition and of both the Beltrami and vertical representatives. -/
theorem insertion_formula (ξ : RealTangent j) (H : FixedPair P)
    (m : BeltramiRep j) (hm : classOf m = ξ)
    {A : Type*} (U : AtlasPartition j A) :
    thetaClass H ξ = (gauges (asField H)).mkQ (thetaCycle (asField H) m) ∧
    ∀ u : cycles (asField H),
      omegaOnCycles H U (thetaCycle (asField H) m) u =
        iotaTheta H ξ ((gauges (asField H)).mkQ u) := by
  obtain ⟨ht, hw⟩ := thetaClass_insertion ξ H m hm U
  refine ⟨ht, ?_⟩
  intro u
  rw [hw u]
  let v := (gauges (asField H)).mkQ u
  change differential ξ H v =
    I * functional ξ ((1 / (2 * I) : ℂ) • mixed H v)
  rw [map_smul, smul_eq_mul, ← mul_assoc, normalization]
  exact differential_eq ξ v

/-- Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.24
(line 2749), citing CTW25 Proposition 7.4.

The insertion is the differential on the entire vertical Dolbeault
quotient. It has the defining first-jet property for every deformation
and computes the ordinary derivative along every smooth solution family.
The last clause identifies it with insertion into the given symplectic
form of the lemma using precisely its displayed representative formula.
The construction of smooth moduli charts and the comparison data for
Theorem 1.16 (= 6.32) remain separate geometric inputs. -/
theorem hamiltonian (ξ : RealTangent j) (H : FixedPair P) :
    iotaTheta H ξ = differential ξ H ∧
    (∀ D : Vertical H →ₗ[ℂ] ℂ,
      IsJetDifferential ξ H D ↔ D = iotaTheta H ξ) ∧
    (∀ v : Vertical H, (∃ R : Deformation H, jetClass R = v) ∧
      ∀ p : SmoothFamily H, Velocity p v →
        HasDerivAt (fun t => phiMu P ξ (familyPoint p t))
          (iotaTheta H ξ v) 0) ∧
    (∀ p : SmoothFamily H, ∃! v : Vertical H, Velocity p v) ∧
    ∀ {A : Type*} (U : AtlasPartition j A),
      (∀ m : BeltramiRep j, classOf m = ξ →
        ∀ u : cycles (asField H),
          omegaOnCycles H U (thetaCycle (asField H) m) u =
            iotaTheta H ξ ((gauges (asField H)).mkQ u)) ∧
      ∀ Ω : Vertical H →ₗ[ℂ] Vertical H →ₗ[ℂ] ℂ,
        (∀ v u : cycles (asField H),
          Ω ((gauges (asField H)).mkQ v) ((gauges (asField H)).mkQ u) =
            omegaOnCycles H U v u) →
        Ω (thetaClass H ξ) = differential ξ H := by
  have hd := fiberwiseDifferential.{_, _, 0, _, _, _} ξ H
  have he : iotaTheta H ξ = differential ξ H := by
    apply LinearMap.ext
    intro v
    change I * functional ξ ((1 / (2 * I) : ℂ) • mixed H v) =
      differential ξ H v
    rw [map_smul, smul_eq_mul, ← mul_assoc, normalization]
    exact ((hd.1 v).1).symm
  have hj : IsJetDifferential ξ H (iotaTheta H ξ) := by
    rw [he]
    intro R
    exact (hd.1 (jetClass R)).2.2.1 R rfl
  refine ⟨he, ?_, ?_, hd.2.1, ?_⟩
  · intro D
    constructor
    · intro hD
      exact (existsUniqueDifferential ξ H).unique hD hj
    · intro hD
      rw [hD]
      exact hj
  · intro v
    refine ⟨(hd.1 v).2.1, ?_⟩
    intro p hp
    rw [he]
    exact ((hd.1 v).2.2.2 p hp).2
  · intro A U
    constructor
    · intro m hm
      exact (insertion_formula ξ H m hm U).2
    · intro Ω hΩ
      obtain ⟨m, hm⟩ : ∃ m : BeltramiRep j, classOf m = ξ := by
        refine Quot.inductionOn ξ ?_
        intro m
        exact ⟨m, rfl⟩
      obtain ⟨ht, hw⟩ := insertion_formula ξ H m hm U
      apply LinearMap.ext
      intro v
      obtain ⟨u, hu⟩ := (gauges (asField H)).mkQ_surjective v
      rw [← hu, ht, hΩ, hw u, he]

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex LieAlgebra
open scoped ContDiff BigOperators

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- Polarization of the infinitesimal Killing identity. -/
private theorem killingSkew (a b t : L) :
    killingForm ℂ L ⁅a,b⁆ t = -killingForm ℂ L ⁅a,t⁆ b := by
  have van (x : L) : killingForm ℂ L ⁅a,x⁆ x = 0 := by
    rw [← lie_skew a x, map_neg, LinearMap.neg_apply, killing_bracket, neg_zero]
  have h := van (b + t)
  simp only [lie_add, map_add, LinearMap.add_apply, van, zero_add, add_zero] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

variable [FiniteDimensional ℂ L]

private theorem expandPair (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (x y : L) :
    B x y = ∑ i, (Module.finBasis ℂ L).coord i y *
      B x (Module.finBasis ℂ L i) := by
  let e := Module.finBasis ℂ L
  have he : (∑ i, e.coord i y • e i) = y := e.sum_repr y
  calc
    B x y = B x (∑ i, e.coord i y • e i) := congrArg (B x) he.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, e]

/-- Both arguments may vary in a smooth splitting of the deformation. -/
private theorem pairDbar (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ)
    {f g : ℂ → L} {z : ℂ} {b d : L}
    (hf : DbarAt f z b) (hg : DbarAt g z d) :
    ScalarBar (fun w => B (f w) (g w)) z
      (B b (g z) + B (f z) d) := by
  let e := Module.finBasis ℂ L
  have he : (fun w => B (f w) (g w)) =
      fun w => ∑ i, e.coord i (g w) * B (f w) (e i) := by
    funext w
    exact expandPair B (f w) (g w)
  rw [he, expandPair B b (g z), expandPair B (f z) d,
    ← Finset.sum_add_distrib]
  refine ScalarBar.sum (z := z) Finset.univ
    (fun i w => e.coord i (g w) * B (f w) (e i))
    (fun i => e.coord i (g z) * B b (e i) + e.coord i d * B (f z) (e i)) ?_
  intro i
  exact (hg (e.coord i)).mul (hf (B.flip (e i)))

private theorem pairSmooth (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ)
    {f g : ℂ → L} {z : ℂ}
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (f w)) z)
    (hg : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (g w)) z) :
    ContDiffAt ℝ ∞ (fun w => B (f w) (g w)) z := by
  classical
  let e := Module.finBasis ℂ L
  have he : (fun w => B (f w) (g w)) =
      fun w => ∑ i, e.coord i (g w) * B (f w) (e i) := by
    funext w
    exact expandPair B (f w) (g w)
  rw [he]
  have hs (s : Finset (Fin (Module.finrank ℂ L))) :
      ContDiffAt ℝ ∞ (fun w => ∑ i ∈ s,
        e.coord i (g w) * B (f w) (e i)) z := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hg (e.coord i)).mul (hf (B.flip (e i)))).add ih
  exact hs Finset.univ

private theorem scalarBar_value {f : ℂ → ℂ} {z b : ℂ}
    (h : ScalarBar f z b) : delBar f z = b := by
  obtain ⟨D, hD, eD⟩ := h
  change D I = I * (D 1 - 2 * b) at eD
  calc
    delBar f z = (D 1 + I * D I) / 2 := by
      unfold delBar
      rw [hD.fderiv]
      ring
    _ = b := by
      rw [eD, ← mul_assoc I I, I_mul_I]
      ring

variable {X ι : Type*} [TopologicalSpace X]
  {j : CurveAtlas X ι} {J : AdjointFrames j L}

/-- Li–Sheng, Lemma 6.24, line 2749. For an infinitesimal gauge
transformation in the first slot, the full two-term wedge coefficient
is the antiholomorphic derivative of the global smooth one-form κ(ψ,u).
This is the local calculation needed for Stokes and descent of Ωᴮ.
The smooth moduli-space comparison for Theorem 1.16 remains separate. -/
theorem gaugePrimitive (F : HiggsField J) (g v : cycles F)
    (hg : g ∈ gauges F) :
    ∃ f : ι → ℂ → ℂ,
      (∀ i z, z ∉ (j.e i).target → f i z = 0) ∧
      (∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (f i) z) ∧
      (∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
        f i (j.e i x) = j.jac i k x * f k (j.e k x)) ∧
      ∀ i z, z ∈ (j.e i).target →
        delBar (f i) z =
          killingForm ℂ L (v.val.2 i z) (g.val.1 i z) -
          killingForm ℂ L (g.val.2 i z) (v.val.1 i z) := by
  obtain ⟨u, hu, bu, pu⟩ := hg
  refine ⟨fun i z => killingForm ℂ L (v.val.2 i z) (u i z), ?_, ?_, ?_, ?_⟩
  · intro i z hz
    change killingForm ℂ L (v.val.2 i z) (u i z) = 0
    rw [hu.1 i z hz, map_zero]
  · intro i z hz
    exact pairSmooth (killingForm ℂ L)
      (v.property.2.1.2.1 i z hz) (hu.2.1 i z hz)
  · intro i k x hi hk
    have hv : v.val.2 i (j.e i x) =
        j.jac i k x • J.g i k x (v.val.2 k (j.e k x)) :=
      v.property.2.1.2.2 i k x hi hk
    have hw : u i (j.e i x) = (1 : ℂ) • J.g i k x (u k (j.e k x)) :=
      hu.2.2 i k x hi hk
    change killingForm ℂ L (v.val.2 i (j.e i x)) (u i (j.e i x)) =
      j.jac i k x * killingForm ℂ L (v.val.2 k (j.e k x)) (u k (j.e k x))
    rw [hv, hw, one_smul, killing_smul,
      killing_transport (J.g i k x) (J.bracket i k x hi hk)]
  · intro i z hz
    have hp := scalarBar_value (pairDbar (killingForm ℂ L)
      (v.property.2.2 i z hz) (bu i z hz))
    change delBar (fun w => killingForm ℂ L (v.val.2 i w) (u i w)) z = _
    rw [hp, pu i z, killing_smul, killing_smul,
      killingSkew (F.a i z) (v.val.1 i z) (u i z)]
    ring

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex LieAlgebra MeasureTheory Filter Set
open scoped ContDiff BigOperators Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable {X ι A : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

/-- A single summand in the partition integral, extended by zero to
its coordinate plane. -/
def cutPlane (p : Cut j) (f : ℂ → ℂ) : ℂ → ℂ :=
  (j.e p.i).target.indicator (fun z => p.c ((j.e p.i).symm z) * f z)

/-- Compact support inside a chart permits smooth extension by zero,
even when the unweighted coefficient is only smooth on the chart. -/
theorem cutPlane_regular (p : Cut j) (f : ℂ → ℂ)
    (hf : ∀ z ∈ (j.e p.i).target, ContDiffAt ℝ ∞ f z) :
    IsCompact ((j.e p.i) '' p.K) ∧
    (∀ z, z ∉ (j.e p.i) '' p.K → cutPlane p f z = 0) ∧
    ∀ z, ContDiffAt ℝ ∞ (cutPlane p f) z := by
  have hK : IsCompact ((j.e p.i) '' p.K) :=
    p.compact.image_of_continuousOn ((j.e p.i).continuousOn.mono p.inside)
  have h0 (z : ℂ) (hz : z ∉ (j.e p.i) '' p.K) : cutPlane p f z = 0 := by
    by_cases ht : z ∈ (j.e p.i).target
    · have hx : (j.e p.i).symm z ∉ p.K :=
        fun h => hz ⟨_, h, (j.e p.i).right_inv ht⟩
      rw [cutPlane, Set.indicator_of_mem ht, Cut.c, p.vanish _ hx,
        Complex.ofReal_zero, zero_mul]
    · exact Set.indicator_of_notMem ht _
  refine ⟨hK, h0, ?_⟩
  intro z
  by_cases hz : z ∈ (j.e p.i).target
  · have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (t : ℂ))
        (p.w ((j.e p.i).symm z)) := Complex.ofRealCLM.contDiff.contDiffAt
    have hw : ContDiffAt ℝ ∞ (fun y => p.c ((j.e p.i).symm y)) z :=
      hc.comp z (p.smooth p.i z hz)
    apply (hw.mul (hf z hz)).congr_of_eventuallyEq
    filter_upwards [(j.e p.i).open_target.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  · have hn : z ∈ ((j.e p.i) '' p.K)ᶜ := by
      rintro ⟨x, hx, rfl⟩
      exact hz ((j.e p.i).map_source (p.inside hx))
    have he : cutPlane p f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with y hy
      exact h0 y hy
    exact (show ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℂ)) z from
      contDiffAt_const).congr_of_eventuallyEq he

private theorem cutPlane_integrable (p : Cut j) (f : ℂ → ℂ)
    (hf : ∀ z ∈ (j.e p.i).target, ContDiffAt ℝ ∞ f z) :
    Integrable (cutPlane p f) := by
  obtain ⟨hK, h0, hs⟩ := cutPlane_regular p f hf
  have hc : Continuous (cutPlane p f) :=
    continuous_iff_continuousAt.mpr fun z => (hs z).continuousAt
  have hk : HasCompactSupport (cutPlane p f) := by
    change IsCompact (closure (Function.support (cutPlane p f)))
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro z hz
    by_contra hn
    exact hz (h0 z hn)
  exact hc.integrable_of_hasCompactSupport hk

/-- The coordinate integral before multiplication by the wedge factor. -/
def atlasIntegral (U : AtlasPartition j A) (f : ι → ℂ → ℂ) : ℂ :=
  ∑' a : A, ∫ z in (j.e (U.p a).i).target,
    (U.p a).c ((j.e (U.p a).i).symm z) * f (U.p a).i z

variable [CompactSpace X]

/-- The same finite set of cutoffs works for all coefficient tables.
This also covers an empty surface and an infinite partition index. -/
theorem atlasIntegral_finite (U : AtlasPartition j A) :
    ∃ s : Finset A, (∀ x, (∑ a ∈ s, (U.p a).c x) = 1) ∧
      ∀ f : ι → ℂ → ℂ, atlasIntegral U f =
        ∑ a ∈ s, ∫ z, cutPlane (U.p a) (f (U.p a).i) z := by
  classical
  choose V t h using U.locallyFinite
  obtain ⟨b, hb⟩ := isCompact_univ.elim_finite_subcover V
    (fun x => (h x).1) (fun x _ => Set.mem_iUnion.mpr ⟨x, (h x).2.1⟩)
  let s := b.biUnion t
  have hzero (a : A) (ha : a ∉ s) (y : X) : (U.p a).w y = 0 := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hb (Set.mem_univ y))
    obtain ⟨hxb, hy⟩ := Set.mem_iUnion.mp hx
    exact (h x).2.2 y hy a (fun hat => ha (Finset.mem_biUnion.mpr ⟨x, hxb, hat⟩))
  refine ⟨s, ?_, ?_⟩
  · intro x
    have ht : (∑' a : A, (U.p a).w x) = ∑ a ∈ s, (U.p a).w x := by
      apply tsum_eq_sum
      exact fun a ha => hzero a ha x
    have hx := ht.symm.trans (U.total x)
    change (∑ a ∈ s, (algebraMap ℝ ℂ) ((U.p a).w x)) = (1 : ℂ)
    rw [← map_sum, hx, map_one]
  · intro f
    calc
      atlasIntegral U f = ∑' a : A, ∫ z, cutPlane (U.p a) (f (U.p a).i) z := by
        unfold atlasIntegral
        apply tsum_congr
        intro a
        rw [cutPlane, integral_indicator (j.e (U.p a).i).open_target.measurableSet]
      _ = _ := by
        apply tsum_eq_sum
        intro a ha
        have he : cutPlane (U.p a) (f (U.p a).i) = fun _ => 0 := by
          funext z
          by_cases hz : z ∈ (j.e (U.p a).i).target
          · rw [cutPlane, Set.indicator_of_mem hz, Cut.c, hzero a ha,
              Complex.ofReal_zero, zero_mul]
          · exact Set.indicator_of_notMem hz _
        rw [he, integral_zero]

private theorem atlasIntegral_add (U : AtlasPartition j A) (f g : ι → ℂ → ℂ)
    (hf : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (f i) z)
    (hg : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (g i) z) :
    atlasIntegral U (f + g) = atlasIntegral U f + atlasIntegral U g := by
  obtain ⟨s, _, hs⟩ := atlasIntegral_finite U
  rw [hs (f + g), hs f, hs g, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let p := U.p a
  rw [← integral_add (cutPlane_integrable p (f p.i) (hf p.i))
    (cutPlane_integrable p (g p.i) (hg p.i))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (j.e (U.p a).i).target
  · simp only [cutPlane, Set.indicator_of_mem hz, Pi.add_apply, mul_add, p]
  · simp only [cutPlane, Set.indicator_of_notMem hz, zero_add, p]

private theorem atlasIntegral_smul (U : AtlasPartition j A) (c : ℂ) (f : ι → ℂ → ℂ) :
    atlasIntegral U (c • f) = c * atlasIntegral U f := by
  unfold atlasIntegral
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (j.e (U.p a).i).open_target.measurableSet fun z _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}

/-- Both terms of the Killing wedge pairing in Li–Sheng, Lemma 6.24. -/
def wedgeDensity (F : HiggsField J) :
    cycles F →ₗ[ℂ] cycles F →ₗ[ℂ] (ι → ℂ → ℂ) := by
  refine LinearMap.mk₂ ℂ (fun v u i z =>
    killingForm ℂ L (u.val.2 i z) (v.val.1 i z) -
    killingForm ℂ L (v.val.2 i z) (u.val.1 i z)) ?_ ?_ ?_ ?_
  · intro v w u
    funext i z
    change killingForm ℂ L (u.val.2 i z) (v.val.1 i z + w.val.1 i z) -
      killingForm ℂ L (v.val.2 i z + w.val.2 i z) (u.val.1 i z) = _
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    ring
  · intro c v u
    funext i z
    change killingForm ℂ L (u.val.2 i z) (c • v.val.1 i z) -
      killingForm ℂ L (c • v.val.2 i z) (u.val.1 i z) = _
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  · intro v u w
    funext i z
    change killingForm ℂ L (u.val.2 i z + w.val.2 i z) (v.val.1 i z) -
      killingForm ℂ L (v.val.2 i z) (u.val.1 i z + w.val.1 i z) = _
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    ring
  · intro c v u
    funext i z
    change killingForm ℂ L (c • u.val.2 i z) (v.val.1 i z) -
      killingForm ℂ L (v.val.2 i z) (c • u.val.1 i z) = _
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sub]

variable [FiniteDimensional ℂ L]

private theorem wedgeDensity_smooth (F : HiggsField J) (v u : cycles F)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (wedgeDensity F v u i) z := by
  exact (pairSmooth (killingForm ℂ L) (u.property.2.1.2.1 i z hz)
    (v.property.1.2.1 i z hz)).sub
      (pairSmooth (killingForm ℂ L) (v.property.2.1.2.1 i z hz)
        (u.property.1.2.1 i z hz))

/-- The actual integral on the space of closed representatives. Its
normalization includes dz ∧ dż = −2i dx ∧ dy and the outer factor i. -/
def cycleOmega (F : HiggsField J) (U : AtlasPartition j A) :
    cycles F →ₗ[ℂ] cycles F →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂ ℂ (fun v u =>
    I * ((-2 * I) * atlasIntegral U (wedgeDensity F v u))) ?_ ?_ ?_ ?_
  · intro v w u
    rw [map_add, LinearMap.add_apply, atlasIntegral_add U _ _
      (wedgeDensity_smooth F v u) (wedgeDensity_smooth F w u)]
    ring
  · intro c v u
    rw [map_smul, LinearMap.smul_apply, atlasIntegral_smul, smul_eq_mul]
    ring
  · intro v u w
    rw [map_add, atlasIntegral_add U _ _
      (wedgeDensity_smooth F v u) (wedgeDensity_smooth F v w)]
    ring
  · intro c v u
    rw [map_smul, atlasIntegral_smul, smul_eq_mul]
    ring

/-- Li–Sheng, Lemma 6.24, line 2749. The representative integral is
alternating and complex bilinear. Descent still requires the global
Stokes identity for the one-form produced by gaugePrimitive. The
smooth moduli-space comparison for Theorem 1.16 remains separate. -/
theorem cycleOmega_alternating (F : HiggsField J) (U : AtlasPartition j A)
    (v : cycles F) : cycleOmega F U v v = 0 := by
  have he : wedgeDensity F v v = 0 := by
    funext i z
    exact sub_self (killingForm ℂ L (v.val.2 i z) (v.val.1 i z))
  change I * ((-2 * I) * atlasIntegral U (wedgeDensity F v v)) = 0
  rw [he]
  simp only [atlasIntegral, Pi.zero_apply, mul_zero, integral_zero, tsum_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex LieAlgebra MeasureTheory Filter Set OpenPartialHomeomorph
open scoped ContDiff BigOperators Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable {X ι A : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

/-- The transformation law for the coefficient of dz ∧ dż. -/
def AreaLaw (j : CurveAtlas X ι) (f : ι → ℂ → ℂ) : Prop :=
  ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    f i (j.e i x) = (j.jac i k x * conj (j.jac i k x)) * f k (j.e k x)

/-- Both Killing wedge terms have the area transformation law. -/
theorem wedgeDensity_area {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {J : AdjointFrames j L} (F : HiggsField J) (v u : cycles F) :
    AreaLaw j (wedgeDensity F v u) := by
  intro i k x hi hk
  have b (w : cycles F) : w.val.1 i (j.e i x) =
      conj (j.jac i k x) • J.g i k x (w.val.1 k (j.e k x)) :=
    w.property.1.2.2 i k x hi hk
  have p (w : cycles F) : w.val.2 i (j.e i x) =
      j.jac i k x • J.g i k x (w.val.2 k (j.e k x)) :=
    w.property.2.1.2.2 i k x hi hk
  change killingForm ℂ L (u.val.2 i (j.e i x)) (v.val.1 i (j.e i x)) -
      killingForm ℂ L (v.val.2 i (j.e i x)) (u.val.1 i (j.e i x)) =
    (j.jac i k x * conj (j.jac i k x)) *
      (killingForm ℂ L (u.val.2 k (j.e k x)) (v.val.1 k (j.e k x)) -
       killingForm ℂ L (v.val.2 k (j.e k x)) (u.val.1 k (j.e k x)))
  rw [p u, p v, b v, b u, killing_smul, killing_smul,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    killing_transport (J.g i k x) (J.bracket i k x hi hk),
    killing_transport (J.g i k x) (J.bracket i k x hi hk)]
  ring

private def areaDerivative (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ

private theorem areaDerivative_apply (a z : ℂ) : areaDerivative a z = z * a := rfl

private theorem areaDet (a : ℂ) : |(areaDerivative a).det| = Complex.normSq a := by
  have hd : (areaDerivative a).det = Complex.normSq a := by
    change LinearMap.det (areaDerivative a).toLinearMap = Complex.normSq a
    have r0 (z : ℂ) : Complex.basisOneI.repr z 0 = z.re := by
      first | rfl | simp
    have r1 (z : ℂ) : Complex.basisOneI.repr z 1 = z.im := by
      first | rfl | simp
    have b0 : Complex.basisOneI 0 = (1 : ℂ) := by simp
    have b1 : Complex.basisOneI 1 = I := by simp
    have ha (z : ℂ) : (areaDerivative a).toLinearMap z = z * a := rfl
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, ha, areaDerivative_apply, r0, r1, b0, b1,
      Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
  rw [hd, abs_of_nonneg (Complex.normSq_nonneg a)]

/-- A coefficient table expressed on one coordinate plane and extended by zero. -/
def chartPlane (j : CurveAtlas X ι) (i : ι) (f : ι → ℂ → ℂ) : ℂ → ℂ :=
  (j.e i).target.indicator (f i)

private theorem restrictChartPlane (j : CurveAtlas X ι) (i k : ι)
    (f : ι → ℂ → ℂ)
    (h : ∀ z ∈ (j.e i).target, (j.e i).symm z ∉ (j.e k).source → f i z = 0) :
    (∫ z, chartPlane j i f z) =
      ∫ z in ((j.e i).symm.trans (j.e k)).source, chartPlane j i f z := by
  let t := (j.e i).symm.trans (j.e k)
  rw [← integral_indicator t.open_source.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ t.source
  · exact (Set.indicator_of_mem hz _).symm
  · have h0 : chartPlane j i f z = 0 := by
      by_cases hi : z ∈ (j.e i).target
      · rw [chartPlane, Set.indicator_of_mem hi]
        exact h z hi (fun hk => hz ⟨hi, hk⟩)
      · exact Set.indicator_of_notMem hi _
    exact h0.trans (Set.indicator_of_notMem hz (chartPlane j i f)).symm

/-- Transfer an area density supported in a chart overlap by the real
Jacobian of the holomorphic coordinate transition. -/
theorem chartPlane_transfer (i k : ι) (f : ι → ℂ → ℂ) (ha : AreaLaw j f)
    (hi : ∀ z ∈ (j.e k).target, (j.e k).symm z ∉ (j.e i).source → f k z = 0)
    (hk : ∀ z ∈ (j.e i).target, (j.e i).symm z ∉ (j.e k).source → f i z = 0) :
    (∫ z, chartPlane j i f z) = ∫ z, chartPlane j k f z := by
  rw [restrictChartPlane j i k f hk, restrictChartPlane j k i f hi]
  let t := (j.e i).symm.trans (j.e k)
  change (∫ z in t.source, chartPlane j i f z) =
    ∫ z in t.target, chartPlane j k f z
  have ht : ∀ z ∈ t.source,
      HasFDerivAt (t : ℂ → ℂ) (areaDerivative (deriv (t : ℂ → ℂ) z)) z := by
    intro z hz
    have h := j.compatible i k ((j.e i).symm z) ((j.e i).map_target hz.1) hz.2
    rw [(j.e i).right_inv hz.1] at h
    change DifferentiableAt ℂ (t : ℂ → ℂ) z at h
    exact h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    (f := t) (f' := fun z => areaDerivative (deriv (t : ℂ → ℂ) z)) ht
    (chartPlane j k f)]
  refine setIntegral_congr_fun t.open_source.measurableSet fun z hz => ?_
  have hzi : z ∈ (j.e i).target := hz.1
  have hx : (j.e i).symm z ∈ (j.e k).source := hz.2
  have hzk : t z ∈ (j.e k).target := (j.e k).map_source hx
  have hd := ha i k ((j.e i).symm z) ((j.e i).map_target hzi) hx
  unfold CurveAtlas.jac at hd
  rw [(j.e i).right_inv hzi] at hd
  change f i z = (deriv (t : ℂ → ℂ) z * conj (deriv (t : ℂ → ℂ) z)) *
    f k (t z) at hd
  rw [Complex.mul_conj] at hd
  simp only [chartPlane, Set.indicator_of_mem hzi, Set.indicator_of_mem hzk,
    hd, areaDet, Complex.real_smul]

/-- Multiply a table by a globally defined cutoff in every chart. -/
def weightedTable (p : Cut j) (f : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℂ :=
  p.c ((j.e i).symm z) * f i z

private theorem weightedTable_area (p : Cut j) (f : ι → ℂ → ℂ)
    (ha : AreaLaw j f) : AreaLaw j (weightedTable p f) := by
  intro i k x hi hk
  unfold weightedTable
  rw [(j.e i).left_inv hi, (j.e k).left_inv hk, ha i k x hi hk]
  ring

private theorem weightedTable_smooth (p : Cut j) (f : ι → ℂ → ℂ)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (hf : ContDiffAt ℝ ∞ (f i) z) :
    ContDiffAt ℝ ∞ (weightedTable p f i) z := by
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (t : ℂ))
      (p.w ((j.e i).symm z)) := Complex.ofRealCLM.contDiff.contDiffAt
  have hw : ContDiffAt ℝ ∞ (fun y => p.c ((j.e i).symm y)) z :=
    hc.comp z (p.smooth i z hz)
  exact hw.mul hf

private theorem chartPlane_integrable (i : ι) (f : ι → ℂ → ℂ)
    {K : Set X} (hc : IsCompact K) (hi : K ⊆ (j.e i).source)
    (h0 : ∀ z ∈ (j.e i).target, (j.e i).symm z ∉ K → f i z = 0)
    (hf : ∀ z ∈ (j.e i).target, ContDiffAt ℝ ∞ (f i) z) :
    Integrable (chartPlane j i f) := by
  have hK : IsCompact ((j.e i) '' K) :=
    hc.image_of_continuousOn ((j.e i).continuousOn.mono hi)
  have hz0 (z : ℂ) (hz : z ∉ (j.e i) '' K) : chartPlane j i f z = 0 := by
    by_cases ht : z ∈ (j.e i).target
    · rw [chartPlane, Set.indicator_of_mem ht]
      exact h0 z ht (fun h => hz ⟨_, h, (j.e i).right_inv ht⟩)
    · exact Set.indicator_of_notMem ht _
  have hcont : Continuous (chartPlane j i f) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ (j.e i).target
    · apply (hf z hz).continuousAt.congr_of_eventuallyEq
      filter_upwards [(j.e i).open_target.mem_nhds hz] with y hy
      exact Set.indicator_of_mem hy _
    · have hn : z ∈ ((j.e i) '' K)ᶜ := by
        rintro ⟨x, hx, rfl⟩
        exact hz ((j.e i).map_source (hi hx))
      have he : chartPlane j i f =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with y hy
        exact hz0 y hy
      exact (show ContinuousAt (fun _ : ℂ => (0 : ℂ)) z from
        continuousAt_const).congr_of_eventuallyEq he
  have hs : HasCompactSupport (chartPlane j i f) := by
    change IsCompact (closure (Function.support (chartPlane j i f)))
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro z hz
    by_contra hn
    exact hz (hz0 z hn)
  exact hcont.integrable_of_hasCompactSupport hs

private theorem planeIntegral_sum (s : Finset A) (g : A → ℂ → ℂ)
    (hg : ∀ a, Integrable (g a)) :
    Integrable (fun z => ∑ a ∈ s, g a z) ∧
      (∫ z, ∑ a ∈ s, g a z) = ∑ a ∈ s, ∫ z, g a z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
    exact ⟨integrable_zero _ _ _, True.intro⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(hg a).add ih.1, by rw [integral_add (hg a) ih.1, ih.2]⟩

/-- Li–Sheng, Lemma 6.24, line 2749. A smooth area coefficient supported
inside a chart has its ordinary plane integral in every atlas partition.
This permits Stokes to be applied separately to localized gauge primitives.
The tangent comparison on the smooth moduli space for Theorem 1.16
remains a separate geometric step. -/
theorem atlasIntegral_local [CompactSpace X] (U : AtlasPartition j A)
    (i : ι) (f : ι → ℂ → ℂ) (ha : AreaLaw j f)
    {K : Set X} (hc : IsCompact K) (hi : K ⊆ (j.e i).source)
    (h0 : ∀ k z, z ∈ (j.e k).target → (j.e k).symm z ∉ K → f k z = 0)
    (hf : ∀ z ∈ (j.e i).target, ContDiffAt ℝ ∞ (f i) z) :
    atlasIntegral U f = ∫ z, chartPlane j i f z := by
  obtain ⟨s, hone, hs⟩ := atlasIntegral_finite U
  have hint (a : A) : Integrable (chartPlane j i (weightedTable (U.p a) f)) := by
    refine chartPlane_integrable i _ hc hi ?_ ?_
    · intro z hz hx
      rw [weightedTable, h0 i z hz hx, mul_zero]
    · intro z hz
      exact weightedTable_smooth (U.p a) f i z hz (hf z hz)
  rw [hs f]
  calc
    _ = ∑ a ∈ s, ∫ z, chartPlane j i (weightedTable (U.p a) f) z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      let p := U.p a
      change (∫ z, chartPlane j p.i (weightedTable p f) z) =
        ∫ z, chartPlane j i (weightedTable p f) z
      refine chartPlane_transfer p.i i _ (weightedTable_area p f ha) ?_ ?_
      · intro z hz hx
        have hn : (j.e i).symm z ∉ p.K := fun h => hx (p.inside h)
        rw [weightedTable, Cut.c, p.vanish _ hn, Complex.ofReal_zero, zero_mul]
      · intro z hz hx
        rw [weightedTable, h0 p.i z hz (fun h => hx (hi h)), mul_zero]
    _ = ∫ z, ∑ a ∈ s, chartPlane j i (weightedTable (U.p a) f) z :=
      (planeIntegral_sum s (fun a => chartPlane j i (weightedTable (U.p a) f)) hint).2.symm
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ (j.e i).target
      · simp only [chartPlane, Set.indicator_of_mem hz, weightedTable,
          ← Finset.sum_mul, hone, one_mul]
      · simp only [chartPlane, Set.indicator_of_notMem hz, Finset.sum_const_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ContDiff BigOperators Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

private theorem barEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    delBar f z = delBar g z := by
  unfold delBar
  rw [h.fderiv_eq]

private theorem barOfDiff {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ f z) :
    ScalarBar f z (delBar f z) := by
  refine ⟨_, h.hasFDerivAt, ?_⟩
  change fderiv ℝ f z I = I * (fderiv ℝ f z 1 - 2 * delBar f z)
  unfold delBar
  calc
    _ = -(I * I) * fderiv ℝ f z I := by rw [I_mul_I, neg_neg, one_mul]
    _ = _ := by ring

private theorem barSmooth {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (delBar f) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := h.fderiv_right (by simp)
  unfold delBar
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))

/-- The antiholomorphic derivative of a pullback by a holomorphic
coordinate change acquires the conjugate Jacobian. -/
private theorem barComp {t g : ℂ → ℂ} {z : ℂ}
    (ht : DifferentiableAt ℂ t z) (hg : DifferentiableAt ℝ g (t z)) :
    delBar (g ∘ t) z = conj (deriv t z) * delBar g (t z) := by
  let a := deriv t z
  let D := fderiv ℝ g (t z)
  have hr : HasFDerivAt t (areaDerivative a) z :=
    ht.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hh : HasFDerivAt (g ∘ t) (D.comp (areaDerivative a)) z :=
    hg.hasFDerivAt.comp z hr
  have ha : a = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hi : I * a = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hc : conj a = (a.re : ℂ) - (a.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hd (r s : ℝ) : D (r • (1 : ℂ) + s • I) =
      (r : ℂ) * D 1 + (s : ℂ) * D I := by
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have he : D a + I * D (I * a) = conj a * (D 1 + I * D I) := by
    calc
      _ = D (a.re • (1 : ℂ) + a.im • I) +
          I * D ((-a.im) • (1 : ℂ) + a.re • I) := by rw [← ha, ← hi]
      _ = _ := by
        rw [hd, hd, Complex.ofReal_neg, hc, sub_mul,
          mul_assoc (a.im : ℂ) I, mul_add I (D 1), ← mul_assoc I I, I_mul_I]
        ring
  unfold delBar
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply, areaDerivative_apply, one_mul]
  rw [he]
  ring

variable {X ι A : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

/-- The coefficient of the antiholomorphic derivative of a smooth
one-form transforms by the real area Jacobian. -/
theorem primitive_area (f : ι → ℂ → ℂ)
    (hs : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (f i) z)
    (hl : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      f i (j.e i x) = j.jac i k x * f k (j.e k x)) :
    AreaLaw j (fun i => delBar (f i)) := by
  intro i k x hi hk
  let t := (j.e i).symm.trans (j.e k)
  let z := j.e i x
  have hz : z ∈ t.source := by
    refine ⟨(j.e i).map_source hi, ?_⟩
    change (j.e i).symm (j.e i x) ∈ (j.e k).source
    rw [(j.e i).left_inv hi]
    exact hk
  have et : t z = j.e k x := congrArg (j.e k) ((j.e i).left_inv hi)
  have ht : DifferentiableOn ℂ (t : ℂ → ℂ) t.source := by
    intro y hy
    have h := j.compatible i k ((j.e i).symm y) ((j.e i).map_target hy.1) hy.2
    rw [(j.e i).right_inv hy.1] at h
    exact h.differentiableWithinAt
  have hat : AnalyticAt ℂ (t : ℂ → ℂ) z :=
    ht.analyticOnNhd t.open_source z hz
  have hg : DifferentiableAt ℝ (f k) (t z) := by
    rw [et]
    exact (hs k _ ((j.e k).map_source hk)).differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (f k ∘ (t : ℂ → ℂ)) z :=
    hg.comp z (hat.differentiableAt.restrictScalars ℝ)
  have he : f i =ᶠ[𝓝 z] fun y =>
      deriv (t : ℂ → ℂ) y * (f k ∘ (t : ℂ → ℂ)) y := by
    filter_upwards [t.open_source.mem_nhds hz] with y hy
    have h := hl i k ((j.e i).symm y) ((j.e i).map_target hy.1) hy.2
    unfold CurveAtlas.jac at h
    rw [(j.e i).right_inv hy.1] at h
    exact h
  have hp := scalarBar_value ((ScalarBar.ofHol hat.deriv.differentiableAt).mul
    (barOfDiff hcomp))
  rw [zero_mul, add_zero, barComp hat.differentiableAt hg, et, ← mul_assoc] at hp
  exact (barEq he).trans hp

/-- Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.24,
line 2749. Localize the gauge primitive κ(ψ,u) before differentiation.
The partition integral of its derivative is the plane integral of the
derivative of its smooth compactly supported extension. This supplies
the chart calculation for Stokes in the descent of Ωᴮ. The smooth
moduli-space comparison for Theorem 1.16 remains separate. -/
theorem localizedPrimitive [CompactSpace X] [T2Space X]
    (U : AtlasPartition j A) (p : Cut j) (f : ι → ℂ → ℂ)
    (hs : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (f i) z)
    (hl : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      f i (j.e i x) = j.jac i k x * f k (j.e k x)) :
    atlasIntegral U (fun i => delBar (weightedTable p f i)) =
      ∫ z, delBar (cutPlane p (f p.i)) z := by
  let g := weightedTable p f
  have hgs (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (g i) z := weightedTable_smooth p f i z hz (hs i z hz)
  have hgl (i k : ι) (x : X) (hi : x ∈ (j.e i).source)
      (hk : x ∈ (j.e k).source) :
      g i (j.e i x) = j.jac i k x * g k (j.e k x) := by
    unfold g weightedTable
    rw [(j.e i).left_inv hi, (j.e k).left_inv hk, hl i k x hi hk]
    ring
  have h0 (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target)
      (hx : (j.e k).symm z ∉ p.K) : delBar (g k) z = 0 := by
    have ht : Tendsto (j.e k).symm (𝓝 z) (𝓝 ((j.e k).symm z)) :=
      (j.e k).symm.continuousAt hz
    have hn : (j.e k).symm z ∈ p.Kᶜ := hx
    have he : g k =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ht (p.compact.isClosed.isOpen_compl.mem_nhds hn)] with y hy
      change (j.e k).symm y ∉ p.K at hy
      change p.c ((j.e k).symm y) * f k y = 0
      rw [Cut.c, p.vanish _ hy, Complex.ofReal_zero, zero_mul]
    exact (barEq he).trans (scalarBar_value (ScalarBar.fixed z 0))
  have hloc := atlasIntegral_local U p.i (fun i => delBar (g i))
    (primitive_area g hgs hgl) p.compact p.inside h0
    (fun z hz => barSmooth (hgs p.i z hz))
  refine hloc.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (j.e p.i).target
  · rw [chartPlane, Set.indicator_of_mem hz]
    apply barEq
    filter_upwards [(j.e p.i).open_target.mem_nhds hz] with y hy
    exact (Set.indicator_of_mem hy _).symm
  · obtain ⟨hK, hz0, _⟩ := cutPlane_regular p (f p.i) (hs p.i)
    have hn : z ∈ ((j.e p.i) '' p.K)ᶜ := by
      rintro ⟨x, hx, rfl⟩
      exact hz ((j.e p.i).map_source (p.inside hx))
    have he : cutPlane p (f p.i) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with y hy
      exact hz0 y hy
    rw [chartPlane, Set.indicator_of_notMem hz]
    exact ((barEq he).trans (scalarBar_value (ScalarBar.fixed z 0))).symm

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex LieAlgebra MeasureTheory Filter Set
open scoped ContDiff BigOperators Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

private theorem compactTranslate {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    (hf : Continuous f) (a : ℂ) :
    Integrable (fun z : ℂ => f (a + z)) := by
  have ht : Continuous (fun z : ℂ => f (a + z)) :=
    hf.comp (continuous_const.add continuous_id)
  have hk : IsCompact ((fun z : ℂ => z - a) '' K) :=
    hc.image (continuous_id.sub continuous_const)
  refine ht.integrable_of_hasCompactSupport ?_
  change IsCompact (closure (Function.support (fun z : ℂ => f (a + z))))
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro z hz
  by_contra hn
  exact hz (h0 (a + z) (fun h => hn ⟨a + z, h, by ring⟩))

private theorem shiftIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℂ → E) (a : ℂ) :
    (∫ z : ℂ, f (a + z)) = ∫ z : ℂ, f z := by
  apply integral_add_left_eq_self

/-- Integrate along translated unit segments. The endpoint integrals
cancel by translation invariance of plane measure. -/
private theorem compactDirection {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    (hf : ∀ z, ContDiffAt ℝ ∞ f z) (v : ℂ) :
    Integrable (fun z => fderiv ℝ f z v) ∧
      (∫ z, fderiv ℝ f z v) = 0 := by
  let g : ℂ → ℂ := fun z => fderiv ℝ f z v
  have hfc : Continuous f :=
    continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
      (hf z).fderiv_right (by simp)
    have hs : ContDiffAt ℝ ∞ g z := hd.clm_apply contDiffAt_const
    exact hs.continuousAt
  have hg0 (z : ℂ) (hz : z ∉ K) : g z = 0 := by
    have he : f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds
        (show z ∈ Kᶜ from hz)] with y hy
      exact h0 y hy
    change fderiv ℝ f z v = 0
    rw [he.fderiv_eq]
    simp
  have hgi : Integrable g := by
    simpa only [zero_add] using compactTranslate hc hg0 hgc 0
  have hfi : Integrable f := by
    simpa only [zero_add] using compactTranslate hc h0 hfc 0
  refine ⟨hgi, ?_⟩
  change (∫ z : ℂ, g z) = 0
  have hp : Integrable (fun p : ℝ × ℂ => g (p.1 • v + p.2))
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        (volume : Measure ℂ)) := by
    have ht : Continuous (fun p : ℝ × ℂ => p.1 • v + p.2) :=
      (continuous_fst.smul continuous_const).add continuous_snd
    have hh : Continuous (fun p : ℝ × ℂ => g (p.1 • v + p.2)) := hgc.comp ht
    refine (integrable_prod_iff hh.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun t => compactTranslate hc hg0 hgc (t • v)
    · have he : (fun t : ℝ => ∫ z : ℂ, ‖g (t • v + z)‖) =
          (fun _ : ℝ => ∫ z : ℂ, ‖g z‖) :=
        funext fun t => shiftIntegral (fun z => ‖g z‖) (t • v)
      change Integrable (fun t : ℝ => ∫ z : ℂ, ‖g (t • v + z)‖)
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))
      rw [he]
      haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ioc]
        simp
      exact integrable_const _
  have hline (z : ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => f (s • v + z)) (g (t • v + z)) t := by
    let T : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight v
    have hs : HasDerivAt (fun s : ℝ => s • v) v t := by
      have hT : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
        T.hasFDerivAt.hasDerivAt
      simpa only [one_smul] using hT
    have hd : DifferentiableAt ℝ f (t • v + z) :=
      (hf _).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt t (hs.add_const z)
  have hsegment (z : ℂ) :
      (∫ t in Ioc (0 : ℝ) 1, g (t • v + z)) = f (v + z) - f z := by
    have ht : Continuous (fun t : ℝ => t • v + z) :=
      (continuous_id.smul continuous_const).add continuous_const
    have hi : IntervalIntegrable (fun t : ℝ => g (t • v + z)) volume 0 1 :=
      (hgc.comp ht).intervalIntegrable _ _
    have hft : (∫ t in (0 : ℝ)..1, g (t • v + z)) =
        f ((1 : ℝ) • v + z) - f ((0 : ℝ) • v + z) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => f (t • v + z)) (fun t _ => hline z t) hi
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    simpa only [one_smul, zero_smul, zero_add] using hft
  calc
    (∫ z : ℂ, g z) =
        (∫ t in Ioc (0 : ℝ) 1, ∫ z : ℂ, g (t • v + z)) := by
      have he (t : ℝ) : (∫ z : ℂ, g (t • v + z)) = ∫ z : ℂ, g z :=
        shiftIntegral g (t • v)
      simp_rw [he]
      rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      simp [intervalIntegral.integral_const]
    _ = ∫ z : ℂ, ∫ t in Ioc (0 : ℝ) 1, g (t • v + z) := by
      apply integral_integral_swap
      exact hp
    _ = ∫ z : ℂ, (f (v + z) - f z) :=
      integral_congr_ae (Eventually.of_forall hsegment)
    _ = 0 := by
      rw [integral_sub (compactTranslate hc h0 hfc v) hfi,
        shiftIntegral f v, sub_self]

private theorem compactBarIntegral {K : Set ℂ} {f : ℂ → ℂ}
    (hc : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0)
    (hf : ∀ z, ContDiffAt ℝ ∞ f z) : (∫ z, delBar f z) = 0 := by
  obtain ⟨h1, e1⟩ := compactDirection hc h0 hf 1
  obtain ⟨hI, eI⟩ := compactDirection hc h0 hf I
  unfold delBar
  rw [integral_const_mul, integral_add h1 (hI.const_mul I),
    integral_const_mul, e1, eI]
  simp

variable {X ι A B : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  [CompactSpace X]

private theorem atlasIntegral_split (U : AtlasPartition j A) (s : Finset B)
    (f : ι → ℂ → ℂ) (g : B → ι → ℂ → ℂ)
    (he : ∀ i z, z ∈ (j.e i).target → f i z = ∑ a ∈ s, g a i z)
    (hs : ∀ a i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (g a i) z) :
    atlasIntegral U f = ∑ a ∈ s, atlasIntegral U (g a) := by
  obtain ⟨t, _, ht⟩ := atlasIntegral_finite U
  simp only [ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  let p := U.p b
  have hh := (planeIntegral_sum s (fun a => cutPlane p (g a p.i))
    (fun a => cutPlane_integrable p (g a p.i) (hs a p.i))).2
  refine Eq.trans ?_ hh
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change cutPlane p (f p.i) z = ∑ a ∈ s, cutPlane p (g a p.i) z
  by_cases hz : z ∈ (j.e p.i).target
  · simp only [cutPlane, Set.indicator_of_mem hz, he p.i z hz, Finset.mul_sum]
  · simp only [cutPlane, Set.indicator_of_notMem hz, Finset.sum_const_zero]

variable [T2Space X]

/-- Stokes for a smooth global one-form. Splitting the primitive before
applying ∂̄ retains the derivatives of every partition weight. -/
theorem atlasIntegral_stokes (U : AtlasPartition j A) (f d : ι → ℂ → ℂ)
    (hs : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (f i) z)
    (hl : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      f i (j.e i x) = j.jac i k x * f k (j.e k x))
    (hd : ∀ i z, z ∈ (j.e i).target → delBar (f i) z = d i z) :
    atlasIntegral U d = 0 := by
  obtain ⟨s, hone, _⟩ := atlasIntegral_finite U
  let g : A → ι → ℂ → ℂ := fun a => weightedTable (U.p a) f
  have hgs (a : A) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (g a i) z :=
    weightedTable_smooth (U.p a) f i z hz (hs i z hz)
  have he (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      d i z = ∑ a ∈ s, delBar (g a i) z := by
    have hsum : (fun y => ∑ a ∈ s, g a i y) = f i := by
      funext y
      change (∑ a ∈ s, (U.p a).c ((j.e i).symm y) * f i y) = f i y
      rw [← Finset.sum_mul, hone, one_mul]
    have hb := scalarBar_value (ScalarBar.sum (z := z) s
      (fun a => g a i) (fun a => delBar (g a i) z)
      (fun a => barOfDiff ((hgs a i z hz).differentiableAt (by simp))))
    rw [hsum, hd i z hz] at hb
    exact hb
  rw [atlasIntegral_split U s d (fun a i => delBar (g a i)) he
    (fun a i z hz => barSmooth (hgs a i z hz))]
  refine Finset.sum_eq_zero fun a _ => ?_
  change atlasIntegral U (fun i => delBar (weightedTable (U.p a) f i)) = 0
  rw [localizedPrimitive U (U.p a) f hs hl]
  obtain ⟨hc, h0, hf⟩ := cutPlane_regular (U.p a) (f (U.p a).i) (hs (U.p a).i)
  exact compactBarIntegral hc h0 hf

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

/-- Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.24,
line 2749, citing CTW25 Proposition 7.4. Both slots of the full Killing
wedge integral annihilate infinitesimal complex gauge transformations.
This gives the kernel condition for descent to the vertical Dolbeault
quotient. The smooth moduli-space comparison for the parent Theorem
1.16 (= 6.32) remains a separate geometric step. -/
theorem cycleOmega_gauge (F : HiggsField J) (U : AtlasPartition j A)
    (g v : cycles F) (hg : g ∈ gauges F) :
    cycleOmega F U g v = 0 ∧ cycleOmega F U v g = 0 := by
  obtain ⟨f, _, hs, hl, hd⟩ := gaugePrimitive F g v hg
  have hz : atlasIntegral U (wedgeDensity F g v) = 0 :=
    atlasIntegral_stokes U f (wedgeDensity F g v) hs hl hd
  have hgv : cycleOmega F U g v = 0 := by
    change I * ((-2 * I) * atlasIntegral U (wedgeDensity F g v)) = 0
    rw [hz, mul_zero, mul_zero]
  refine ⟨hgv, ?_⟩
  have h := cycleOmega_alternating F U (g + v)
  simpa only [map_add, LinearMap.add_apply, cycleOmega_alternating, hgv,
    zero_add, add_zero] using h

/-- A smooth area density gives the same integral for any two
subordinate partitions, including partitions with different index types. -/
theorem atlasIntegral_independent (U : AtlasPartition j A)
    (V : AtlasPartition j B) (f : ι → ℂ → ℂ) (ha : AreaLaw j f)
    (hf : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (f i) z) :
    atlasIntegral U f = atlasIntegral V f := by
  obtain ⟨s, hone, hV⟩ := atlasIntegral_finite V
  have he (i : ι) (z : ℂ) (_hz : z ∈ (j.e i).target) :
      f i z = ∑ a ∈ s, weightedTable (V.p a) f i z := by
    unfold weightedTable
    rw [← Finset.sum_mul, hone, one_mul]
  rw [atlasIntegral_split U s f (fun a => weightedTable (V.p a) f) he
    (fun a i z hz => weightedTable_smooth (V.p a) f i z hz (hf i z hz)), hV f]
  refine Finset.sum_congr rfl fun a _ => ?_
  let p := V.p a
  change atlasIntegral U (weightedTable p f) =
    ∫ z, chartPlane j p.i (weightedTable p f) z
  refine atlasIntegral_local U p.i _ (weightedTable_area p f ha)
    p.compact p.inside ?_ ?_
  · intro k z hz hx
    rw [weightedTable, Cut.c, p.vanish _ hx, Complex.ofReal_zero, zero_mul]
  · intro z hz
    exact weightedTable_smooth p f p.i z hz (hf p.i z hz)

private def omegaFirstQuotient (F : HiggsField J) (U : AtlasPartition j A) :
    Tangent F →ₗ[ℂ] cycles F →ₗ[ℂ] ℂ :=
  (gauges F).liftQ (cycleOmega F U) (by
    intro g hg
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    exact (cycleOmega_gauge F U g v hg).1)

/-- The Killing wedge integral on the vertical Dolbeault quotient,
obtained by descending both arguments through infinitesimal gauges. -/
def verticalOmega (F : HiggsField J) (U : AtlasPartition j A) :
    Tangent F →ₗ[ℂ] Tangent F →ₗ[ℂ] ℂ :=
  ((gauges F).liftQ (omegaFirstQuotient F U).flip (by
    intro g hg
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := (gauges F).mkQ_surjective v
    exact (cycleOmega_gauge F U g u hg).2)).flip

/-- Li–Sheng, Lemma 6.24, line 2749. The descended form evaluates by
both terms of the displayed wedge integral in every partition and on
every pair of representatives. The smooth moduli-space comparison for
Theorem 1.16 (= 6.32) remains a separate geometric step. -/
theorem verticalOmega_formula (F : HiggsField J) (U : AtlasPartition j A)
    (V : AtlasPartition j B) (v u : cycles F) :
    verticalOmega F U ((gauges F).mkQ v) ((gauges F).mkQ u) =
      cycleOmega F V v u := by
  change I * ((-2 * I) * atlasIntegral U (wedgeDensity F v u)) =
    I * ((-2 * I) * atlasIntegral V (wedgeDensity F v u))
  rw [atlasIntegral_independent U V _ (wedgeDensity_area F v u)
    (wedgeDensity_smooth F v u)]

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff BigOperators

namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

universe uPart

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {j : CurveAtlas X ι}

/-- A coordinate bump equal to one at the specified point. -/
private theorem unitCut (j : CurveAtlas X ι) (x : X) :
    ∃ p : Cut j, p.w x = 1 := by
  obtain ⟨i, hi⟩ := j.cover x
  let e := j.e i
  have hx : x ∈ e.source := hi
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let b : ContDiffBump (e x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let K := e.symm '' Metric.closedBall (e x) r
  have hc : IsCompact K :=
    (isCompact_closedBall (e x) r).image_of_continuousOn
      (e.symm.continuousOn.mono hball)
  have hin : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  let w : X → ℝ := e.source.indicator (fun y => b (e y))
  have hzero (y : X) (hy : y ∉ K) : w y = 0 := by
    by_cases h : y ∈ e.source
    · rw [show w y = b (e y) from Set.indicator_of_mem h (fun a => b (e a))]
      by_contra hb
      have hm : e y ∈ Function.support (b : ℂ → ℝ) := hb
      rw [b.support_eq] at hm
      exact hy ⟨e y, Metric.ball_subset_closedBall hm, e.left_inv h⟩
    · exact Set.indicator_of_notMem h _
  have hn (y : X) : 0 ≤ w y := by
    by_cases h : y ∈ e.source
    · rw [show w y = b (e y) from Set.indicator_of_mem h (fun a => b (e a))]
      exact b.nonneg
    · simp [w, h]
  have hs (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target) :
      ContDiffAt ℝ ∞ (fun y => w ((j.e k).symm y)) z := by
    by_cases h : (j.e k).symm z ∈ e.source
    · let t := (j.e k).symm.trans e
      have ht : z ∈ t.source := ⟨hz, h⟩
      have hd : DifferentiableOn ℂ (t : ℂ → ℂ) t.source := by
        intro y hy
        have he := j.compatible k i ((j.e k).symm y)
          ((j.e k).map_target hy.1) hy.2
        rw [(j.e k).right_inv hy.1] at he
        exact he.differentiableWithinAt
      have ha : ContDiffAt ℂ ∞ (t : ℂ → ℂ) z :=
        (hd.analyticOnNhd t.open_source z ht).contDiffAt
      have hb : ContDiff ℝ ∞ (b : ℂ → ℝ) := b.contDiff
      have hbt : ContDiffAt ℝ ∞ (fun y => b (t y)) z :=
        hb.contDiffAt.comp z (ha.restrict_scalars ℝ)
      apply hbt.congr_of_eventuallyEq
      filter_upwards [t.open_source.mem_nhds ht] with y hy
      have hy' : (j.e k).symm y ∈ e.source := hy.2
      exact Set.indicator_of_mem hy' (fun a => b (e a))
    · have ht : Tendsto (j.e k).symm (𝓝 z) (𝓝 ((j.e k).symm z)) :=
        (j.e k).symm.continuousAt hz
      have hm : (j.e k).symm z ∈ Kᶜ := fun hK => h (hin hK)
      have he : (fun y => w ((j.e k).symm y)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [ht (hc.isClosed.isOpen_compl.mem_nhds hm)] with y hy
        exact hzero _ hy
      exact (show ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) z from
        contDiffAt_const).congr_of_eventuallyEq he
  refine ⟨⟨i, K, hc, hin, w, hn, hzero, hs⟩, ?_⟩
  change w x = 1
  rw [show w x = b (e x) from Set.indicator_of_mem hx (fun a => b (e a))]
  apply b.one_of_mem_closedBall
  exact Metric.mem_closedBall_self (half_pos hr).le

variable [CompactSpace X]

/-- Normalize a finite subcover drawn from all coordinate cutoffs.
The indexing subtype can be empty when the underlying curve is empty. -/
private theorem finitePartition (j : CurveAtlas X ι) :
    Nonempty (Σ s : Finset (Cut j), AtlasPartition j ↥s) := by
  classical
  have hcont (p : Cut j) : Continuous p.w := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨i, hi⟩ := j.cover x
    have h : Tendsto (fun y => p.w ((j.e i).symm (j.e i y))) (𝓝 x)
        (𝓝 (p.w ((j.e i).symm (j.e i x)))) :=
      (p.smooth i _ ((j.e i).map_source hi)).continuousAt.comp
        ((j.e i).continuousAt hi)
    rw [(j.e i).left_inv hi] at h
    change Tendsto p.w (𝓝 x) (𝓝 (p.w x))
    apply h.congr'
    filter_upwards [(j.e i).open_source.mem_nhds hi] with y hy
    rw [(j.e i).left_inv hy]
  let V : Cut j → Set X := fun p => {x | 0 < p.w x}
  have ho (p : Cut j) : IsOpen (V p) := isOpen_lt continuous_const (hcont p)
  have hcover : (Set.univ : Set X) ⊆ ⋃ p : Cut j, V p := by
    intro x _
    obtain ⟨p, hp⟩ := unitCut j x
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    change 0 < p.w x
    rw [hp]
    exact zero_lt_one
  obtain ⟨s, hsub⟩ := isCompact_univ.elim_finite_subcover V ho hcover
  let d : X → ℝ := fun y => ∑ a : ↥s, a.val.w y
  have hd (y : X) : 0 < d y := by
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hsub (Set.mem_univ y))
    obtain ⟨hps, hy⟩ := Set.mem_iUnion.mp hp
    unfold d
    exact Finset.sum_pos' (fun a _ => a.val.nonneg y)
      ⟨⟨p, hps⟩, Finset.mem_univ _, hy⟩
  have hds (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (fun y => d ((j.e i).symm y)) z := by
    have ht (t : Finset ↥s) : ContDiffAt ℝ ∞
        (fun y => ∑ a ∈ t, a.val.w ((j.e i).symm y)) z := by
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact contDiffAt_const
      | @insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (a.val.smooth i z hz).add ih
    exact ht Finset.univ
  let q : ↥s → Cut j := fun a => {
    i := a.val.i
    K := a.val.K
    compact := a.val.compact
    inside := a.val.inside
    w := fun y => a.val.w y / d y
    nonneg := fun y => div_nonneg (a.val.nonneg y) (hd y).le
    vanish := by
      intro y hy
      rw [a.val.vanish y hy, zero_div]
    smooth := by
      intro i z hz
      exact (a.val.smooth i z hz).div (hds i z hz) (hd _).ne' }
  refine ⟨⟨s, ⟨q, ?_, ?_⟩⟩⟩
  · intro y
    exact ⟨Set.univ, Finset.univ, isOpen_univ, Set.mem_univ y,
      fun _ _ a ha => (ha (Finset.mem_univ a)).elim⟩
  · intro y
    rw [tsum_fintype]
    change (∑ a : ↥s, a.val.w y / d y) = 1
    rw [← Finset.sum_div]
    exact div_self (hd y).ne'

variable {G L Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] [TopologicalSpace Y]
  {n : ℕ} {C : GroupFrame G L n} {P : Principal C j Y}

/-- The fiberwise Killing wedge pairing of Lemma 6.24 on the quotient
of closed Dolbeault representatives by infinitesimal principal gauges. -/
def omegaB (H : FixedPair P) : Vertical H →ₗ[ℂ] Vertical H →ₗ[ℂ] ℂ := by
  letI : FiniteDimensional ℂ L := Module.Finite.of_basis C.B
  exact verticalOmega (asField H) (Classical.choice (finitePartition j)).2

/-- The defining two-term integral holds for every partition. -/
theorem omegaB_formula (H : FixedPair P) {A : Type*} (U : AtlasPartition j A)
    (v u : cycles (asField H)) :
    omegaB H ((gauges (asField H)).mkQ v) ((gauges (asField H)).mkQ u) =
      omegaOnCycles H U v u := by
  letI : FiniteDimensional ℂ L := Module.Finite.of_basis C.B
  exact verticalOmega_formula (asField H)
    (Classical.choice (finitePartition j)).2 U v u

/-- Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.24,
line 2749, citing CTW25 Proposition 7.4.

In the fixed-curve Dolbeault presentation, contraction of the descended
Killing wedge form with the class of ((2i)⁻¹ Φμ, 0) is the differential
of the quarter-integral on gauge classes. The differential is tested
both on every first-order deformation and on genuine smooth families.
The calculation applies to every holomorphic pair, hence in particular
to the stable pairs of the lemma. Construction of smooth moduli charts
and the nonabelian Hodge comparison for the parent Theorem 1.16
(= 6.32) remain separate geometric inputs. -/
theorem hamiltonianHiggsVectorField (ξ : RealTangent j) (H : FixedPair P) :
    omegaB H (thetaClass H ξ) = differential ξ H ∧
    IsJetDifferential ξ H (omegaB H (thetaClass H ξ)) ∧
    (∀ v : Vertical H, omegaB H v v = 0 ∧
      (∃ R : Deformation H, jetClass R = v) ∧
      ∀ p : SmoothFamily H, Velocity p v →
        HasDerivAt (fun t => phiMu P ξ (familyPoint p t))
          (omegaB H (thetaClass H ξ) v) 0) ∧
    (∀ p : SmoothFamily H, ∃! v : Vertical H, Velocity p v) ∧
    ∀ (A : Type uPart) (U : AtlasPartition j A),
      (∀ v u : cycles (asField H),
        omegaB H ((gauges (asField H)).mkQ v) ((gauges (asField H)).mkQ u) =
          omegaOnCycles H U v u) ∧
      ∀ m : BeltramiRep j, classOf m = ξ →
        thetaClass H ξ = (gauges (asField H)).mkQ (thetaCycle (asField H) m) ∧
        ∀ S : CurveSolution P,
          phiMu P ξ (Quot.mk _ S) = (1 / 4 : ℂ) * chartIntegral U m (h2 S) ∧
          ∀ i z, (h2 S).val i z = killingForm ℂ L (S.phi i z) (S.phi i z) := by
  let U := (Classical.choice (finitePartition j)).2
  have he : omegaB H (thetaClass H ξ) = differential ξ H :=
    ((hamiltonian ξ H).2.2.2.2 U).2 (omegaB H) (omegaB_formula H U)
  have hd := fiberwiseDifferential.{_, _, uPart, _, _, _} ξ H
  refine ⟨he, ?_, ?_, hd.2.1, ?_⟩
  · rw [he]
    intro R
    exact (hd.1 (jetClass R)).2.2.1 R rfl
  · intro v
    refine ⟨?_, (hd.1 v).2.1, ?_⟩
    · letI : FiniteDimensional ℂ L := Module.Finite.of_basis C.B
      obtain ⟨u, rfl⟩ := (gauges (asField H)).mkQ_surjective v
      rw [omegaB_formula H U]
      exact cycleOmega_alternating (asField H) U u
    · intro p hp
      rw [he]
      exact ((hd.1 v).2.2.2 p hp).2
  · intro A V
    refine ⟨omegaB_formula H V, ?_⟩
    intro m hm
    exact ⟨(thetaClass_insertion ξ H m hm V).1, (hd.2.2 m hm A V).1⟩

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

end
noncomputable section
open Complex LieAlgebra MeasureTheory Filter
open scoped Topology BigOperators
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

universe ua ub ue
variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X : Type ua} {ι : Type ub} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {E : Type ue} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : FixedPair P}

/-- A finite-dimensional smooth variation through H in the fixed-curve solution
space. We only need smoothness on the radial curves and differentiability
at zero of the Higgs components in the uniform norm on compact patches.
The base and velocity of the resulting map to the gauge quotient are derived.
No derivative, or linearization, of the invariant is specified here. -/
structure Variation (H : FixedPair P) (E : Type ue) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  S : E → CurveSolution P
  conn0 : (S 0).D.coeff = 0
  higgs0 : (S 0).phi = H.phi
  regular : ∀ v : E, ∃ U ∈ 𝓝 (0 : ℝ),
    SmoothSections P star U (fun t => (S (t • v)).D.coeff) ∧
    SmoothSections P id U (fun t => (S (t • v)).phi)
  components : ∀ (i : ι) (K : Set ℂ) [CompactSpace K],
    K ⊆ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ, ∃ a : E → C(K, ℂ),
      DifferentiableAt ℝ a 0 ∧ ∀ x z, a x z = l ((S x).phi i z)

namespace Variation
variable (s : Variation H E)

def point (v : E) : SolutionClass P := Quot.mk _ (s.S v)

def ray (v : E) : SmoothFamily H where
  domain := (s.regular v).choose
  around := (s.regular v).choose_spec.1
  conn := fun t => (s.S (t • v)).D
  higgs := fun t => (s.S (t • v)).phi
  conn0 := by rw [zero_smul]; exact s.conn0
  higgs0 := by rw [zero_smul]; exact s.higgs0
  connSmooth := (s.regular v).choose_spec.2.1
  higgsSmooth := (s.regular v).choose_spec.2.2
  solves := fun t _ => (s.S (t • v)).solves

def tangent (v : E) : Vertical H := (velocity_unique (s.ray v)).exists.choose

theorem tangent_spec (v : E) : Velocity (s.ray v) (s.tangent v) :=
  (velocity_unique (s.ray v)).exists.choose_spec

def dq (v : E) : quadratic j := (2 : ℂ) • mixed H (s.tangent v)

theorem lineDeriv (v : E) (i : ι) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (h2 (s.S (t • v))).val i z) ((s.dq v).val i z) 0 := by
  apply (chartDerivative (familyExpansion (s.tangent_spec v)) i z).congr_of_eventuallyEq
  filter_upwards [(s.ray v).around] with t ht
  exact (familySection_val _ _ ht i z).symm

theorem squarePatch (i : ι) (K : Set ℂ) [CompactSpace K]
    (hK : K ⊆ (j.e i).target) :
    ∃ a : E → C(K, ℂ), DifferentiableAt ℝ a 0 ∧
      ∀ x z, a x z = (h2 (s.S x)).val i z := by
  choose b hb hb' using s.components i K hK
  let l : Fin n → L →ₗ[ℂ] ℂ := C.B.coord
  let k : Fin n → L →ₗ[ℂ] ℂ := fun m => killingForm ℂ L (C.B m)
  refine ⟨∑ m : Fin n, (b (l m)) * (b (k m)), ?_, ?_⟩
  · exact DifferentiableAt.sum (fun m _ => (hb (l m)).mul (hb (k m)))
  intro x z
  let u := (s.S x).phi i z
  change _ = killingForm ℂ L u u
  rw [Finset.sum_apply, ContinuousMap.sum_apply]
  simp only [Pi.mul_apply, ContinuousMap.mul_apply, hb']
  calc
    _ = killingForm ℂ L (∑ m : Fin n, C.B.repr u m • C.B m) u := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rfl
    _ = _ := by rw [C.B.sum_repr]

theorem patchDeriv (i : ι) (K : Set ℂ) [CompactSpace K]
    (hK : K ⊆ (j.e i).target) :
    ∃ (a : E → C(K, ℂ)) (D : E →L[ℝ] C(K, ℂ)), HasFDerivAt a D 0 ∧
      (∀ x z, a x z = (h2 (s.S x)).val i z) ∧
      ∀ v z, D v z = (s.dq v).val i z := by
  obtain ⟨a, ha, he⟩ := s.squarePatch i K hK
  let D := fderiv ℝ a 0
  refine ⟨a, D, ha.hasFDerivAt, he, ?_⟩
  intro v z
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd : HasFDerivAt a D ((fun t : ℝ => t • v) 0) := by
    simp only [zero_smul]
    exact ha.hasFDerivAt
  let ev : C(K, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ z
  have hv := ev.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 ht)
  apply hv.unique
  apply (s.lineDeriv v i z).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => he _ z

theorem differential_add (u v : E) : s.dq (u + v) = s.dq u + s.dq v := by
  apply Subtype.ext
  funext i z
  change (s.dq (u+v)).val i z = (s.dq u).val i z + (s.dq v).val i z
  by_cases hz : z ∈ (j.e i).target
  · let _ : CompactSpace ({z} : Set ℂ) := isCompact_iff_compactSpace.1 isCompact_singleton
    obtain ⟨_, D, _, _, hD⟩ := s.patchDeriv i {z} (Set.singleton_subset_iff.mpr hz)
    let t : ({z} : Set ℂ) := ⟨z, rfl⟩
    simpa only [map_add, ContinuousMap.add_apply, hD] using hD (u+v) t |>.symm
  · rw [(s.dq (u+v)).property.1 i z hz, (s.dq u).property.1 i z hz,
      (s.dq v).property.1 i z hz, zero_add]

theorem differential_smul (r : ℝ) (v : E) : s.dq (r • v) = (r : ℂ) • s.dq v := by
  apply Subtype.ext
  funext i z
  change (s.dq (r • v)).val i z = (r : ℂ) * (s.dq v).val i z
  by_cases hz : z ∈ (j.e i).target
  · let _ : CompactSpace ({z} : Set ℂ) := isCompact_iff_compactSpace.1 isCompact_singleton
    obtain ⟨_, D, _, _, hD⟩ := s.patchDeriv i {z} (Set.singleton_subset_iff.mpr hz)
    let t : ({z} : Set ℂ) := ⟨z, rfl⟩
    simpa only [map_smul, ContinuousMap.smul_apply, hD, Complex.real_smul] using
      (hD (r • v) t).symm
  · rw [(s.dq (r • v)).property.1 i z hz, (s.dq v).property.1 i z hz, mul_zero]

def remainder (v : E) : quadratic j :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • (h2 (s.S v) - h2 (s.S 0) - s.dq v)

theorem remainder_small : LocalUniform (𝓝 (0 : E)) s.remainder 0 := by
  intro i K hK hi ε he
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨a,D,ha,heq,hD⟩ := s.patchDeriv i K hi
  have hh := hasFDerivAt_iff_tendsto.mp ha
  filter_upwards [hh.eventually (gt_mem_nhds he)] with v hv
  intro z hz
  let t : K := ⟨z,hz⟩
  simp only [sub_zero] at hv
  have ht := ContinuousMap.norm_coe_le_norm (a v - a 0 - D v) t
  simp only [ContinuousMap.sub_apply, heq, hD] at ht
  change ‖((‖v‖⁻¹ : ℝ) : ℂ) * ((h2 (s.S v)).val i z - (h2 (s.S 0)).val i z -
    (s.dq v).val i z) - (0 : ℂ)‖ < ε
  rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (norm_nonneg v))) hv

variable [CompactSpace X] [T2Space X] [FiniteDimensional ℝ E]

def covector (ξ : RealTangent j) : E →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => quarterIntegral ξ (s.dq v)
      map_add' := by intro u v; rw [s.differential_add, map_add]
      map_smul' := by
        intro c v
        rw [s.differential_smul, map_smul, RingHom.id_apply, Complex.real_smul, smul_eq_mul] }

theorem covector_eq (ξ : RealTangent j) (v : E) :
    s.covector ξ v = differential ξ H (s.tangent v) := by
  rw [differential_eq]
  change (1 / 4 : ℂ) * functional ξ ((2 : ℂ) • mixed H (s.tangent v)) = _
  rw [map_smul, smul_eq_mul]
  ring

theorem hasFDeriv (ξ : RealTangent j) :
    HasFDerivAt (fun v => phiMu P ξ (s.point v)) (s.covector ξ) 0 := by
  have ht : Tendsto (fun v => functional ξ (s.remainder v)) (𝓝 (0 : E))
      (𝓝 (functional ξ 0)) := by
    refine Quot.inductionOn ξ ?_
    intro m
    exact (coordinateIndependenceAndDescent.{ua, ub, 0, 0, ue}
      (classOf m) m rfl).2.2.2.2 E _ s.remainder _ s.remainder_small
  rw [map_zero] at ht
  have hs : Tendsto (fun v => quarterIntegral ξ (s.remainder v)) (𝓝 (0 : E))
      (𝓝 (0 : ℂ)) := by
    have hc : Tendsto (fun _ : E => (1 / 4 : ℂ)) (𝓝 (0 : E)) (𝓝 (1 / 4 : ℂ)) :=
      tendsto_const_nhds
    have h := hc.mul ht
    rw [mul_zero] at h
    exact h
  rw [hasFDerivAt_iff_tendsto]
  have hn := hs.norm
  rw [norm_zero] at hn
  apply hn.congr'
  refine Eventually.of_forall fun v => ?_
  simp only [sub_zero]
  change ‖quarterIntegral ξ (((‖v‖⁻¹ : ℝ) : ℂ) • (h2 (s.S v) - h2 (s.S 0) - s.dq v))‖ =
    ‖v‖⁻¹ * ‖quarterIntegral ξ (h2 (s.S v)) - quarterIntegral ξ (h2 (s.S 0)) -
      quarterIntegral ξ (s.dq v)‖
  rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), map_sub, map_sub]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Y' : Type*} [TopologicalSpace Y'] {P' : Principal C j Y'} {H' : FixedPair P'}

/-- The quotient covector is unchanged after varying the principal
representative and pulling back by a differentiable change of parameters.
The two pairs may be written in different reference holomorphic frames. -/
theorem transition (ξ : RealTangent j) (s' : Variation H' E')
    (g : E' → E) (D : E' →L[ℝ] E) (hg : HasFDerivAt g D 0) (h0 : g 0 = 0)
    (he : ∀ᶠ v in 𝓝 (0 : E'), Reframes (s'.S v) (s.S (g v))) :
    s'.covector ξ = (s.covector ξ).comp D := by
  apply (s'.hasFDeriv ξ).unique
  have h : HasFDerivAt (fun v => phiMu P ξ (s.point v)) (s.covector ξ) (g 0) := by
    rw [h0]; exact s.hasFDeriv ξ
  apply (h.comp 0 hg).congr_of_eventuallyEq
  filter_upwards [he] with v hv
  exact congrArg (quarterIntegral ξ) (frameIndependent _ _ hv)

/-- A comparison on the gauge quotient itself. No common representatives
are required and no lift of the change of coordinates to the gauge group
is used. -/
theorem quotientTransition (ξ : RealTangent j) (s' : Variation H E')
    (g : E' → E) (D : E' →L[ℝ] E) (hg : HasFDerivAt g D 0) (h0 : g 0 = 0)
    (he : s'.point =ᶠ[𝓝 (0 : E')] s.point ∘ g) :
    s'.covector ξ = (s.covector ξ).comp D := by
  apply (s'.hasFDeriv ξ).unique
  have h : HasFDerivAt (fun v => phiMu P ξ (s.point v)) (s.covector ξ) (g 0) := by
    rw [h0]; exact s.hasFDeriv ξ
  apply (h.comp 0 hg).congr_of_eventuallyEq
  filter_upwards [he] with v hv
  exact congrArg (phiMu P ξ) hv

omit [CompactSpace X] [T2Space X] [FiniteDimensional ℝ E] in
theorem rawVelocity (v : E) :
    ∃ c : Cycle H,
      HasOperatorDeriv (s.ray v).conn c.val.1 0 ∧
      HasSectionDeriv j (s.ray v).higgs c.val.2 0 ∧
      (normalizedCycle c).val = (((2 : ℂ) * I) • c.val.1, c.val.2) ∧
      higgsFactor • (normalizedCycle c).val.1 = c.val.1 ∧
      (gauges (asField H)).mkQ (normalizedCycle c) = s.tangent v := by
  obtain ⟨c,h₁,h₂,h₃⟩ := s.tangent_spec v
  refine ⟨c,h₁,h₂,rfl,?_,h₃⟩
  change (1 / ((2 : ℂ) * I)) • (((2 : ℂ) * I) • c.val.1) = _
  rw [smul_smul, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) I_ne_zero), one_smul]

/-- For every smooth solution slice through the chosen pair, take the
ordinary Fréchet derivative on the gauge quotient itself, written in the
slice coordinates. Taking a representative identifies the tangent with
the normalized cocycle, without introducing a velocity hypothesis.

This is the Hamiltonian identity in all smooth solution coordinates, with
descent across principal frames and coordinate changes. The construction
of the ambient joint moduli space and of its slice atlas in CTW25, §4.7,
is separate from this chart calculation. -/
theorem hamiltonianInCoordinates (ξ : RealTangent j)
    (q : E → SolutionClass P) (hq : q =ᶠ[𝓝 (0 : E)] s.point) :
    HasFDerivAt (fun v => phiMu P ξ (q v)) (s.covector ξ) 0 ∧
    (∀ v, fderiv ℝ (fun w => phiMu P ξ (q w)) 0 v =
      omegaB H (thetaClass H ξ) (s.tangent v)) ∧
    (∀ v, ∃ c : Cycle H, HasOperatorDeriv (s.ray v).conn c.val.1 0 ∧
      HasSectionDeriv j (s.ray v).higgs c.val.2 0 ∧
      (normalizedCycle c).val = (((2 : ℂ) * I) • c.val.1, c.val.2) ∧
      higgsFactor • (normalizedCycle c).val.1 = c.val.1 ∧
      (gauges (asField H)).mkQ (normalizedCycle c) = s.tangent v) ∧
    (∀ (s' : Variation H' E') (g : E' → E) (D : E' →L[ℝ] E),
      HasFDerivAt g D 0 → g 0 = 0 →
      (∀ᶠ v in 𝓝 (0 : E'), Reframes (s'.S v) (s.S (g v))) →
      ∀ v, omegaB H' (thetaClass H' ξ) (s'.tangent v) =
        omegaB H (thetaClass H ξ) (s.tangent (D v))) ∧
    (∀ (s' : Variation H E') (g : E' → E) (D : E' →L[ℝ] E),
      HasFDerivAt g D 0 → g 0 = 0 → s'.point =ᶠ[𝓝 (0 : E')] q ∘ g →
      ∀ v, omegaB H (thetaClass H ξ) (s'.tangent v) =
        omegaB H (thetaClass H ξ) (s.tangent (D v))) ∧
    omegaB H (thetaClass H ξ) = differential ξ H ∧
    ∀ (A : Type*) (U : AtlasPartition j A) (m : BeltramiRep j), classOf m = ξ →
      thetaClass H ξ = (gauges (asField H)).mkQ (thetaCycle (asField H) m) ∧
      (∀ v u : cycles (asField H),
        omegaB H ((gauges (asField H)).mkQ v) ((gauges (asField H)).mkQ u) =
          omegaOnCycles H U v u) ∧
      ∀ S : CurveSolution P,
        phiMu P ξ (Quot.mk _ S) = (1 / 4 : ℂ) * chartIntegral U m (h2 S) ∧
        ∀ i z, (h2 S).val i z = killingForm ℂ L (S.phi i z) (S.phi i z) := by
  have hd : HasFDerivAt (fun v => phiMu P ξ (q v)) (s.covector ξ) 0 := by
    apply (s.hasFDeriv ξ).congr_of_eventuallyEq
    exact hq.mono fun _ h => congrArg (phiMu P ξ) h
  let U₀ := (Classical.choice (finitePartition j)).2
  have H₀ : omegaB H (thetaClass H ξ) = differential ξ H :=
    ((hamiltonian ξ H).2.2.2.2 U₀).2 (omegaB H) (omegaB_formula H U₀)
  refine ⟨hd, ?_, s.rawVelocity, ?_, ?_, H₀, ?_⟩
  · intro v
    rw [hd.fderiv, s.covector_eq, H₀]
  · intro s' g D hg h0 he v
    have H₁ : omegaB H' (thetaClass H' ξ) = differential ξ H' :=
      ((hamiltonian ξ H').2.2.2.2 U₀).2 (omegaB H') (omegaB_formula H' U₀)
    rw [H₁, H₀, ← s'.covector_eq, ← s.covector_eq,
      s.transition ξ s' g D hg h0 he]
    rfl
  · intro s' g D hg h0 he v
    have ht := hg.continuousAt.tendsto
    rw [h0] at ht
    have hh : s'.point =ᶠ[𝓝 (0 : E')] s.point ∘ g :=
      he.trans (hq.comp_tendsto ht)
    rw [H₀, ← s'.covector_eq, ← s.covector_eq,
      s.quotientTransition ξ s' g D hg h0 hh]
    rfl
  · intro A U m hm
    have e := (hamiltonianHiggsVectorField ξ H).2.2.2.2 A U
    exact ⟨(e.2 m hm).1, e.1, (e.2 m hm).2⟩

open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

theorem onManifold (ξ : RealTangent j) (q : M → SolutionClass P) (x : M)
    (hq : ∀ᶠ y in 𝓝 x,
      q y = s.point (extChartAt 𝓘(ℝ, E) x y - extChartAt 𝓘(ℝ, E) x x)) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => phiMu P ξ (q y)) x (s.covector ξ) := by
  let χ := extChartAt 𝓘(ℝ,E) x
  have hχ := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E x)).hasMFDerivAt
  rw [mfderiv_extChartAt_self] at hχ
  have h₁ : HasFDerivAt (fun v : E => v - χ x) (ContinuousLinearMap.id ℝ E) (χ x) :=
    (hasFDerivAt_id (χ x)).sub_const (χ x)
  have h₂ : HasFDerivAt (fun v => phiMu P ξ (s.point v)) (s.covector ξ)
      ((fun v : E => v - χ x) (χ x)) := by
    simp only [sub_self]
    exact s.hasFDeriv ξ
  have h₃ := ((h₂.comp (f := fun v : E => v - χ x) (χ x) h₁).hasMFDerivAt.comp (f := χ) x hχ)
  have ht : (fun y => phiMu P ξ (q y)) =ᶠ[𝓝 x]
      ((fun v => phiMu P ξ (s.point v)) ∘ (fun v : E => v - χ x)) ∘ χ := by
    filter_upwards [hq] with y hy
    exact congrArg (phiMu P ξ) hy
  exact h₃.congr_of_eventuallyEq ht

omit [CompactSpace X] [T2Space X] [FiniteDimensional ℝ E] in
theorem realizeTangent (q : M → SolutionClass P) (x : M)
    (hq : ∀ᶠ y in 𝓝 x,
      q y = s.point (extChartAt 𝓘(ℝ, E) x y - extChartAt 𝓘(ℝ, E) x x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    ∃ c : ℝ → M, c 0 = x ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight (v : E)) ∧
      q ∘ c =ᶠ[𝓝 0] familyPoint (s.ray v) := by
  let χ := extChartAt 𝓘(ℝ,E) x
  let w : E := v
  let r := fun t : ℝ => χ x + t • w
  let c := χ.symm ∘ r
  have h₀ : r 0 = χ x := by simp [r]
  have hc₀ : c 0 = x := by
    rw [show c 0 = χ.symm (r 0) from rfl, h₀]
    exact extChartAt_to_inv x
  have hr : HasDerivAt r w (0 : ℝ) := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (χ x))
  have hi := (mdifferentiableWithinAt_extChartAt_symm
    (I := 𝓘(ℝ, E)) (mem_extChartAt_target x)).hasMFDerivWithinAt
  rw [mfderivWithin_range_extChartAt_symm] at hi
  have hx : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm (r 0) (ContinuousLinearMap.id ℝ E) := by
    rw [h₀]
    exact hi.hasMFDerivAt (by simp)
  have hc := hx.comp (f := r) 0 hr.hasFDerivAt.hasMFDerivAt
  refine ⟨c,hc₀,hc,?_⟩
  have ht : Tendsto c (𝓝 0) (𝓝 x) := hc₀ ▸ hc.continuousAt.tendsto
  have hu : Tendsto r (𝓝 0) (𝓝 (χ x)) := h₀ ▸ hr.continuousAt.tendsto
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), r t ∈ χ.target :=
    hu (extChartAt_target_mem_nhds x)
  filter_upwards [ht.eventually hq, hv, (s.ray v).around] with t hy hyt lt
  change q (c t) = _
  rw [hy]
  change s.point (χ (χ.symm (r t)) - χ x) = _
  rw [χ.right_inv hyt, show r t = χ x + t • w from rfl, add_sub_cancel_left]
  simp only [familyPoint, dite_eq_left lt]
  rfl

/-- The manifold-level formula at every point in a smooth solution chart.
The input hq is only equality of the gauge classes of the points, in
the chart centered at x. We construct a solution family for **each**
actual tangent vector, prove that its projected curve has the specified
derivative, and calculate the ordinary manifold differential. The
slice existence theorem providing the ambient moduli atlas is CTW25
Proposition 4.19 and Theorem 4.6, separate from Lemma 6.24. -/
theorem hamiltonianAt (ξ : RealTangent j) (q : M → SolutionClass P) (x : M)
    (hq : ∀ᶠ y in 𝓝 x,
      q y = s.point (extChartAt 𝓘(ℝ, E) x y - extChartAt 𝓘(ℝ, E) x x)) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => phiMu P ξ (q y)) x (s.covector ξ) ∧
    (∀ v : TangentSpace 𝓘(ℝ, E) x,
      (∃ c : ℝ → M, c 0 = x ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight (v : E)) ∧
        q ∘ c =ᶠ[𝓝 0] familyPoint (s.ray v)) ∧
      Velocity (s.ray v) (s.tangent v) ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => phiMu P ξ (q y)) x v =
        omegaB H (thetaClass H ξ) (s.tangent v)) ∧
    omegaB H (thetaClass H ξ) = differential ξ H ∧
    ∀ (A : Type*) (U : AtlasPartition j A) (m : BeltramiRep j), classOf m = ξ →
      thetaClass H ξ = (gauges (asField H)).mkQ (thetaCycle (asField H) m) ∧
      (∀ v u : cycles (asField H),
        omegaB H ((gauges (asField H)).mkQ v) ((gauges (asField H)).mkQ u) =
          omegaOnCycles H U v u) ∧
      ∀ S : CurveSolution P,
        phiMu P ξ (Quot.mk _ S) = (1 / 4 : ℂ) * chartIntegral U m (h2 S) ∧
        ∀ i z, (h2 S).val i z = killingForm ℂ L (S.phi i z) (S.phi i z) := by
  have hd := s.onManifold ξ q x hq
  let U₀ := (Classical.choice (finitePartition j)).2
  have he : omegaB H (thetaClass H ξ) = differential ξ H :=
    ((hamiltonian ξ H).2.2.2.2 U₀).2 (omegaB H) (omegaB_formula H U₀)
  refine ⟨hd, ?_, he, ?_⟩
  · intro v
    refine ⟨s.realizeTangent q x hq v, s.tangent_spec v, ?_⟩
    rw [hd.mfderiv, he]
    exact s.covector_eq ξ v
  · intro A U m hm
    have h := (hamiltonianHiggsVectorField ξ H).2.2.2.2 A U
    exact ⟨(h.2 m hm).1, h.1, (h.2 m hm).2⟩


end Variation

variable [CompactSpace X] [T2Space X]

/-- Auxiliary fixed-curve result for `HamiltonianHiggsVectorField`. This refers to all Dolbeault
classes, not only to the image of a tangent map of some chosen family.
No solution slice or quotient chart is an input. The third assertion
is an additional calculation on arbitrary smooth parameter families. -/
theorem hamiltonianDescent (ξ : RealTangent j) (H : FixedPair P) :
    (omegaB H (thetaClass H ξ) = differential ξ H ∧
      IsJetDifferential ξ H (omegaB H (thetaClass H ξ))) ∧
    (∀ v : Vertical H, omegaB H v v = 0 ∧
      (∃ R : Deformation H, jetClass R = v) ∧
      omegaB H (thetaClass H ξ) v = (1 / 2 : ℂ) * functional ξ (mixed H v)) ∧
    (∀ (E : Type ue) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] (s : Variation H E),
      HasFDerivAt (fun v => phiMu P ξ (s.point v)) (s.covector ξ) 0 ∧
      ∀ v : E, Velocity (s.ray v) (s.tangent v) ∧
        fderiv ℝ (fun w => phiMu P ξ (s.point w)) 0 v =
          omegaB H (thetaClass H ξ) (s.tangent v)) ∧
    ∀ (A : Type uPart) (U : AtlasPartition j A),
      (∀ v u : cycles (asField H),
        omegaB H ((gauges (asField H)).mkQ v) ((gauges (asField H)).mkQ u) =
          omegaOnCycles H U v u) ∧
      ∀ m : BeltramiRep j, classOf m = ξ →
        thetaClass H ξ = (gauges (asField H)).mkQ (thetaCycle (asField H) m) ∧
        ∀ S : CurveSolution P,
          phiMu P ξ (Quot.mk _ S) = (1 / 4 : ℂ) * chartIntegral U m (h2 S) ∧
          ∀ i z, (h2 S).val i z = killingForm ℂ L (S.phi i z) (S.phi i z) := by
  have h := hamiltonianHiggsVectorField.{uPart, _, _, _, _, _} ξ H
  refine ⟨⟨h.1, h.2.1⟩, ?_, ?_, h.2.2.2.2⟩
  · intro v
    refine ⟨(h.2.2.1 v).1, (h.2.2.1 v).2.1, ?_⟩
    rw [h.1, differential_eq]
  · intro E _ _ _ s
    refine ⟨s.hasFDeriv ξ, fun v => ⟨s.tangent_spec v, ?_⟩⟩
    rw [(s.hasFDeriv ξ).fderiv, h.1, s.covector_eq]

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
end
