import NonlinearBKNMorphism.Geometry.Energy.QuadraticInvariantFirstJet
import NonlinearBKNMorphism.Geometry.Energy.BeltramiPairingFirstJet
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Ring

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, arXiv 2602.13838v3,
Lemma 6.24 near line 2749, citing CTW25 Proposition 7.4.

We fix the curve and the real Beltrami class. The principal bundle and
its holomorphic frames encode the reference holomorphic structure.
The calculation works for every fixed holomorphic Higgs pair and hence
on the stable locus. Vertical H uses the paper's Dolbeault normalization,
with the second entry of a representative equal to ψ.

We integrate the genuine dual-number first jet of the quadratic invariant.
We also prove the derivative formula along smooth families of solutions
by passing their locally uniform difference quotients through the global
Beltrami functional.
-/

noncomputable section

open Filter LieAlgebra MeasureTheory
open scoped Topology Classical BigOperators

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.BeltramiPairingFirstJet (differentiateBeltramiIntegral)

universe uX uI w

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X : Type uX} {ι : Type uI} {Y : Type*}
  [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

/-- Fixed-curve solutions modulo finite principal gauge transformations. -/
abbrev SolutionClass (P : Principal C j Y) :=
  Quot (fun S T : CurveSolution P => GaugeIdentified S T)

/-- The class of a genuine solution family, extended by the reference
class outside its parameter neighborhood. -/
def familyPoint (p : SmoothFamily H) (t : ℝ) : SolutionClass P :=
  if ht : t ∈ p.domain then Quot.mk _ (slice p t ht)
  else Quot.mk _ (reference H)

variable [CompactSpace X] [T2Space X]

/-- The fixed linear functional q ↦ ¼ ∫ q μ. -/
def quarterIntegral (ξ : RealTangent j) : (quadratic j) →ₗ[ℂ] ℂ :=
  (1 / 4 : ℂ) • functional ξ

/-- The quadratic Hamiltonian function on gauge classes. -/
def phiMu (P : Principal C j Y) (ξ : RealTangent j) (x : SolutionClass P) : ℂ :=
  quarterIntegral ξ (onGauge P x)

theorem phiMu_mk (ξ : RealTangent j) (S : CurveSolution P) :
    phiMu P ξ (Quot.mk _ S) = (1 / 4 : ℂ) * functional ξ (h2 S) := rfl

/-- Scalar extension of the fixed integral to dual-number sections. -/
def integrateJet (ξ : RealTangent j) : DualSection j →ₗ[ℂ] DualNumber ℂ :=
  TensorProduct.lift ((quarterIntegral ξ).smulRight
    (LinearMap.id : DualNumber ℂ →ₗ[ℂ] DualNumber ℂ))

private theorem integrateJet_tmul (ξ : RealTangent j) (q : quadratic j)
    (a : DualNumber ℂ) :
    integrateJet ξ (TensorProduct.tmul ℂ q a) = quarterIntegral ξ q • a := by
  simp [integrateJet] <;> rfl

/-- Integration applies the same functional to both Taylor coefficients. -/
theorem integrateJet_tensorJet (ξ : RealTangent j) (q d : quadratic j) :
    integrateJet ξ (tensorJet q d) =
      (⟨quarterIntegral ξ q, quarterIntegral ξ d⟩ : DualNumber ℂ) := by
  simp only [tensorJet, map_add, integrateJet_tmul]
  change (⟨quarterIntegral ξ q * 1 + quarterIntegral ξ d * 0,
    quarterIntegral ξ q * 0 + quarterIntegral ξ d * 1⟩ : DualNumber ℂ) = _
  simp only [mul_one, mul_zero, zero_add, add_zero]

/-- A differential evaluates on every fixed-curve deformation as the
ε coefficient of the integral of its quadratic invariant. -/
def IsJetDifferential (ξ : RealTangent j) (H : FixedPair P)
    (D : Vertical H →ₗ[ℂ] ℂ) : Prop :=
  ∀ R : Deformation H, integrateJet ξ (jetValue R) =
    (⟨phiMu P ξ (Quot.mk _ (reference H)), D (jetClass R)⟩ : DualNumber ℂ)

/-- The intrinsic quadratic first jet supplies existence. Surjectivity of
the deformation-to-tangent map supplies uniqueness on all tangent classes. -/
theorem existsUniqueDifferential (ξ : RealTangent j) (H : FixedPair P) :
    ∃! D : Vertical H →ₗ[ℂ] ℂ, IsJetDifferential ξ H D := by
  let D : Vertical H →ₗ[ℂ] ℂ :=
    (quarterIntegral ξ).comp ((2 : ℂ) • mixed H)
  have hD : IsJetDifferential ξ H D := by
    intro R
    rw [jetExpansion, integrateJet_tensorJet] <;> rfl
  refine ⟨D, hD, ?_⟩
  intro E hE
  apply LinearMap.ext
  intro v
  obtain ⟨R, hR⟩ := deformation_exists v
  rw [← hR]
  exact congrArg (fun z : DualNumber ℂ => z.snd) ((hE R).symm.trans (hD R))

/-- The fiberwise differential characterized by evaluation on deformations. -/
def differential (ξ : RealTangent j) (H : FixedPair P) : Vertical H →ₗ[ℂ] ℂ :=
  Classical.choose (existsUniqueDifferential ξ H).exists

theorem differential_jet (ξ : RealTangent j) (R : Deformation H) :
    integrateJet ξ (jetValue R) =
      (⟨phiMu P ξ (Quot.mk _ (reference H)), differential ξ H (jetClass R)⟩ :
        DualNumber ℂ) :=
  Classical.choose_spec (existsUniqueDifferential ξ H).exists R

private theorem differential_coefficient (ξ : RealTangent j) (v : Vertical H) :
    differential ξ H v = quarterIntegral ξ ((2 : ℂ) • mixed H v) := by
  obtain ⟨R, hR⟩ := deformation_exists v
  have e := differential_jet ξ R
  rw [jetExpansion, integrateJet_tensorJet, hR] at e
  exact congrArg (fun z : DualNumber ℂ => z.snd) e.symm

/-- The two symmetric Killing contractions contribute the factor two. -/
theorem differential_eq (ξ : RealTangent j) (v : Vertical H) :
    differential ξ H v = (1 / 2 : ℂ) * functional ξ (mixed H v) := by
  rw [differential_coefficient]
  change (1 / 4 : ℂ) * functional ξ ((2 : ℂ) • mixed H v) = _
  rw [map_smul, smul_eq_mul]
  ring

private theorem complexSlope (f : ℝ → ℂ) (t : ℝ) :
    slope f 0 t = ((t⁻¹ : ℝ) : ℂ) * (f t - f 0) := by
  change (t - (0 : ℝ))⁻¹ • (f t - f 0) = _
  rw [sub_zero, Complex.real_smul]

/-- Pass the compact-open first jet through integration. The section-valued
slopes are holomorphic quadratic differentials because the curve is fixed. -/
private theorem quarter_hasDerivAt (ξ : RealTangent j)
    {a : ℝ → quadratic j} {q d : quadratic j} (h : HasFirstJet a q d) :
    HasDerivAt (fun t => quarterIntegral ξ (a t)) (quarterIntegral ξ d) (0 : ℝ) := by
  let s : ℝ → quadratic j := fun t => ((t⁻¹ : ℝ) : ℂ) • (a t - a 0)
  have hs : LocalUniform (𝓝[≠] (0 : ℝ)) s d := by
    intro i K hK hsub ε hε
    filter_upwards [h.2 i K hK hsub ε hε] with t ht
    intro z hz
    have hz' := ht z hz
    rw [complexSlope] at hz'
    exact hz'
  have hlim : Tendsto (fun t => functional ξ (s t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (functional ξ d)) := by
    refine Quot.inductionOn ξ ?_
    intro m
    exact (coordinateIndependenceAndDescent.{uX, uI, 0, 0, 0}
      (classOf m) m rfl).2.2.2.2 ℝ _ s d hs
  have es : slope (fun t => quarterIntegral ξ (a t)) (0 : ℝ) =
      fun t => quarterIntegral ξ (s t) := by
    funext t
    change slope (fun x => quarterIntegral ξ (a x)) 0 t =
      quarterIntegral ξ (((t⁻¹ : ℝ) : ℂ) • (a t - a 0))
    rw [complexSlope, map_smul, map_sub, smul_eq_mul]
  rw [hasDerivAt_iff_tendsto_slope, es]
  have hc : Tendsto (fun _ : ℝ => (1 / 4 : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4 : ℂ)) := tendsto_const_nhds
  exact hc.mul hlim

/-- The deformation-theoretic differential agrees with the ordinary
real-parameter derivative when both the operator and Higgs field vary
through actual solutions. -/
theorem alongFamily (ξ : RealTangent j) {p : SmoothFamily H} {v : Vertical H}
    (hv : Velocity p v) :
    phiMu P ξ (familyPoint p 0) = phiMu P ξ (Quot.mk _ (reference H)) ∧
    HasDerivAt (fun t => phiMu P ξ (familyPoint p t))
      (differential ξ H v) (0 : ℝ) := by
  have h := familyExpansion hv
  have e : (fun t => phiMu P ξ (familyPoint p t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => quarterIntegral ξ (familySection p t)) := by
    have hd : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ p.domain := p.around
    filter_upwards [hd] with t ht
    simp only [phiMu, familyPoint, familySection, dif_pos ht]
  constructor
  · exact e.eq_of_nhds.trans (congrArg (fun r => quarterIntegral ξ r) h.1)
  · rw [differential_coefficient]
    exact (quarter_hasDerivAt ξ h).congr_of_eventuallyEq e

/-- The fiberwise differential of φ_μ on every vertical class. The final
formula spells out the integral for an arbitrary Dolbeault representative,
Beltrami representative and atlas partition, with the wedge-area factor
−2i in the paper's convention. -/
theorem fiberwiseDifferential (ξ : RealTangent j) (H : FixedPair P) :
    (∀ v : Vertical H,
      differential ξ H v = (1 / 2 : ℂ) * functional ξ (mixed H v) ∧
      (∃ R : Deformation H, jetClass R = v) ∧
      (∀ R : Deformation H, jetClass R = v →
        integrateJet ξ (jetValue R) =
          (⟨phiMu P ξ (Quot.mk _ (reference H)), differential ξ H v⟩ : DualNumber ℂ)) ∧
      ∀ p : SmoothFamily H, Velocity p v →
        phiMu P ξ (familyPoint p 0) = phiMu P ξ (Quot.mk _ (reference H)) ∧
        HasDerivAt (fun t => phiMu P ξ (familyPoint p t))
          (differential ξ H v) (0 : ℝ)) ∧
    (∀ p : SmoothFamily H, ∃! v : Vertical H, Velocity p v) ∧
    ∀ m : BeltramiRep j, classOf m = ξ →
      ∀ (A : Type w) (U : AtlasPartition j A),
        (∀ S : CurveSolution P,
          phiMu P ξ (Quot.mk _ S) = (1 / 4 : ℂ) * chartIntegral U m (h2 S) ∧
          ∀ i z, (h2 S).val i z = killingForm ℂ L (S.phi i z) (S.phi i z)) ∧
        (∀ v : Vertical H, differential ξ H v =
          (1 / 2 : ℂ) * chartIntegral U m (mixed H v)) ∧
        ∀ u : cycles (asField H),
          differential ξ H ((gauges (asField H)).mkQ u) =
            (1 / 2 : ℂ) * ((-2 * Complex.I) *
              (∑' a : A, ∫ z in (j.e (U.p a).i).target,
                ((U.p a).w ((j.e (U.p a).i).symm z) : ℂ) *
                  (killingForm ℂ L (u.val.2 (U.p a).i z)
                    (H.phi (U.p a).i z) * m.v (U.p a).i z))) := by
  refine ⟨?_, fun p => velocity_unique p, ?_⟩
  · intro v
    refine ⟨differential_eq ξ v, deformation_exists v, ?_, ?_⟩
    · intro R hR
      simpa only [hR] using differential_jet ξ R
    · intro p hp
      exact alongFamily ξ hp
  · intro m hm A U
    have h := (differentiateBeltramiIntegral.{uX, uI, w, 0} ξ m hm).1 A U
    refine ⟨?_, ?_, ?_⟩
    · intro S
      refine ⟨?_, (firstJet H).1 P S⟩
      rw [phiMu_mk, (h (h2 S)).1]
    · intro v
      rw [differential_eq, (h (mixed H v)).1]
    · intro u
      rw [differential_eq, (h (mixed H ((gauges (asField H)).mkQ u))).2]
      simp only [mixed_mk]

end ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

end
