import ComplexFiberBundle.Geometry.HodgeVariation.DiscPointReconstruction

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


open Asymptotics
variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Real restriction in both arguments of the complex Killing form. -/
private def realKilling (C : GroupFrame G L n) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℂ :=
  let B := coordKilling C
  let Br : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →L[ℝ] ℂ :=
    { toFun := fun v => (B v).restrictScalars ℝ
      map_add' := fun v w => by
        ext u
        change B (v+w) u = B v u + B w u
        rw [map_add,add_apply]
      map_smul' := fun c v => by
        ext u
        change B (c • v) u = c • B v u
        rw [← Complex.coe_smul c v,map_smul,smul_apply,
          Complex.coe_smul] }
  Br.toContinuousLinearMap

private theorem realKilling_apply (C : GroupFrame G L n) (a b : L) :
    realKilling C (C.B.equivFun a) (C.B.equivFun b) = killingForm ℂ L a b := by
  change killingForm ℂ L (C.B.equivFun.symm (C.B.equivFun a))
    (C.B.equivFun.symm (C.B.equivFun b)) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

/-- At this one point and in one Lie frame, the Higgs coefficient is
differentiable at zero, with derivative determined by the tangent class
modulo a pointwise change of frame. No neighborhood on the curve or
simultaneous lift at distinct points occurs in this proposition. -/
def PointJet (H : FixedPair P) (i : ι) (z : ℂ)
    (q : E → SolutionClass P) (τ : E →ₗ[ℝ] Vertical H) : Prop :=
  ∃ (f : E → L) (d : E →L[ℝ] (Fin n → ℂ)),
    f 0 = H.phi i z ∧ HasFDerivAt (fun t => C.B.equivFun (f t)) d 0 ∧
    (∀ᶠ t in 𝓝 0, ∃ (S : CurveSolution P) (A : L ≃ₗ[ℂ] L), Quot.mk _ S = q t ∧
      (∀ a b, A ⁅a,b⁆ = ⁅A a,A b⁆) ∧ f t = A (S.phi i z)) ∧
    ∀ t, ∃ (u : cycles (asField H)) (a : L), (gauges (asField H)).mkQ u = τ t ∧
      d t = C.B.equivFun (u.val.2 i z + ⁅H.phi i z,a⁆)

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] [FiniteDimensional ℝ E] in
theorem pointJet_derivative (H : FixedPair P) (i : ι) (z : ℂ)
    (q : E → SolutionClass P) (τ : E →ₗ[ℝ] Vertical H) (h : PointJet H i z q τ) :
    ∃ D : E →L[ℝ] ℂ,
      HasFDerivAt (fun t => (onGauge P (q t)).val i z) D 0 ∧
      ∀ t, D t = 2 * (mixed H (τ t)).val i z := by
  obtain ⟨f,d,h0,hf,hs,ht⟩ := h
  have hB := (realKilling C).hasFDerivAt_of_bilinear hf hf
  refine ⟨_,hB.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hs] with t ht
    obtain ⟨S,A,hS,hA,ha⟩ := ht
    rw [realKilling_apply,ha,killing_transport A hA,← hS]
    rfl
  · intro t
    obtain ⟨u,a,hu,hd⟩ := ht t
    change realKilling C (C.B.equivFun (f 0)) (d t) +
      realKilling C (d t) (C.B.equivFun (f 0)) = _
    rw [h0,hd,realKilling_apply,realKilling_apply,← hu,mixed_mk]
    rw [killingSwap (H.phi i z), map_add, LinearMap.add_apply, killing_bracket]
    ring


/-- For every disc one fixed finite sample computes all the integrals.
First derivatives at just those points give the Hamiltonian formula. -/
theorem finite_point_criterion (j : CurveAtlas X ι) (i : ι) (x : ℂ) (r : ℝ)
    (hr : 0 < r) (hD : ball x r ⊆ (j.e i).target) :
    ∃ s : Finset (ball x r),
      (∃ R : (↥s → ℂ) →ₗ[ℂ] (quadratic j), ∀ Q : quadratic j,
        R (fun z => Q.val i z.val.val) = Q) ∧
      (∀ ξ : RealTangent j, ∃ w : ↥s → ℂ,
        ∀ Q : quadratic j, functional ξ Q = ∑ z : s, w z * Q.val i z.val.val) ∧
      ∀ {P : Principal C j Y} (H : FixedPair P) (q : E → SolutionClass P)
          (τ : E →ₗ[ℝ] Vertical H),
        (∀ z : s, PointJet H i z.val.val q τ) →
        ∀ ξ : RealTangent j, HasFDerivAt (fun t => phiMu P ξ (q t))
          (((omegaB H (thetaClass H ξ)).restrictScalars ℝ).comp τ).toContinuousLinearMap 0 := by
  classical
  obtain ⟨s,hR,hs⟩ := sampling_formula j i x r hr hD
  refine ⟨s,hR,hs,?_⟩
  intro P H q τ h ξ
  obtain ⟨w,hw⟩ := hs ξ
  choose D hd hv using fun z : s => pointJet_derivative H i z.val.val q τ (h z)
  let F (z : s) (t : E) := w z * (onGauge P (q t)).val i z.val.val
  let B (z : s) := w z • D z
  have hb : HasFDerivAt (∑ z : s, F z) (∑ z : s, B z) 0 :=
    HasFDerivAt.sum (fun z _ => (hd z).const_mul (w z))
  have hf : (fun t => phiMu P ξ (q t)) =
      fun t => (1/4:ℂ) * (∑ z : s, F z) t := by
    funext t
    change (1/4:ℂ) * functional ξ (onGauge P (q t)) = _
    rw [hw,Finset.sum_apply]
  have he : (((omegaB H (thetaClass H ξ)).restrictScalars ℝ).comp τ).toContinuousLinearMap =
      (1/4:ℂ) • (∑ z : s, B z) := by
    ext t
    change omegaB H (thetaClass H ξ) (τ t) = (1/4:ℂ) * (∑ z : s, B z) t
    rw [(hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H).1,differential_eq,hw,
      sum_apply,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    change _ = (1/4:ℂ) * (w z * D z t)
    rw [hv]
    ring
  rw [hf,he]
  exact hb.const_mul _

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
