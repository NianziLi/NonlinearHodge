import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbertSamples

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

open Set Metric
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
open ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl (reconstruct_in_disc)
open scoped Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert

set_option maxHeartbeats 2400000

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [LieRing L] [LieAlgebra ℂ L] {n : ℕ} {C : GroupFrame G L n}
  {P : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (H : FixedPair P) (T : Evaluations P V) (D : Samples j)

variable [T2Space X] [CompactSpace X] (ξ : RealTangent j)

/-- A complex polynomial of degree at most two on the completed configuration
space. Only its values on the solution locus and its differential on the
linearized kernel will be used. -/
def extension (u : V) : ℂ :=
  (1/4 : ℂ) * D.integrate ξ (fun z => sq H T D.i z.val.val u)

theorem extension_hasFDeriv (u : V) :
    HasFDerivAt (extension H T D ξ)
      ((1/4 : ℂ) • (D.integrate ξ).comp
        (ContinuousLinearMap.pi (fun z : D.points => fderiv ℂ (sq H T D.i z.val.val) u))) u := by
  have h := hasFDerivAt_pi.mpr fun z : D.points =>
    (sq_deriv H T D.i z.val.val u).1.hasFDerivAt
  exact ((D.integrate ξ).hasFDerivAt.comp u h).const_smul (1/4 : ℂ)

theorem extension_solution (S : CurveSolution P) :
    extension H T D ξ (T.incl (increment H S)) = phiMu P ξ (Quot.mk _ S) := by
  have h : (fun z : D.points => sq H T D.i z.val.val (T.incl (increment H S))) =
      fun z : D.points => (h2 S).val D.i z.val.val := by
    funext z
    have he : atPoint H T D.i z.val.val (T.incl (increment H S)) =
        C.B.equivFun (S.phi D.i z.val.val) := by
      rw [atPoint,T.eval,← map_add]
      exact congrArg C.B.equivFun (coefficient_increment H S D.i z.val.val)
    rw [sq,he,killing_eval]
    rfl
  rw [extension,h,D.integrate_eval]
  rfl

def tangent (v : (linearPart H).ker) : Vertical H :=
  (gauges (asField H)).mkQ (kernelEquiv H v)

omit [T2Space X] [CompactSpace X] in
theorem tangent_onto : Function.Surjective (tangent H) := by
  intro W
  obtain ⟨u,hu⟩ := (gauges (asField H)).mkQ_surjective W
  exact ⟨(kernelEquiv H).symm u,by rw [tangent,LinearEquiv.apply_symm_apply,hu]⟩

theorem extension_tangent (v : (linearPart H).ker) :
    fderiv ℂ (extension H T D ξ) 0 (T.incl v.val) =
      omegaB H (thetaClass H ξ) (tangent H v) := by
  let Q := mixed H (tangent H v)
  have hd : (fun z : D.points => fderiv ℂ (sq H T D.i z.val.val) 0 (T.incl v.val)) =
      (2 : ℂ) • fun z : D.points => Q.val D.i z.val.val := by
    funext z
    rw [sq_deriv_embed,Pi.smul_apply,smul_eq_mul]
    exact congrArg ((2 : ℂ) * ·) (mixed_mk (kernelEquiv H v) D.i z.val.val).symm
  rw [(extension_hasFDeriv H T D ξ 0).fderiv]
  change (1/4 : ℂ) * D.integrate ξ (fun z =>
    fderiv ℂ (sq H T D.i z.val.val) 0 (T.incl v.val)) = _
  rw [hd,map_smul,smul_eq_mul,D.integrate_eval,
    (hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H).1,differential_eq]
  change (1/4 : ℂ) * (2 * functional ξ Q) = (1/2 : ℂ) * functional ξ Q
  ring

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert
end
