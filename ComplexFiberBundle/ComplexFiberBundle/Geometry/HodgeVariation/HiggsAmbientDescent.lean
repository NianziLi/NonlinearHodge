import ComplexFiberBundle.Geometry.HodgeVariation.HiggsAmbientExtension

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


/-- No representative in the quotient is excluded. In particular,
the restriction of the ambient covector has a unique descent. -/
theorem extension_descent :
    ∃! A : Vertical H →ₗ[ℂ] ℂ,
      ∀ v : (linearPart H).ker, fderiv ℂ (extension H T D ξ) 0 (T.incl v.val) =
        A (tangent H v) := by
  refine ⟨omegaB H (thetaClass H ξ),extension_tangent H T D ξ,?_⟩
  intro A hA
  apply LinearMap.ext
  intro W
  obtain ⟨v,rfl⟩ := tangent_onto H W
  exact (hA v).symm.trans (extension_tangent H T D ξ v)

/-- Independence of the finite sampling and the completion on the closure
of the graph of equivalent representatives. -/
theorem extension_compatible {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (T' : Evaluations P V') (D' : Samples j) (u : V) (u' : V')
    (h : (u,u') ∈ closure {x : V × V' | ∃ v v' : (linearPart H).ker,
      tangent H v = tangent H v' ∧ x = (T.incl v.val,T'.incl v'.val)}) :
    fderiv ℂ (extension H T D ξ) 0 u =
      fderiv ℂ (extension H T' D' ξ) 0 u' := by
  let f := fderiv ℂ (extension H T D ξ) 0
  let g := fderiv ℂ (extension H T' D' ξ) 0
  have hc : IsClosed {x : V × V' | f x.1 = g x.2} :=
    isClosed_eq (f.continuous.comp continuous_fst) (g.continuous.comp continuous_snd)
  refine closure_minimal ?_ hc h
  rintro _ ⟨v,v',he,rfl⟩
  exact (extension_tangent H T D ξ v).trans
    ((congrArg (omegaB H (thetaClass H ξ)) he).trans (extension_tangent H T' D' ξ v').symm)

/-- The form representing a semiharmonic vertical direction is automatically
in the kernel. The embedding uses exactly its two entries. -/
theorem extension_semiharmonic [FiniteDimensional ℂ L]
    (K : CompactReduction P.adjoint) (m : BeltramiRep j)
    (β : forms P.adjoint star) (ψ : forms P.adjoint id)
    (hm : ∀ i z, m.v i z = 0) (hv : Semiharmonic ⟨asField H,K⟩ m β ψ) :
    let v : smoothPairs P := ⟨(β.val,ψ.val),β.property,ψ.property⟩
    v ∈ (linearPart H).ker ∧ fderiv ℂ (extension H T D ξ) 0 (T.incl v) =
      omegaB H (thetaClass H ξ) (verticalRepresentative H K m β ψ hm hv) := by
  let v := (kernelEquiv H).symm (verticalCycle ⟨asField H,K⟩ m β ψ hm hv)
  refine ⟨v.property,?_⟩
  have h := extension_tangent H T D ξ v
  rw [tangent,show kernelEquiv H v = _ from LinearEquiv.apply_symm_apply _ _] at h
  exact h

/-- The differential statement to be applied to the actual Sobolev space.
The quantified directions comprise the entire smooth linearized kernel. -/
def AllDirections [FiniteDimensional ℂ L] : Prop :=
  Differentiable ℂ (extension H T D ξ) ∧
  (∀ S : CurveSolution P, extension H T D ξ (T.incl (increment H S)) =
    phiMu P ξ (Quot.mk _ S)) ∧
  Function.Surjective (tangent H) ∧
  (∀ v : (linearPart H).ker, fderiv ℂ (extension H T D ξ) 0 (T.incl v.val) =
    omegaB H (thetaClass H ξ) (tangent H v)) ∧
  ∀ (K : CompactReduction P.adjoint) (m : BeltramiRep j)
    (β : forms P.adjoint star) (ψ : forms P.adjoint id)
    (hm : ∀ i z, m.v i z = 0) (hv : Semiharmonic ⟨asField H,K⟩ m β ψ),
    let v : smoothPairs P := ⟨(β.val,ψ.val),β.property,ψ.property⟩
    v ∈ (linearPart H).ker ∧ fderiv ℂ (extension H T D ξ) 0 (T.incl v) =
      omegaB H (thetaClass H ξ) (verticalRepresentative H K m β ψ hm hv)

theorem all_directions [FiniteDimensional ℂ L] : AllDirections H T D ξ :=
  ⟨fun v => (extension_hasFDeriv H T D ξ v).differentiableAt,
    extension_solution H T D ξ,tangent_onto H,extension_tangent H T D ξ,
    extension_semiharmonic H T D ξ⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert
end
