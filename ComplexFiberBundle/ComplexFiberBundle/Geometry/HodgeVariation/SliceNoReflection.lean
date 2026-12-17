import ComplexFiberBundle.Geometry.HodgeVariation.VerticalGaugeReading
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointMoment

noncomputable section

open Complex LieAlgebra Filter Set
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open LinearizedHodge
open RotateSemiharmonicLift.HiggsData

variable [CompactSpace X] [T2Space X] (M : HitchinConnection P D)
  {U : Type*} [AddCommGroup U] [Module ℂ U]


/-- On a normalized parameter space for the principal slice, a periodic
linear stabilizer fixing Beltrami coefficients and acting by a change
of adjoint frame modulo infinitesimal gauge fixes the curve tangent
and has no complex reflections. -/
theorem slice_no_reflection (e : U ≃ₗ[ℂ] SemiharmonicTangent M)
    (β : U →ₗ[ℂ] semiharmonicTriples P)
    (b : BaseTangent j →ₗ[ℂ] baseForms j)
    (he : ∀ x, e x = tangentClass M (β x))
    (hn : ∀ x, (β x).val.1 = (b (tangentProjection M (e x))).val)
    (g : Module.End ℂ U)
    (hperiod : ∃ n : ℕ, 0 < n ∧ ∀ x, g^[n] x = x)
    (hb : ∀ x, (β (g x)).val.1 = (β x).val.1)
    (R : ι → ℂ → L ≃ₗ[ℂ] L)
    (hR : ∀ i z, z ∈ (j.e i).target → ∀ u v, R i z ⁅u,v⁆ = ⁅R i z u,R i z v⁆)
    (hr : ∀ x, (β x).val.1 = 0 →
      VerticalReading P (fun i z => R i z) (coefficients (β x)) (coefficients (β (g x)))) :
    (∀ x, tangentProjection M (e (g x)) = tangentProjection M (e x)) ∧
    ∀ x, g x - x ≠ 0 → ∃ y, g y - y ∉ Submodule.span ℂ {g x - x} := by
  let f := (e.toLinearMap.comp g).comp e.symm.toLinearMap
  have eq (x : U) : f (e x) = e (g x) := by
    change e (g (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  let d := fun x => β (e.symm x)
  have ed (x : U) : d (e x) = β x := by simp [d]
  have hd (x) : tangentClass M (d x) = x := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [ed,← he]
  have hz (x) (h : tangentProjection M x = 0) : (d x).val.1 = 0 := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [ed,hn,h,map_zero]
    rfl
  have hc (x) : (d (f x)).val.1 = (d x).val.1 := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [eq,ed,ed,hb]
  constructor
  · intro x
    rw [← eq,projection_fixed M f d hd hc]
  have hf : ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] x = x := by
    obtain ⟨n,hn',h⟩ := hperiod
    refine ⟨n,hn',fun x => ?_⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    have se : Function.Semiconj e g f := fun t => (eq t).symm
    rw [← se.iterate_right n y,h]
  have hm (x) (h : (d x).val.1 = 0) :
      VerticalReading P (fun i z => R i z) (coefficients (d x)) (coefficients (d (f x))) := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [ed] at h
    rw [eq,ed,ed]
    exact hr y h
  intro x hx
  have h' := tangent_no_reflection (fun i z => R i z) M f hf d hd hz hc
    (fun i z h => GaugeIso.automorphism_pair M (R i z) (hR i z h)) hm (e x)
  rw [eq,← map_sub] at h'
  obtain ⟨y,hy⟩ := h' (fun h => hx (e.injective (h.trans (map_zero e).symm)))
  obtain ⟨y,rfl⟩ := e.surjective y
  refine ⟨y,fun hh => hy ?_⟩
  obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp hh
  exact Submodule.mem_span_singleton.mpr ⟨c,by rw [eq,← map_sub,← map_smul,hc']⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
end
