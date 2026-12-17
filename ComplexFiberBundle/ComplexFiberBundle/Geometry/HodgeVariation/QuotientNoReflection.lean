import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalStabilizerAction
noncomputable section

open Complex LieAlgebra Set Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
  {A : ι → ℂ → Module.End ℂ L}


open SignedFiber LinearizedHodge
variable [T2Space X] [CompactSpace X] (M : HitchinConnection P D)


open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

/-- The action on the tangent quotient is a change of adjoint frames.
It suffices to read one representative of each class. -/
def ReadsTangent {U : Type*} [AddCommGroup U] [Module ℂ U]
    (d : U ≃ₗ[ℂ] SemiharmonicTangent M) (g : Module.End ℂ U)
    (hA : MetricStabilizer P A) : Prop :=
  ∀ x, ∃ v : semiharmonicTriples P, d x = tangentClass M v ∧
    d (g x) = tangentClass M (hA.act v)

/-- No splitting of the Beltrami projection and no equivariant
choice of representatives are needed for this quotient criterion. -/
theorem quotient_no_reflection {U : Type*} [AddCommGroup U] [Module ℂ U]
    (e : U ≃ₗ[ℂ] SemiharmonicTangent M) (g : Module.End ℂ U)
    (hperiod : ∃ n : ℕ, 0 < n ∧ ∀ x, g^[n] x = x)
    (hA : MetricStabilizer P A) (hc : ReadsTangent M e g hA) :
    (∀ x, tangentProjection M (e (g x)) = tangentProjection M (e x)) ∧
    ∀ x, g x - x ≠ 0 → ∃ y, g y - y ∉ Submodule.span ℂ {g x - x} := by
  let f := (e.toLinearMap.comp g).comp e.symm.toLinearMap
  have eq (x : U) : f (e x) = e (g x) := by
    change e (g (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have ha (u : semiharmonicTriples P) :
      f (tangentClass M u) = tangentClass M (hA.act u) := by
    obtain ⟨x,hx⟩ := e.surjective (tangentClass M u)
    obtain ⟨v,hv,hg⟩ := hc x
    rw [← hx,eq,hg]
    exact Subtype.ext (hA.joint_eq v u (congrArg Subtype.val (hv.symm.trans hx)))
  have hp (x : SemiharmonicTangent M) :
      tangentProjection M (f x) = tangentProjection M x := by
    obtain ⟨u,rfl⟩ := tangentClass_surjective M x
    rw [ha]
    rfl
  refine ⟨fun x => by rw [← eq,hp],?_⟩
  have hf : ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] x = x := by
    obtain ⟨n,hn,h⟩ := hperiod
    refine ⟨n,hn,fun x => ?_⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    have se : Function.Semiconj e g f := fun t => (eq t).symm
    rw [← se.iterate_right n y,h]
  have hm (w : V P) :
      VerticalReading P (fun i z => A i z) w.val (verticalAction M f hp w).val := by
    let u := representative ((semiharmonic_at_zero P _ _).mpr (harmonic_pair w))
    have hw := vertical_coordinates M (verticalAction M f hp w) (hA.act u)
      ((ha u).symm.trans (vertical_action_eq M f hp w)) rfl
    rw [← hw]
    refine ⟨0,?_⟩
    intro i z hz
    change DbarAt (fun _ => (0 : L)) z
      (A i z (w.val.1 i z) - A i z (w.val.1 i z)) ∧
      A i z (w.val.2 i z) - A i z (w.val.2 i z) = ⁅higgsPart P i z,(0 : L)⁆
    rw [sub_self,sub_self,lie_zero]
    exact ⟨DbarAt.zero z,rfl⟩
  intro x hx
  have h' := no_reflection M f hf hp (verticalAction M f hp)
    (vertical_action_eq M f hp) (verticalForm P) (vertical_injective P)
    (vertical_alternating P)
    (fun u v => vertical_preserved P (fun i z => A i z) hA.pair (hm u) (hm v)) (e x)
  rw [eq,← map_sub] at h'
  obtain ⟨y,hy⟩ := h' (fun h => hx (e.injective (h.trans (map_zero e).symm)))
  obtain ⟨y,rfl⟩ := e.surjective y
  refine ⟨y,fun hh => hy ?_⟩
  obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp hh
  exact Submodule.mem_span_singleton.mpr ⟨c,by rw [eq,← map_sub,← map_smul,hc']⟩

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
