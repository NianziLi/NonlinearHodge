import ComplexFiberBundle.Geometry.HodgeVariation.QuotientNoReflection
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

abbrev JointArray (ι L : Type*) := (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)

/-- Actual differential in holomorphic frames, before any gauge correction. -/
def FrameChange (j : CurveAtlas X ι) (A : ι → ℂ → Module.End ℂ L)
    (u v : JointArray ι L) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    v.1 i z = u.1 i z ∧ v.2.1 i z = A i z (u.2.1 i z) ∧ v.2.2 i z = A i z (u.2.2 i z)

theorem transformed_cycle (hA : MetricStabilizer P A)
    (u v : jointCycles P) (h : FrameChange j A u.val v.val)
    (b : semiharmonicTriples P)
    (hb : (jointGauges P).mkQ u = jointClass P b) :
    (jointGauges P).mkQ v = jointClass P (hA.act b) := by
  change (jointGauges P).mkQ u = (jointGauges P).mkQ (fromSemiharmonic P b) at hb
  change (jointGauges P).mkQ v = (jointGauges P).mkQ (fromSemiharmonic P (hA.act b))
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ] at hb ⊢
  obtain ⟨V,s,hs⟩ := hb
  refine ⟨V,hA.actForm s,?_⟩
  intro i z hz
  obtain ⟨hm,hb,hq⟩ := hs i z hz
  obtain ⟨h₀,h₁,h₂⟩ := h i z hz
  refine ⟨?_,?_,?_⟩
  · change ScalarBar _ _ (v.val.1 i z - b.val.1 i z)
    rw [h₀]
    exact hm
  · have ht := hA.on_dbar i z hz hb
    change DbarAt _ _ ((v.val.2.1 i z - A i z (b.val.2.1.val i z)) - _)
    rw [h₁,← map_sub (A i z)]
    rw [map_sub,hA.bracket i z hz,hA.fixed_adj i z hz,map_smul,hA.fixed i z hz] at ht
    exact ht
  · have ht := hA.on_fixed_chern i z hz (V.v i) hq
    change ChernAt _ _ _ _ ((v.val.2.2 i z - A i z (b.val.2.2.val i z)) - _)
    rw [h₂,← map_sub (A i z)]
    rw [map_sub,hA.higgs i z hz] at ht
    exact ht

variable {U E : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : HitchinConnection P D) (d : U ≃ₗ[ℂ] SemiharmonicTangent M)
  (σ : U → E) (r : E →ₗ[ℂ] JointArray ι L)

/-- The class of the differential of the given slice. Its actual
differential need only be a cycle, not a semiharmonic representative. -/
def SliceDifferential : Prop :=
  ∀ x, ∃ u : jointCycles P, u.val = r (fderiv ℝ σ 0 x) ∧
    (jointGauges P).mkQ u = sliceCoordinates M (d x)

/-- Differentiate the equivariant germ. Read the transformed ordinary
tangent cycle and then pass to the semiharmonic quotient. -/
theorem reads_equivariant_germ (hσ : DifferentiableAt ℝ σ 0)
    (hd : SliceDifferential M d σ r) {g : U → U} (hg : DifferentiableAt ℂ g 0)
    (h₀ : g 0 = 0) {a : E → E} (ha : DifferentiableAt ℝ a (σ 0))
    (he : σ ∘ g =ᶠ[𝓝 0] a ∘ σ)
    (hA : MetricStabilizer P A)
    (hF : ∀ x, FrameChange j A (r (fderiv ℝ σ 0 x))
      (r (fderiv ℝ a (σ 0) (fderiv ℝ σ 0 x)))) :
    ReadsTangent M d (fderiv ℂ g 0).toLinearMap hA := by
  have hp : DifferentiableAt ℝ σ (g 0) := by rw [h₀]; exact hσ
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 hp (hg.restrictScalars ℝ),fderiv_comp 0 ha hσ,
    h₀,(hg.hasFDerivAt.restrictScalars ℝ).fderiv] at h
  have heq (x : U) :
      fderiv ℝ σ 0 (fderiv ℂ g 0 x) = fderiv ℝ a (σ 0) (fderiv ℝ σ 0 x) :=
    congrArg (fun T : U →L[ℝ] E => T x) h
  intro x
  obtain ⟨b,hb⟩ := tangentClass_surjective M (d x)
  obtain ⟨u,hu,h₁⟩ := hd x
  obtain ⟨v,hv,h₂⟩ := hd (fderiv ℂ g 0 x)
  have hf : FrameChange j A u.val v.val := by
    rw [hu,hv,heq]
    exact hF x
  refine ⟨b,hb.symm,?_⟩
  apply sliceCoordinates_injective
  rw [← hb,sliceCoordinates_class] at h₁
  exact h₂.symm.trans (transformed_cycle hA u v hf b h₁)

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
