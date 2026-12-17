import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicVerticalKernel
noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}


section Linear
variable {E U W : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

private theorem periodic_displacement (g : E →ₗ[ℂ] E)
    (hg : ∃ n : ℕ, 0 < n ∧ ∀ x, g^[n] x = x)
    (x : E) (hd : g (g x - x) = g x - x) : g x - x = 0 := by
  have h (n : ℕ) : g^[n] x = x + n • (g x - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,map_add,map_nsmul,hd,add_smul,one_smul]
      abel
  obtain ⟨n,hn,he⟩ := hg
  have h₀ : n • (g x - x) = 0 := by
    have e := (h n).symm.trans (he x)
    exact add_left_cancel (e.trans (add_zero x).symm)
  have h₁ : (n : ℂ) • (g x - x) = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using h₀
  exact (smul_eq_zero.mp h₁).resolve_left (by exact_mod_cast hn.ne')

/-- An alternating form with arbitrary vector-valued coefficients
suffices. The displacement line would be fixed by invariance and
nondegeneracy, which gives a translation ruled out by finite order. -/
theorem periodic_symplectic (g : E →ₗ[ℂ] E)
    (hg : ∃ n : ℕ, 0 < n ∧ ∀ x, g^[n] x = x)
    (j : U →ₗ[ℂ] E) (hj : Function.Injective j)
    (hsub : ∀ x, ∃ u, j u = g x - x)
    (ρ : U →ₗ[ℂ] U) (hρ : ∀ v, g (j v) = j (ρ v))
    (Ω : U →ₗ[ℂ] U →ₗ[ℂ] W) (hΩ : Function.Injective Ω)
    (halt : ∀ v, Ω v v = 0) (hinv : ∀ v w, Ω (ρ v) (ρ w) = Ω v w) :
    ∀ x, g x - x ≠ 0 → ∃ y, g y - y ∉ Submodule.span ℂ {g x - x} := by
  intro x hx
  by_contra! hs
  obtain ⟨w,hw⟩ := hsub x
  have h (u : U) : ∃ c : ℂ, ρ u = u + c • w := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hs (j u))
    rw [← hw,hρ] at hc
    refine ⟨c,hj ?_⟩
    rw [map_add,map_smul,hc]
    abel
  have ho : Ω (ρ w) w = 0 := by
    obtain ⟨c,hc⟩ := h w
    rw [hc,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,halt,smul_zero,zero_add]
  have he : ρ w = w := by
    apply hΩ
    apply LinearMap.ext
    intro u
    obtain ⟨c,hc⟩ := h u
    have hi := hinv w u
    rwa [hc,map_add,map_smul,ho,smul_zero,add_zero] at hi
  apply hx
  apply periodic_displacement g hg
  rw [← hw,hρ,he]

end Linear

variable [T2Space X] [CompactSpace X]

/-- Finite stabilizers acting over the base cannot act by a complex
reflection on the joint tangent if their vertical action preserves
the alternating pairing. -/
theorem no_reflection (M : HitchinConnection P D)
    (g : SemiharmonicTangent M →ₗ[ℂ] SemiharmonicTangent M)
    (hg : ∃ n : ℕ, 0 < n ∧ ∀ x, g^[n] x = x)
    (hproj : ∀ x, tangentProjection M (g x) = tangentProjection M x)
    (ρ : V P →ₗ[ℂ] V P)
    (hρ : ∀ v, g (intoKernel M v).val = (intoKernel M (ρ v)).val)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Ω : V P →ₗ[ℂ] V P →ₗ[ℂ] W) (hΩ : Function.Injective Ω)
    (halt : ∀ v, Ω v v = 0) (hinv : ∀ v w, Ω (ρ v) (ρ w) = Ω v w) :
    ∀ x, g x - x ≠ 0 → ∃ y, g y - y ∉ Submodule.span ℂ {g x - x} := by
  let j := (LinearMap.ker (tangentProjection M)).subtype.comp (intoKernel M).toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp (intoKernel M).injective
  refine periodic_symplectic g hg j hj ?_ ρ hρ Ω hΩ halt hinv
  intro x
  have h : g x - x ∈ LinearMap.ker (tangentProjection M) := by
    rw [LinearMap.mem_ker,map_sub,hproj,sub_self]
  let a := (⟨g x - x,h⟩ : LinearMap.ker (tangentProjection M))
  exact ⟨(intoKernel M).symm a,congrArg Subtype.val ((intoKernel M).apply_symm_apply a)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
end
