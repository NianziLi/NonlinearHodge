import ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L}

omit [FiniteDimensional ℂ L] in
theorem dbar_zero_unique {z : ℂ} {d : L} (h : DbarAt (fun _ => (0 : L)) z d) :
    d = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ d).mp
  intro l
  obtain ⟨D,hD,he⟩ := h l
  have hz : D = 0 := hD.unique (hasFDerivAt_const (𝕜 := ℝ) (l 0) z)
  rw [hz] at he
  change 0 = Complex.I * (0 - 2 * l d) at he
  exact (mul_eq_zero.mp (sub_eq_zero.mp
    ((mul_eq_zero.mp he.symm).resolve_left Complex.I_ne_zero)).symm).resolve_left two_ne_zero

/-- The vertical part of the semiharmonic representatives of the paper
maps to the normalized deformation complex, without rescaling ψ or β. -/
def verticalCycle (P : HiggsData J) (m : BeltramiRep j)
    (β : forms J star) (ψ : forms J id) (hm : ∀ i z, m.v i z = 0)
    (hs : Semiharmonic P m β ψ) : cycles P.H := by
  refine ⟨(β.val,ψ.val),β.property,ψ.property,?_⟩
  intro i z hz
  obtain ⟨d,hd,hψ⟩ := hs.closed i z hz
  have hd₀ : DbarAt (fun _ => (0 : L)) z (P.dag i z d) := by
    simpa only [ChernAt,beltramiHiggs,hm,zero_smul,map_zero] using hd
  have he : d = 0 := (P.dag i z).injective ((dbar_zero_unique hd₀).trans
    (map_zero (P.dag i z)).symm)
  rw [he,add_zero,higgsPart,smul_lie] at hψ
  exact hψ

variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {C : GroupFrame G L n}
  {Q : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y}
  (H : FixedPair Q) (K : CompactReduction Q.adjoint)
  (m : BeltramiRep j) (β : forms Q.adjoint star) (ψ : forms Q.adjoint id)
  (hm : ∀ i z, m.v i z = 0)
  (hs : Semiharmonic ⟨asField H,K⟩ m β ψ)

def verticalRepresentative : Vertical H :=
  (gauges (asField H)).mkQ (verticalCycle ⟨asField H,K⟩ m β ψ hm hs)

theorem vertical_pairing [T2Space X] [CompactSpace X]
    (ξ : RealTangent j) :
    let V := verticalRepresentative H K m β ψ hm hs
    omegaB H (thetaClass H ξ) V = (1/2 : ℂ) * functional ξ (QuadraticInvariant.mixed H V) ∧
    ∀ i z, (QuadraticInvariant.mixed H V).val i z =
      killingForm ℂ L (ψ.val i z) (H.phi i z) := by
  exact ⟨by rw [(hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H).1,differential_eq],
    mixed_mk (verticalCycle ⟨asField H,K⟩ m β ψ hm hs)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
