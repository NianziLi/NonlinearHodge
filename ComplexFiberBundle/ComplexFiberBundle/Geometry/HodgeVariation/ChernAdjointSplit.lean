import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames

noncomputable section
open scoped ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

/-- Transporting the compact adjoint term conjugates the scalar on the
Higgs coefficient. -/
theorem adjoint_split (hg : ComplexSemisimple H e) (g : G) (σ : Z → Z)
    (D : Z ≃ₛₗ[starRingEnd ℂ] Z)
    (h : ∀ v, D v = adjointAt H e g (σ (adjointAt H e g⁻¹ v)))
    (a : ℂ) (q : Z) :
    let x := adjointAt H e g⁻¹ (a • q)
    adjointAt H e g (x + σ x) = a • q + conj a • D q := by
  dsimp only
  rw [map_add, ← h, D.map_smulₛₗ, ← ContinuousLinearMap.comp_apply,
    ← hg.adjoint_product, mul_inv_cancel, hg.adjoint_unit, ContinuousLinearMap.id_apply]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
