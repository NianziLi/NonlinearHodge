import ComplexFiberBundle.Geometry.WeilCriterion.WeilAdjointRep

noncomputable section
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
namespace ComplexFiberBundle.Geometry.WeilCriterion
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (G : ComplexManifold) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

private def adjointLinear : G.carrier →* Module.End ℂ G.model where
  toFun g := (PrincipalGeometry.adjointTangent G g).toLinearMap
  map_one' := by
    obtain ⟨ρ,hρ,_⟩ := CentralProduct.actualAdjoint G
    rw [←hρ,map_one]
    rfl
  map_mul' g h := by
    obtain ⟨ρ,hρ,_⟩ := CentralProduct.actualAdjoint G
    simp only [←hρ,map_mul]
    rfl

private def adjointAlgebra : MonoidAlgebra ℂ G.carrier →ₐ[ℂ] Module.End ℂ G.model :=
  MonoidAlgebra.lift ℂ _ _ (adjointLinear G)

/-- The coefficient module of principal forms in actual identity tangent coordinates. -/
abbrev adjointModule : Module (MonoidAlgebra ℂ G.carrier) G.model where
  smul a v := adjointAlgebra G a v
  one_smul v := by change adjointAlgebra G 1 v = v; rw [map_one]; rfl
  mul_smul a b v := by change adjointAlgebra G (a*b) v = _; rw [map_mul]; rfl
  smul_zero a := map_zero (adjointAlgebra G a)
  smul_add a v w := map_add (adjointAlgebra G a) v w
  zero_smul v := by change adjointAlgebra G 0 v = 0; rw [map_zero]; rfl
  add_smul a b v := by change adjointAlgebra G (a+b) v = _; rw [map_add]; rfl

local instance installedAdjoint : Module (MonoidAlgebra ℂ G.carrier) G.model := adjointModule G

theorem adjointTower : IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) G.model :=
  IsScalarTower.of_algebraMap_smul fun r v => by
    change adjointAlgebra G (algebraMap ℂ (MonoidAlgebra ℂ G.carrier) r) v = r • v
    rw [AlgHom.commutes]
    rfl

theorem adjoint_action (g : G.carrier) (v : G.model) :
    MonoidAlgebra.of ℂ G.carrier g • v = PrincipalGeometry.adjointTangent G g v := by
  change adjointAlgebra G (MonoidAlgebra.of ℂ G.carrier g) v = _
  rw [adjointAlgebra,MonoidAlgebra.lift_of]
  rfl

end ComplexFiberBundle.Geometry.WeilCriterion
end
