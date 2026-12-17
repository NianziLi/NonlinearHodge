import ComplexFiberBundle.Geometry.WeilCriterion.WeilAdjointRep
import ComplexFiberBundle.Geometry.WeilCriterion.AdjointCharacterForms
import ComplexFiberBundle.Geometry.WeilCriterion.WeilCompactRetraction

noncomputable section
open Set Function Topology TopologicalSpace ContinuousMonoidHom
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.HolomorphicTau
open ComplexFiberBundle.Algebra.LieAlgebras
namespace ComplexFiberBundle.Geometry.WeilCriterion
open CentralProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local notation "IC" => 𝓘(ℂ,ℂ)
local notation "IG(" G ")" => 𝓘(ℂ, ComplexManifold.model G)
local instance scalarCharacter {Γ : Type} [Group Γ] : Module (MonoidAlgebra ℂ Γ) ℂ :=
  characterCoefficientModule
local instance scalarTowerForWeilDetectedForms {Γ : Type} [Group Γ] : IsScalarTower ℂ (MonoidAlgebra ℂ Γ) ℂ := characterCoefficientTower

variable {G B Total : ComplexManifold} [Group G.carrier] [LieGroup IG(G) ⊤ G.carrier]
    [ConnectedSpace G.carrier] [ChartedSpace ℂ B.carrier]
    {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Module (MonoidAlgebra ℂ G.carrier) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P]
    {O : ι → Opens B.carrier} {g : ι → ι → B.carrier → G.carrier}
    {J : ι → ι → B.carrier → ℂ →L[ℂ] ℂ} {shift : ι → ι → B.carrier → ℂ → P}
    (bundle : PrincipalGeometry Total B G) (frames : bundle.FormCoordinates O g J shift)
    (e : Remak.CurveFrames O J)
    (gHol : ∀ i j, MDifferentiableOn IC IG(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames e)
    (adj : Remak.Bundle O G.model)
    (hadj : ∀ i j s, s ∈ O i → s ∈ O j → adj.T i j s = PrincipalGeometry.adjointTangent G (g i j s))

include gHol law hadj in
/-- Apply compact averaging to the true adjoint representation together
with the character differentials. No semisimplicity of a coefficient
module or choice of an equivariant inverse is required. -/
theorem forms_iff_detected (red : IsReductiveComplexGroup G)
    {r : ℕ} (χ : Fin r → (G.carrier →ₜ* ℂˣ))
    (hχ : ∀ i, MDifferentiable IG(G) IC (fun x => (χ i x : ℂ)))
    (sep : ∀ X : G.model, adjointDifferential G X = 0 →
      (∀ i, characterDifferential (χ i).toMonoidHom X = 0) → X = 0) :
    Nonempty (ConnectionForms O g J shift) ↔ Nonempty (Remak.Forms e adj) ∧
      ∀ l, Nonempty (ConnectionForms O g J (fun i j s v =>
        characterDifferentialInForms bundle frames (χ l).toMonoidHom (hχ l) (shift i j s v))) := by
  obtain ⟨ρ,hρ,hol,dequiv⟩ := actualAdjoint G
  let d := fun i => (characterDifferential (χ i).toMonoidHom).toLinearMap
  let a := (adjointDifferential G).toLinearMap.prod (LinearMap.pi d)
  have ha : Injective a := by
    apply (injective_iff_map_eq_zero a).mpr
    intro X hx
    apply sep X (congrArg Prod.fst hx)
    exact fun i => congrFun (congrArg Prod.snd hx) i
  have hi : Intertwines (sourceRep G ρ hol) (targetRep G ρ hol r) a := by
    intro h u
    change (adjointDifferential G (ρ h u),fun j => d j (ρ h u)) =
      (((ρ h).comp (adjointDifferential G u)).comp (ρ h⁻¹), fun j => d j u)
    rw [hρ,hρ]
    exact Prod.ext (dequiv h u) (funext fun j =>
      characterDifferential_adjointTangent bundle (χ j).toMonoidHom (hχ j) h u)
  obtain ⟨q,left,eqv⟩ := Associated.retract_of_reductive red _ _ a hi ha
  let R := frames.lieFrame.symm.toLinearEquiv.toLinearMap.comp q
  refine forms_iff_adjoint_characters bundle frames e gHol law ρ hρ hol adj hadj dequiv
    (fun l => characterDifferentialInForms bundle frames (χ l).toMonoidHom (hχ l)) R ?_ ?_
  · intro v
    change frames.lieFrame.symm (q (a (frames.lieFrame v))) = v
    rw [left,ContinuousLinearEquiv.symm_apply_apply]
  · intro h b v
    apply frames.lieFrame.injective
    rw [frames.adjoint,←hρ,←hρ]
    change frames.lieFrame (frames.lieFrame.symm (q ((targetRep G ρ hol r).act h (b,v)))) =
      ρ h (frames.lieFrame (frames.lieFrame.symm (q (b,v))))
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact eqv h (b,v)

end ComplexFiberBundle.Geometry.WeilCriterion
end
