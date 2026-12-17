import ComplexFiberBundle.Geometry.Suspension.SubgroupSuspension
import ComplexFiberBundle.Topology.Coverings.HolomorphicCoverAtlas

/-! # The finite holomorphic cover and restricted suspensions in §5.22 -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
variable (preserve : ∀ (g : Γ) (e : E), p (g • e) = p e)
variable (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
variable (H : Subgroup Γ) [H.FiniteIndex]
local notation "J(" X ")" => 𝓘(ℂ,ComplexManifold.model X)

section Base

variable (onto : Function.Surjective p)
variable (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)

/-- The intermediate complex base with its genuine quotient topology. -/
def subgroupBaseManifold : ComplexManifold.{u} :=
  liftedComplexManifold (S := S) (subgroupProjection_isCoveringMap H p preserve cover onto free transitive)
    (fun s => by
      have := subgroupProjection_finiteFiber H p preserve cover onto free transitive s
      infer_instance)

theorem subgroupBase_localDiffeomorph :
    let B := subgroupBaseManifold cover preserve free H onto transitive
    IsLocalDiffeomorph J(B) J(S) ⊤ (show B.carrier → S.carrier from subgroupProjection H p preserve) :=
  liftedComplexManifold_localDiffeomorph (S := S)
    (subgroupProjection_isCoveringMap H p preserve cover onto free transitive)
    (fun s => by
      have := subgroupProjection_finiteFiber H p preserve cover onto free transitive s
      infer_instance)


/-- The intermediate covering over a compact base is compact. -/
theorem subgroupBase_compactSpace [CompactSpace S.carrier] :
    CompactSpace (subgroupBaseManifold cover preserve free H onto transitive).carrier :=
  finiteCover_compactSpace (S := S)
    (subgroupProjection_isCoveringMap H p preserve cover onto free transitive)
    (subgroupProjection_finiteFiber H p preserve cover onto free transitive)

end Base

section Total

variable {X : ComplexManifold.{u}} {Y : Type u} [TopologicalSpace Y] [MulAction Γ Y]
  [ContinuousConstSMul Γ Y] (identify : Total Γ E Y ≃ₜ X.carrier)

/-- The actual map from the restricted suspension to the original total space. -/
def subgroupTotalProjection : Total H E Y → X.carrier :=
  identify ∘ restrictOrbits H

omit [H.FiniteIndex] in
theorem subgroupTotalProjection_isCoveringMap
    (q : E → S.carrier) (c : IsCoveringMap q)
    (inv : ∀ (g : Γ) (e : E), q (g • e) = q e)
    (fr : ∀ (e : E) (g h : Γ), g • e = h • e → g = h) :
    IsCoveringMap (subgroupTotalProjection H identify) :=
  isCoveringMap_comp_homeomorph
    (restrictSuspension_isCoveringMap H q c inv fr) identify

omit [ContinuousConstSMul Γ E] [ContinuousConstSMul Γ Y] in
theorem subgroupTotalProjection_finiteFiber
    (fr : ∀ (e : E) (g h : Γ), g • e = h • e → g = h) (x : X.carrier) :
    Finite (subgroupTotalProjection H identify ⁻¹' {x}) := by
  obtain ⟨q,rfl⟩ := identify.surjective x
  have eq : subgroupTotalProjection H identify ⁻¹' {identify q} = restrictOrbits H ⁻¹' {q} := by
    ext z
    change identify (restrictOrbits H z) = identify q ↔ restrictOrbits H z = q
    exact identify.injective.eq_iff
  rw [eq]
  induction q using Quotient.inductionOn with
  | _ z =>
    exact restrictOrbits_finiteFiber H z (fun g h e => fr z.1 g h (congrArg Prod.fst e))

/-- The restricted suspension equipped with the complex structure pulled
back from the original Higgs total space. -/
def subgroupTotalManifold : ComplexManifold.{u} :=
  liftedComplexManifold (S := X) (subgroupTotalProjection_isCoveringMap H identify p cover preserve free)
    (fun x => by
      have := subgroupTotalProjection_finiteFiber H identify free x
      infer_instance)

theorem subgroupTotal_localDiffeomorph :
    let U := subgroupTotalManifold cover preserve free H identify
    IsLocalDiffeomorph J(U) J(X) ⊤ (show U.carrier → X.carrier from subgroupTotalProjection H identify) :=
  liftedComplexManifold_localDiffeomorph (S := X)
    (subgroupTotalProjection_isCoveringMap H identify p cover preserve free)
    (fun x => by
      have := subgroupTotalProjection_finiteFiber H identify free x
      infer_instance)

end Total

end NonlinearHodge.PaperGeometry.Suspension
