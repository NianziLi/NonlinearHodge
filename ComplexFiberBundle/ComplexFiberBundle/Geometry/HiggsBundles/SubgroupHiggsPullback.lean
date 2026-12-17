import ComplexFiberBundle.Algebra.LieGroups.HolomorphicSubgroupCover
import ComplexFiberBundle.Geometry.HiggsBundles.HiggsPullback

/-! # The pullback Higgs bundles on the intermediate suspension cover -/

noncomputable section
open Set Filter
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
variable (preserve : ∀ (g : Γ) (e : E), p (g • e) = p e)
variable (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
variable (H : Subgroup Γ) [H.FiniteIndex]
variable (onto : Function.Surjective p)
variable (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)
local notation "J(" X ")" => 𝓘(ℂ,ComplexManifold.model X)

private theorem holomorphic_of_comp_biholomorph {U V W : ComplexManifold.{u}} {a : V.carrier → W.carrier}
    (loc : IsLocalDiffeomorph J(V) J(W) ⊤ a) (f : U.carrier → V.carrier)
    (hf : Continuous f) (hc : MDifferentiable J(U) J(W) (a ∘ f)) :
    MDifferentiable J(U) J(V) f := by
  intro x
  have h := (loc (f x)).mdifferentiableAt_localInverse (by simp)
  apply (h.comp x (hc x)).congr_of_eventuallyEq
  have germ := (loc (f x)).localInverse_eventuallyEq_left.comp_tendsto (hf.continuousAt (x := x))
  exact germ.symm

section Object

variable {Y : Type u} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y] [Nonempty Y]
variable (X : HiggsMorphisms.Object S) (identify : Total Γ E Y ≃ₜ X.total.carrier)
variable (isOver : ∀ e y, X.projection (identify (Quotient.mk (MulAction.orbitRel Γ (E × Y)) (e,y))) = p e)

/-- The projection of the restricted suspension over the intermediate base. -/
def subgroupBaseOfTotal : Total H E Y → Quotient (MulAction.orbitRel H E) :=
  Quotient.map' Prod.fst fun _ _ h => by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,congrArg Prod.fst hg⟩

omit [TopologicalSpace E] [ContinuousConstSMul Γ E] [H.FiniteIndex] [TopologicalSpace Y] [ContinuousConstSMul Γ Y] in
theorem subgroupBaseOfTotal_surjective : Function.Surjective (subgroupBaseOfTotal (E := E) (Y := Y) H) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ e => exact ⟨Quotient.mk _ (e,Classical.arbitrary Y),rfl⟩

omit [ContinuousConstSMul Γ E] [H.FiniteIndex] [ContinuousConstSMul Γ Y] [Nonempty Y] in
theorem subgroupBaseOfTotal_continuous : Continuous (subgroupBaseOfTotal (E := E) (Y := Y) H) :=
  (continuous_quot_mk.comp continuous_fst).quotient_lift _

omit [ContinuousConstSMul Γ E] [H.FiniteIndex] [ContinuousConstSMul Γ Y] [Nonempty Y] in
theorem subgroupProjections_commute (isOver : ∀ e y,
    X.projection (identify (Quotient.mk (MulAction.orbitRel Γ (E × Y)) (e,y))) = p e) :
    X.projection ∘ subgroupTotalProjection H identify =
      subgroupProjection H p preserve ∘ subgroupBaseOfTotal (E := E) (Y := Y) H := by
  funext z
  induction z using Quotient.inductionOn with
  | _ q => exact isOver q.1 q.2

/-- The restricted suspension projection is holomorphic for the two
covering atlases. -/
def subgroupHolomorphicProjection
    (isOver : ∀ e y, X.projection (identify (Quotient.mk (MulAction.orbitRel Γ (E × Y)) (e,y))) = p e) :
    ComplexManifold.HolomorphicMap (subgroupTotalManifold cover preserve free H identify)
      (subgroupBaseManifold cover preserve free H onto transitive) := by
  let B := subgroupBaseManifold cover preserve free H onto transitive
  let M := subgroupTotalManifold cover preserve free H identify
  let b : B.carrier → S.carrier := subgroupProjection H p preserve
  let q : M.carrier → X.total.carrier := subgroupTotalProjection H identify
  let g : M.carrier → B.carrier := subgroupBaseOfTotal (E := E) (Y := Y) H
  have hb : IsLocalDiffeomorph J(B) J(S) ⊤ b :=
    subgroupBase_localDiffeomorph cover preserve free H onto transitive
  have hq : IsLocalDiffeomorph J(M) J(X.total) ⊤ q :=
    subgroupTotal_localDiffeomorph cover preserve free H identify
  have e : b ∘ g = X.projection ∘ q :=
    (subgroupProjections_commute preserve H X identify isOver).symm
  have h : MDifferentiable J(M) J(S) (b ∘ g) := by
    rw [e]
    exact X.projection.holomorphic.comp (hq.mdifferentiable (by simp))
  exact ⟨g,holomorphic_of_comp_biholomorph hb g (subgroupBaseOfTotal_continuous H) h⟩

/-- The nonlinear Higgs pullback on the actual restricted suspension. -/
def subgroupHiggs :
    HiggsMorphisms.Object (subgroupBaseManifold cover preserve free H onto transitive) :=
  HiggsMorphisms.pullbackCover X (subgroupTotalManifold cover preserve free H identify)
    (subgroupProjection H p preserve) (subgroupTotalProjection H identify)
    (subgroupHolomorphicProjection cover preserve free H onto transitive X identify isOver)
    (subgroupBase_localDiffeomorph cover preserve free H onto transitive)
    (subgroupTotal_localDiffeomorph cover preserve free H identify)
    (congrFun (subgroupProjections_commute preserve H X identify isOver))
    (subgroupBaseOfTotal_surjective H)

end Object

private theorem localDiffeomorph_one {U V : ComplexManifold.{u}} {φ : U.carrier → V.carrier}
    (h : IsLocalDiffeomorph J(U) J(V) ⊤ φ) : IsLocalDiffeomorph J(U) J(V) 1 φ := by
  intro x
  obtain ⟨e,hx,he⟩ := h x
  exact ⟨{ e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := e.contMDiffOn_toFun.of_le le_top
      contMDiffOn_invFun := e.contMDiffOn_invFun.of_le le_top },hx,he⟩

section Comparison

variable {Y Z : Type u} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y] [Nonempty Y]
  [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z] [Nonempty Z]
variable (X₁ X₂ : HiggsMorphisms.Object S)
variable (i₁ : Total Γ E Y ≃ₜ X₁.total.carrier) (i₂ : Total Γ E Z ≃ₜ X₂.total.carrier)
variable (over₁ : ∀ e y, X₁.projection (i₁ (Quotient.mk (MulAction.orbitRel Γ (E × Y)) (e,y))) = p e)
variable (over₂ : ∀ e z, X₂.projection (i₂ (Quotient.mk (MulAction.orbitRel Γ (E × Z)) (e,z))) = p e)

/-- A comparison of the Higgs pullbacks on the actual intermediate cover
implies the downstairs Higgs condition on the original induced map. -/
theorem subgroupHiggs_comparison (f : Y → Z) (eqv : ∀ (g : Γ) (y : Y), f (g • y) = g • f y)
    (F' : HiggsMorphisms.Hom
      (subgroupHiggs cover preserve free H onto transitive X₁ i₁ over₁)
      (subgroupHiggs cover preserve free H onto transitive X₂ i₂ over₂))
    (hF' : ∀ z, F'.map z = mapFiber (Γ := H) (E := E) f (fun h => eqv h.val) z) :
    HiggsMorphisms.LocalComparison X₁ X₂ (i₂ ∘ mapFiber (Γ := Γ) (E := E) f eqv ∘ i₁.symm) := by
  let T := subgroupBaseManifold cover preserve free H onto transitive
  let X₁' := subgroupHiggs cover preserve free H onto transitive X₁ i₁ over₁
  let X₂' := subgroupHiggs cover preserve free H onto transitive X₂ i₂ over₂
  let a : T.carrier → S.carrier := subgroupProjection H p preserve
  let q₁ : X₁'.total.carrier → X₁.total.carrier := subgroupTotalProjection H i₁
  let q₂ : X₂'.total.carrier → X₂.total.carrier := subgroupTotalProjection H i₂
  let F : X₁.total.carrier → X₂.total.carrier := i₂ ∘ mapFiber f eqv ∘ i₁.symm
  have ha : IsLocalDiffeomorph J(T) J(S) ⊤ a :=
    subgroupBase_localDiffeomorph cover preserve free H onto transitive
  have h₁ : IsLocalDiffeomorph J(X₁'.total) J(X₁.total) ⊤ q₁ :=
    subgroupTotal_localDiffeomorph cover preserve free H i₁
  have h₂ : IsLocalDiffeomorph J(X₂'.total) J(X₂.total) ⊤ q₂ :=
    subgroupTotal_localDiffeomorph cover preserve free H i₂
  have square : F ∘ q₁ = q₂ ∘ F'.map := by
    funext x
    change i₂ (mapFiber f eqv (i₁.symm (i₁ (restrictOrbits H x)))) =
      i₂ (restrictOrbits H (F'.map x))
    rw [i₁.symm_apply_apply, hF' x]
    exact congrArg i₂ (congrFun (restrictSuspension_mapFiber_commutes H f eqv) x).symm
  refine HiggsMorphisms.comparison_of_pullback a (localDiffeomorph_one ha) q₁ q₂
    (i₁.surjective.comp (restrictOrbits_surjective H)) (localDiffeomorph_one h₁)
    (h₂.mdifferentiable (by simp)) ?_ ?_ ?_ ?_ F F' square
  · exact congrFun (subgroupProjections_commute preserve H X₁ i₁ over₁)
  · exact congrFun (subgroupProjections_commute preserve H X₂ i₂ over₂)
  · exact HiggsMorphisms.pulledTheta_map X₁ X₁'.total a q₁ X₁'.projection h₁
  · exact HiggsMorphisms.pulledTheta_map X₂ X₂'.total a q₂ X₂'.projection h₂

end Comparison

end NonlinearHodge.PaperGeometry.Suspension
