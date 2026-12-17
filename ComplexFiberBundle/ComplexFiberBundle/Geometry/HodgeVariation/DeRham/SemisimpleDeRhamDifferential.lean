import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamIdentification

/-! # Transport to the actual tangent sequence of a separate flat bundle -/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}

namespace DeRhamComparison

variable (G : DeRhamComparison a A) (h : a.SmoothPatches)

local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))
local notation "JX" => 𝓘(ℂ,X.model)
local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IX" => 𝓘(ℝ,X.model)

local notation "JS" => 𝓘(ℂ,S.model)
local notation "Vπ" z => TangentSequence.Vertical (E := X.model) (B := S.model) π z
local notation "dπ" z => TangentSequence.projection (E := X.model) (B := S.model) π z

def differential (x : D.total.carrier) : D.total.model →L[ℝ] X.model :=
  mfderiv ID IX (G.smoothComparison h) x

theorem differential_apply (x : D.total.carrier) (v : D.total.model) :
    G.differential h x v =
      mfderiv JA JX (G.bettiMap h) (show (a.bettiSpace h).carrier from x)
        ((a.bettiAtlas h).change x v) :=
  ((a.bettiAtlas h).change_apply X (f := G.bettiMap h) (x := x)
    (G.holomorphic h x) v).symm

theorem differential_bijective (x : D.total.carrier) :
    Function.Bijective (G.differential h x) := by
  rw [funext (G.differential_apply h x)]
  exact (G.derivative_bijective h x).comp ((a.bettiAtlas h).change_bijective x)

theorem differential_gm (x : D.total.carrier) (μ : S.model) :
    G.differential h x ((a.descend x).gm.val μ) = (τ (G.comparison x)).val μ := by
  erw [G.differential_apply h x,a.transport_gm h x μ]
  exact G.transport h x μ

theorem lifts_iff (x : D.total.carrier) (L : NativeLift D x) :
    L = (a.descend x).gm ↔
      ∀ μ : S.model, G.differential h x (L.val μ) = (τ (G.comparison x)).val μ := by
  constructor
  · rintro rfl
    exact G.differential_gm h x
  · intro hL
    apply Subtype.ext
    apply LinearMap.ext
    intro μ
    exact (G.differential_bijective h x).injective ((hL μ).trans (G.differential_gm h x μ).symm)

theorem differential_complex (x : D.total.carrier) (v : D.total.model) :
    G.differential h x ((a.descend x).totalA v) = Complex.I • G.differential h x v := by
  have hc : (a.bettiAtlas h).change x ((a.descend x).totalA v) =
      Complex.I • (a.bettiAtlas h).change x v :=
    (a.bettiAtlas h).realDiffeomorph_intertwines x v
  rw [G.differential_apply h x,G.differential_apply h x,hc]
  exact map_smul _ _ _

theorem differential_projects (x : D.total.carrier) (v : D.total.model) :
    (dπ (G.comparison x)) (G.differential h x v) = VariationAtlas.proj (D := D) x v := by
  have he : π ∘ G.bettiMap h = (a.bettiProjection h) := funext G.over
  have hp : MDifferentiable JX JS π := by
    have eq : π = (a.bettiProjection h) ∘ (G.biholomorph h).symm := by
      funext z
      exact (congrArg π ((G.biholomorph h).apply_symm_apply z)).symm.trans
        (G.over ((G.biholomorph h).symm z))
    rw [eq]
    exact (a.bettiProjection h).holomorphic.comp (G.inverse_holomorphic h)
  rw [G.differential_apply h x]
  have t := mfderiv_comp_apply (show (a.bettiSpace h).carrier from x)
    (hp (G.bettiMap h x)) (G.holomorphic h x) ((a.bettiAtlas h).change x v)
  rw [he] at t
  exact t.symm.trans (a.transport_projection h x v)

/-- Restrict the differential to the two vertical subspaces. -/
def verticalEquiv (x : D.total.carrier) :
    NativeVertical D x ≃ₗ[ℝ] (Vπ (G.comparison x)) := by
  let e := LinearEquiv.ofBijective (G.differential h x).toLinearMap (G.differential_bijective h x)
  have proj (v : D.total.model) :
      (dπ (G.comparison x)) (e v) = VariationAtlas.proj (D := D) x v :=
    G.differential_projects h x v
  exact {
    toFun := fun v => ⟨e v.val,(proj _).trans v.property⟩
    invFun := fun w => ⟨e.symm w.val, (proj _).symm.trans
      ((congrArg (dπ (G.comparison x)) (e.apply_symm_apply w.val)).trans w.property)⟩
    map_add' := fun v w => Subtype.ext (e.map_add v.val w.val)
    map_smul' := fun r v => Subtype.ext (e.map_smul r v.val)
    left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
    right_inv := fun w => Subtype.ext (e.apply_symm_apply w.val) }

theorem verticalEquiv_apply (x : D.total.carrier) (v : NativeVertical D x) :
    (G.verticalEquiv h x v).val = G.differential h x v.val := rfl

theorem verticalEquiv_complex (x : D.total.carrier) (v : NativeVertical D x) :
    G.verticalEquiv h x ((a.descend x).A v) = Complex.I • G.verticalEquiv h x v := by
  apply Subtype.ext
  change G.differential h x ((a.descend x).A v).val = Complex.I • G.differential h x v.val
  rw [← (a.descend x).totalA_vertical]
  exact G.differential_complex h x v.val

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
