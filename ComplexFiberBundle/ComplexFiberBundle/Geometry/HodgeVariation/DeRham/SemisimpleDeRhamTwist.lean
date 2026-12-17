import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamDifferential

/-! # The twisted Simpson formulas between the two vertical tangent spaces

The comparison differential and the twisting isometry have different
roles. The latter, composed with the inverse vertical differential, is
complex linear from the flat fiber to the Dolbeault fiber.
-/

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

/-- The actual complex-linear twisting map on distinct vertical tangents. -/
def beta (x : D.total.carrier) :
    (Vπ (G.comparison x)) ≃ₗ[ℂ] NativeVertical D x := by
  let e := (G.verticalEquiv h x).symm.trans (a.laws x).twist
  have hi (w : Vπ (G.comparison x)) : e (Complex.I • w) = Complex.I • e w := by
    obtain ⟨v,rfl⟩ := (G.verticalEquiv h x).surjective w
    rw [← G.verticalEquiv_complex h x]
    simp only [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact (a.laws x).twist_linear v
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c w
  change e (c • w) = c • e w
  have hu : c • w = c.re • w + c.im • (Complex.I • w) :=
    Subtype.ext (complex_smul_split c (show X.model from w.val))
  have hv : c • e w = c.re • e w + c.im • (Complex.I • e w) :=
    Subtype.ext (complex_smul_split c (show D.total.model from (e w).val))
  rw [hu,hv,map_add,map_smul,map_smul,hi]

theorem beta_vertical (x : D.total.carrier) (w : NativeVertical D x) :
    G.beta h x (G.verticalEquiv h x w) = (a.laws x).twist w :=
  congrArg (a.laws x).twist ((G.verticalEquiv h x).symm_apply_apply w)

theorem beta_isometric (x : D.total.carrier) (u v : Vπ (G.comparison x)) :
    (a.descend x).metric (G.beta h x u) (G.beta h x v) =
      (a.descend x).metric ((G.verticalEquiv h x).symm u) ((G.verticalEquiv h x).symm v) :=
  (a.laws x).twist_isometry _ _

/-- The actual Gauss–Manin lift minus the pushforward of the energy-orthogonal lift. -/
def gap (x : D.total.carrier) (μ : S.model) : Vπ (G.comparison x) :=
  G.verticalEquiv h x (Splittings.difference (a.descend x).symplectic (a.descend x).gm μ)

theorem gap_val (x : D.total.carrier) (μ : S.model) :
    (G.gap h x μ).val = (τ (G.comparison x)).val μ -
      (show TangentSpace JX (G.comparison x) from G.differential h x ((a.descend x).symplectic.val μ)) := by
  change G.differential h x ((a.descend x).gm.val μ - (a.descend x).symplectic.val μ) = _
  erw [map_sub,G.differential_gm]
  rfl

theorem gap_higgs (x : D.total.carrier) (μ : S.model) :
    verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ • G.beta h x (G.gap h x μ) := by
  unfold gap
  erw [G.beta_vertical]
  exact (a.laws x).recover_higgs μ

theorem gap_formula (x : D.total.carrier) (μ : S.model) :
    G.gap h x μ = (2 * Real.sqrt 2) • (G.beta h x).symm (verticalHiggs D x μ) := by
  have eq : (2 * Real.sqrt 2) • verticalHiggs D x μ = G.beta h x (G.gap h x μ) := by
    rw [G.gap_higgs h x μ,smul_inv_smul₀ (by positivity : 2 * Real.sqrt 2 ≠ 0)]
  have e := congrArg (G.beta h x).symm eq
  rw [LinearEquiv.symm_apply_apply] at e
  rw [← e]
  exact (G.beta h x).symm.toLinearMap.map_smul_of_tower _ _

/-- The pushforward of the symplectic lift is a *complex* splitting
of the holomorphic tangent sequence on the external flat space. -/
def symplecticLift (x : D.total.carrier) :
    TangentSequence.HorizontalLift (E := X.model) (B := S.model) π (G.comparison x) := by
  let θ := (D.theta x).toLinearMap.codRestrict (NativeVertical D x) (fun μ => D.vertical x μ)
  let C : TangentSpace JS (π (G.comparison x)) →ₗ[ℂ] TangentSpace JX (G.comparison x) :=
    (Vπ (G.comparison x)).subtype.comp ((G.beta h x).symm.toLinearMap.comp θ)
  refine ⟨(τ (G.comparison x)).val - (2 * Real.sqrt 2) • C, ?_⟩
  intro μ
  change (dπ (G.comparison x)) ((τ (G.comparison x)).val μ -
    (2 * Real.sqrt 2) • ((G.beta h x).symm (θ μ)).val) = μ
  rw [map_sub,(τ (G.comparison x)).property,LinearMap.map_smul_of_tower,
    show (dπ (G.comparison x)) ((G.beta h x).symm (θ μ)).val = 0 from
      ((G.beta h x).symm (θ μ)).property,smul_zero,sub_zero]

theorem symplecticLift_apply (x : D.total.carrier) (μ : S.model) :
    (G.symplecticLift h x).val μ = G.differential h x ((a.descend x).symplectic.val μ) := by
  have hv := G.gap_val h x μ
  rw [G.gap_formula] at hv
  exact (congrArg (fun w => (τ (G.comparison x)).val μ - w) hv).trans (sub_sub_cancel _ _)

theorem difference_eq_gap (x : D.total.carrier) (μ : S.model) :
    Splittings.difference (G.symplecticLift h x) (τ (G.comparison x)) μ = G.gap h x μ := by
  apply Subtype.ext
  change (τ (G.comparison x)).val μ - (G.symplecticLift h x).val μ = _
  rw [G.symplecticLift_apply,G.gap_val]

theorem recover_higgs (x : D.total.carrier) (μ : S.model) :
    verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ • G.beta h x
      (Splittings.difference (G.symplecticLift h x) (τ (G.comparison x)) μ) := by
  rw [G.difference_eq_gap]
  exact G.gap_higgs h x μ

theorem recover_connection (x : D.total.carrier) (μ : S.model) :
    (τ (G.comparison x)).val μ = (G.symplecticLift h x).val μ +
      (2 * Real.sqrt 2) • ((G.beta h x).symm (verticalHiggs D x μ)).val := by
  have eq := congrArg Subtype.val ((G.difference_eq_gap h x μ).trans (G.gap_formula h x μ))
  exact (sub_eq_iff_eq_add'.mp eq)

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
