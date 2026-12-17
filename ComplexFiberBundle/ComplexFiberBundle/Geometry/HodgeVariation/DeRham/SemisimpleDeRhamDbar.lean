import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamDifferential

/-! # The antiholomorphic equation for a given de Rham connection

Both the real lift and the vertical complex structure in the formulas
below are now obtained by pullback from the given complex flat space.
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

/-- The inverse real differential of the comparison, in native coordinates. -/
def tangentEquiv (x : D.total.carrier) : D.total.model ≃ₗ[ℝ] X.model :=
  LinearEquiv.ofBijective (G.differential h x).toLinearMap (G.differential_bijective h x)

theorem tangentEquiv_symm_apply (x : D.total.carrier) (w : X.model) :
    (G.tangentEquiv h x).symm w =
      mfderiv IX ID (G.smoothComparison h).symm (G.smoothComparison h x) w := by
  obtain ⟨v,rfl⟩ := (G.tangentEquiv h x).surjective w
  rw [LinearEquiv.symm_apply_apply]
  have e := mfderiv_comp_apply x
    ((G.smoothComparison h).symm.contMDiffAt.mdifferentiableAt (by simp))
    ((G.smoothComparison h).contMDiffAt.mdifferentiableAt (by simp)) v
  rw [show (G.smoothComparison h).symm ∘ G.smoothComparison h = id from
    funext (G.smoothComparison h).symm_apply_apply,mfderiv_id] at e
  exact e

/-- Pull back the prescribed connection by the comparison differential. -/
def pullLift (x : D.total.carrier) : NativeLift D x := by
  let L : S.model →ₗ[ℝ] X.model := (τ (G.comparison x)).val.restrictScalars ℝ
  refine ⟨(G.tangentEquiv h x).symm.toLinearMap.comp L, ?_⟩
  intro μ
  have pr := G.differential_projects h x ((G.tangentEquiv h x).symm (L μ))
  have he : G.differential h x ((G.tangentEquiv h x).symm (L μ)) = L μ :=
    (G.tangentEquiv h x).apply_symm_apply _
  rw [he] at pr
  exact pr.symm.trans ((τ (G.comparison x)).property μ)

theorem pullLift_eq (x : D.total.carrier) : G.pullLift h x = (a.descend x).gm := by
  apply (G.lifts_iff h x _).mpr
  intro μ
  exact (G.tangentEquiv h x).apply_symm_apply ((τ (G.comparison x)).val μ)

/-- Conjugation of the complex multiplication on the external flat fiber. -/
def pullI (x : D.total.carrier) (v : NativeVertical D x) : NativeVertical D x :=
  (G.verticalEquiv h x).symm (Complex.I • G.verticalEquiv h x v)

theorem pullI_eq (x : D.total.carrier) (v : NativeVertical D x) :
    G.pullI h x v = (a.descend x).A v := by
  unfold pullI
  rw [← G.verticalEquiv_complex,LinearEquiv.symm_apply_apply]

theorem pullI_effective (x : D.total.carrier) :
    (∀ v, G.pullI h x v = Complex.I • v) ↔ Subsingleton (NativeVertical D x) := by
  constructor
  · intro hi
    by_contra hn
    haveI := not_subsingleton_iff_nontrivial.mp hn
    apply (a.laws x).twist_effective.2 this
    apply LinearMap.ext
    intro v
    rw [← G.pullI_eq h x v,hi,(a.laws x).dolbeault]
  · intro hs _
    exact hs.elim _ _

def antiPart (x : D.total.carrier) (μ : S.model) : NativeVertical D x :=
  Splittings.difference (nativeHolPart D x (G.pullLift h x)) (G.pullLift h x) μ

theorem dbar (x : D.total.carrier) (μ : S.model) :
    G.antiPart h x μ = Complex.I • G.pullI h x (verticalHiggs D x μ) := by
  unfold antiPart
  rw [G.pullLift_eq,G.pullI_eq]
  exact (a.laws x).dbar μ

theorem recover_dbar (x : D.total.carrier) (μ : S.model) :
    verticalHiggs D x μ = -(Complex.I • G.pullI h x (G.antiPart h x μ)) := by
  unfold antiPart
  erw [G.pullLift_eq,G.pullI_eq]
  exact (a.laws x).recover_dbar μ

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
