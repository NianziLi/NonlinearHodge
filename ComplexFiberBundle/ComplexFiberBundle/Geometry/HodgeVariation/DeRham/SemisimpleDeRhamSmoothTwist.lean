import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamTwist

/-! # Smoothness of the twist between the two vertical bundles

Along an arbitrary parameter manifold, a vertical field on the de Rham
side is tested in the ambient real tangent bundle. The tangent maps of
the real comparison and its inverse identify this condition with the
one on the Dolbeault side.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff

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
  {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace T] [ChartedSpace H T]

local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "TD" => (ModelWithCorners.tangent ID)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "Vπ" z => TangentSequence.Vertical (E := X.model) (B := S.model) π z

/-- Smoothness of an external vertical vector along the comparison map. -/
abbrev SmoothExternalVerticalAt (I : ModelWithCorners ℝ E H) (f : T → D.total.carrier)
    (c : ∀ t, Vπ (G.comparison (f t))) (p : T) : Prop :=
  ContMDiffAt I TX ∞ (fun t => (⟨G.comparison (f t),(c t).val⟩ : TangentBundle IX X.carrier)) p

variable {I : ModelWithCorners ℝ E H} {f : T → D.total.carrier} {p : T}
  {b : ∀ t, NativeVertical D (f t)} {c : ∀ t, TangentSequence.Vertical (E := X.model) (B := S.model) π (G.comparison (f t))}

theorem verticalEquiv_smooth (hb : SmoothVerticalAt I f b p) :
    G.SmoothExternalVerticalAt I f (fun t => G.verticalEquiv h (f t) (b t)) p := by
  have d : ContMDiff TD TX ∞ (tangentMap ID IX (G.smoothComparison h)) :=
    (G.smoothComparison h).contMDiff.contMDiff_tangentMap (by simp)
  exact d.contMDiffAt.comp p hb

theorem verticalEquiv_inverse_smooth (hc : G.SmoothExternalVerticalAt I f c p) :
    SmoothVerticalAt I f (fun t => (G.verticalEquiv h (f t)).symm (c t)) p := by
  let g := G.smoothComparison h
  have dg : ContMDiff TX TD ∞ (tangentMap IX ID g.symm) :=
    g.symm.contMDiff.contMDiff_tangentMap (by simp)
  have inv (z : TangentBundle ID D.total.carrier) :
      tangentMap IX ID g.symm (tangentMap ID IX g z) = z := by
    have ge : g.symm ∘ g = id := funext g.symm_apply_apply
    rw [← tangentMap_comp_at z (g.symm.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) _),
      ge, tangentMap_id]
    rfl
  apply (dg.contMDiffAt.comp p hc).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  change (⟨f t,((G.verticalEquiv h (f t)).symm (c t)).val⟩ : TangentBundle ID D.total.carrier) =
    tangentMap IX ID g.symm ⟨G.comparison (f t),(c t).val⟩
  obtain ⟨v,hv⟩ := (G.verticalEquiv h (f t)).surjective (c t)
  rw [← hv, LinearEquiv.symm_apply_apply]
  exact (inv ⟨f t,v.val⟩).symm

/-- The complex-linear twist transports smooth de Rham fields to smooth
Dolbeault fields. -/
theorem beta_smooth (hc : G.SmoothExternalVerticalAt I f c p) :
    SmoothVerticalAt I f (fun t => G.beta h (f t) (c t)) p :=
  a.twist_smooth h (G.verticalEquiv_inverse_smooth h hc)

/-- The inverse twist is smooth along the same parameters. -/
theorem beta_inverse_smooth (hb : SmoothVerticalAt I f b p) :
    G.SmoothExternalVerticalAt I f (fun t => (G.beta h (f t)).symm (b t)) p :=
  G.verticalEquiv_smooth h (a.twist_inverse_smooth h hb)

theorem verticalEquiv_smooth_iff :
    G.SmoothExternalVerticalAt I f (fun t => G.verticalEquiv h (f t) (b t)) p ↔
      SmoothVerticalAt I f b p := by
  refine ⟨fun hb => ?_, G.verticalEquiv_smooth h⟩
  simpa only [LinearEquiv.symm_apply_apply] using
    G.verticalEquiv_inverse_smooth h (I := I) (f := f) (p := p)
      (c := fun t => G.verticalEquiv h (f t) (b t)) hb

theorem beta_smooth_iff :
    SmoothVerticalAt I f (fun t => G.beta h (f t) (c t)) p ↔ G.SmoothExternalVerticalAt I f c p := by
  refine ⟨fun hc => ?_, G.beta_smooth h⟩
  simpa only [LinearEquiv.symm_apply_apply] using G.beta_inverse_smooth h hc

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
