import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamIdentification
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleTransportComparison

/-! # Whole-fiber trivializations, complete transport and monodromy

The marking comparison promotes the local plaques of the reconstructed
Betti space to complete flat products over the domains of the given atlas.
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

open CategoryTheory

variable (G : DeRhamComparison a A) (h : a.SmoothPatches)

local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))
local notation "JX" => 𝓘(ℂ,X.model)
local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IX" => 𝓘(ℝ,X.model)

def products : HorizontalProducts (a.bettiSpace h) S Y (a.bettiProjection h) (a.bettiLift h) κ :=
  A.pullComparison (M := a.bettiSpace h) (p := a.bettiProjection h) (σ := a.bettiLift h)
    (G.biholomorph h).toHomeomorph (G.holomorphic h) (G.inverse_holomorphic h) G.over
    (G.transport h)

theorem products_chart (j : κ) (x : (a.bettiSpace h).carrier) :
    (G.products h).chart j x = A.chart j (G.comparison x) := rfl

theorem products_core : (G.products h).core = A.core :=
  A.pullComparison_core (M := a.bettiSpace h) (p := a.bettiProjection h) (σ := a.bettiLift h)
    (G.biholomorph h).toHomeomorph (G.holomorphic h) (G.inverse_holomorphic h) G.over
    (G.transport h)

include G in
theorem complete : PlaqueAtlas.SmoothComplete (X := a.bettiSpace h) (B := S)
    (f := a.bettiProjection h) (a.bettiLift h) :=
  (G.products h).smoothComplete

def bundle : CompleteBundle S :=
  (G.products h).toCompleteBundle (a.bettiProjection h).holomorphic

def bundleIso : G.bundle h ≅ A.toCompleteBundle A.projection_holomorphic :=
  A.pullComparisonIso (M := a.bettiSpace h) (p := a.bettiProjection h) (σ := a.bettiLift h)
    (G.biholomorph h).toHomeomorph (G.holomorphic h) (G.inverse_holomorphic h) G.over
    (G.transport h)

def monodromyIso :
    (CompleteBundle.monodromy (B := S)).obj (G.bundle h) ≅
      (CompleteBundle.monodromy (B := S)).obj (A.toCompleteBundle A.projection_holomorphic) :=
  (CompleteBundle.monodromy (B := S)).mapIso (G.bundleIso h)

/-- The given equivalences of sets intertwine transport on the actual
fibers for every path class. No choice of frame occurs in the statement. -/
theorem fiber_transport {s t : FundamentalGroupoid S.carrier} (γ : s ⟶ t)
    (x : {x // D.projection x = s.as}) :
    G.fiber t.as ((G.bundle h).geometricTransport γ x) =
      (A.toCompleteBundle A.projection_holomorphic).geometricTransport γ (G.fiber s.as x) := by
  have eq (r : S.carrier) (y : {x // D.projection x = r}) :
      G.comparison y.val = (G.fiber r y).val := by
    rcases y with ⟨y,rfl⟩
    rfl
  apply Subtype.ext
  erw [← eq]
  have hx : (⟨G.comparison x.val,(G.over x.val).trans x.property⟩ : {z // π z = s.as}) =
      G.fiber s.as x := Subtype.ext (eq _ x)
  erw [← hx]
  exact A.pullComparison_transport (M := a.bettiSpace h) (p := a.bettiProjection h)
    (σ := a.bettiLift h) (G.biholomorph h).toHomeomorph (G.holomorphic h)
    (G.inverse_holomorphic h) G.over (G.transport h) γ x.val x.property

theorem fiber_monodromy {s : S.carrier} (ℓ : FundamentalGroup S.carrier s)
    (x : {x // D.projection x = s}) :
    G.fiber s ((G.bundle h).geometricTransport ℓ.asHom x) =
      (A.toCompleteBundle A.projection_holomorphic).geometricTransport ℓ.asHom (G.fiber s x) :=
  G.fiber_transport h ℓ.asHom x

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
