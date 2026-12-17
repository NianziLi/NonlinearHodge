import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamCoordinate
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleProductIdentification
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleHolomorphicInverse

/-! # Identification of the reconstructed manifold with a given flat space

The comparison consists of equivalences of sets on individual fibers
and compatibility with markings as germs. In particular neither the
continuity of the total map nor regularity of the inverse is assumed.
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

/-- Input from the smooth-locus nonabelian Hodge correspondence. The
second component of a local flat chart reads the given Betti coordinate.
Different points can use different markings and different fiber charts. -/
structure DeRhamComparison (a : VariationAtlas.{u,v,w} D ι)
    (A : HorizontalProducts X S Y π τ κ) where
  fiber : ∀ s : S.carrier, {x // D.projection x = s} ≃ {z // π z = s}
  compatible : ∀ x : D.total.carrier, ∃ (i : ι) (hx : x ∈ a.domain i) (j : κ),
    D.projection x ∈ (A.chart j).baseSet ∧
      ∃ c : (a.chart i x hx).FiberCoordinate Y,
        c.readout =ᶠ[𝓝 x] fun y => (A.chart j (Equiv.ofFiberEquiv fiber y)).2

namespace DeRhamComparison

variable (G : DeRhamComparison a A) (h : a.SmoothPatches)

local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))
local notation "JX" => 𝓘(ℂ,X.model)
local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IX" => 𝓘(ℝ,X.model)

def comparison : D.total.carrier ≃ X.carrier := Equiv.ofFiberEquiv G.fiber

theorem over (x : D.total.carrier) : π (G.comparison x) = D.projection x :=
  Equiv.ofFiberEquiv_map G.fiber x

def bettiMap : (a.bettiSpace h).carrier → X.carrier := G.comparison

theorem identificationAt (x : (a.bettiSpace h).carrier) :
    MDifferentiableAt JA JX (G.bettiMap h) x ∧
    Function.Bijective (mfderiv JA JX (G.bettiMap h) x) ∧
    ∀ μ : S.model, mfderiv JA JX (G.bettiMap h) x ((a.bettiLift h x).val μ) =
      (τ (G.bettiMap h x)).val μ := by
  obtain ⟨i,hx,j,hj,c,he⟩ := G.compatible x
  exact product_identification (M := a.bettiSpace h) (p := a.bettiProjection h)
    (a.bettiLift h) A (G.bettiMap h) G.over (x := x) j hj (a.fiberReadout h i hx c) he
    ((a.bettiProjection h).holomorphic x) (a.fiberReadout_holomorphic h i hx c)
    (a.fiberReadout_kernel h i hx c) (a.fiberReadout_surjective h i hx c)

theorem holomorphic : MDifferentiable JA JX (G.bettiMap h) :=
  fun x => (G.identificationAt h x).1

theorem derivative_bijective (x : (a.bettiSpace h).carrier) :
    Function.Bijective (mfderiv JA JX (G.bettiMap h) x) := (G.identificationAt h x).2.1

theorem transport (x : (a.bettiSpace h).carrier) (μ : S.model) :
    mfderiv JA JX (G.bettiMap h) x ((a.bettiLift h x).val μ) = (τ (G.bettiMap h x)).val μ :=
  (G.identificationAt h x).2.2 μ

def biholomorph : Diffeomorph JA JX (a.bettiSpace h).carrier X.carrier ω :=
  biholomorphOfBijectiveDifferential (a.bettiSpace h) X (G.bettiMap h)
    G.comparison.bijective (G.holomorphic h) (G.derivative_bijective h)

theorem inverse_holomorphic : MDifferentiable JX JA (G.biholomorph h).symm :=
  inverse_holomorphic_of_bijective_differential (a.bettiSpace h) X (G.bettiMap h)
    G.comparison.bijective (G.holomorphic h) (G.derivative_bijective h)

/-- The original Dolbeault atlas is used on the source of this real diffeomorphism. -/
def smoothComparison : Diffeomorph ID IX D.total.carrier X.carrier ∞ :=
  (a.bettiAtlas h).realDiffeomorph.trans
    (realDiffeomorphOfBijectiveDifferential (a.bettiSpace h) X (G.bettiMap h)
      G.comparison.bijective (G.holomorphic h) (G.derivative_bijective h))

theorem smoothComparison_apply (x : D.total.carrier) :
    G.smoothComparison h x = G.comparison x := rfl

theorem smoothComparison_over (x : D.total.carrier) :
    π (G.smoothComparison h x) = D.projection x := G.over x

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
