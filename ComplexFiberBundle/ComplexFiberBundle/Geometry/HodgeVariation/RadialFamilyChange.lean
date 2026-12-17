import ComplexFiberBundle.Geometry.HodgeVariation.FamilyGaugeTransport
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarHomeomorphism
import ComplexFiberBundle.Geometry.HodgeVariation.ChartGraphEquivalence

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open OrbitDefect OrbitDefect.BundleTypes SmoothModel Isom
open OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

namespace Relative

variable (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    (m : Identified ss R) (s t : S)

local notation "F₀" => (ℂ × Coord d)

abbrev radialBranch (δ : bundleLabels A genus L s ss) :=
  Marked.SmoothPart F₀ (bundles ss R s δ) (actualCurves R s) (hodgeGroup L) 1

abbrev radialClass (δ : bundleLabels A genus L s ss) (b : S) (hb : b ∈ (R s).N.domain) :=
  Marked.GoodFiber F₀ (bundles ss R s δ ⟨b,hb⟩) (curves A genus b) (hodgeGroup L) 1

abbrev radialPlots (δ : bundleLabels A genus L s ss) :=
  Marked.smoothPlots F₀ (bundles ss R s δ) (actualCurves R s) (hodgeGroup L) 1 (R s).M

abbrev radialFamily (δ : bundleLabels A genus L s ss) :=
  inducedPlots
    (Marked.families F₀ (bundles ss R s δ) (actualCurves R s) (hodgeGroup L) 1 (R s).M)
    (Marked.inclusion F₀ (bundles ss R s δ) (actualCurves R s) (hodgeGroup L) 1)

variable (δ : bundleLabels A genus L s ss) (δ' : bundleLabels A genus L t ss)

theorem put_same {b : S} (hs : b ∈ (R s).N.domain) (ht : b ∈ (R t).N.domain)
    (v : radialClass ss R s δ b hs) (v' : radialClass ss R t δ' b ht)
    (he : put ss R m s ⟨δ,⟨b,hs⟩,v⟩ = put ss R m t ⟨δ',⟨b,ht⟩,v'⟩) :
    Same v.val.val v'.val.val := by
  let z : Actual ss R s := ⟨δ,⟨b,hs⟩,v⟩
  let y : Actual ss R t := ⟨δ',⟨b,ht⟩,v'⟩
  have e : (put ss R m s z).2 = (put ss R m t y).2 := eq_of_heq (Sigma.mk.inj he).2
  have h : SameBundle ss R s z (put ss R m t y).2 :=
    e ▸ put_spec ss R m s z
  exact (show Same v.val.val
    (fixedIndex ss R b (put ss R m t y).2).2.val.val from h).trans
    (Same.symm (put_spec ss R m t y))

private theorem radial_family_transfer (T : Parameter) (b b' : T.Pts → S)
    (hs : ∀ u, b u ∈ (R s).N.domain) (ht : ∀ u, b' u ∈ (R t).N.domain)
    (v : ∀ u, radialClass ss R s δ (b u) (hs u))
    (v' : ∀ u, radialClass ss R t δ' (b' u) (ht u))
    (he : ∀ u, put ss R m s ⟨δ,⟨b u,hs u⟩,v u⟩ =
      put ss R m t ⟨δ',⟨b' u,ht u⟩,v' u⟩)
    (hv : radialFamily ss R s δ T (fun u => ⟨⟨b u,hs u⟩,v u⟩)) :
    radialFamily ss R t δ' T (fun u => ⟨⟨b' u,ht u⟩,v' u⟩) := by
  have eb : b = b' := funext fun u => congrArg Sigma.fst (he u)
  subst b'
  have h₁ := ((R s).base_iff T (fun u => ⟨b u,hs u⟩)).mp hv.1
  refine ⟨((R t).base_iff T (fun u => ⟨b u,ht u⟩)).mpr h₁,?_⟩
  exact Marked.represents_of_same (D := T) (X := fun u => CurveFiber f (b u))
    (A := fun u => bundles ss R s δ ⟨b u,hs u⟩)
    (B := fun u => bundles ss R t δ' ⟨b u,ht u⟩)
    (c := fun u => curves A genus (b u)) (q := fun u => (v u).val.val)
    (q' := fun u => (v' u).val.val)
    (fun u => put_same ss R m s t δ δ' _ _ _ _ (he u)) hv.2

/-- On an overlap, each actual frame family for one marked branch gives
a frame family for the same geometric points in any other marking.
No dependence on a parameter of the pointwise gauge is required. -/
theorem radial_family_change (T : Parameter)
    (v : T.Pts → radialBranch ss R s δ) (v' : T.Pts → radialBranch ss R t δ')
    (he : ∀ u, put ss R m s ⟨δ,v u⟩ = put ss R m t ⟨δ',v' u⟩)
    (hv : radialFamily ss R s δ T v) : radialFamily ss R t δ' T v' :=
  radial_family_transfer ss R m s t δ δ' T (fun u => (v u).1.val)
    (fun u => (v' u).1.val) (fun u => (v u).1.property) (fun u => (v' u).1.property)
    (fun u => (v u).2) (fun u => (v' u).2) he hv

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
