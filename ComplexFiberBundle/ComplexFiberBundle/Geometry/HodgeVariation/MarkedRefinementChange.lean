import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCenterCurve
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameRefinement

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w w'

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c)
    {δ : Type*} {l : CurveAtlas (CurveFiber f s) δ} {ρ : δ → κ}

/-- From a refined marked coordinate to any chart of the actual curve. -/
theorem refined_to_original (t : ↥R.N.domain)
    (hl : Refines (hc.centerCurve (R.φ t)) l ρ)
    (i : δ) (j) (z : ℂ) (hz : z ∈ (l.e i).target)
    (hj : R.α t ((l.e i).symm z) ∈ (R.originalCharts t j).source) :
    DifferentiableAt ℂ (fun w => R.originalCharts t j (R.α t ((l.e i).symm w))) z := by
  have ht : z ∈ (familyCharts R.N c R.φ R.α t (ρ i)).target := by
    rw [familyCharts,markedCurveCharts_target]
    exact hl.target i hz
  rw [hl.inv i] at hj ⊢
  exact (hc.change R).dc.fixed t (ρ i) j z ht hj

/-- From a chart of the actual curve to a refined marked coordinate. -/
theorem original_to_refined (t : ↥R.N.domain)
    (hl : Refines (hc.centerCurve (R.φ t)) l ρ)
    (j) (i : δ) (z : ℂ) (hz : z ∈ (R.originalCharts t j).target)
    (hi : (R.α t).symm ((R.originalCharts t j).symm z) ∈ (l.e i).source) :
    DifferentiableAt ℂ (fun w => l.e i ((R.α t).symm ((R.originalCharts t j).symm w))) z := by
  have h : (R.originalCharts t j).symm z ∈ (familyCharts R.N c R.φ R.α t (ρ i)).source :=
    ⟨mem_univ _,hl.source i hi⟩
  rw [hl.eq i]
  exact (hc.change R).cd.fixed t j (ρ i) z hz h

variable {s' : S} {R' : RadialCoordinates A genus L s'}
    {κ' : Type w'} {c' : R'.Base → κ' → OpenPartialHomeomorph (CurveFiber f s') ℂ}
    {δ' : Type*} {l' : CurveAtlas (CurveFiber f s') δ'} {ρ' : δ' → κ'}

/-- The two marked models over a common parameter are compared through
the same actual fiber. Exchanging the models gives the inverse change. -/
theorem refined_change (hc' : R'.Compatible c')
    (t : S) (ht : t ∈ R.N.domain) (ht' : t ∈ R'.N.domain)
    (hl : Refines (hc.centerCurve (R.φ ⟨t,ht⟩)) l ρ)
    (hl' : Refines (hc'.centerCurve (R'.φ ⟨t,ht'⟩)) l' ρ') :
    let α := (R.α ⟨t,ht⟩).trans (R'.α ⟨t,ht'⟩).symm
    ∀ i k z, z ∈ (l.e i).target → α ((l.e i).symm z) ∈ (l'.e k).source →
      DifferentiableAt ℂ (fun w => l'.e k (α ((l.e i).symm w))) z := by
  intro α i k z hz hk
  let a : ↥R.N.domain := ⟨t,ht⟩
  let a' : ↥R'.N.domain := ⟨t,ht'⟩
  let x := R.α a ((l.e i).symm z)
  obtain ⟨j,hj⟩ := (hc.change R).left.1 a x
  let E := R.originalCharts a j
  have hj' : E.symm (E x) = x := E.left_inv hj
  have h₁ := hc.refined_to_original a hl i j z hz hj
  have h₂ : (R'.α a').symm (E.symm (E x)) ∈ (l'.e k).source := by
    rw [hj']
    exact hk
  have h₃ := hc'.original_to_refined a' hl' j k (E x) (E.map_source hj) h₂
  apply (h₃.comp z (f := fun w => E (R.α a ((l.e i).symm w))) h₁).congr_of_eventuallyEq
  have h₄ : ContinuousAt (fun w => R.α a ((l.e i).symm w)) z :=
    (R.α a).continuous.continuousAt.comp ((l.e i).continuousAt_symm hz)
  filter_upwards [h₄.eventually (E.open_source.eventually_mem hj)] with w hw
  exact congrArg (fun y => l'.e k ((R'.α a').symm y)) (E.left_inv hw).symm

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
