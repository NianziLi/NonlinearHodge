import ComplexFiberBundle.Geometry.HodgeVariation.NaturalHiggsFibers
import ComplexFiberBundle.Geometry.HodgeVariation.ModelFibrationCharts
import ComplexFiberBundle.Geometry.HodgeVariation.OriginalCurveCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G] {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates

/-- In the given projective family the analytic fibers of the smooth
Dolbeault fibration are the smooth Dolbeault spaces of its curves,
with their natural identifications and all bundle types. -/
def FixedFibers (R : RadialCoordinates A genus L s) (ss : SemisimpleGroup G) : Prop :=
  Marked.NaturalFibers (R.localAtlas ss) R.originalCharts (hodgeGroup L) 1 R.M

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}

/-- Recharting and passage to the actual representative of a single
bundle type preserves the fixed-fiber identification in both directions. -/
theorem Compatible.fixedFibers_iff (hc : R.Compatible c) (ss : SemisimpleGroup G) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    R.FixedFibers ss ↔ ∀ δ : bundleLabels A genus L s ss,
      let P := toModel (SmoothModel.rep δ).pr
      ∀ (u : ↥R.N.domain) (T : Parameter) (b : T.Pts → Representatives.atSource hg c R.φ α P u),
        Representatives.relative hg c R.φ α P R.M T (fun t => ⟨u,b t⟩) →
          Representatives.relativeFiber hg c R.φ α P u T b := by
  let _ := R.top
  intro _ hg α
  let h := hc.change R
  let F := R.localAtlas ss
  let M := R.M
  let C := familyCharts R.N c R.φ R.α
  let H := hodgeGroup L
  have he : R.FixedFibers ss ↔ Marked.NaturalFibers F C H 1 M :=
    ⟨Marked.NaturalFibers.rechart F R.originalCharts H 1 M h,
      Marked.NaturalFibers.rechart F C H 1 M h.symm⟩
  exact he.trans (Marked.naturalFibers_iff F C H 1 M)

theorem Compatible.relative_fiber (hc : R.Compatible c) (ss : SemisimpleGroup G)
    (hf : R.FixedFibers ss) (δ : bundleLabels A genus L s ss) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    let P := toModel (SmoothModel.rep δ).pr
    ∀ (u : ↥R.N.domain) (T : Parameter) (b : T.Pts → Representatives.atSource hg c R.φ α P u),
      Representatives.relative hg c R.φ α P R.M T (fun t => ⟨u,b t⟩) →
        Representatives.relativeFiber hg c R.φ α P u T b :=
  (hc.fixedFibers_iff ss).mp hf δ

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
