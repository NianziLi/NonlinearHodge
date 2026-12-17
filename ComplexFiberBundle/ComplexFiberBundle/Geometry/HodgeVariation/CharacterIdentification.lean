import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveHodgeProduct

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


open SmoothModel

namespace RadialCoordinates.Compatible

variable {A genus L s} {R : RadialCoordinates A genus L s}
    {κ : Type*} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

/-- Read only the unnormalized character of the marked Higgs pair,
remembering its smooth bundle type. -/
def rawCharacter (z : R.actual ss) : Σ δ, Y δ :=
  let y := toJoint R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α (hc.toMarked ss z)
  ⟨y.1,χ y.1 y.2.1 y.2.2⟩

def normalizedValue (z : R.actual ss) :=
  character (R.bundleAtlas ss) c (hodgeGroup L) 1
    (R.normalized ss c χ (hc.atCenter ss Hₛ))
    (toJoint R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α (hc.toMarked ss z))

theorem level {z x : R.actual ss}
    (h : hc.normalizedValue ss χ Hₛ z = hc.normalizedValue ss χ Hₛ x) :
    hc.rawCharacter ss χ z = hc.rawCharacter ss χ x := by
  let a := centralCharacter R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α
    (hc.atCenter ss Hₛ)
  let i : (Σ δ, Y δ) ≃ Marked.AtBase (R.bundleAtlas ss) c (hodgeGroup L) 1
      (R.φ ⟨s,R.N.mem⟩) :=
    Equiv.sigmaCongrRight (fun δ => (χ δ (R.φ ⟨s,R.N.mem⟩)).symm)
  exact (i.trans a).injective h

theorem normalized_origin (x : R.actualCenter ss) :
    hc.normalizedValue ss χ Hₛ x.val = Hₛ x :=
  (character_center R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α
    χ (hc.atCenter ss Hₛ) (hc.onCenter ss x)).trans
      (congrArg Hₛ ((hc.onCenter ss).symm_apply_apply x))

end RadialCoordinates.Compatible

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end