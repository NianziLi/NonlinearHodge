import ComplexFiberBundle.Geometry.HodgeVariation.DiskUniformizers
import ComplexFiberBundle.Geometry.HodgeVariation.SelectedMarkedAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.ReindexMarkedPatch
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHodgeHomeomorphism

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Geometry.HodgeVariation
open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open DiskParametrix.ProductComparison DiskParametrix
open OrbitDefect OrbitDefect.BundleTypes
open SmoothModel Isom OrbitDefect.JointReal OrbitDefect.Unramified

universe u v uE uO

namespace Relative

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)

variable (ss : SemisimpleGroup G) (s : S)

local notation "Σ₀" => CurveFiber f s

local notation "R₀" => (chosen A genus L s)
local notation "c₀" => (coordinates A genus L s)
local notation "hn₀" => (Common.fiber_nonempty genus)

local instance : TopologicalSpace (R₀).Base := (R₀).top

open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

/-- A presentation of the actual chosen patch by finite disk charts.
The parameter map and both sets of curve charts are on this same patch. -/
def DiskRealization :=
  let _ := DiskParametrix.Projective.charts A hn₀
  let _ := smoothCharts Σ₀
  Σ g : ℕ, Σ D : UnifiedDiskPatch.{u,u} (orientation (atlas A hn₀ s)) g,
    {i : (R₀).Base ≃ₜ D.R.base // 2 ≤ g ∧
      i ((R₀).φ ⟨s,(R₀).N.mem⟩) = D.R.origin ∧
      (∀ T p, (R₀).T.plots T p ↔ (manifoldBase D.R.base (3*g-3)).plots T (i ∘ p)) ∧
      ∀ b, range (c₀ b) = range (D.R.familyCharts D.m (i b))}

omit [T2Space G] [ConnectedSpace G] in
theorem disk_exists : Nonempty (DiskRealization A genus L s) := by
  obtain ⟨g,hg,D,i,h₀,hp,he,_⟩ := (projectivePatch A genus L s).identified
  exact ⟨⟨g,D,i,hg,h₀,hp,he⟩⟩

def chosenDisk := Classical.choice (disk_exists A genus L s)

omit [T2Space G] [ConnectedSpace G] in
theorem disk_change (V : DiskRealization A genus L s) :
    let _ := DiskParametrix.Projective.charts A hn₀
    let _ := smoothCharts Σ₀
    Marked.Rechart.Change (X := fun _ => Σ₀) (R₀).T c₀
      (fun b => V.2.1.R.familyCharts V.2.1.m (V.2.2.val b)) := by
  intro hc hr
  obtain ⟨g,D,i,_,_,hp,he⟩ := V
  have hd := (R₀).patch_marked D i hp
  apply (compatible A genus L s).marked.finite_change hd he
  intro b b' j
  ext x
  exact (D.R.mark_source D.m (i b) j x).trans (D.R.mark_source D.m (i b') j x).symm

variable (δ : bundleLabels A genus L s ss)
variable (O : FiniteSlices.{uO,_} (Representatives.ambient
  ((LieCharts.ofComplex e L).complexSemisimple ss) (coordinates A genus L s)
  (toModel (SmoothModel.rep δ).pr)))

def ChosenExponential : Prop :=
  let _ := DiskParametrix.Projective.charts A hn₀
  let _ := smoothCharts Σ₀
  let _ : CompactSpace Σ₀ := FiberChart.compact (A.localChart s)
  let _ : T2Space Σ₀ := FiberChart.hausdorff (A.localChart s)
  let V := chosenDisk A genus L s
  Representatives.DiskUniformizers V.2.1 (atlas A hn₀ s) ((LieCharts.ofComplex e L).complexSemisimple ss) (toModel (SmoothModel.rep δ).pr) c₀ O
    (R₀).T V.2.2.val (disk_change A genus L s V)

/-- The marked joint atlas of the stable quotient in the chosen
projective patch. The fixed-fiber charts, centered quotient coordinates
and tangent identifications have the same meaning as in
`AllModels.JointAtlas`. Exponential tensors are read on the given smooth
representative of the bundle label, in the disk of that same patch. -/
structure ChosenJointAtlas : Prop where
  overlap : O.OverlapHol
  centered : O.Centered
  fixed : Representatives.FixedCurveCharts ((LieCharts.ofComplex e L).complexSemisimple ss) c₀ (toModel (SmoothModel.rep δ).pr) O
  tangent : ∀ z : Representatives.dst ((LieCharts.ofComplex e L).complexSemisimple ss) c₀ (toModel (SmoothModel.rep δ).pr),
    ∃ i, O.label i 0 = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss) c₀ (toModel (SmoothModel.rep δ).pr) z ∧
      Nonempty (FiniteSlices.CenterTangent.{_,_,uE,_,u,0,0} O i Sigma.fst (R₀).T)
  exp : ChosenExponential A genus L ss s δ O

variable {A genus L ss s δ O}

theorem ChosenJointAtlas.charts (h : ChosenJointAtlas.{u,v,uE,uO} A genus L ss s δ O) :
    Representatives.CenterCharts.{_,_,_,uE,u,0,0} ((LieCharts.ofComplex e L).complexSemisimple ss) c₀ (toModel (SmoothModel.rep δ).pr) O (R₀).T := by
  let _ := DiskParametrix.Projective.charts A hn₀
  let _ := smoothCharts Σ₀
  let _ : CompactSpace Σ₀ := FiberChart.compact (A.localChart s)
  let _ : T2Space Σ₀ := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace Σ₀ := (genus s).choose_spec.2.1
  let V := chosenDisk A genus L s
  exact Representatives.centerCharts_of_submersion ((LieCharts.ofComplex e L).complexSemisimple ss) c₀ (toModel (SmoothModel.rep δ).pr) O h.overlap h.centered h.fixed h.tangent
    (Representatives.disk_center_families V.2.1 (atlas A hn₀ s) ((LieCharts.ofComplex e L).complexSemisimple ss) (toModel (SmoothModel.rep δ).pr) c₀ O
      (R₀).T V.2.2.val (disk_change A genus L s V)
      (periodsThroughMarking V.2.1.m.symm V.2.1.hg)
      V.2.2.property.1 V.2.2.property.2.2.1 h.exp)

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
