import ComplexFiberBundle.Geometry.HodgeVariation.SliceParameter
import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyBlockFamily
import ComplexFiberBundle.Geometry.HodgeVariation.TeichmullerLabel
import ComplexFiberBundle.Geometry.HodgeVariation.PlaneFamilyBlock

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe v

variable {n : ℕ} {G E P ι η Z F : Type*} [Group G] [TopologicalSpace G]
    {S : Type v} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : Atlas P E S G ι} {u : Coord n → FixedTensor ι E Z}
    {H : Charts G Z η} {e : η}

open FamilyParam
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas
open SurfaceMarking.MarkedClassification SurfaceMarking.MarkedPatch SurfaceMarking.RadialMark
open DiskParametrix DiskParametrix.ProductComparison DiskParametrix.DiskMotion.Cover.Embeddings
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open DeRhamCharts.DifferentialModuli.Comparison
open SliceNN
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

variable [IsTopologicalGroup G] [FiniteDimensional ℝ E] [Nonempty P]
    [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
    {Q R ν : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {g : ℕ}

local instance : ChartedSpace SurfaceMarking.Plane S := smoothCharts S

variable {o : SurfaceOrientation S} {A : UnifiedDiskPatch.{v,v} o g}
    {B : A.R.base → Atlas Q R S G ν} {N : ComplexBase A.R.base}
    {V : Opens (Coord n)}
    {w : Coord n → Space F B (A.R.familyCharts A.m) H e}

/-- Pointwise meaning of a label in the marked stable quotient.
For each marked realization of the surface tensor, the indicated point
is the isomorphism class of the given tensors on that surface. -/
def Labels (L : Atlas P E S G ι) (A : UnifiedDiskPatch.{v,v} o g)
    {B : A.R.base → Atlas Q R S G ν}
    (u : Coord n → FixedTensor ι E Z) (w : Coord n → Space F B (A.R.familyCharts A.m) H e)
    (j : S → Coord n × SurfaceMarking.Plane → SurfaceMarking.Plane →L[ℝ] SurfaceMarking.Plane)
    (V : Opens (Coord n)) : Prop :=
  ∀ t ∈ (V : Set (Coord n)), ∀ (b : A.R.base) (α : DirectDiffeo o),
    isotopyClass o α = isotopyClass o (MarkedMaps.unitMark o) →
    let d := ChartLabel.d A b α
    (∀ i s, s ∈ (d i).source →
      ∀ x, s ∈ (chartAt SurfaceMarking.Plane x).source → ∀ v,
        let D := fderiv ℝ (d i ∘ (chartAt SurfaceMarking.Plane x).symm)
          (chartAt SurfaceMarking.Plane x s)
        D (j x (t,chartAt SurfaceMarking.Plane x s) v) = Complex.I • D v) →
    stablePair L d H e F (u t) ∧ CTWLabel o d L (u t) (w t).2.val

theorem local_family (a : ComplexAtlas S) (pr : Principal L (surfaceAtlas a) H)
    (hg : HasGenus S g) (h2 : 2 ≤ g) (hG : ComplexSemisimple H e)
    (hc : RelativeCoordinates N (A.R.familyCharts A.m))
    (s : TensorMap L (V : Set (Coord n)) u) (h0 : (0 : Coord n) ∈ V)
    (J : BlockStructure V S)
    (hJ : RealizesVertical (fun x => J.J x (0,chartAt SurfaceMarking.Plane x x))
      (A.R.marking A.m (w 0).1))
    (hl : Labels L A u w J.J V)
    (hp : N.plots (openParam (V : Set (Coord n)) V.isOpen) (fun t => (w t.val).1)) :
    ∃ U : Set (Coord n), ∃ ho : IsOpen U, 0 ∈ U ∧ U ⊆ (V : Set (Coord n)) ∧
      families F B (A.R.familyCharts A.m) H e N (openParam U ho)
        (fun t => w t.val) := by
  let _ := reference_real a
  obtain ⟨φ,α,U,_,_,ho,ht,hU,_,hm,hc',hC,hd⟩ :=
    J.classify A ⟨0,h0⟩ (w 0).1 hg h2 hJ
  let c := pulledCharts (A.R.familyCharts A.m) φ α
  have hlabel (t : Coord n) (h : t ∈ U) :
      stablePair L (c t) H e F (u t) ∧ CTWLabel o (c t) L (u t) (w t).2.val :=
    hl t (hU h) (φ t) (α t) (hm t h).1 fun i x hx => hd i t h x hx
  have hr := s.realize (c := c) (F := F) a pr hG ho hU
    (fun t h => (hlabel t h).1) hc' hC
  refine ⟨U,ho,ht,hU,labeled_family ho hc hg h2 hr ?_ ⟨o,α,?_⟩⟩
  · refine N.stable (openParam _ V.isOpen) (openParam U ho) (fun t => (w t.val).1) (fun t => ⟨t.val,hU t.property⟩) hp ?_
    exact ⟨continuous_subtype_val.subtype_mk _,fun t =>
      ⟨fun z => z,Eventually.of_forall (fun _ => differentiableAt_id),
        Eventually.of_forall (fun _ => rfl)⟩⟩
  · intro t h
    have he : φ t = (w t).1 :=
      ChartLabel.ctw_parameter A hg h2 (hm t h).1 (b := φ t) (hlabel t h).2
    refine ⟨(hm t h).1,?_,(hlabel t h).2⟩
    change markedCurveCharts _ (A.R.familyCharts A.m (φ t)) = _
    rw [he]
    rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
