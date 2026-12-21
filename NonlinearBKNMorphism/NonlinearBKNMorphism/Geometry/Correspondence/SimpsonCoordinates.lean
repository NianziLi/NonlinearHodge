import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonTensor
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeFrame

/-!
# The original suspension in the new complex coordinates

The original flat sheet is carried by the inverse gauge to the
holomorphic product coordinates. At the center they have exactly
the same fiber coordinate, even if the fiber is disconnected.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}

local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "D" => atlas K

open ComplexFiberBundle.Geometry.HarmonicMetrics HiggsGerms
open NonlinearBKNMorphism.Dolbeault
open NzLean.DifferentialGeometry.Lemma232 (algebraBracket)
open NzLean.NonlinearHarmonicMetrics.Lemma54 (unitProduct)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
set_option maxSynthPendingDepth 6

variable {R : Reduction L} {A : Sheets K}

local notation "M" => R.p.G.model
local notation "H" => R.p.G.carrier
local notation "IG" => 𝓘(ℂ,R.p.G.model)
local notation "IB" => 𝓘(ℂ,B)
local notation "IY" => 𝓘(ℂ,V)

namespace SimpsonGauges

open SimpsonRealization.GaugeFrame
variable (P : SimpsonGauges R A)
local notation "Z" => P.gauged.total
local notation "IZ" => 𝓘(ℂ,P.gauged.total.model)
local notation "o₀" => HiggsGerms.center K

def pointAt (s : S) (y : Y) : (Z).carrier :=
  P.gauged.insert s (o₀ s) y

theorem pointAt_eq (s : S) (y : Y) :
    P.pointAt s y = P.gauged.identify
      (L.bracket (K.toPaths.symm (A.lift s (o₀ s))) y) := P.place_center s y

theorem project_pointAt (s : S) (y : Y) :
    P.gauged.project (P.pointAt s y) = s :=
  (P.gauged.projection_insert s _ (P.patch s).center y).trans
    ((chartAt B s).left_inv (mem_chart_source _ _))

theorem label_pointAt (s : S) (y : Y) :
    P.gauged.label (P.pointAt s y) = y := by
  change (P.patch (P.gauged.project (P.pointAt s y))).fiber (P.pointAt s y) = _
  rw [P.project_pointAt]
  exact (P.patch s).fiber_place (P.patch s).center y

theorem coord_pointAt (s : S) (y : Y) :
    chartAt (Z).model (P.pointAt s y) = (P.patch s).coord y := by
  change (P.patch (P.gauged.project (P.pointAt s y))).coord (P.gauged.label (P.pointAt s y)) = _
  rw [P.project_pointAt,P.label_pointAt]

theorem center_pointAt (s : S) (y : Y) :
    chartAt (Z).model (P.pointAt s y) (P.pointAt s y) = (o₀ s, chartAt V y y) := by
  rw [P.gauged.coordinates,P.project_pointAt,P.label_pointAt]
  rfl

def flat (s : S) (y : Y) (z : B × V) : (Z).carrier :=
  P.gauged.identify (L.bracket (K.toPaths.symm (A.lift s z.1)) ((chartAt V y).symm z.2))

theorem flat_continuous (s : S) (y : Y) :
    ContinuousAt (P.flat s y) (o₀ s,chartAt V y y) := by
  have h₁ := ((P.patch s).regular.continuousAt ((P.patch s).isOpen.mem_nhds (P.patch s).center))
  have h₂ := (chartAt V y).continuousAt_symm ((chartAt V y).map_source (mem_chart_source _ _))
  let f (z : B × V) := ((P.patch s).path z.1,(chartAt V y).symm z.2)
  have hf : ContinuousAt f (o₀ s,chartAt V y y) :=
    (h₁.comp (f := Prod.fst) continuousAt_fst).prodMk (h₂.comp (f := Prod.snd) continuousAt_snd)
  exact ((D).point_continuous L).continuousAt.comp (f := f) hf

theorem in_gauge (s : S) (y : Y) :
    let _ := L.analyticAction R.p
    chartAt (Z).model (P.pointAt s y) ∘ P.flat s y =ᶠ[𝓝 (o₀ s,chartAt V y y)]
      direct R.p.G L.Y (P.g s) y := by
  let _ := L.analyticAction R.p
  rw [P.coord_pointAt]
  have hb : ∀ᶠ z : B × V in 𝓝 (o₀ s,chartAt V y y), z.1 ∈ (P.patch s).domain :=
    continuousAt_fst.eventually ((P.patch s).isOpen.eventually_mem (P.patch s).center)
  filter_upwards [hb] with z hz
  let u := (P.g s z.1)⁻¹ • (chartAt V y).symm z.2
  have he : (P.patch s).place z.1 u = P.flat s y z := by
    rw [P.place]
    dsimp only [u]
    rw [smul_inv_smul]
    rfl
  rw [Function.comp_apply,← he]
  exact Prod.ext ((P.patch s).base_place hz u)
    (congrArg (chartAt V y) ((P.patch s).fiber_place hz u))

theorem out_of_gauge (s : S) (y : Y) :
    let _ := L.analyticAction R.p
    ∀ᶠ z in 𝓝 (o₀ s,chartAt V y y),
      P.flat s y (backward R.p.G L.Y (P.g s) y z) =
        (chartAt (Z).model (P.pointAt s y)).symm z := by
  let _ := L.analyticAction R.p
  rw [P.coord_pointAt]
  have hg := (P.equations s _ (P.mem s)).2.1.continuousAt
  have h₁ : ContinuousAt (fun z : B × V => P.g s z.1) (o₀ s,chartAt V y y) :=
    hg.comp (f := Prod.fst) continuousAt_fst
  have h₂ : ContinuousAt (fun z : B × V => (chartAt V y).symm z.2) (o₀ s,chartAt V y y) :=
    ((chartAt V y).continuousAt_symm ((chartAt V y).map_source (mem_chart_source _ _))).comp
      (f := Prod.snd) continuousAt_snd
  let h (z : B × V) := P.g s z.1 • (chartAt V y).symm z.2
  have hc : ContinuousAt h (o₀ s,chartAt V y y) :=
    (action_holomorphic R).continuous.continuousAt.comp
      (f := fun z : B × V => (P.g s z.1,(chartAt V y).symm z.2)) (h₁.prodMk h₂)
  have he : h (o₀ s,chartAt V y y) ∈ (chartAt V y).source := by
    dsimp only [h]
    rw [P.normalized,one_smul,(chartAt V y).left_inv (mem_chart_source _ _)]
    exact mem_chart_source _ _
  filter_upwards [hc.eventually ((chartAt V y).open_source.eventually_mem he)] with z hz
  refine Eq.trans ?_ (P.place s z.1 ((chartAt V y).symm z.2)).symm
  exact congrArg (fun u => (D).identity L (L.bracket (K.toPaths.symm (A.lift s z.1)) u))
    ((chartAt V y).left_inv hz)

end SimpsonGauges
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
