import NonlinearBKNMorphism.Geometry.Correspondence.GaugePatch

/-!
# The complex atlas corresponding to the local gauges

Take one normalized product frame over each point. In particular the
preferred chart is centered in the preferred charts of the base and fiber.
This makes the projection differential the ordinary first projection.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}

local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "D" => atlas K

structure GaugedAtlas (L : ReductiveOfKahlerType K) where
  patch : ∀ s : K.S.carrier, GaugePatch L s
  compatible : ∀ s t y u z, z ∈ ((patch s).coord y).target →
    ((patch s).coord y).symm z ∈ ((patch t).coord u).source →
    DifferentiableAt ℂ ((patch t).coord u ∘ ((patch s).coord y).symm) z

namespace GaugedAtlas

variable (A : GaugedAtlas L)

def label (x : X) : Y := (A.patch ((D).project L x)).fiber x

def preferred (x : X) := (A.patch ((D).project L x)).coord (A.label x)

theorem mem (x : X) : x ∈ (A.preferred x).source :=
  ((A.patch _).source _ _).mpr ⟨(A.patch _).baseCenter,mem_chart_source _ _⟩

@[instance_reducible] def charts : ChartedSpace (B × V) X where
  atlas := {e | ∃ s y, e = (A.patch s).coord y}
  chartAt := A.preferred
  mem_chart_source := A.mem
  chart_mem_atlas _ := ⟨_,_,rfl⟩

theorem holomorphic : let _ := A.charts
    IsManifold 𝓘(ℂ,B × V) ω X := by
  let _ := A.charts
  let _ := FiniteDimensional.completeSpace ℂ (B × V)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨s,y,rfl⟩ ⟨t,u,rfl⟩
  let e := ((A.patch s).coord y).symm.trans ((A.patch t).coord u)
  have hd : DifferentiableOn ℂ e e.source :=
    fun z hz => (A.compatible s t y u z hz.1 hz.2).differentiableWithinAt
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,range_id,inter_univ]
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd e.open_source hd).contDiffOn
    e.open_source.uniqueDiffOn

def total : ComplexManifold.{0} where
  carrier := X
  model := B × V
  charted := A.charts
  smoothAtlas := A.holomorphic

def identify : L.Total ≃ A.total.carrier := (D).identity L

def project : A.total.carrier → S := (D).project L

theorem project_identify (t : L.Total) : A.project (A.identify t) = (L.projection t).as := rfl

theorem chart_eq (x : A.total.carrier) :
    chartAt A.total.model x = A.preferred x := rfl

theorem coordinates (x : A.total.carrier) :
    chartAt A.total.model x x =
      (chartAt B (A.project x) (A.project x), chartAt V (A.label x) (A.label x)) := rfl

theorem proj_inverse (x : A.total.carrier) (z : B × V)
    (hz : z ∈ (chartAt A.total.model x).target) :
    A.project ((chartAt A.total.model x).symm z) = (chartAt B (A.project x)).symm z.1 :=
  (A.patch (A.project x)).proj_place
    (((A.patch (A.project x)).range (A.label x) z).mp hz).1 _

local notation "IX" => 𝓘(ℂ,A.total.model)
local notation "IB" => 𝓘(ℂ,B)

theorem proj_derivative (x : A.total.carrier) :
    HasMFDerivAt IX IB A.project x (ContinuousLinearMap.fst ℂ B V) := by
  refine ⟨(D).continuous_project L |>.continuousAt,?_⟩
  let e := chartAt A.total.model x
  have h := e.map_source (mem_chart_source _ x)
  have he : writtenInExtChartAt IX IB x A.project =ᶠ[𝓝 (e x)] Prod.fst := by
    filter_upwards [e.open_target.eventually_mem h] with z hz
    change chartAt B (A.project x) (A.project (e.symm z)) = z.1
    rw [show A.project (e.symm z) = _ from A.proj_inverse x z hz]
    exact (chartAt B (A.project x)).right_inv
      ((A.patch (A.project x)).target (((A.patch (A.project x)).range (A.label x) z).mp hz).1)
  exact (hasFDerivAt_fst.congr_of_eventuallyEq he).hasFDerivWithinAt

def projection : ComplexManifold.HolomorphicMap A.total K.S :=
  ⟨A.project,fun x => (A.proj_derivative x).mdifferentiableAt⟩

theorem d_projection (x : A.total.carrier) :
    mfderiv IX IB A.projection x = ContinuousLinearMap.fst ℂ B V :=
  (A.proj_derivative x).mfderiv

theorem submersion (x : A.total.carrier) :
    Function.Surjective (mfderiv IX IB A.projection x) := by
  rw [A.d_projection]
  exact fun v => ⟨(v,0),rfl⟩

theorem onto [Nonempty L.Y.carrier] : Function.Surjective A.projection :=
  (D).project_surjective L (surjective K)

end GaugedAtlas
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
