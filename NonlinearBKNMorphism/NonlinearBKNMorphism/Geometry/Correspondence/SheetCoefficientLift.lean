import NonlinearBKNMorphism.Geometry.Correspondence.SheetCoefficient

/-!
# The reduced connection in any lifted base chart

Compare the chosen lift of a base chart with the translated axis of
the suspension by a single deck transformation. The gauge equation is
needed only as a germ of equality of cosets. Differentiability of the
representative is used just at the center.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)

open GeometricData Axes FiberFrame

local notation "X" => CoverAtlas.Space (atlas K) L

local notation "A" => B × V
local notation "JB" => 𝓘(ℝ,B)
local notation "JE" => 𝓘(ℝ,E)
local notation "dev" => development K L

private theorem axis_center (x : X) :
    ((0 : B),(0 : V)) ∈ domain L x ∧
      endpoint (slicePath L x 0) = (atlas K).project L x := by
  let s := (atlas K).project L x
  have hs : s ∈ (atlas K).sheet (Axes.path L x) := ((atlas K).chart_cover L x).choose_spec
  have hc : s ∈ (baseChart L x).source := mem_chart_source _ _
  have ho : (baseChart L x).symm (Axes.origin L x + 0) = s := by
    rw [add_zero]
    exact (baseChart L x).left_inv hc
  constructor
  · change (Axes.origin L x + 0 ∈ (baseChart L x).target ∧
      (baseChart L x).symm (Axes.origin L x + 0) ∈ (atlas K).sheet (Axes.path L x)) ∧
        (0 : V) ∈ Metric.ball 0 1
    rw [ho,add_zero]
    exact ⟨⟨(baseChart L x).map_source hc,hs⟩,Metric.mem_ball_self zero_lt_one⟩
  · rw [slicePath,ho]
    exact (atlas K).sheet_proj hs

private theorem slice_deck (x : X) {s : S}
    (hx : (atlas K).project L x = s) (τ : B → PathCover K)
    (hc : ContinuousAt τ (chartAt B s s))
    (hτ : ∀ᶠ z in 𝓝 (chartAt B s s), endpoint (τ z) = (chartAt B s).symm z) :
    ∃ γ : K.PiOne, ∀ᶠ t in 𝓝 (0 : B),
      slicePath L x t = γ • τ (chartAt B s s + t) := by
  let o := chartAt B s s
  let q := slicePath L x 0
  have hp : endpoint (τ o) = s := hτ.self_of_nhds.trans
    ((chartAt B s).left_inv (mem_chart_source _ _))
  have hq : endpoint q = s := (axis_center x).2.trans hx
  obtain ⟨γ,hγ⟩ : ∃ γ : K.PiOne, γ • τ o = q :=
    CoverAtlas.transitive (K := K) (p := τ o) (q := q) (hp.trans hq.symm)
  have h₁ : Tendsto (slicePath L x) (𝓝 0) (𝓝 q) :=
    (slicePath_smooth L x (axis_center x).1).continuousAt
  have ht : Tendsto (fun t => o + t) (𝓝 0) (𝓝 o) := by
    have h : Tendsto (fun t : B => o + t) (𝓝 0) (𝓝 (o + 0)) :=
      (continuous_const.add continuous_id).tendsto _
    rwa [add_zero] at h
  have h₂ : Tendsto (fun t => γ • τ (o + t)) (𝓝 0) (𝓝 q) := by
    rw [← hγ]
    exact ((continuous_deck γ).tendsto _).comp (hc.tendsto.comp ht)
  have hd : ∀ᶠ t in 𝓝 (0 : B), (t,(0 : V)) ∈ domain L x :=
    (continuousAt_id.prodMk continuousAt_const).eventually
      ((domain L x).isOpen.eventually_mem (axis_center x).1)
  refine ⟨γ,?_⟩
  filter_upwards [h₁.eventually ((atlas K).left q),h₂.eventually ((atlas K).left q),
    ht.eventually hτ,hd] with t h₃ h₄ h₅ h₆
  have he : endpoint (slicePath L x t) = endpoint (γ • τ (o + t)) := by
    change endpoint (slicePath L x t) = endpoint (τ (o + t))
    have hh : endpoint (slicePath L x t) = (baseChart L x).symm (Axes.origin L x + t) :=
      (atlas K).sheet_proj h₆.1.2
    rw [hh,h₅]
    unfold Axes.origin baseChart
    rw [hx]
  exact h₃.symm.trans ((congrArg ((atlas K).branch q) he).trans h₄)

namespace SmoothReduction

variable {m} (r : m.SmoothReduction) [Nonempty L.Y.carrier]

private theorem axis_lift (x : X) {g : B → G} (hg : MDifferentiableAt JB JE g 0)
    (hr : ∀ᶠ z in 𝓝 (0 : B), QuotientGroup.mk (g z) = r.orbit (slicePath L x z))
    (v : B) (y : Y) :
    let p := slicePath L x 0
    (r.connection.lift ((atlas K).point L p y) v : A) =
      (v,0) + (show A from ((dev).vf p y (fundamental G E V y (m.coefficient g 0 v))).val) := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  let _ := smoothGroupAction L (MatrixModel.coordinates.{u} L.G)
  have hi := m.inclusion.mdifferentiable (by simp) 1
  have horb := inverseOrbitHol L (MatrixModel.coordinates.{u} L.G)
  obtain ⟨hd,hp⟩ := axis_center x
  have he := r.coefficient_eq x 0 hd g hg (by
    filter_upwards [hr] with t ht
    unfold HarmonicReduction.family
    rw [← ht]
    rfl)
  let p := slicePath L x 0
  let z := (atlas K).point L p y
  let s := (atlas K).project L x
  have hf := r.data.in_flat_frame m.kahler r.charts r.cartan hi horb x 0 hd.1 y v
  rw [← he] at hf
  change (r.connection.lift z (baseAxis s (axisCoord s v) (endpoint p)) : A) -
      ((realConnection L).lift z (baseAxis s (axisCoord s v) (endpoint p)) : A) =
    (show A from ((dev).vf p y (fundamental G E V y (m.coefficient g 0 v))).val) at hf
  have hm : endpoint p = s := hp
  have h₀ : ((realConnection L).lift z v : A) = (v,0) :=
    (atlas K).horizontal_eq_inl L z v
  rw [hm,GeometricData.center_axis,h₀] at hf
  exact (sub_eq_iff_eq_add'.mp hf)

/-- The lift in the flat frame of an arbitrary local section of the
universal cover. At the chart center the base part is the identity.
The vertical part is the fundamental field of the matrix coefficient. -/
theorem lift_coefficient (s : S) (τ : B → PathCover K)
    (hc : ContinuousAt τ (chartAt B s s))
    (hτ : ∀ᶠ z in 𝓝 (chartAt B s s), endpoint (τ z) = (chartAt B s).symm z)
    (g : B → G) (hg : MDifferentiableAt JB JE g (chartAt B s s))
    (hr : ∀ᶠ z in 𝓝 (chartAt B s s), QuotientGroup.mk (g z) = r.orbit (τ z))
    (v : B) (y : Y) :
    let o := chartAt B s s
    let p := τ o
    (r.connection.lift ((atlas K).point L p y) v : A) =
      (v,0) + (show A from ((dev).vf p y (fundamental G E V y (m.coefficient g o v))).val) := by
  let o := chartAt B s s
  let p := τ o
  let x := (atlas K).point L p y
  have hx : (atlas K).project L x = s := hτ.self_of_nhds.trans
    ((chartAt B s).left_inv (mem_chart_source _ _))
  obtain ⟨γ,hγ⟩ := slice_deck x hx τ hc hτ
  let f := fun z => L.ρ γ * g (o + z)
  have ht : Tendsto (fun t => o + t) (𝓝 0) (𝓝 o) := by
    have h : Tendsto (fun t : B => o + t) (𝓝 0) (𝓝 (o + 0)) :=
      (continuous_const.add continuous_id).tendsto _
    rwa [add_zero] at h
  have hf : ∀ᶠ z in 𝓝 (0 : B), QuotientGroup.mk (f z) = r.orbit (slicePath L x z) := by
    filter_upwards [hγ,ht.eventually hr] with z hz hz'
    rw [hz,r.equivariant,← hz']
    rfl
  have he := r.axis_lift x (translate_diff (L.ρ γ) hg) hf v (L.ρ γ • y)
  have hp : slicePath L x 0 = γ • p := by
    simpa only [add_zero] using hγ.self_of_nhds
  have hd : (atlas K).point L (γ • p) (L.ρ γ • y) = x := ((dev).deck p γ y).symm
  dsimp only at he
  rw [hp,hd,m.coefficient_translate (L.ρ γ) hg] at he
  exact he.trans (congrArg (fun u : A => (v,0) + u)
    (deck_vertical (L := L) γ p y (m.coefficient g o v)))

end SmoothReduction
end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
