import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyQuotient

/-!
# The holomorphic atlas of the suspension

Take products of a base chart and a chart of the reference manifold.
Locally the fiber transition is one fixed monodromy automorphism.
All charts used by the smooth bundle trivializations belong to the atlas.
-/


noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open Filter Set
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u w v
local instance atlasRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance atlasRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}} {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]

namespace CoverAtlas
variable (D : CoverAtlas K B R S)


variable (L : ReductiveOfKahlerType K) [D.ContinuousDeck]

def localChart (p : R) (s : S) (y : L.Y.carrier) :
    OpenPartialHomeomorph (D.Space L) (B × L.Y.model) :=
  (D.chart L p).trans ((chartAt B s).prod (chartAt L.Y.model y))

instance charts : ChartedSpace (B × L.Y.model) (D.Space L) where
  atlas := {e | ∃ p s y, e = D.localChart L p s y}
  chartAt x :=
    let p := (D.chart_cover L x).choose
    D.localChart L p (D.project L x) (D.coord L p x)
  mem_chart_source x := ⟨(D.chart_cover L x).choose_spec,mem_chart_source _ _,mem_chart_source _ _⟩
  chart_mem_atlas _ := ⟨_,_,_,rfl⟩

theorem localChart_mem (p : R) (s : S) (y : L.Y.carrier) :
    D.localChart L p s y ∈ atlas (B × L.Y.model) (D.Space L) := ⟨p,s,y,rfl⟩

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S]


omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
private theorem derivative (p q : R) (s t : S) (y z : L.Y.carrier) :
    DifferentiableOn ℂ ((D.localChart L p s y).symm.trans (D.localChart L q t z))
      ((D.localChart L p s y).symm.trans (D.localChart L q t z)).source := by
  intro w hw
  let a := chartAt B s
  let b := chartAt B t
  let c := chartAt L.Y.model y
  let d := chartAt L.Y.model z
  let u (r : B × L.Y.model) := (a.symm r.1,c.symm r.2)
  let e := D.chart L p
  let f := D.chart L q
  have hw₁ : w.1 ∈ a.target := hw.1.1.1
  have hw₂ : w.2 ∈ c.target := hw.1.1.2
  have hu : u w ∈ ((D.frame L p).symm.trans (D.frame L q)).source := ⟨hw.1.2,hw.2.1⟩
  obtain ⟨γ,hγ⟩ := D.overlap L hu
  have hm : f (e.symm (u w)) ∈ (b.prod d).source := hw.2.2
  have hx : f (e.symm (u w)) = ((u w).1,monodromy L γ (u w).2) := hγ.eq_of_nhds
  rw [hx] at hm
  have ha : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) a.symm w.1 :=
    (mdifferentiable_chart (I := 𝓘(ℂ,B)) s).symm.mdifferentiableAt hw₁
  have hc : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) c.symm w.2 :=
    (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) y).symm.mdifferentiableAt hw₂
  have hb : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) b (a.symm w.1) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,B)) t).mdifferentiableAt hm.1
  have hd : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) d (monodromy L γ (c.symm w.2)) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) z).mdifferentiableAt hm.2
  have h₁ := mdifferentiableAt_iff_differentiableAt.mp (hb.comp w.1 ha)
  have h₂ := mdifferentiableAt_iff_differentiableAt.mp
    (hd.comp w.2 ((monodromy_hol L γ _).comp w.2 hc))
  have ht : ContinuousAt u w :=
    (ha.continuousAt.comp continuousAt_fst).prodMk (hc.continuousAt.comp continuousAt_snd)
  have hh : DifferentiableAt ℂ (fun r => (b (u r).1,d (monodromy L γ (u r).2))) w :=
    (h₁.comp w differentiableAt_fst).prodMk (h₂.comp w differentiableAt_snd)
  refine (hh.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ht.eventually hγ] with r hr
  exact congrArg (b.prod d) hr


instance complexManifold :
    IsManifold 𝓘(ℂ,B × L.Y.model) ∞ (D.Space L) := by
  have := FiniteDimensional.completeSpace ℂ (B × L.Y.model)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,s,y,rfl⟩ ⟨q,t,z,rfl⟩
  have ho := ((D.localChart L p s y).symm.trans (D.localChart L q t z)).open_source
  exact ((MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (D.derivative L p q s t y z)).contDiffOn ho.uniqueDiffOn).mono fun _ h => h.1

instance realManifold :
    IsManifold 𝓘(ℝ,B × L.Y.model) ∞ (D.Space L) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,B × L.Y.model)) he he').1
  exact ContDiffOn.restrict_scalars ℝ h

theorem trivialization (p : R) :
    SmoothTrivialization (B := B) (V := L.Y.model) (D.project L) (D.sheet p) (D.chart L p) where
  open_base := D.sheet_open p
  source_eq := rfl
  target_eq := rfl
  over_base _ _ := rfl
  forward_smooth s y := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (D.localChart_mem L p s y))
  inverse_smooth s y := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,B × L.Y.model)) (n := ∞)
        (D.localChart_mem L p s y))
    exact h.mono fun _ hw => ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩


/-- A fixed covering point gives a holomorphic parameterization of
the corresponding fiber. -/
theorem point_hol (p : R) :
    MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,B × L.Y.model) (D.point L p) := by
  intro y
  let s := D.π p
  let a := chartAt B s
  let c := chartAt L.Y.model y
  let e := D.localChart L p s y
  let g := fun z => (a s,c z)
  have hg : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,B × L.Y.model) g y :=
    mdifferentiableAt_const.prodMk_space
      ((mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) y).mdifferentiableAt (mem_chart_source _ _))
  have hh (z : L.Y.carrier) : e (D.point L p z) = g z :=
    Prod.ext rfl (congrArg c ((D.inverse_near L p).self_of_nhds _))
  have hx (z : L.Y.carrier) (hz : z ∈ c.source) : D.point L p z ∈ e.source := by
    refine ⟨D.sheet_center p,mem_chart_source B s,?_⟩
    change D.coord L p (D.point L p z) ∈ c.source
    rw [(D.inverse_near L p).self_of_nhds]
    exact hz
  have ht : g y ∈ e.target := (hh y) ▸ e.map_source (hx y (mem_chart_source _ _))
  have he : ContMDiffAt 𝓘(ℂ,B × L.Y.model) 𝓘(ℂ,B × L.Y.model) ∞ e.symm (g y) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.localChart_mem L p s y)) ht
  apply ((he.mdifferentiableAt (by simp)).comp y hg).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem (mem_chart_source _ _)] with z hz
  exact (e.left_inv (hx z hz)).symm.trans (congrArg e.symm (hh z))


theorem project_hol :
    MDifferentiable 𝓘(ℂ,B × L.Y.model) 𝓘(ℂ,B) (D.project L) := by
  intro x
  obtain ⟨p,hp⟩ := D.chart_cover L x
  let s := D.project L x
  let y := D.coord L p x
  let e := D.localChart L p s y
  have hx : x ∈ e.source := ⟨hp,mem_chart_source _ _,mem_chart_source _ _⟩
  have hm : ContMDiffAt 𝓘(ℂ,B × L.Y.model) 𝓘(ℂ,B × L.Y.model) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.localChart_mem L p s y)) hx
  have hf : MDifferentiableAt 𝓘(ℂ,B × L.Y.model) 𝓘(ℂ,B) Prod.fst (e x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hs : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (chartAt B s).symm ((Prod.fst ∘ e) x) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,B)) s).symm.mdifferentiableAt
      ((chartAt B s).map_source (mem_chart_source _ _))
  apply (hs.comp x (hf.comp x (hm.mdifferentiableAt (by simp)))).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hx] with a ha
  exact ((chartAt B s).left_inv ha.2.1).symm

theorem project_smooth :
    ContMDiff 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B) ∞ (D.project L) :=
  real_smooth (D.project_hol L)

variable [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]

theorem coordinate_smooth (p : R) {x : D.Space L} (hp : x ∈ (D.chart L p).source) :
    ContMDiffAt 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,L.Y.model) ∞ (D.coord L p) x := by
  let s := D.project L x
  let y := D.coord L p x
  let e := D.localChart L p s y
  have hx : x ∈ e.source := ⟨hp,mem_chart_source _ _,mem_chart_source _ _⟩
  have hm : ContMDiffAt 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B × L.Y.model) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.localChart_mem L p s y)) hx
  have hf : ContMDiffAt 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,L.Y.model) ∞ Prod.snd (e x) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have hs : ContMDiffAt 𝓘(ℝ,L.Y.model) 𝓘(ℝ,L.Y.model) ∞ (chartAt L.Y.model y).symm
      ((Prod.snd ∘ e) x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      ((chartAt L.Y.model y).map_source (mem_chart_source _ _))
  apply (hs.comp x (hf.comp x hm)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hx] with a ha
  exact ((chartAt L.Y.model y).left_inv ha.2.2).symm


variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- The diagonal quotient map is smooth in both variables. -/
theorem point_smooth :
    ContMDiff (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) 𝓘(ℝ,B × L.Y.model) ∞
      (Function.uncurry (D.point L)) := by
  rintro ⟨p,y⟩
  let s := D.π p
  let a := chartAt B s
  let c := chartAt L.Y.model y
  let e := D.localChart L p s y
  have ha : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a s :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℝ,L.Y.model) 𝓘(ℝ,L.Y.model) ∞ c y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  let g := fun z : R × L.Y.carrier => (a (D.π z.1), c z.2)
  have hg : ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) 𝓘(ℝ,B × L.Y.model) ∞ g (p,y) :=
    ((ha.comp p (D.smooth p)).comp (p,y) contMDiffAt_fst).prodMk_space
      (hc.comp (p,y) contMDiffAt_snd)
  have hx : D.point L p y ∈ e.source := by
    refine ⟨D.sheet_center p,mem_chart_source B s,?_⟩
    change D.coord L p (D.point L p y) ∈ c.source
    rw [(D.inverse_near L p).self_of_nhds]
    exact mem_chart_source _ _
  have hv : ∀ᶠ z in 𝓝 (p,y), e (D.point L z.1 z.2) = g z := by
    filter_upwards [continuousAt_fst.eventually (D.inverse_near L p)] with z hz
    exact Prod.ext rfl (congrArg c (hz _))
  have htarget : g (p,y) ∈ e.target := hv.self_of_nhds ▸ e.map_source hx
  have he : ContMDiffAt 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B × L.Y.model) ∞ e.symm (g (p,y)) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.localChart_mem L p s y)) htarget
  apply (he.comp (p,y) hg).congr_of_eventuallyEq
  filter_upwards [hv,(D.point_continuous L).continuousAt.eventually (e.open_source.eventually_mem hx)]
    with z hz hz'
  exact (e.left_inv hz').symm.trans (congrArg e.symm hz)

end CoverAtlas
end NonlinearBKNMorphism.Graphs.Suspension
