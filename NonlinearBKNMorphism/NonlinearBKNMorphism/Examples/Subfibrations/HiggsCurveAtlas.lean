import NonlinearBKNMorphism.Examples.Subfibrations.HiggsMetric
import NonlinearBKNMorphism.Cohomology.Sections.ChernDegree
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernMetricChange

/-!
# The two holomorphic line summands on the actual curve

The given holomorphic coordinates determine a complex manifold structure.
Each line metric gives a Bochner line atlas with the original transition
functions and the prescribed squared length. The Chern degree is defined
by the exterior integral, independently of the chosen line metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Matrix Complex Bochner Coupling.Global Subfibrations
open scoped Topology ComplexConjugate ContDiff Manifold

variable {S ι : Type*} [TopologicalSpace S] (E : Bundle S ι)

@[instance_reducible] def surface : ChartedSpace ℂ S where
  atlas := Set.range E.e
  chartAt x := E.e (E.cover x).choose
  mem_chart_source x := (E.cover x).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

theorem complex_surface : letI := E.surface; IsManifold 𝓘(ℂ,ℂ) 1 S := by
  let := E.surface
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  intro z hz
  have hi : z ∈ (E.e i).target := hz.1.1
  have hj : (E.e i).symm z ∈ (E.e j).source := hz.1.2
  have he := E.analytic i j _ ((E.e i).map_target hi) hj
  rw [(E.e i).right_inv hi] at he
  exact he.contDiffAt.contDiffWithinAt

/-- A centered choice from the original chart cover. The canonical
choice uses the charted space constructed above. -/
structure Centers [ChartedSpace ℂ S] where
  idx : S → ι
  eq_chart : ∀ x, chartAt ℂ x = E.e (idx x)

def centers : letI := E.surface; E.Centers :=
  letI := E.surface
  ⟨fun x => (E.cover x).choose,fun _ => rfl⟩

variable {E} [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (c : E.Centers)

local instance curveReal : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S

namespace Centers

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem mem (x : S) : x ∈ (E.e (c.idx x)).source :=
  c.eq_chart x ▸ mem_chart_source ℂ x

include c in
theorem smooth_chart {i : ι} {x : S} (hi : x ∈ (E.e i).source) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (E.e i) x := by
  let p := E.e i ∘ (E.e (c.idx x)).symm
  have hp : AnalyticAt ℂ p (E.e (c.idx x) x) :=
    E.analytic _ _ x (c.mem x) hi
  have hc : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (E.e (c.idx x)) x := by
    rw [← c.eq_chart]
    exact contMDiffOn_chart.contMDiffAt ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ _))
  apply (((hp.contDiffAt.restrict_scalars ℝ).contMDiffAt).comp x hc).congr_of_eventuallyEq
  filter_upwards [(E.e (c.idx x)).open_source.mem_nhds (c.mem x)] with y hy
  simp only [p,Function.comp_apply,(E.e (c.idx x)).left_inv hy]

include c in
theorem complex_chart {i : ι} {x : S} (hi : x ∈ (E.e i).source) :
    MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (E.e i) x := by
  let p := E.e i ∘ (E.e (c.idx x)).symm
  have hp : AnalyticAt ℂ p (E.e (c.idx x) x) := E.analytic _ _ x (c.mem x) hi
  have hc : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (E.e (c.idx x)) x := by
    rw [← c.eq_chart]
    exact (mdifferentiable_chart x).mdifferentiableAt (mem_chart_source _ _)
  apply ((mdifferentiableAt_iff_differentiableAt.mpr hp.differentiableAt).comp x hc).congr_of_eventuallyEq
  filter_upwards [(E.e (c.idx x)).open_source.mem_nhds (c.mem x)] with y hy
  simp only [p,Function.comp_apply,(E.e (c.idx x)).left_inv hy]

include c in
theorem regular {i : ι} {f : S → ℂ} {x : S} (hi : x ∈ (E.e i).source)
    (hf : AnalyticAt ℂ (f ∘ (E.e i).symm) (E.e i x)) :
    Bochner.Line.Regular (B := ℂ) f x := by
  have he : f =ᶠ[𝓝 x] (f ∘ (E.e i).symm) ∘ E.e i :=
    ((E.e i).open_source.eventually_mem hi).mono fun _ hy => by
      simp only [Function.comp_apply,(E.e i).left_inv hy]
  have hs : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f x :=
    ((hf.contDiffAt.restrict_scalars ℝ).contMDiffAt.comp x (c.smooth_chart hi)).congr_of_eventuallyEq he
  have hc : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) f x :=
    ((mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt).comp x
      (c.complex_chart hi)).congr_of_eventuallyEq he
  exact ⟨hs,fun v => complexJ_mfderiv hc (hs.mdifferentiableAt (by simp)) v⟩

open Arrow
variable (split : E.Split) {k : Fin 2} {a : ι → ℂ → ℂ} (ha : LineMetric E k a)

/-- In the atlas convention eⱼ = gᵢⱼ eᵢ, the transition is the j-to-i
entry of the original change of coordinates. -/
def line : Bochner.Line.Atlas ℂ S where
  U i := (E.e (c.idx i)).source
  opened i := (E.e (c.idx i)).open_source
  center := c.mem
  g i j x := E.g (c.idx j) (c.idx i) x k k
  reg i j x hi hj := c.regular hj (E.hol _ _ _ hj hi k k)
  diag i x hi := by rw [E.identity _ _ hi]; simp
  cocycle i j l x hi hj hl := by
    have h := congrFun (congrFun (E.cocycle _ _ _ _ hl hj hi) k) k
    obtain ⟨h₁,h₂⟩ := split _ _ x hj hi
    fin_cases k <;> simpa [Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂] using h
  h i x := (a (c.idx i) (E.e (c.idx i) x)).re
  pos i x hx := ha.positive _ _ ((E.e (c.idx i)).map_source hx)
  smooth i x hx :=
    (reCLM.contDiff.contDiffAt.comp _ (ha.smooth _ _ ((E.e (c.idx i)).map_source hx))).contMDiffAt.comp
      x (c.smooth_chart hx)
  metric i j x hi hj := by
    rw [ha.change _ _ x hj hi, mul_assoc, mul_left_comm, mul_comm (conj _), Complex.mul_conj,
      Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Complex.sq_norm]

end Centers
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
