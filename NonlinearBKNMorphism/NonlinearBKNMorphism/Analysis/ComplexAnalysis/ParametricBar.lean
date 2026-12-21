import NonlinearBKNMorphism.Analysis.ComplexAnalysis.ParametricDisk
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.ParametricCoordinates

/-! # One-variable Koszul–Malgrange with holomorphic parameter directions -/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault
open Filter Set Metric Topology
open scoped BoundedContinuousFunction ContDiff
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B]

namespace ParametricBar

variable {x : E} {A : E → B →L[ℂ] B} (hA : ContDiff ℝ ∞ A)
  (v : E) (S : Set E) (b : B)

private theorem choose_nonzero {X : Type*} [TopologicalSpace X] {x : X}
    (P : X → ℝ → Prop) (Q : ℝ → Prop)
    (hp : ∀ᶠ q : X × ℝ in 𝓝 (x,0), P q.1 q.2) (hq : ∀ᶠ r in 𝓝 0, Q r) :
    ∃ r : ℝ, r ≠ 0 ∧ Q r ∧ ∀ᶠ p in 𝓝 x, P p r := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp hp
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ t ∧ Q r :=
    (Filter.Eventually.and ht hq).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr₀,hrt,hrV⟩ := (hpos.and hr).exists
  refine ⟨r, ne_of_gt hr₀, hrV, ?_⟩
  filter_upwards [hs] with p hps
  exact hst (show (p,r) ∈ s ×ˢ t from ⟨hps,hrt⟩)

/-- Choose a nonzero scale at which the coefficient is small and the prescribed
parameter equations hold uniformly over the support of the cutoff. -/
theorem choose_scale (hS : ∀ᶠ p in 𝓝 x, ∀ w ∈ S, barD A p w = 0)
    {V : Set B} (hV : V ∈ 𝓝 b) :
    ∃ r : ℝ, r ≠ 0 ∧ sol hA v b (0,x,r) ∈ V ∧
      ∀ᶠ p in 𝓝 x, Good hA v p r ∧
        ∀ t ∈ closedBall (0 : ℂ) 2, ∀ w ∈ S, barD A (p + r • t • v) w = 0 := by
  have hg := good_near hA v x
  have hh := hg.and (near_disk v hS)
  have hc := (sol_smooth hA v b (q := (0,x,0)) hg.self_of_nhds).continuousAt
  have h0 : Tendsto (fun r : ℝ => sol hA v b (0,x,r)) (𝓝 0) (𝓝 b) := by
    have hi : ContinuousAt (fun r : ℝ => ((0 : ℂ), x, r)) 0 := by fun_prop
    have he := hc.comp (f := fun r : ℝ => ((0 : ℂ), x, r)) hi
    simpa only [Function.comp_def, sol_zero] using he.tendsto
  exact choose_nonzero (fun p r => Good hA v p r ∧
    ∀ t ∈ closedBall (0 : ℂ) 2, ∀ w ∈ S, barD A (p + r • t • v) w = 0)
    (fun r => sol hA v b (0,x,r) ∈ V) hh (h0 hV)

include hA in
theorem solve_global (l : E →L[ℂ] ℂ) (hl : l v = 1) (hlS : ∀ w ∈ S, l w = 0)
    (hS : ∀ᶠ p in 𝓝 x, ∀ w ∈ S, barD A p w = 0)
    {V : Set B} (hV : V ∈ 𝓝 b) :
    ∃ u : E → B, u x ∈ V ∧ ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ u p ∧
      barD u p v = A p (u p) ∧ ∀ w ∈ S, barD u p w = 0 := by
  obtain ⟨r,hr,hrV,hp⟩ := choose_scale hA v S b hS hV
  let j := splitLine x v l r
  let f := fun q : ℂ × E => sol hA v b (q.1,q.2,r)
  have hj : ContDiff ℝ ∞ j := splitLine_smooth x v l r
  have ht : Tendsto j (𝓝 x) (𝓝 (0,x)) := by
    simpa only [j, splitLine_self] using hj.continuous.tendsto x
  refine ⟨f ∘ j, ?_, ?_⟩
  · simpa only [Function.comp_apply, j, f, splitLine_self] using hrV
  have hz : Tendsto (fun y => (j y).1) (𝓝 x) (𝓝 0) :=
    (continuous_fst.tendsto (0,x)).comp ht
  have ht' : Tendsto (fun y => (j y).2) (𝓝 x) (𝓝 x) :=
    (continuous_snd.tendsto (0,x)).comp ht
  have hunit : ∀ᶠ y in 𝓝 x, ‖(j y).1‖ < 1 :=
    hz.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [hunit, ht'.eventually hp] with y hy h
  obtain ⟨hg,hw⟩ := h
  have hf : ContDiffAt ℝ ∞ f (j y) := by
    have hi : ContDiffAt ℝ ∞ (fun q : ℂ × E => (q.1,q.2,r)) (j y) := by fun_prop
    exact (sol_smooth hA v b (q := ((j y).1,(j y).2,r)) hg).comp (j y) hi
  have hd := hf.differentiableAt (by simp)
  refine ⟨hf.comp y hj.contDiffAt, ?_, ?_⟩
  · have h1 := bar_splitLine_axis x v l r hl (f := f) (y := y) hd
    refine h1.trans ?_
    change r⁻¹ • barD (fun z => sol hA v b (z,(j y).2,r)) (j y).1 1 = _
    rw [sol_bar_disk hA v b hg hy, inv_smul_smul₀ hr]
    have hjoin : (j y).2 + r • (j y).1 • v = y := splitLine_join x v l r hr y
    rw [hjoin]
    rfl
  · intro w hwS
    exact (bar_splitLine_param x v l r (hlS w hwS) (f := f) (y := y) hd).trans
      (sol_bar_param hA v b hg (j y).1 w (fun z hz => hw z hz w hwS))

end ParametricBar

/-- Solve a linear Dolbeault equation along one complex direction, preserving
holomorphicity along every prescribed direction in the kernel of the coordinate.
The value at the centre can be kept in any neighborhood of the chosen vector. -/
theorem exists_parametric_bar {x : E} {A : E → B →L[ℂ] B}
    (v : E) (l : E →L[ℂ] ℂ) (hl : l v = 1) (S : Set E) (hS : ∀ w ∈ S, l w = 0)
    (hs : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ A p)
    (hA : ∀ᶠ p in 𝓝 x, ∀ w ∈ S, barD A p w = 0) (b : B) {V : Set B} (hV : V ∈ 𝓝 b) :
    ∃ u : E → B, u x ∈ V ∧ ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ u p ∧
      barD u p v = A p (u p) ∧ ∀ w ∈ S, barD u p w = 0 := by
  obtain ⟨C,hC,he⟩ := ParametricBar.globalize hs
  have hbar : ∀ᶠ p in 𝓝 x, ∀ w ∈ S, barD C p w = 0 := by
    filter_upwards [barD_eventuallyEq he, hA] with p hp h w hw
    exact (congrFun hp w).trans (h w hw)
  obtain ⟨u,hu,hsu⟩ := ParametricBar.solve_global hC v S b l hl hS hbar hV
  refine ⟨u,hu,?_⟩
  filter_upwards [hsu,he] with p hp h
  rw [← h]
  exact hp

end NonlinearBKNMorphism.Dolbeault
