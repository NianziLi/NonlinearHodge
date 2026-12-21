import NonlinearBKNMorphism.Analysis.Vanishing.VectorMetricAtlas
import NonlinearBKNMorphism.Analysis.Vanishing.VectorWindows

/-!
# Local trivializations on arbitrary neighborhoods

Each frame need only be defined on its own open neighborhood in the
base. The metric is tested on its constant columns. Holomorphicity of
transition maps and regularity of a section are manifold conditions on
these original neighborhoods, independent of the preferred chart sizes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S]

/-- A vector bundle specified by local frames on a neighborhood of
each point. The frame is never needed off its own neighborhood. -/
structure LocalFrames (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (V : S → Type*) [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)] where
  cover : Windows S
  frame : ∀ p s : S, s ∈ cover.patch p → W ≃ₗ[ℂ] V s

namespace LocalFrames

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    (L : LocalFrames W V) (u : ∀ s, V s)

open scoped Classical in
/-- A total function for expressing the differentiability predicates.
Only its values on the open domain of the given frame are used. -/
def basis (p s : S) : W ≃ₗ[ℂ] V s :=
  if h : s ∈ L.cover.patch p then L.frame p s h else L.frame s s (L.cover.mem s)

theorem basis_eq {p s : S} (h : s ∈ L.cover.patch p) : L.basis p s = L.frame p s h := by
  rw [basis,dite_eq_left h]

def coeff (p s : S) := (L.basis p s).symm (u s)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [ChartedSpace E S]

def Smooth : Prop := ∀ p a b, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞
  (fun s => inner ℂ (L.basis p s a) (L.basis p s b)) (L.cover.patch p)

def Regular : Prop := ∀ p, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (L.coeff u p) (L.cover.patch p)

def Holomorphic : Prop := ∀ p, MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,W) (L.coeff u p) (L.cover.patch p)

variable [FiniteDimensional ℂ W]

def change (p q s : S) : W →L[ℂ] W :=
  ((L.basis p s).trans (L.basis q s).symm).toContinuousLinearEquiv.toContinuousLinearMap

def Compatible : Prop := ∀ p q, MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,W →L[ℂ] W) (L.change p q)
  (L.cover.patch p ∩ L.cover.patch q)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

local instance framesSmooth : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S

variable {E} (hs : L.Smooth E)

/-- Coordinate frame on the restricted preferred chart. -/
def metric (p : S) : MetricFrame W V (L.cover.chart E p) where
  frame y := L.basis p ((chartAt E p).symm y)
  smooth := by
    intro a b y hy
    have h := (hs p a b).contMDiffAt ((L.cover.opened p).mem_nhds hy.2)
    have hg := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt E p).open_target.mem_nhds hy.1)
    exact (h.comp y hg).contDiffAt.contDiffWithinAt

omit [FiniteDimensional ℂ W] in
theorem regular (h : L.Regular u E) :
    let F := L.metric hs
    letI := L.cover.charts E
    MetricFrame.Regular F u := by
  intro F p y hy
  have hh := (h p).contMDiffAt ((L.cover.opened p).mem_nhds hy.2)
  have hg := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := p)).contMDiffAt
    ((chartAt E p).open_target.mem_nhds hy.1)
  exact (hh.comp y hg).contDiffAt

omit [FiniteDimensional ℂ W] in
theorem holomorphic (h : L.Holomorphic u E) :
    let F := L.metric hs
    letI := L.cover.charts E
    MetricFrame.Holomorphic F u := by
  intro F p y hy
  have hh := (h p).mdifferentiableAt ((L.cover.opened p).mem_nhds hy.2)
  have hg := (contMDiffOn_chart_symm (I := 𝓘(ℂ,E)) (n := 1) (x := p)).contMDiffAt
    ((chartAt E p).open_target.mem_nhds hy.1)
  exact ((hh.comp y (hg.mdifferentiableAt one_ne_zero)).differentiableAt).differentiableWithinAt

/-- Fiber transition in the restricted charts. -/
def transition (p q : S) (y : E) : W →L[ℂ] W :=
  let F := L.metric hs
  letI := L.cover.charts E
  Metric.matrix (MetricFrame.transition F p q) y

theorem transition_eq {p q : S} {y : E}
    (hy : (chartAt E p).symm y ∈ (L.cover.chart E q).source) :
    L.transition hs p q y = L.change p q ((chartAt E p).symm y) := by
  let F := L.metric hs
  let e := L.cover.chart E q
  let t := (chartAt E p).symm y
  let _ := L.cover.charts E
  ext a
  let z := fun s => L.basis p s a
  have h := MetricFrame.transition_apply F z (p := p) (q := q) (x := y) hy
  change L.coeff z q (e.symm (e t)) =
    (MetricFrame.transition F p q y) ((L.basis p t).symm (L.basis p t a)) at h
  rw [e.left_inv hy,LinearEquiv.symm_apply_apply] at h
  exact h.symm

theorem compatible (h : L.Compatible E) :
    let F := L.metric hs
    letI := L.cover.charts E
    MetricFrame.Compatible F := by
  intro F p q
  let e := L.cover.chart E p
  let d := L.cover.chart E q
  let U := e.target ∩ e.symm ⁻¹' d.source
  have ho : IsOpen U := e.isOpen_inter_preimage_symm d.open_source
  change DifferentiableOn ℂ (L.transition hs p q) U
  intro y hy
  have hh := (h p q).mdifferentiableAt (((L.cover.opened p).inter
    (L.cover.opened q)).mem_nhds (show e.symm y ∈ L.cover.patch p ∩ L.cover.patch q from
      ⟨hy.1.2,hy.2.2⟩))
  have hg := (contMDiffOn_chart_symm (I := 𝓘(ℂ,E)) (n := 1) (x := p)).contMDiffAt
    ((chartAt E p).open_target.mem_nhds hy.1.1)
  apply DifferentiableAt.differentiableWithinAt
  apply ((hh.comp y (hg.mdifferentiableAt one_ne_zero)).differentiableAt).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hy] with x hx using L.transition_eq hs hx.2

end LocalFrames

end NonlinearBKNMorphism.Vanishing.Vector
