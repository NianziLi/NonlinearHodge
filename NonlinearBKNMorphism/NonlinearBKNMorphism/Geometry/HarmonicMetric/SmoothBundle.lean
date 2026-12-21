module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smoothness of the vertical bundle along a section

A unitary frame is smooth over the reals. Its changes of frame are complex
linear on fibers and need not be holomorphic on the base. We take the
real restriction of the complex bundle core, without changing any of its
underlying coordinate maps or their topology.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric

variable {S ι B E : Type*} [TopologicalSpace S]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem jet_smooth {W : FieldCoeff B E} {s : B}
    (h : ∀ᶠ t in 𝓝 s, Regular W t) (hW : ContDiffAt ℝ ∞ W (s,0)) :
    ContDiffAt ℝ ∞ (fun t => (jet W t).restrictScalars ℝ) s := by
  have hg : ContDiffAt ℝ ∞ (fun t : B => (t,(0:E))) s :=
    contDiffAt_id.prodMk contDiffAt_const
  have hd := hW.fderiv_right (m := ∞) (by simp)
  have he : (fun t => (jet W t).restrictScalars ℝ) =ᶠ[𝓝 s]
      fun t => (fderiv ℝ W (t,0)).comp (ContinuousLinearMap.inr ℝ B E) := by
    filter_upwards [h] with t ht
    ext e
    exact jet_eq ht e
  exact ((hd.comp s hg).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ B E))).congr_of_eventuallyEq he

namespace AdaptedAtlas

variable (A : AdaptedAtlas S ι B E)

def realBundle : VectorBundleCore ℝ S E ι where
  baseSet := A.verticalBundle.baseSet
  isOpen_baseSet := A.verticalBundle.isOpen_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.covers
  coordChange i j x := (A.frame i j x).restrictScalars ℝ
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.isEmbedding_restrictScalars ℝ).continuous.comp_continuousOn
      (A.frame_continuous i j)
  coordChange_self := A.verticalBundle.coordChange_self
  coordChange_comp := A.verticalBundle.coordChange_comp

theorem underlying_bundle :
    A.realBundle.toFiberBundleCore = A.verticalBundle.toFiberBundleCore := rfl

variable [ChartedSpace B S]

/-- Smoothness of the base charts and the original nonlinear coordinate
changes at the section. No derivative-transition regularity is assumed. -/
structure Smooth : Prop where
  base : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.baseChart i) (A.baseChart i).source
  change : ∀ i j x, x ∈ (A.baseChart i).source → x ∈ (A.baseChart j).source →
    ContDiffAt ℝ ∞ (A.change i j) (A.baseChart i x,0)

theorem smooth_core (h : A.Smooth) :
    A.realBundle.IsContMDiff 𝓘(ℝ,B) ∞ := by
  constructor
  intro i j x hx
  obtain ⟨hi,hj⟩ := hx
  change x ∈ (A.baseChart i).source at hi
  change x ∈ (A.baseChart j).source at hj
  have ht := (A.baseChart i).map_source hi
  have ha : ∀ᶠ t in 𝓝 (A.baseChart i x), Regular (A.change i j) t := by
    have hb := (A.baseChart i).symm.continuousAt ht
    have hj' : (A.baseChart i).symm (A.baseChart i x) ∈ (A.baseChart j).source := by
      rwa [(A.baseChart i).left_inv hi]
    filter_upwards [(A.baseChart i).open_target.eventually_mem ht,
      hb.eventually ((A.baseChart j).open_source.eventually_mem hj')] with t ht' h'
    have d := (A.overlap i j ((A.baseChart i).symm t)
      ((A.baseChart i).map_target ht') h').regular
    rwa [(A.baseChart i).right_inv ht'] at d
  have dh := jet_smooth ha (h.change i j x hi hj)
  have dc := (h.base i).contMDiffAt ((A.baseChart i).open_source.mem_nhds hi)
  exact (dh.comp_contMDiffAt dc).contMDiffWithinAt

theorem smooth_bundle (h : A.Smooth) :
    ContMDiffVectorBundle ∞ E A.realBundle.Fiber 𝓘(ℝ,B) := by
  let _ := A.smooth_core h
  infer_instance

end AdaptedAtlas

end NonlinearBKNMorphism.HarmonicMetric
