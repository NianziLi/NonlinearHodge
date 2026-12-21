module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.CoordinateChange
public import Mathlib.Topology.VectorBundle.Basic

/-!
# Descent of the linearized harmonic data

An adapted atlas records the local equations of a nonlinear bundle in
fiberwise holomorphic coordinates around a section. The base changes are
those of an open cover by complex coordinates. The nonlinear cocycle is
only required on fiber germs. Its vertical derivative defines a Mathlib
`VectorBundleCore` over the original base. On this vector bundle the local
metric, Chern matrices, Higgs field and flat connection satisfy their
respective change-of-frame laws.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology InnerProduct

namespace NonlinearBKNMorphism.HarmonicMetric

variable {S ι B E : Type*} [TopologicalSpace S]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Continuity in operator norm, including the change from the total
real derivative to the complex vertical derivative. -/
lemma jet_continuousAt {W : FieldCoeff B E} {s : B}
    (h : ∀ᶠ t in 𝓝 s, Regular W t) : ContinuousAt (jet W) s := by
  have hg : ContinuousAt (fun t : B => (t,(0:E))) s :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have hd : ContinuousAt (fderiv ℝ W) (s,0) :=
    (h.self_of_nhds.smooth.fderiv_right (m := 1) (by norm_num)).continuousAt
  have he : (ContinuousLinearMap.restrictScalars ℝ ∘ jet W) =ᶠ[𝓝 s]
      fun t => (fderiv ℝ W (t,0)).comp (ContinuousLinearMap.inr ℝ B E) := by
    filter_upwards [h] with t ht
    ext e
    exact jet_eq ht e
  apply (ContinuousLinearMap.isEmbedding_restrictScalars ℝ).isInducing.continuousAt_iff.mpr
  exact ((hd.comp (f := fun t : B => (t,(0:E))) hg).clm_comp
    (continuousAt_const (y := ContinuousLinearMap.inr ℝ B E))).congr_of_eventuallyEq he

/-- A coordinate atlas centered on a section. The overlap equations
refer to the original nonlinear data, not to the sought linear bundle. -/
structure AdaptedAtlas (S ι B E : Type*) [TopologicalSpace S]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  baseChart : ι → OpenPartialHomeomorph S B
  indexAt : S → ι
  covers : ∀ x, x ∈ (baseChart (indexAt x)).source
  data : ι → Chart B E
  adapted : ∀ i t, t ∈ (baseChart i).target → (data i).AdaptedAt t
  change : ι → ι → FieldCoeff B E
  overlap : ∀ i j x, x ∈ (baseChart i).source → x ∈ (baseChart j).source →
    (data i).ChangeAt (data j) (baseChart j ∘ (baseChart i).symm) (change i j) (baseChart i x)
  identity : ∀ i x, x ∈ (baseChart i).source →
    ∀ᶠ z in 𝓝 (0:E), change i i (baseChart i x,z) = z
  cocycle : ∀ i j k x,
    x ∈ (baseChart i).source → x ∈ (baseChart j).source → x ∈ (baseChart k).source →
    ∀ᶠ z in 𝓝 (0:E), change i k (baseChart i x,z) =
      change j k (baseChart j x,change i j (baseChart i x,z))

namespace AdaptedAtlas

variable (A : AdaptedAtlas S ι B E)

def frame (i j : ι) (x : S) := jet (A.change i j) (A.baseChart i x)

def transition (i j : ι) := A.baseChart j ∘ (A.baseChart i).symm

lemma transition_at {i j : ι} {x : S} (hi : x ∈ (A.baseChart i).source) :
    A.transition i j (A.baseChart i x) = A.baseChart j x := by
  simp [transition, (A.baseChart i).left_inv hi]

lemma frame_continuous (i j : ι) :
    ContinuousOn (A.frame i j) ((A.baseChart i).source ∩ (A.baseChart j).source) := by
  rintro x ⟨hi,hj⟩
  have ht := (A.baseChart i).map_source hi
  have ha : ∀ᶠ t in 𝓝 (A.baseChart i x), Regular (A.change i j) t := by
    have hb := (A.baseChart i).symm.continuousAt ht
    have hj' : (A.baseChart i).symm (A.baseChart i x) ∈ (A.baseChart j).source := by
      rwa [(A.baseChart i).left_inv hi]
    filter_upwards [(A.baseChart i).open_target.eventually_mem ht,
      hb.eventually ((A.baseChart j).open_source.eventually_mem hj')] with t ht' h'
    have h := (A.overlap i j ((A.baseChart i).symm t)
      ((A.baseChart i).map_target ht') h').regular
    rwa [(A.baseChart i).right_inv ht'] at h
  exact ((jet_continuousAt ha).comp ((A.baseChart i).continuousAt hi)).continuousWithinAt

/-- The vertical tangent along the section, obtained from the derivative
of the actual coordinate transitions. -/
def verticalBundle : VectorBundleCore ℂ S E ι where
  baseSet i := (A.baseChart i).source
  isOpen_baseSet i := (A.baseChart i).open_source
  indexAt := A.indexAt
  mem_baseSet_at := A.covers
  coordChange := A.frame
  continuousOn_coordChange := A.frame_continuous
  coordChange_self i x hx e := DFunLike.congr_fun (jet_id (A.identity i x hx)) e
  coordChange_comp i j k x hx e := by
    have hij := A.overlap i j x hx.1.1 hx.1.2
    have hjk := A.overlap j k x hx.1.2 hx.2
    have h := jet_comp (P := A.change i k) hij.regular.hol.self_of_nhds
      hjk.regular.hol.self_of_nhds hij.center (A.cocycle i j k x hx.1.1 hx.1.2 hx.2)
    exact DFunLike.congr_fun h.symm e

/-- A section satisfying both nonlinear equations on all charts. -/
def HiggsFlat : Prop := ∀ i t, t ∈ (A.baseChart i).target → (A.data i).HiggsFlatAt t

/-- Vanishing nonlinear curvature and pseudocurvature. -/
def NonlinearHarmonic : Prop :=
  ∀ i t, t ∈ (A.baseChart i).target →
    (∀ v w, ∀ᶠ z in 𝓝 (0:E), curvature (A.data i).flatLift v w (t,z) = 0) ∧
    HiggsAt (part01 (A.data i).H) (A.data i).T t

variable [CompleteSpace E]

/-- Descent and harmonicity of the induced matrices in the given atlas.
All overlaps refer to the transition maps of the constructed bundle. -/
structure LinearHarmonic : Prop where
  localEquations : ∀ i t, t ∈ (A.baseChart i).target → (A.data i).HarmonicAt t
  metric : ∀ i j x, x ∈ (A.baseChart i).source → x ∈ (A.baseChart j).source →
    ∀ a b, inner ℂ (A.verticalBundle.coordChange i j x a)
      (A.verticalBundle.coordChange i j x b) = inner ℂ a b
  chern : ∀ i j x, x ∈ (A.baseChart i).source → x ∈ (A.baseChart j).source →
    ∀ v e, derivEnd (jet (A.change i j)) v (A.baseChart i x) e +
      (A.data j).chern (fderiv ℂ (A.transition i j) (A.baseChart i x) v) (A.baseChart j x)
        (A.verticalBundle.coordChange i j x e) =
      A.verticalBundle.coordChange i j x ((A.data i).chern v (A.baseChart i x) e)
  higgs : ∀ i j x, x ∈ (A.baseChart i).source → x ∈ (A.baseChart j).source →
    ∀ v e,
      (A.data j).higgs (fderiv ℂ (A.transition i j) (A.baseChart i x) v) (A.baseChart j x)
        (A.verticalBundle.coordChange i j x e) =
      A.verticalBundle.coordChange i j x ((A.data i).higgs v (A.baseChart i x) e)
  flat : ∀ i j x, x ∈ (A.baseChart i).source → x ∈ (A.baseChart j).source →
    ∀ v e, derivEnd (jet (A.change i j)) v (A.baseChart i x) e +
      (A.data j).associated (fderiv ℂ (A.transition i j) (A.baseChart i x) v) (A.baseChart j x)
        (A.verticalBundle.coordChange i j x e) =
      A.verticalBundle.coordChange i j x ((A.data i).associated v (A.baseChart i x) e)

/-- Theorem `thm:hE_harmonic` in an adapted atlas on the entire base.
No compactness or global triviality is needed. -/
theorem hE_harmonic (hu : A.HiggsFlat) (h : A.NonlinearHarmonic) :
    A.LinearHarmonic := by
  have main (i : ι) := Chart.hE_harmonicOn (A.baseChart i).open_target
    (A.adapted i) (hu i) (fun t ht => (h i t ht).1) (fun t ht => (h i t ht).2)
  refine ⟨main, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i j x hi hj
    have he : A.transition i j (A.baseChart i x) = A.baseChart j x := A.transition_at hi
    have d : (A.data i).ChangeAt (A.data j) (A.transition i j)
        (A.change i j) (A.baseChart i x) := A.overlap i j x hi hj
    have ha := A.adapted i _ ((A.baseChart i).map_source hi)
    have hb := A.adapted j _ ((A.baseChart j).map_source hj)
    have hua := hu i _ ((A.baseChart i).map_source hi)
    have hub := hu j _ ((A.baseChart j).map_source hj)
    rw [← he] at hb hub
  · exact d.unitary ha hb
  · have e := d.chern ha hb hua
    rw [he] at e
    exact e
  · have e := d.higgs ha hb hua
    rw [he] at e
    exact e
  · have e := d.associated ha hb hua hub
    rw [he] at e
    exact e

end AdaptedAtlas

end NonlinearBKNMorphism.HarmonicMetric
