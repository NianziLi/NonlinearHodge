import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorSections
import NonlinearBKNMorphism.Geometry.ClassicalBundles.Vector

/-!
# Connections and horizontal lifts in a smooth complex vector bundle

A connection is given by real one-forms with values in complex
endomorphisms, in all the local frames of the bundle. Their change of
frame is the usual inhomogeneous law in real base coordinates.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Atlas

set_option maxHeartbeats 450000

universe u
variable {B V : Type u} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,B) ∞ S]
  {A : Atlas B S V ι} {s : S} {i j : ι}

open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

/-- An intrinsic real one-form in a moving base chart, for fixed frame
index i. All base variables use the same chart centered at s. -/
def inBase (M : ι → S → B →L[ℝ] V →L[ℂ] V) (i : ι) (s : S) (z : B) :
    B →L[ℝ] V →L[ℂ] V :=
  let t := (chartAt B s).symm z
  (M i t).comp (fderiv ℝ (chartAt B t ∘ (chartAt B s).symm) z)

omit [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem inBase_center (M : ι → S → B →L[ℝ] V →L[ℂ] V) (i : ι) (s : S) :
    inBase M i s (chartAt B s s) = M i s := by
  have hx := mem_chart_source B s
  have he : chartAt B s ∘ (chartAt B s).symm =ᶠ[𝓝 (chartAt B s s)] id := by
    filter_upwards [(chartAt B s).open_target.eventually_mem
      ((chartAt B s).map_source hx)] with z hz
    exact (chartAt B s).right_inv hz
  simp only [inBase,(chartAt B s).left_inv hx,he.fderiv_eq (𝕜 := ℝ),fderiv_id,
    ContinuousLinearMap.comp_id]

/-- The atlas presentation of a smooth linear connection. -/
structure Connection (A : Atlas B S V ι) where
  form : ι → S → B →L[ℝ] V →L[ℂ] V
  smooth : ∀ i s, s ∈ A.baseSet i → ContDiffAt ℝ ∞ (inBase form i s) (chartAt B s s)
  gauge : ∀ i j s, s ∈ A.baseSet i → s ∈ A.baseSet j → ∀ v : B,
    ∀ᶠ z in 𝓝 (chartAt B s s),
      (inBase form j s z v).comp (A.transition i j s z) =
        (A.transition i j s z).comp (inBase form i s z v) -
          fderiv ℝ (A.transition i j s) z v

omit [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem graph_derivative {u : S → V} (hu : A.Smooth u) (s : S) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) (A.graph u) s =
      fderiv ℝ (fun z => (z,A.localValue u (A.indexAt s) s z)) (chartAt B s s) := by
  let e := chartAt B s
  let c := chartAt (B × V) (A.graph u s)
  have hx : s ∈ e.source := mem_chart_source _ _
  have h : c ∘ A.graph u ∘ e.symm =ᶠ[𝓝 (e s)]
      fun z => (z,A.localValue u (A.indexAt s) s z) := by
    filter_upwards [e.open_target.eventually_mem (e.map_source hx)] with z hz
    change chartAt (B × V) (A.point s (u s))
      (A.point (e.symm z) (u (e.symm z))) = _
    rw [A.chart_point,e.right_inv hz]
    rfl
  unfold mfderiv
  rw [ite_eq_left ((hu s).mdifferentiableAt (by simp))]
  change fderivWithin ℝ (c ∘ A.graph u ∘ e.symm) (Set.range (id : B → B)) (e s) = _
  rw [Set.range_id,fderivWithin_univ,h.fderiv_eq]

namespace Connection

variable (D : Connection A)

/-- Real horizontal lift in the preferred total tangent chart. -/
def horizontal (s : S) (w : V) (v : B) : B × V :=
  (v,-(D.form (A.indexAt s) s v w))

omit [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem horizontal_right (s : S) (w : V) (v : B) :
    A.dProj s w (D.horizontal s w v) = v := by
  rw [A.dProj_eq]
  rfl

/-- Linear covariant derivative in the preferred frame. -/
def covariant (u : S → V) (s : S) (v : B) : V :=
  classicalReal (inBase D.form (A.indexAt s) s)
    (A.localValue u (A.indexAt s) s) (chartAt B s s) v

/-- Lemma 2.30 for the actual differential of the section and the
horizontal lift on the total space. -/
theorem covariant_eq {u : S → V} (hu : A.Smooth u) (s : S) (v : B) :
    (show B × V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) (A.graph u) s v) - D.horizontal s (u s) v =
      (A.iota s (u s) (D.covariant u s v)).val := by
  have d := (A.localValue_smooth (A.mem_baseSet_at s) hu).differentiableAt (by simp)
  have h := vectorConnectionReal (inBase D.form (A.indexAt s) s) d v
  unfold derivativeReal field at h
  simp only [inBase_center,A.localValue_preferred] at h
  rw [graph_derivative hu]
  exact h

end Connection

end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
