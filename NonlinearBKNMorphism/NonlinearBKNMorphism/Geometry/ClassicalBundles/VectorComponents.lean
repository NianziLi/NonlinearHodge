import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorConnection

/-!
# Type decomposition and the two induced covariant derivatives

The real transformation law implies both complex transformation laws.
Consequently each nonlinear operator and each pullback operator has the
prescribed expression in every frame.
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

namespace Connection

variable (D : Connection A)

/-- One of the two type components in local base coordinates. -/
def part (p : Bool) (i : ι) (s : S) (v : B) : B → V →L[ℂ] V :=
  component p (inBase D.form i s) v

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem part_diff (p : Bool) (hi : s ∈ A.baseSet i) (v : B) :
    DifferentiableAt ℝ (D.part p i s v) (chartAt B s s) := by
  have hd (w : B) : DifferentiableAt ℝ (fun z => inBase D.form i s z w) (chartAt B s s) :=
    ((D.smooth i s hi).clm_apply (contDiffAt_const (c := w))).differentiableAt (by simp)
  have hv := hd v
  have hw := hd (Complex.I • v)
  cases p
  · exact (hv.add (hw.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  · exact (hv.sub (hw.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

section
omit [IsManifold 𝓘(ℝ,B) ∞ S] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]

private theorem pre (p : Bool) (f g l : V →L[ℂ] V) :
    (splitC p f g).comp l = splitC p (f.comp l) (g.comp l) := by
  have h := splitC_map ((ContinuousLinearMap.compL ℂ V V V).flip l).toLinearMap p f g
  exact h.symm

private theorem post (p : Bool) (f g l : V →L[ℂ] V) :
    l.comp (splitC p f g) = splitC p (l.comp f) (l.comp g) := by
  have h := splitC_map ((ContinuousLinearMap.compL ℂ V V V) l).toLinearMap p f g
  exact h.symm
end

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem gauge_part (p : Bool) (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : B) :
    ∀ᶠ z in 𝓝 (chartAt B s s), (D.part p j s v z).comp (A.transition i j s z) =
      (A.transition i j s z).comp (D.part p i s v z) - delta p (A.transition i j s) z v := by
  filter_upwards [D.gauge i j s hi hj v,D.gauge i j s hi hj (Complex.I • v)] with z h k
  rw [eq_sub_iff_add_eq] at h k ⊢
  unfold part component delta
  rw [pre,post,← splitC_add,h,k]

/-- Type component of the classical covariant derivative. -/
def deriv (p : Bool) (u : S → V) (s : S) (v : B) : V :=
  classical p (D.part p (A.indexAt s) s v) (A.localValue u (A.indexAt s) s)
    (chartAt B s s) v

theorem deriv_frame (p : Bool) (hi : s ∈ A.baseSet i) {u : S → V} (hu : A.Smooth u) (v : B) :
    A.frame i s (D.deriv p u s v) =
      classical p (D.part p i s v) (A.localValue u i s) (chartAt B s s) v := by
  have hx := A.mem_baseSet_at s
  have hg := (A.transition_smooth hx hi).differentiableAt (by simp)
  have du := (A.localValue_smooth hx hu).differentiableAt (by simp)
  have h := changeOfFrame p hg du _ _ v (D.gauge_part p hx hi v).self_of_nhds
  have he := A.localValue_change hx hi u
  conv_rhs at h => rw [A.transition_center]
  refine h.symm.trans ?_
  unfold classical delta
  rw [he.fderiv_eq,he.eq_of_nhds]

theorem deriv_eq (p : Bool) {u : S → V} (hu : A.Smooth u) (s : S) (v : B) :
    D.deriv p u s v = splitC p (D.covariant u s v) (D.covariant u s (Complex.I • v)) := by
  let M := inBase D.form (A.indexAt s) s
  have d := (A.localValue_smooth (A.mem_baseSet_at s) hu).differentiableAt (by simp)
  have h := vectorConnection p M d v
  rw [vectorConnectionReal M d,vectorConnectionReal M d] at h
  exact h.symm

/-- The expression from the nonlinear type derivative. -/
theorem defect_frame (p : Bool) (hi : s ∈ A.baseSet i) {u : S → V} (hu : A.Smooth u) (v : B) :
    defect p (field (D.part p i s v)) (A.localValue u i s) v (chartAt B s s) =
      A.frame i s (D.deriv p u s v) := by
  rw [derivative_eq_classical,D.deriv_frame p hi hu]

/-- The pullback connection along *any* section has the original linear
connection coefficients in every vertical frame. -/
theorem pullback_frame (p : Bool) (hi : s ∈ A.baseSet i) (u : S → V) {W : S → V}
    (hW : A.Smooth W) (v : B) :
    pullbackD p 0 (field (D.part p i s v)) (A.localValue u i s)
      v (A.localValue W i s) (chartAt B s s) = A.frame i s (D.deriv p W s v) := by
  rw [vectorPullback,D.deriv_frame p hi hW]

end Connection
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
