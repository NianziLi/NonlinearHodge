import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorHiggs

/-!
# A partial connection without a choice of real connection

A linear Dolbeault operator is specified by smooth antiholomorphic-type
matrix one-forms with the inhomogeneous change-of-frame law. There is no
integrability requirement and no choice of its (1,0) counterpart.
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

/-- Smooth (0,1) connection matrices on the given frame domains. -/
structure Dolbeault (A : Atlas B S V ι) where
  form : ι → S → B →L[ℝ] V →L[ℂ] V
  type01 : ∀ i s, s ∈ A.baseSet i → ∀ v : B,
    form i s (Complex.I • v) = -(Complex.I • form i s v)
  smooth : ∀ i s, s ∈ A.baseSet i → ContDiffAt ℝ ∞ (inBase form i s) (chartAt B s s)
  gauge : ∀ i j s, s ∈ A.baseSet i → s ∈ A.baseSet j → ∀ v : B,
    ∀ᶠ z in 𝓝 (chartAt B s s),
      (inBase form j s z v).comp (A.transition i j s z) =
        (A.transition i j s z).comp (inBase form i s z v) -
          delta false (A.transition i j s) z v

namespace Dolbeault

variable (D : Dolbeault A)

def part (i : ι) (s : S) (v z : B) := inBase D.form i s z v

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem part_diff (hi : s ∈ A.baseSet i) (v : B) :
    DifferentiableAt ℝ (D.part i s v) (chartAt B s s) :=
  ((D.smooth i s hi).clm_apply (contDiffAt_const (c := v))).differentiableAt (by simp)

def deriv (u : S → V) (s : S) (v : B) : V :=
  classical false (D.part (A.indexAt s) s v) (A.localValue u (A.indexAt s) s)
    (chartAt B s s) v

theorem deriv_frame (hi : s ∈ A.baseSet i) {u : S → V} (hu : A.Smooth u) (v : B) :
    A.frame i s (D.deriv u s v) =
      classical false (D.part i s v) (A.localValue u i s) (chartAt B s s) v := by
  have hx := A.mem_baseSet_at s
  have hg := (A.transition_smooth hx hi).differentiableAt (by simp)
  have du := (A.localValue_smooth hx hu).differentiableAt (by simp)
  have h := changeOfFrame false hg du (D.part (A.indexAt s) s v) (D.part i s v) v
    (D.gauge _ _ s hx hi v).self_of_nhds
  have he := A.localValue_change hx hi u
  conv_rhs at h => rw [A.transition_center]
  refine h.symm.trans ?_
  unfold classical delta
  rw [he.fderiv_eq,he.eq_of_nhds]

def nonlinear (u : S → V) (s : S) (v : B) : A.Vertical s (u s) :=
  A.iota s (u s) (defect false (field (D.part (A.indexAt s) s v))
    (A.localValue u (A.indexAt s) s) v (chartAt B s s))

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem nonlinear_eq (u : S → V) (s : S) (v : B) :
    D.nonlinear u s v = A.iota s (u s) (D.deriv u s v) := by
  rw [nonlinear,derivative_eq_classical]
  rfl

theorem nonlinear_frame (hi : s ∈ A.baseSet i) {u : S → V}
    (hu : A.Smooth u) (v : B) :
    A.readVertical i (D.nonlinear u s v) =
      defect false (field (D.part i s v)) (A.localValue u i s) v (chartAt B s s) := by
  rw [D.nonlinear_eq,read_iota,D.deriv_frame hi hu,derivative_eq_classical]

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem higgsSection_iff (T : Higgs A) (u : S → V) :
    (∀ s v, D.nonlinear u s v = 0 ∧ T.nonlinear s v (u s) = 0) ↔
      (∀ s v, D.deriv u s v = 0 ∧ T.action s v (u s) = 0) := by
  simp only [D.nonlinear_eq,Higgs.nonlinear,tau,LinearEquiv.map_eq_zero_iff,neg_eq_zero]

end Dolbeault
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
