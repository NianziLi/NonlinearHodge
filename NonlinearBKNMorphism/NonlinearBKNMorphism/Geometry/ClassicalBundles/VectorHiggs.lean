import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorPullback

/-!
# The signed Higgs action on a smooth complex vector bundle

An endomorphism acts on all points of its fiber. The action is
injective even on restrictions to arbitrary base subsets. The induced
almost Higgs field is relatively holomorphic, and on a section it is
the negative of the classical field.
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

section
omit [IsManifold 𝓘(ℝ,B) ∞ S]

/-- The infinitesimal vertical action, including the sign convention. -/
def tau (A : Atlas B S V ι) (F : S → V →L[ℂ] V) (s : S) (z : V) :
    A.Vertical s z := A.iota s z (-(F s z))

theorem tau_injective_on {F G : S → V →L[ℂ] V} {U : Set S}
    (h : ∀ s ∈ U, ∀ z, A.tau F s z = A.tau G s z) : Set.EqOn F G U := by
  intro t ht
  exact ContinuousLinearMap.ext fun z => neg_injective ((A.iota t z).injective (h t ht z))

theorem tau_injective : Function.Injective (A.tau) := by
  intro F G h
  ext t z
  exact neg_injective ((A.iota t z).injective (congrFun (congrFun h t) z))

theorem tau_holomorphic (F : S → V →L[ℂ] V) (s : S) :
    Differentiable ℂ (fun z => (A.tau F s z).val.2) :=
  (F s).differentiable.neg

end

/-- A smooth (1,0)-form with values in the endomorphism bundle.
The coefficient in every fiber is complex linear in the base input. -/
structure Higgs (A : Atlas B S V ι) where
  form : ι → S → B →L[ℝ] V →L[ℂ] V
  type10 : ∀ i s, s ∈ A.baseSet i → ∀ v : B,
    form i s (Complex.I • v) = Complex.I • form i s v
  smooth : ∀ i s, s ∈ A.baseSet i → ContDiffAt ℝ ∞ (inBase form i s) (chartAt B s s)
  gauge : ∀ i j s, s ∈ A.baseSet i → s ∈ A.baseSet j → ∀ v : B,
    (form j s v).comp (A.coordChange i j s) = (A.coordChange i j s).comp (form i s v)

namespace Higgs

variable (T : Higgs A)

section
omit [IsManifold 𝓘(ℝ,B) ∞ S]

def part (i : ι) (s : S) (v z : B) := inBase T.form i s z v

theorem part_center (i : ι) (s : S) (v : B) :
    T.part i s v (chartAt B s s) = T.form i s v := by
  rw [part,inBase_center]

theorem part_diff (hi : s ∈ A.baseSet i) (v : B) :
    DifferentiableAt ℝ (T.part i s v) (chartAt B s s) :=
  ((T.smooth i s hi).clm_apply (contDiffAt_const (c := v))).differentiableAt (by simp)

theorem gauge_part (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : B) :
    ∀ᶠ z in 𝓝 (chartAt B s s), (T.part j s v z).comp (A.transition i j s z) =
      (A.transition i j s z).comp (T.part i s v z) := by
  let c := chartAt B s
  have hs : s ∈ c.source := mem_chart_source _ _
  have he : c.symm (c s) ∈ A.baseSet i ∩ A.baseSet j := by
    rw [c.left_inv hs]
    exact ⟨hi,hj⟩
  filter_upwards [(c.symm.continuousAt (c.map_source hs)).eventually
    (((A.isOpen_baseSet i).inter (A.isOpen_baseSet j)).eventually_mem he)] with z hz
  exact T.gauge i j (c.symm z) hz.1 hz.2
    (fderiv ℝ (chartAt B (c.symm z) ∘ c.symm) z v)

def action (s : S) (v : B) := T.form (A.indexAt s) s v

def nonlinear (s : S) (v : B) (z : V) : A.Vertical s z :=
  A.tau (fun t => T.action t v) s z

theorem action_frame (hi : s ∈ A.baseSet i) (v : B) (z : V) :
    T.form i s v (A.frame i s z) = A.frame i s (T.action s v z) :=
  DFunLike.congr_fun (T.gauge _ i s (A.mem_baseSet_at s) hi v) z

theorem nonlinear_frame (hi : s ∈ A.baseSet i) (v : B) (z : V) :
    A.readVertical i (T.nonlinear s v z) =
      field (T.part i s v) (chartAt B s s,A.frame i s z) := by
  change A.frame i s (-(T.action s v z)) = -(T.part i s v (chartAt B s s) (A.frame i s z))
  rw [map_neg,T.part_center,T.action_frame hi]

theorem relatively_holomorphic (i : ι) (s : S) (v : B) :
    Differentiable ℂ (fun z => field (T.part i s v) (chartAt B s s,z)) :=
  field_holomorphic _ _

/-- Evaluation along any section in the intrinsic vertical tangent. -/
theorem along_eq (u : S → V) (s : S) (v : B) :
    (A.iota s (u s)).symm (T.nonlinear s v (u s)) = -(T.action s v (u s)) :=
  LinearEquiv.symm_apply_apply _ _

end

/-- The nonlinear and classical Higgs section conditions agree. -/
theorem higgsSection_iff (D : Connection A) {u : S → V} (hu : A.Smooth u) :
    (∀ s v, D.nonlinear false u s v = 0 ∧ T.nonlinear s v (u s) = 0) ↔
      (∀ s v, D.deriv false u s v = 0 ∧ T.action s v (u s) = 0) := by
  simp only [D.nonlinear_eq false hu,nonlinear,tau,LinearEquiv.map_eq_zero_iff,neg_eq_zero]

end Higgs
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
