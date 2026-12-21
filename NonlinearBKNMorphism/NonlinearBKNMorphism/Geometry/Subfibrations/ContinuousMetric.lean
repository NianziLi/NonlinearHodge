import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Joint continuity of a bilinear form and continuity in the Hom bundle
-/

noncomputable section

open Bundle Filter Topology
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M]

private theorem eval_isInducing {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] X → X → ℝ)
    (h : Function.Injective f) : IsInducing f :=
  (LinearMap.isClosedEmbedding_of_injective (f := f)
    (LinearMap.ker_eq_bot.mpr h)).isInducing

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 80000 in
private theorem continuousAt_of_eval {f : M → E →L[ℝ] E →L[ℝ] ℝ} {x : M}
    (h : ∀ v w, ContinuousAt (fun y => f y v w) x) : ContinuousAt f x := by
  let A : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (E → E → ℝ) := {
    toFun := fun L v w => L v w
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hi : Function.Injective A := by
    intro L R he
    ext v w
    exact congrFun (congrFun he v) w
  have hA := eval_isInducing (V := E →L[ℝ] E →L[ℝ] ℝ) (X := E)
    (show (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (E → E → ℝ) from A) hi
  rw [hA.continuousAt_iff]
  exact continuousAt_pi.mpr fun v => continuousAt_pi.mpr fun w => h v w

variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "T" => TangentSpace 𝓘(ℝ,E)
local notation "Pair" => TotalSpace (E × E) (fun x : M => T x × T x)
local notation "Hom" => E →L[ℝ] E →L[ℝ] ℝ

/-- Test a continuous bilinear form on two coordinate vectors in a
local trivialization of the tangent bundle. -/
theorem continuous_bilinear_of_eval (g : ∀ x : M, T x →L[ℝ] T x →L[ℝ] ℝ)
    (h : Continuous (fun p : Pair => g p.1 p.2.1 p.2.2)) :
    Continuous (fun x : M => TotalSpace.mk' Hom x (g x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let e := trivializationAt E (fun y : M => T y) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, continuousAt_of_eval fun v w => ?_⟩
  let s (y : M) : Pair := ⟨y, e.symmL ℝ y v, e.symmL ℝ y w⟩
  have hs : ContinuousAt s x := by
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, (continuousAt_const (y := (v,w))).congr_of_eventuallyEq ?_⟩
    filter_upwards [e.open_baseSet.eventually_mem hx] with y hy
    change ((e ⟨y, e.symmL ℝ y v⟩).2, (e ⟨y, e.symmL ℝ y w⟩).2) = (v,w)
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hy, e.continuousLinearMapAt_symmL hy,
      e.continuousLinearMapAt_symmL hy]
  refine (h.continuousAt.comp hs).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.eventually_mem hx] with y hy
  let a := trivializationAt (E →L[ℝ] ℝ) (fun x : M => T x →L[ℝ] ℝ) x
  let b := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have hby : y ∈ b.baseSet := Set.mem_univ _
  have hay : y ∈ a.baseSet := ⟨hy,hby⟩
  change a.continuousLinearMapAt ℝ y (g y (e.symmL ℝ y v)) w =
    g y (e.symmL ℝ y v) (e.symmL ℝ y w)
  rw [a.continuousLinearMapAt_apply_of_mem ℝ hay]
  change b.continuousLinearMapAt ℝ y (g y (e.symmL ℝ y v) (e.symmL ℝ y w)) = _
  rw [b.continuousLinearMapAt_apply_of_mem ℝ hby]
  rfl

end NonlinearBKNMorphism.Subfibrations
