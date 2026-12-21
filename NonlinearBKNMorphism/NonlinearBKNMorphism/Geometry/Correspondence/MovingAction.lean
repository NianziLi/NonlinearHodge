import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionFields
import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie
import NonlinearBKNMorphism.Geometry.Coupling.AssociatedCurvature
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Infinitesimal generators varying over a base chart

Differentiate a moving fundamental field in a product chart. The
commutator and the scalar derivative of the comoment use the same
generator, the sum of the derivative and the adjoint term.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Bundle Filter Set VectorField FiberFrame
open scoped Manifold Topology ContDiff
open private FiberFrame.moving from NonlinearBKNMorphism.Geometry.Coupling.AssociatedCurvature

variable {K L Y E B : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace E Y] [MulAction K Y]
    [LieGroup 𝓘(ℝ,L) ∞ K] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ K Y]

namespace MovingAction

variable (K) (y : Y)

local notation "e" => chartAt E y
local notation "τ" => chartField K L (chartAt E y)

def field (a : B) (α : B → L) (t : B × E) : B × E := (a,τ t.2 (α t.1))

omit [LieGroup 𝓘(ℝ,L) ∞ K] [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ K Y] in
theorem at_center (a : L) :
    τ (e y) a = fundamental K L E y a := by
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e ((e).symm (e y))
    (fundamental K L E ((e).symm (e y)) a) = _
  rw [(e).left_inv (mem_chart_source _ _)]
  exact chart_self _ _

theorem field_bracket (a b : L) :
    lieBracket ℝ (fun z => τ z a) (fun z => τ z b) (e y) =
      τ (e y) (commutator K a b) := by
  let X (u : L) (v : Y) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e v (fundamental K L E v u)
  have h (u : L) : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (X u) y :=
    (smooth_components (K := K) (E := E) y u).mdifferentiableAt (by simp)
  rw [lieBracket,at_center,at_center,at_center]
  change fderiv ℝ (X b ∘ (e).symm) _ _ - fderiv ℝ (X a ∘ (e).symm) _ _ = _
  rw [coord_deriv (h b),coord_deriv (h a)]
  exact (bracket_in_chart y _ _ (X a) (X b) (h a) (h b)
    (fun _ => rfl) (fun _ => rfl)).symm.trans (mlieBracket_fundamental (K := K) y a b)

variable [FiniteDimensional ℝ L]

theorem smooth_chart : ContDiffAt ℝ ∞ τ (e y) := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro a
  have hx := (e).left_inv (mem_chart_source _ _)
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := y) (n := ∞)).contMDiffAt
    ((e).open_target.mem_nhds ((e).map_source (mem_chart_source _ _)))
  let X (v : Y) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e v (fundamental K L E v a)
  have hX : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ X ((e).symm (e y)) := by
    rw [hx]
    exact smooth_components (K := K) (E := E) y a
  exact (contMDiffAt_iff_contDiffAt.mp (hX.comp (e y) hc)).contDiffWithinAt

variable {s : B} {α β : B → L}

theorem diff_field (a : B) (ha : DifferentiableAt ℝ α s) :
    DifferentiableAt ℝ (field K y a α) (s,e y) := by
  have ht := ((smooth_chart K y (L := L) (E := E)).differentiableAt (by simp)).comp
    (s,e y) (differentiableAt_snd (𝕜 := ℝ))
  exact (differentiableAt_const _).prodMk
    (ht.clm_apply (ha.comp (s,e y) (differentiableAt_fst (𝕜 := ℝ))))

theorem derivative (a : B) (ha : DifferentiableAt ℝ α s) (v : B × E) :
    fderiv ℝ (field K y a α) (s,e y) v =
      (0,τ (e y) (fderiv ℝ α s v.1) + fderiv ℝ (fun z => τ z (α s)) (e y) v.2) := by
  have ht := (smooth_chart K y (L := L) (E := E)).differentiableAt (by simp)
  have h := ht.comp (s,e y) (differentiableAt_snd (𝕜 := ℝ))
  have h' := ha.comp (s,e y) (differentiableAt_fst (𝕜 := ℝ))
  have hp := ((hasFDerivAt_const a (s,e y) (𝕜 := ℝ)).prodMk
    (h.clm_apply h').hasFDerivAt).fderiv
  unfold field
  erw [hp]
  exact Prod.ext rfl (FiberFrame.moving (x := (s,e y)) ht ha v)

theorem bracket (a : B) (ha : DifferentiableAt ℝ α s) (hb : DifferentiableAt ℝ β s) :
    lieBracket ℝ (field K y a α) (field K y 0 β) (s,e y) =
      (0,τ (e y) (fderiv ℝ β s a + commutator K (α s) (β s))) := by
  rw [lieBracket,derivative K y 0 hb,derivative K y a ha,map_add]
  have h := field_bracket K y (E := E) (α s) (β s)
  unfold lieBracket at h
  simp only [field,Prod.mk_sub_mk,sub_self,← h,map_zero,zero_add,add_sub_assoc]

variable {K} (M : HamiltonianAction K L Y E)

omit [FiniteDimensional ℝ L] in
theorem parallel (a : B) (hb : DifferentiableAt ℝ β s) (u : L) :
    fderiv ℝ (fun t : B × E => M.μ ((e).symm t.2) (β t.1)) (s,e y) (a,τ (e y) u) =
      M.μ y (fderiv ℝ β s a + commutator K u (β s)) := by
  let m := M.μ ∘ (e).symm
  have hx := (e).left_inv (mem_chart_source _ _)
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := y) (n := ∞)).contMDiffAt
    ((e).open_target.mem_nhds ((e).map_source (mem_chart_source _ _)))
  have h : DifferentiableAt ℝ m (e y) :=
    (contMDiffAt_iff_contDiffAt.mp ((M.smooth _).comp (e y) hc)).differentiableAt (by simp)
  have he : (fun t => m t (β s)) = (fun z => M.μ z (β s)) ∘ (e).symm := rfl
  have h' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => M.μ z (β s)) y :=
    ((M.smooth y).clm_apply contMDiffAt_const).mdifferentiableAt (by simp)
  have hv := FiberFrame.moving (x := (s,e y)) h hb (a,τ (e y) u)
  refine hv.trans ?_
  change m (e y) (fderiv ℝ β s a) + fderiv ℝ (fun t => m t (β s)) (e y) (τ (e y) u) = _
  rw [he,coord_deriv h',at_center,M.moment,map_add,M.bracket y u (β s)
    ((smooth_inverse_orbit (K := K) (L := L) (E := E) y 1).mdifferentiableAt (by simp))
    ((smooth_adjoint_apply (K := K) (β s) 1).mdifferentiableAt (by simp)),← M.skew]
  simp only [m,Function.comp_apply,hx]

end MovingAction
end NonlinearBKNMorphism.Coupling.Associated
