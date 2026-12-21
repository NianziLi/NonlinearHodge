import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedAtlas
import NonlinearBKNMorphism.Geometry.HarmonicMetric.EllipticField
import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPoissonForDivergence

/-!
# Descent of holomorphic vector fields in the split ruling

The chart center in the definition of the lifted field varies with
the argument. On any one sheet the cocycle law identifies this
expression with a holomorphic field in a fixed patch.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

open ComplexFiberBundle.Geometry.Mabuchi

variable (W : Patch 2 (Twisted u) → Coord 2 → Coord 2)
  (h : PoissonFieldLaw W) (hh : ∀ c, ContDiffOn ℂ ∞ (W c) c.dom)

include h hh in
theorem field_hol (i : Bool) :
    Differentiable ℂ (fun y : Coord 2 => W (patch u i (y 0)) y) := by
  intro x
  let c := patch u i (x 0)
  have hx : x ∈ c.dom := mem_target u i x
  apply (((hh c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)).congr_of_eventuallyEq
  filter_upwards [c.openDom.eventually_mem hx] with y hy
  have he := h c (patch u i (y 0)) y id hy (mem_target u i y)
    differentiableAt_id (Eventually.of_forall fun _ => rfl)
  simpa only [fderiv_id,ContinuousLinearMap.id_apply,id_eq] using he.symm

private def moveCoord (d : ℂ) (f : ℂ → ℂ) (x : Coord 2) : Coord 2 :=
  ![x 0 + d,f (x 1)]

private theorem move_deriv (d : ℂ) {f : ℂ → ℂ} (x : Coord 2) {r : ℂ}
    (hf : HasDerivAt f r (x 1)) : DifferentiableAt ℂ (moveCoord d f) x ∧
      ∀ v, fderiv ℝ (moveCoord d f) x v = ![v 0,r*v 1] := by
  have hd : DifferentiableAt ℂ (moveCoord d f) x := by
    apply differentiableAt_pi.mpr
    intro k
    fin_cases k
    · exact (differentiableAt_apply (0 : Fin 2) x).add_const d
    · change DifferentiableAt ℂ (fun t : Coord 2 => f (t 1)) x
      exact hf.differentiableAt.comp x (differentiableAt_apply (1 : Fin 2) x)
  refine ⟨hd,?_⟩
  intro v
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  let γ := fun t : ℂ => x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x
  have hx : x = γ 0 := by simp [γ]
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hx
  funext k
  fin_cases k
  · exact (hasDerivAt_pi.mp he 0).unique ((hasDerivAt_pi.mp hγ 0).add_const d)
  · exact (hasDerivAt_pi.mp he 1).unique
      (hf.comp_of_eq 0 (hasDerivAt_pi.mp hγ 1) (congrFun hx 1))

include h in
private theorem field_move (i j : Bool) (z w d : ℂ) {f : ℂ → ℂ} {r : ℂ}
    (hf : HasDerivAt f r w)
    (he : ∀ᶠ x in 𝓝 (![z,w] : Coord 2), param u i x = param u j (moveCoord d f x)) :
    W (patch u j (z+d)) ![z+d,f w] =
      ![W (patch u i z) ![z,w] 0,r*W (patch u i z) ![z,w] 1] := by
  obtain ⟨hd,hv⟩ := move_deriv d (f := f) ![z,w] hf
  exact (h (patch u i z) (patch u j (z+d)) ![z,w] (moveCoord d f)
    (patch_mem u i z w) (patch_mem u j (z+d) (f w)) hd he).symm.trans (hv _)

theorem field_law (u : ℂ) (hu : ‖u‖ = 1)
    (W : Patch 2 (Twisted u) → Coord 2 → Coord 2)
    (h : PoissonFieldLaw W) (hh : ∀ c, ContDiffOn ℂ ∞ (W c) c.dom) :
    Lattice.FieldLaw u (fun i z w => W (patch u i z) ![z,w]) := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  constructor
  · intro i w
    refine (field_hol u W h hh i).comp (f := fun z => ![z,w]) ?_
    intro z
    apply differentiableAt_pi.mpr
    intro k
    fin_cases k
    · exact differentiableAt_id
    · exact differentiableAt_const w
  · intro i z
    refine (field_hol u W h hh i).comp (f := fun w => ![z,w]) ?_
    intro w
    apply differentiableAt_pi.mpr
    intro k
    fin_cases k
    · exact differentiableAt_const z
    · exact differentiableAt_id
  · intro z w
    refine field_move u W h false false z w 1 (f := fun y => u*y)
      (by simpa using (hasDerivAt_id' w).const_mul u) ?_
    filter_upwards with x
    rw [param_raw,param_raw]
    exact (add_one u hu (x 0) (x 1) 1).symm
  · intro z w
    refine field_move u W h true true z w 1 (f := fun y => u⁻¹*y)
      (by simpa using (hasDerivAt_id' w).const_mul u⁻¹) ?_
    filter_upwards with x
    rw [param_raw,param_raw]
    change raw u (x 0) 1 (x 1) = raw u (x 0+1) 1 (u⁻¹*x 1)
    rw [← scale u (x 0+1) 1 _ u hne, mul_inv_cancel_left₀ hne, add_one u hu]
  · intro i z w
    have he := field_move u W h i i z w I (f := id) (hasDerivAt_id w) (by
      filter_upwards with x
      rw [param_raw,param_raw]
      cases i
      · exact (add_I u hu (x 0) (x 1) 1).symm
      · exact (add_I u hu (x 0) 1 (x 1)).symm)
    refine he.trans ?_
    funext k
    fin_cases k
    · rfl
    · exact one_mul _
  · intro z w hw
    have he := field_move u W h false true z w 0 (f := fun t => t⁻¹)
      ((hasDerivAt_id' w).inv hw) (by
        filter_upwards [(continuous_apply (1 : Fin 2)).continuousAt.eventually_ne
          (show (![z,w] : Coord 2) 1 ≠ 0 from hw)] with x hx
        rw [param_raw,param_raw]
        change raw u (x 0) (x 1) 1 = raw u (x 0+0) 1 (x 1)⁻¹
        rw [add_zero,← scale u (x 0) 1 _ (x 1) hx, mul_one,mul_inv_cancel₀ hx])
    rw [add_zero] at he
    refine he.trans ?_
    congr 2
    ring

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

