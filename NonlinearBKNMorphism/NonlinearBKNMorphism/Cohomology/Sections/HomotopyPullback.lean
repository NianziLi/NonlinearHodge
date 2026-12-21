import NonlinearBKNMorphism.Cohomology.Sections.IntervalHomotopy
import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal
import NonlinearBKNMorphism.Geometry.Correspondence.ChartVelocity

/-!
# Smooth homotopies and pullbacks of two-forms

In the pullback to the parameter space times the base, the mixed
coefficients give a one-form for each parameter value. This one-form
can be evaluated in any source chart or on any smooth plot.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Homotopy

open Filter Set Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold ContDiff Topology

variable {B E C : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {M X : Type*} [TopologicalSpace M] [ChartedSpace B M]
    [TopologicalSpace X] [ChartedSpace E X]
    {H : ℝ × M → X} (hH : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,E) ∞ H)
    {p : C → M} {U : Set C}
    {α : Subfibrations.TwoForm E X}

def cylinder (H : ℝ × M → X) (p : C → M) : ℝ × C → X :=
  fun z => H (z.1,p z.2)

def velocity (H : ℝ × M → X) (z : ℝ × M) : ℝ × B →L[ℝ] E :=
  mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,E) H z

include hH in
theorem cylinder_smooth (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ p U) :
    ContMDiffOn 𝓘(ℝ,ℝ × C) 𝓘(ℝ,E) ∞ (cylinder H p) (univ ×ˢ U) := by
  have ht : ContMDiff 𝓘(ℝ,ℝ × C) 𝓘(ℝ,ℝ) ∞ Prod.fst := contDiff_fst.contMDiff
  have hx : ContMDiff 𝓘(ℝ,ℝ × C) 𝓘(ℝ,C) ∞ Prod.snd := contDiff_snd.contMDiff
  exact hH.comp_contMDiffOn (ht.contMDiffOn.prodMk
    (hp.comp hx.contMDiffOn (fun _ h => h.2)))

include hH in
theorem cylinder_deriv (t : ℝ) (x : C)
    (hp : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ p x) (r : ℝ) (v : C) :
    D (ℝ × C) E (cylinder H p) (t,x) (r,v) =
      velocity H (t,p x) (r,D C B p x v) := by
  have ht : MDifferentiableAt 𝓘(ℝ,ℝ × C) 𝓘(ℝ,ℝ) Prod.fst (t,x) :=
    differentiableAt_fst.mdifferentiableAt
  have hx : MDifferentiableAt 𝓘(ℝ,ℝ × C) 𝓘(ℝ,C) Prod.snd (t,x) :=
    differentiableAt_snd.mdifferentiableAt
  have hp' := hp.mdifferentiableAt (by simp)
  have hq := hp'.comp (t,x) hx
  let q := fun y : ℝ × C => (y.1,(p ∘ Prod.snd) y)
  have hd := mfderiv_comp (t,x) ((hH (q (t,x))).mdifferentiableAt (by simp))
    (ht.prodMk hq)
  rw [mfderiv_prodMk ht hq, mfderiv_comp (t,x) hp' hx, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv] at hd
  exact DFunLike.congr_fun hd (r,v)

include hH in
theorem time_component (α : Subfibrations.TwoForm E X) (t : ℝ) (x : C)
    (hp : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ p x) (v : C) :
    plot α (cylinder H p) (t,x) ![(1,0),(0,v)] =
      val α (H (t,p x)) ![velocity H (t,p x) (1,(0:B)),
        velocity H (t,p x) (0,D C B p x v)] := by
  rw [plot_eval, cylinder_deriv hH t x hp, cylinder_deriv hH t x hp, map_zero]
  rfl

include hH in
theorem endpoint (α : Subfibrations.TwoForm E X) (t : ℝ) (x : C)
    (hp : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ p x) (v w : C) :
    plot α (cylinder H p) (t,x) ![(0,v),(0,w)] =
      plot (Subfibrations.pullTwo B (fun s => H (t,s)) α) p x ![v,w] := by
  have ht : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) (fun _ => t) (p x) :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) id (p x) := mdifferentiableAt_id
  have hd := mfderiv_comp (p x) ((hH (t,p x)).mdifferentiableAt (by simp))
    (ht.prodMk hi)
  erw [mfderiv_prodMk ht hi, mfderiv_const, mfderiv_id] at hd
  have hd' (a : B) : D B E (fun s => H (t,s)) (p x) a = velocity H (t,p x) (0,a) :=
    DFunLike.congr_fun hd a
  rw [plot_eval, plot_eval, val_pull, hd', hd', cylinder_deriv hH t x hp,
    cylinder_deriv hH t x hp]
  rfl

variable [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ M]

/-- Integrate the time component after pulling back along a source
chart. The next lemma computes this covector independently of the chart. -/
def primitive (H : ℝ × M → X) (α : Subfibrations.TwoForm E X) (s : M) : B →L[ℝ] ℝ :=
  let c := chartAt B s
  (intervalPrimitive (plot α (cylinder H c.symm)) (c s)).comp (D B B c s)

include hH in
theorem primitive_apply (ha : Subfibrations.SmoothTwo α) (s : M) (v : B) :
    primitive (B := B) H α s v = ∫ t in (0:ℝ)..1,
      val α (H (t,s)) ![velocity H (t,s) (1,(0:B)), velocity H (t,s) (0,v)] := by
  let c := chartAt B s
  have hs : s ∈ c.source := mem_chart_source _ _
  have ci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hc := (regularity_plot ha (isOpen_univ.prod c.open_target)
    (cylinder_smooth hH ci)).1
  have hv : D B B c.symm (c s) (D B B c s v) = v :=
    DFunLike.congr_fun (anchor_at c s hs contMDiffOn_chart ci) v
  change intervalPrimitive (plot α (cylinder H c.symm)) (c s) (D B B c s v) = _
  rw [intervalPrimitive_apply c.open_target hc (c s) (c.map_source hs)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [time_component hH α t (c s)
    (ci.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))), hv, c.left_inv hs]

include hH in
theorem primitive_plot [FiniteDimensional ℝ C] (ha : Subfibrations.SmoothTwo α)
    (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ p U) :
    EqOn (plotOne (primitive (B := B) H α) p) (intervalPrimitive (plot α (cylinder H p))) U := by
  have hc := (regularity_plot ha (isOpen_univ.prod ho) (cylinder_smooth hH hp)).1
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  rw [plotOne, ContinuousLinearMap.comp_apply, primitive_apply hH ha,
    intervalPrimitive_apply ho hc x hx]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [time_component hH α t x (hp.contMDiffAt (ho.mem_nhds hx))]

include hH in
/-- The endpoint difference of the two pullbacks has a global primitive
obtained by integrating in the homotopy parameter. -/
theorem primitiveOf (ha : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α) :
    PrimitiveOf (primitive (B := B) H α)
      (Subfibrations.pullTwo B (fun s => H (1,s)) α -
       Subfibrations.pullTwo B (fun s => H (0,s)) α) := by
  intro n p U ho hp
  obtain ⟨hs,hd⟩ := smooth_closed_plot ha hc (isOpen_univ.prod ho) (cylinder_smooth hH hp)
  have he := primitive_plot hH ha ho hp
  refine ⟨(contDiffOn_intervalPrimitive ho hs).congr he, ?_⟩
  intro x hx
  have hx' := hp.contMDiffAt (ho.mem_nhds hx)
  rw [((he.eventuallyEq_of_mem (ho.mem_nhds hx)).fun_comp asOne).extDeriv_eq]
  apply two_ext (A := Fin n → ℝ)
  intro v w
  rw [extDeriv_intervalPrimitive ho hs hd x hx, endpoint hH α 1 x hx',
    endpoint hH α 0 x hx']
  rfl

include hH in
theorem exact_pullback_sub (ha : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α)
    {u v : M → X} (hu : ∀ s, H (1,s) = u s) (hv : ∀ s, H (0,s) = v s) :
    ExactTwo (Subfibrations.pullTwo B u α - Subfibrations.pullTwo B v α) := by
  rw [← show (fun s => H (1,s)) = u from funext hu,
    ← show (fun s => H (0,s)) = v from funext hv]
  exact ⟨_,primitiveOf hH ha hc⟩

end NonlinearBKNMorphism.Bochner.Homotopy

