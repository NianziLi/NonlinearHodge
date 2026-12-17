import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterTransition
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilySard

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.ProductChart OrbitDefect.Marked.FamilyParam
open DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B U : Type*} [TopologicalSpace B] [TopologicalSpace U]
    {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}

namespace DeRhamCharts.ComplexBase

/-- The inverse of any base chart, restricted to its open target,
is a plot in the analytic structure of the base. -/
theorem inverse_plot (M : ComplexBase U) (u : U) :
    M.plots (openParam (M.c u).target (M.c u).open_target)
      (fun z => (M.c u).symm z.val) := by
  refine ⟨?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    have hc : ContinuousAt (Subtype.val : ↥(M.c u).target → Coord (M.dim u)) z :=
      continuous_subtype_val.continuousAt
    exact ((M.c u).continuousAt_symm (show z.val ∈ (M.c u).target from z.property)).comp hc
  · intro z j hj
    refine ⟨M.c j ∘ (M.c u).symm,?_,Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [(M.c u).open_target.eventually_mem z.property,
      ((M.c u).continuousAt_symm z.property).eventually ((M.c j).open_source.eventually_mem hj)]
      with x hx hy
    exact M.change u j x hx hy

/-- Testing the inverse source charts suffices to read holomorphy of a
continuous change of parameter from preservation of plots. -/
theorem hol_of_plots (hc : Continuous φ)
    (h : ∀ P p, M.plots P p → N.plots P (φ ∘ p)) : Hol M N φ := by
  refine ⟨hc,?_⟩
  intro u b z hz hb
  let P := openParam (M.c u).target (M.c u).open_target
  let t : P.Pts := ⟨z,hz⟩
  let p : P.Pts → U := fun t => (M.c u).symm t.val
  obtain ⟨f,hf,he⟩ := (h P p (M.inverse_plot u)).2 t b hb
  apply hf.self_of_nhds.congr_of_eventuallyEq
  have ho : IsOpen P.region := (M.c u).open_target
  have hr : ContinuousAt (ret t) z := ret_cont ho t hz
  have he' : ∀ᶠ y in 𝓝 z, f (ret t y).val = N.c b (φ (p (ret t y))) := by
    have eq : ret t z = t := ret_val t t
    exact hr.eventually (p := fun y => f y.val = N.c b (φ (p y))) (by rwa [eq])
  filter_upwards [he',ho.eventually_mem hz] with y hy hy'
  unfold p at hy
  rw [val_ret t hy'] at hy
  exact hy.symm

end DeRhamCharts.ComplexBase

namespace OrbitDefect.ProductChart

private theorem lift_regular (h : ComplexBase.Hol M N φ) (u : U)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    let F := fun z : Coord (M.dim u) × X =>
      (N.c (φ u) (φ ((M.c u).symm z.1)),z.2)
    ContDiffAt ℝ ∞ F (M.c u u,x) ∧ F (M.c u u,x) = (N.c (φ u) (φ u),x) ∧
      ∀ᶠ z in 𝓝 (M.c u u,x), (N.c (φ u)).symm (F z).1 = φ ((M.c u).symm z.1) := by
  intro F
  have ht := (M.c u).map_source (M.mem u)
  have hv : φ ((M.c u).symm (M.c u u)) ∈ (N.c (φ u)).source := by
    rw [(M.c u).left_inv (M.mem u)]
    exact N.mem _
  have hc : ContinuousAt (fun z => φ ((M.c u).symm z)) (M.c u u) :=
    h.1.continuousAt.comp ((M.c u).continuousAt_symm ht)
  have hg : ∀ᶠ z in 𝓝 (M.c u u), φ ((M.c u).symm z) ∈ (N.c (φ u)).source :=
    hc.eventually ((N.c (φ u)).open_source.eventually_mem hv)
  have ha : ∀ᶠ z in 𝓝 (M.c u u),
      DifferentiableAt ℂ (fun w => N.c (φ u) (φ ((M.c u).symm w))) z := by
    filter_upwards [(M.c u).open_target.eventually_mem ht,hg] with z hz hy
    exact h.2 u (φ u) z hz hy
  have hs := NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt ha
  refine ⟨(hs.comp (M.c u u,x) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd,?_,?_⟩
  · exact Prod.ext (congrArg (fun y => N.c (φ u) (φ y)) ((M.c u).left_inv (M.mem u))) rfl
  · filter_upwards [continuousAt_fst.eventually hg] with z hz
    exact (N.c (φ u)).left_inv hz

variable {S α κ : Type*} [TopologicalSpace S] {D : Charts S (Fin 2 → ℝ) κ}
    {c : B → α → OpenPartialHomeomorph S ℂ}

private theorem into_comp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X} {F : X → Y} {g : Y → S} {G : X → S}
    (hs : Into D g (F x)) (ha : ContDiffAt ℝ ∞ F x) (eq : G =ᶠ[𝓝 x] g ∘ F) :
    Into D G x := by
  refine ⟨?_,?_⟩
  · have hf : ContinuousAt (g ∘ F) x := hs.1.comp ha.continuousAt
    unfold ContinuousAt
    rw [eq.eq_of_nhds]
    exact hf.tendsto.congr' eq.symm
  intro j hj
  rw [eq.eq_of_nhds] at hj
  have hv := hs.2 j hj
  apply (hv.comp x ha).congr_of_eventuallyEq
  filter_upwards [eq] with q hq
  exact congrArg (D.c j) hq

/-- Smooth real dependence in the fixed marking, including the smooth
inverse coordinates, is preserved by holomorphic base change. -/
theorem MarkedCoordinates.rebase (hc : MarkedCoordinates N D c)
    (h : ComplexBase.Hol M N φ) : MarkedCoordinates M D (fun u => c (φ u)) := by
  have hφ : Continuous (fun p : U × S => (φ p.1,p.2)) :=
    (h.1.comp continuous_fst).prodMk continuous_snd
  refine ⟨?_,fun i => (hc.op i).preimage hφ,
    fun i p hp => (hc.cont i (φ p.1,p.2) hp).comp (f := fun q : U × S => (φ q.1,q.2)) hφ.continuousAt,?_,?_⟩
  · have h' := hc.hol.pullback (Y := fun _ => S) h (fun _ => Homeomorph.refl S)
    have he : (fun u => markedCurveCharts (Homeomorph.refl S) (c (φ u))) = (fun u => c (φ u)) :=
      funext fun u => funext fun i => (c (φ u) i).refl_trans
    rwa [he] at h'
  · intro u i j x hi hj
    obtain ⟨ha,hb,he⟩ := lift_regular h u (D.c j x)
    have hs := hc.smooth (φ u) i j x hi hj
    rw [← hb] at hs
    let F := fun z : Coord (M.dim u) × (Fin 2 → ℝ) =>
      (N.c (φ u) (φ ((M.c u).symm z.1)),z.2)
    apply (hs.comp _ (f := F) ha).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    exact congrArg (fun t => c t i ((D.c j).symm z.2)) hz.symm
  · intro u i z hz
    obtain ⟨ha,hb,he⟩ := lift_regular h u z
    have hs := hc.inverse (φ u) i z hz
    rw [← hb] at hs
    let F := fun x : Coord (M.dim u) × ℂ =>
      (N.c (φ u) (φ ((M.c u).symm x.1)),x.2)
    let g := fun q : Coord (N.dim (φ u)) × ℂ => (c ((N.c (φ u)).symm q.1) i).symm q.2
    have eq : (fun q : Coord (M.dim u) × ℂ => (c (φ ((M.c u).symm q.1)) i).symm q.2) =ᶠ[𝓝 (M.c u u,z)] g ∘ F := by
      filter_upwards [he] with q hq
      exact congrArg (fun t => (c t i).symm q.2) hq.symm
    exact into_comp (F := F) (g := g) hs ha eq

end OrbitDefect.ProductChart
end ComplexFiberBundle.Geometry.HodgeVariation
end
