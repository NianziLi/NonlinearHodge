import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneDefect
import NonlinearBKNMorphism.Geometry.Correspondence.FlowAverage
import NonlinearBKNMorphism.Analysis.Vanishing.LocalPullback

/-!
# The averaged hyperplane defect

The compact closure of the real flow fixes its own generator. In particular
the Dolbeault obstruction commutes with averaging the curvature pullbacks.
A real moment for the averaged form gives a scalar primitive of the resulting
averaged defect in every preferred chart.
-/

noncomputable section
open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Coupling Coupling.Global Graphs.Suspension.PathCover Vanishing.Scalar

universe u

attribute [local instance] realModel realTower realManifold flowBorelSpace flowBorel

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (v : L.G.Lie)

local notation "E" => L.Y.model
local notation "T" => L.Y.carrier
local notation "C" => (L.G.flowClosure v : Type)
local notation "RI" => 𝓘(ℝ,E)

private def realOrbit (y : T) (t : ℝ) := flow L v t y

private theorem realOrbit_zero (y : T) : realOrbit L v y 0 = y := by
  rw [realOrbit,Complex.ofReal_zero,flow_zero]

private theorem realOrbit_diff (y : T) :
    MDifferentiable 𝓘(ℝ,ℝ) RI (realOrbit L v y) :=
  ((Graphs.Suspension.real_smooth (flow_holomorphic L v y)).mdifferentiable
    (by simp)).comp (Complex.ofRealCLM.differentiable.mdifferentiable)

/-- The real orbit has the prescribed velocity in the moving preferred chart. -/
theorem realOrbit_generator (y : T) :
    D ℝ E (fun t : ℝ => flow L v t y) 0 1 = field L v y (chartAt E y y) := by
  have h := flow_chart_deriv L v y y 0 (by rw [flow_zero]; exact mem_chart_source _ _)
  rw [flow_zero] at h
  change D ℝ E (realOrbit L v y) 0 1 = _
  unfold D mfderiv
  rw [ite_eq_left (realOrbit_diff L v y 0)]
  change fderivWithin ℝ (chartAt E (realOrbit L v y 0) ∘ realOrbit L v y)
    (range (id : ℝ → ℝ)) 0 1 = _
  rw [realOrbit_zero,range_id,fderivWithin_univ]
  exact (real_axis_deriv h).deriv

theorem flowClosure_commutes (k : C) (t : ℝ) (y : T) :
    L.act k.val (flow L v t y) = flow L v t (L.act k.val y) := by
  let a : C := ⟨_,L.G.realExp_mem_flowClosure v t⟩
  have : IsMulCommutative C := by
    unfold ReductiveGroup.flowClosure
    infer_instance
  have he : k.val * a.val = a.val * k.val := congrArg Subtype.val (mul_comm' k a)
  have hm (g h : L.G.Points) : L.act (g * h) y = L.act g (L.act h y) := by
    rw [ReductiveOfKahlerType.act,map_mul]
    rfl
  change L.act k.val (L.act a.val y) = L.act a.val (L.act k.val y)
  exact (hm k.val a.val).symm.trans ((congrArg (fun g => L.act g y) he).trans (hm a.val k.val))

/-- Translation by an element of the compact closure fixes the orbit field. -/
theorem flowClosure_generator (k : C) (y : T) :
    D E E (L.act k.val) y (field L v y (chartAt E y y)) =
      field L v (L.act k.val y) (chartAt E (L.act k.val y) (L.act k.val y)) := by
  have hd := ((closure_translates L v).slice k).mdifferentiable (by simp)
  have he : L.act k.val ∘ realOrbit L v y = realOrbit L v (L.act k.val y) :=
    funext fun t => flowClosure_commutes L v k t y
  have h := DFunLike.congr_fun (mfderiv_comp 0 (hd _) (realOrbit_diff L v y 0)) (1 : ℝ)
  rw [← realOrbit_generator,← realOrbit_generator]
  change D ℝ E (L.act k.val ∘ realOrbit L v y) 0 1 =
    D E E (L.act k.val) (realOrbit L v y 0) (D ℝ E (realOrbit L v y) 0 1) at h
  rw [he,realOrbit_zero] at h
  exact h.symm

section Averaging

variable (Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier) (hs : Subfibrations.SmoothTwo Ω)

private def evaluateBar (u w : E) : Coupling.TwoForm E →L[ℝ] ℂ :=
  let f := fun z => Complex.ofRealCLM.comp (ContinuousAlternatingMap.apply ℝ E ℝ ![u,z])
  (2 : ℝ)⁻¹ • (f w + Complex.I • f (Complex.I • w))

private theorem evaluateBar_defect (y : T) (w : E) :
    evaluateBar L (field L v y (chartAt E y y)) w (val Ω y) = defect L v Ω y w := by
  change (2 : ℝ)⁻¹ • ((val Ω y ![field L v y (chartAt E y y),w] : ℂ) +
    Complex.I * (val Ω y ![field L v y (chartAt E y y),Complex.I • w] : ℂ)) =
    (2 : ℝ)⁻¹ • ((contraction L v Ω y w : ℂ) +
      Complex.I * (contraction L v Ω y (Complex.I • w) : ℂ))
  rw [contraction_apply,contraction_apply]

theorem defect_pull (k : C) (y : T) (w : E) :
    defect L v (Subfibrations.pullTwo E (L.act k.val) Ω) y w =
      defect L v Ω (L.act k.val y) (D E E (L.act k.val) y w) := by
  have hr := ((closure_translates L v).slice k).mdifferentiable (by simp) y
  have hc : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (L.act k.val) y := actionHol L k.val y
  have rot : D E E (L.act k.val) y (Complex.I • w) =
      Complex.I • D E E (L.act k.val) y w := Subfibrations.complexJ_mfderiv hc hr _
  simp only [defect,barPart_apply,ContinuousLinearMap.comp_apply,contraction_apply,
    val_pull,flowClosure_generator L v k y,rot]

variable [CompactSpace (L.G.flowClosure v)]

include hs in
theorem flow_defect_integrable (y : T) (w : E) :
    Integrable (fun k : C => defect L v Ω (L.act k.val y) (D E E (L.act k.val) y w))
      (flowHaar L v) := by
  refine ((evaluateBar L (field L v y (chartAt E y y)) w).integrable_comp
    (flow_pull_integrable L v Ω hs y)).congr ?_
  exact Eventually.of_forall fun k =>
    (evaluateBar_defect L v (Subfibrations.pullTwo E (L.act k.val) Ω) y w).trans
      (defect_pull L v Ω k y w)

include hs in
theorem defect_average (y : T) (w : E) :
    defect L v (avgTwo L v Ω) y w =
      ∫ k : C, defect L v Ω (L.act k.val y) (D E E (L.act k.val) y w) ∂flowHaar L v := by
  rw [← evaluateBar_defect]
  refine ((evaluateBar L (field L v y (chartAt E y y)) w).integral_comp_comm
    (flow_pull_integrable L v Ω hs y)).symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun k =>
    (evaluateBar_defect L v (Subfibrations.pullTwo E (L.act k.val) Ω) y w).trans
      (defect_pull L v Ω k y w)

include hs in
theorem coordinate_defect_integrable (p : T) (x : E) (hx : x ∈ (chartAt E p).target)
    (w : E) :
    Integrable (fun k : C => coordinatePull (Y := L.Y) (defect L v Ω) (L.act k.val) p x w)
      (flowHaar L v) := by
  refine (flow_defect_integrable L v Ω hs ((chartAt E p).symm x)
    (D E E (chartAt E p).symm x w)).congr ?_
  exact Eventually.of_forall fun k =>
    (coordinatePull_apply (Y := L.Y) (defect L v Ω) p (L.act k.val)
      (actionHol L k.val) x hx w).symm

include hs in
theorem coordinate_defect_average (p : T) (x : E) (hx : x ∈ (chartAt E p).target)
    (w : E) :
    inParameter (Y := L.Y) (defect L v (avgTwo L v Ω)) (chartAt E p).symm x w =
      ∫ k : C, coordinatePull (Y := L.Y) (defect L v Ω) (L.act k.val) p x w
        ∂flowHaar L v := by
  refine (defect_average L v Ω hs ((chartAt E p).symm x)
    (D E E (chartAt E p).symm x w)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun k =>
    (coordinatePull_apply (Y := L.Y) (defect L v Ω) p (L.act k.val)
      (actionHol L k.val) x hx w).symm)

variable (g : L.Y.carrier → ℝ) (hg : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ g)
    (he : ∀ y (u : L.Y.model), D L.Y.model ℝ g y u =
        ∫ k : L.G.flowClosure v, val Ω (L.act k.val y)
          ![D L.Y.model L.Y.model (L.act k.val) y (field L v y (chartAt L.Y.model y y)),
            D L.Y.model L.Y.model (L.act k.val) y u] ∂flowHaar L v)

include hs he in
theorem average_moment_derivative (y : T) :
    D E ℝ g y = contraction L v (avgTwo L v Ω) y := by
  apply ContinuousLinearMap.ext
  intro w
  rw [contraction_apply,avgTwo_apply L v Ω hs,he]

include hs hg he in
/-- A moment for the averaged real form solves the averaged Dolbeault equation. -/
theorem defect_average_moment (p : T) (x : E) (hx : x ∈ (chartAt E p).target)
    (w : E) :
    barPart (fderiv ℝ ((fun y => (g y : ℂ)) ∘ (chartAt E p).symm) x) w =
      ∫ k : C, coordinatePull (Y := L.Y) (defect L v Ω) (L.act k.val) p x w
        ∂flowHaar L v := by
  let e := chartAt E p
  have ha := (mdifferentiable_chart (I := RI) p).symm.mdifferentiableAt hx
  have hb := hg.mdifferentiable (by simp) (e.symm x)
  have hd := mfderiv_comp x hb ha
  rw [mfderiv_eq_fderiv] at hd
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x
    (mdifferentiableAt_iff_differentiableAt.mp (hb.comp x ha)).hasFDerivAt
  have hf : fderiv ℝ ((fun y => (g y : ℂ)) ∘ e.symm) x =
      (Complex.ofRealCLM.comp (D E ℝ g (e.symm x))).comp (D E E e.symm x) := by
    refine hc.fderiv.trans ?_
    change fderiv ℝ (g ∘ e.symm) x = (D E ℝ g (e.symm x)).comp (D E E e.symm x) at hd
    rw [hd]
    rfl
  rw [hf,barPart_chart p x hx,average_moment_derivative L v Ω hs g he]
  exact coordinate_defect_average L v Ω hs p x hx w

end Averaging

end NonlinearBKNMorphism.ProjectiveMonodromy
