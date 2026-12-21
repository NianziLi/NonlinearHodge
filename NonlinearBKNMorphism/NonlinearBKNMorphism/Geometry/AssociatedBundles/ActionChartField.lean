import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryFiberSimpson
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GroupHolPair

/-!
# Vertical action fields in a fixed fiber chart

The signed infinitesimal action is read in an arbitrary chart. The
vertical differentiation in the bracket leaves the base coefficients
unchanged, even though they may vary with the base point.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.ActionChartField

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u d
variable (G Y : ComplexManifold.{u}) [Group G.carrier] [MulAction G.carrier Y.carrier]
    {E : Type d} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Y.carrier)

local notation "IG" => 𝓘(ℂ,G.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "e" => chartAt Y.model p

def component (a : G.model) (w : Y.model) : Y.model :=
  mfderiv IY IY e ((e).symm w) (actionField G Y a ((e).symm w))

def field (T : E → G.model) (q : E × Y.model) : E × Y.model :=
  (0,component G Y p (T q.1) q.2)

private def patch : Patch Y := ⟨p,0⟩

private theorem mem {w : Y.model} (hw : w ∈ (e).target) : w ∈ (patch Y p).window := by
  change w + 0 ∈ (e).target
  rwa [add_zero]

private theorem read_eq : (patch Y p).read = e := funext fun _ => sub_zero _

private theorem back_eq : (patch Y p).back = (e).symm :=
  funext fun w => congrArg (e).symm (add_zero w)

private theorem signed (ha : MDifferentiable (ModelWithCorners.prod IG IY) IY
      (fun z : G.carrier × Y.carrier => z.1 • z.2)) (a : G.model) (y : Y.carrier) :
    actionField G Y a y = -(mfderiv IG IY (fun g : G.carrier => g • y) 1 a : Y.model) :=
  congrArg Neg.neg (localAction_fundamental_identification G Y ha y a)

/-- The differential in the fiber chart is exactly the signed generator
used by the local action rule. -/
theorem component_eq (ha : MDifferentiable (ModelWithCorners.prod IG IY) IY
      (fun z : G.carrier × Y.carrier => z.1 • z.2)) {w : Y.model} (hw : w ∈ (e).target) (a : G.model) :
    component G Y p a w = tau (actionChart G Y (patch Y p)) w a := by
  let j := patch Y p
  let y := j.back w
  let q := fun g : G.carrier => g • y
  have dy : MDifferentiableAt IG (ModelWithCorners.prod IG IY)
      (fun g : G.carrier => (g,y)) 1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have dq : MDifferentiableAt IG IY q 1 := (ha (1,y)).comp (1 : G.carrier) dy
  have dr : MDifferentiableAt IY IY j.read (q 1) := by
    apply j.hol_read
    simp only [q,one_smul]
    exact j.back_mem (mem Y p hw)
  have h : HasMFDerivAt IG IY (j.read ∘ q) (decode G 1 0)
      ((mfderiv IY IY j.read (q 1)).comp (mfderiv IG IY q 1)) := by
    rw [decode_zero]
    exact dr.hasMFDerivAt.comp _ dq.hasMFDerivAt
  have hd : HasFDerivAt (fun v => actionChart G Y j (v,w))
      (show G.model →L[ℂ] Y.model from
        (mfderiv IY IY j.read y).comp (mfderiv IG IY q 1)) (0 : G.model) := by
    have H := hasMFDerivAt_iff_hasFDerivAt.mp (h.comp 0 (decode_derivative_zero G 1))
    change HasFDerivAt (fun v => actionChart G Y j (v,w))
      (((mfderiv IY IY j.read (1 • y)).comp (mfderiv IG IY q 1)).comp
        (ContinuousLinearMap.id ℂ G.model)) (0 : G.model) at H
    rw [one_smul] at H
    exact H
  have hc := (action_regular (actionCharts_of_joint ha) j w (mem Y p hw)).differentiableAt
    (by decide)
  rw [← negative_slice _ _ _ hc,hd.fderiv]
  change component G Y p a w = mfderiv IY IY j.read y (mfderiv IG IY q 1 (-a))
  have hpatch := congrArg₂
    (fun (f : Y.carrier → Y.model) (g : Y.model → Y.carrier) =>
      (mfderiv IY IY f (g w) (mfderiv IG IY (fun h : G.carrier => h • g w) 1 (-a)) : Y.model))
    (read_eq Y p) (back_eq Y p)
  refine Eq.trans ?_ hpatch.symm
  exact congrArg (mfderiv IY IY e ((e).symm w))
    ((signed G Y ha a ((e).symm w)).trans
      (map_neg (mfderiv IG IY (fun g : G.carrier => g • (e).symm w) 1) a).symm)

variable (T U : E → G.model)

/-- The coefficient is allowed to depend holomorphically on the base. -/
theorem differentiable (ha : MDifferentiable (ModelWithCorners.prod IG IY) IY
      (fun z : G.carrier × Y.carrier => z.1 • z.2)) {q : E × Y.model} (hw : q.2 ∈ (e).target)
    (hT : DifferentiableAt ℂ T q.1) :
    DifferentiableAt ℂ (field G Y p T) q := by
  let A := actionChart G Y (patch Y p)
  have h : ContDiffAt ℂ 2 A (0,q.2) :=
    action_regular (actionCharts_of_joint ha) _ _ (mem Y p hw)
  have hf : DifferentiableAt ℂ (fun z : E × Y.model => fderiv ℂ A (0,z.2)) q :=
    ((h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).comp q
      ((differentiableAt_const _).prodMk differentiableAt_snd)
  have hg : DifferentiableAt ℂ (fun z : E × Y.model => (T z.1,(0 : Y.model))) q :=
    (hT.comp q differentiableAt_fst).prodMk (differentiableAt_const _)
  refine ((differentiableAt_const (0 : E)).prodMk
    (hf.clm_apply hg).neg).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually ((e).open_target.eventually_mem hw)] with z hz
  exact Prod.ext rfl (component_eq G Y p ha hz (T z.1))

private theorem vertical_derivative {q : E × Y.model}
    (hd : DifferentiableAt ℂ (field G Y p T) q) (v : Y.model) :
    fderiv ℂ (field G Y p T) q (0,v) =
      (0,fderiv ℂ (component G Y p (T q.1)) q.2 v) := by
  have incl : HasFDerivAt (fun w : Y.model => (q.1,w))
      ((0 : Y.model →L[ℂ] E).prod (ContinuousLinearMap.id ℂ Y.model)) q.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h := hd.hasFDerivAt.comp q.2 incl
  have h' : DifferentiableAt ℂ (component G Y p (T q.1)) q.2 :=
    (ContinuousLinearMap.snd ℂ E Y.model).differentiableAt.comp q.2 h.differentiableAt
  have hh : HasFDerivAt (fun w => ((0 : E),component G Y p (T q.1) w))
      ((0 : Y.model →L[ℂ] E).prod (fderiv ℂ (component G Y p (T q.1)) q.2)) q.2 :=
    (hasFDerivAt_const 0 _).prodMk h'.hasFDerivAt
  exact DFunLike.congr_fun (h.fderiv.symm.trans hh.fderiv) v

variable [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

private theorem lie_charts : LieGroupCharts G := by
  refine ⟨holPair_of_joint ?_,?_⟩
  · exact (contMDiff_mul (I := IG) (n := ∞)).mdifferentiable (by simp)
  · exact (contMDiff_inv (I := IG) (n := ∞)).mdifferentiable (by simp)

/-- Commutation is needed only at the given point of the base. -/
theorem bracket_zero (ha : MDifferentiable (ModelWithCorners.prod IG IY) IY
      (fun z : G.carrier × Y.carrier => z.1 • z.2)) {q : E × Y.model} (hw : q.2 ∈ (e).target)
    (hT : DifferentiableAt ℂ T q.1) (hU : DifferentiableAt ℂ U q.1)
    (hcomm : algebraBracket (unitProduct G) (T q.1) (U q.1) = 0) :
    VectorField.lieBracket ℂ (field G Y p T) (field G Y p U) q = 0 := by
  let j := patch Y p
  have hc (a : G.model) :
      component G Y p a =ᶠ[𝓝 q.2] fun w => tau (actionChart G Y j) w a :=
    ((e).open_target.eventually_mem hw).mono fun _ h => component_eq G Y p ha h a
  have hb := (fieldBracket_congr (hc (T q.1)) (hc (U q.1))).trans
    (chart_bracket (lie_charts G) (actionCharts_of_joint ha) j q.2
      (mem Y p hw) (T q.1) (U q.1))
  change algebraBracket (multiplicationChart G) (T q.1) (U q.1) = 0 at hcomm
  rw [hcomm,map_zero] at hb
  rw [VectorField.lieBracket_eq]
  change fderiv ℂ (field G Y p U) q (0,component G Y p (T q.1) q.2) -
    fderiv ℂ (field G Y p T) q (0,component G Y p (U q.1) q.2) = _
  rw [vertical_derivative G Y p U (differentiable G Y p U ha hw hU),
    vertical_derivative G Y p T (differentiable G Y p T ha hw hT)]
  exact Prod.ext (sub_self (0 : E)) hb

end NonlinearBKNMorphism.ActionChartField
