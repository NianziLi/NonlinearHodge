import ComplexFiberBundle.Geometry.HodgeVariation.NoReflectionPurity
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitDimension
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter Module
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X : Type*} {r : Plots X} {n : ℕ}

theorem express_analytic (P : Parameter) (hP : IsOpen P.region)
    (a : P.Pts → Coord n) (ha : ∀ p, ParamAt P a p) (p : P.Pts) :
    AnalyticAt ℂ (express P a) p.val := by
  obtain ⟨g,hg,he⟩ := ha p
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hg
  have hh : AnalyticAt ℂ g p.val := differentiableOn_analyticOnNhd ho
    (fun x hx => (hU hx).differentiableWithinAt) _ hm
  apply hh.congr
  have hn : Subtype.val '' {y : P.Pts | g y.val = a y} ∈ 𝓝 p.val :=
    hP.isOpenMap_subtype_val.image_mem_nhds he
  filter_upwards [hn] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact hy.trans (express_eq P a y).symm

namespace OrbitChart
variable (O : OrbitChart r n) (C : GeometricChart r)

def actionMap (g : O.Γ) : Coord n → Coord n :=
  express (openParam O.U O.op) (fun y => (O.act g y).val)

theorem actionMap_apply (g : O.Γ) (p : (openParam O.U O.op).Pts) :
    O.actionMap g p.val = (O.act g p).val :=
  express_eq (openParam O.U O.op) (fun y => (O.act g y).val) p

theorem analytic_actionMap (g : O.Γ) (p : (openParam O.U O.op).Pts) :
    AnalyticAt ℂ (O.actionMap g) p.val :=
  express_analytic (openParam O.U O.op) O.op _ (O.hol g).2 p

theorem actionMap_one (p : (openParam O.U O.op).Pts) :
    letI := O.grp
    O.actionMap 1 =ᶠ[𝓝 p.val] id := by
  let _ := O.grp
  filter_upwards [O.op.mem_nhds p.property] with z hz
  exact (O.actionMap_apply 1 ⟨z,hz⟩).trans (congrArg Subtype.val (O.identity _))

theorem actionMap_mul (p : (openParam O.U O.op).Pts) :
    letI := O.grp
    ∀ h k, O.actionMap (h*k) =ᶠ[𝓝 p.val] O.actionMap h ∘ O.actionMap k := by
  let _ := O.grp
  intro h k
  filter_upwards [O.op.mem_nhds p.property] with z hz
  let u : (openParam O.U O.op).Pts := ⟨z,hz⟩
  change O.actionMap (h*k) u.val = O.actionMap h (O.actionMap k u.val)
  rw [actionMap_apply,actionMap_apply,actionMap_apply,O.composition]

/-- At a smooth quotient point, construct the actual coordinate map
from the representatives. There is no prior choice of a coarse lift. -/
theorem coordinate_germ (hr : ParamStable r)
    (p : (openParam O.U O.op).Pts) (x : C.D.Pts) (hx : O.w p = C.c x) :
    ∃ f : Coord n → Coord C.D.dim,
      f p.val = x.val ∧ AnalyticAt ℂ f p.val ∧
      ∀ᶠ z in 𝓝 p.val, ∃ y : (openParam O.U O.op).Pts, ∃ u : C.D.Pts,
        y.val = z ∧ u.val = f z ∧ O.w y = C.c u := by
  let Q := openParam O.U O.op
  have hQ : IsOpen Q.region := O.op
  have hs := Descent.family_map hr Q O.w O.family
  let A := O.w ⁻¹' range C.c
  have hA : IsOpen A := saturated_preimage_open C.open_range hs
  let P := paramPart Q A hA
  have hP : IsOpen P.region := hQ.isOpenMap_subtype_val _ hA
  let v : P.Pts := ⟨p.val,p,⟨x,hx.symm⟩,rfl⟩
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hs
  let b := fun y : P.Pts => (a y).val
  have hax : a v = x := C.inj ((he v).trans hx)
  refine ⟨express P b,(express_eq P b v).trans (congrArg Subtype.val hax),
    express_analytic P hP b ha.2 v,?_⟩
  filter_upwards [hP.mem_nhds v.property] with z hz
  let w : P.Pts := ⟨z,hz⟩
  exact ⟨pin Q A hA w,a w,rfl,(express_eq P b w).symm,(he w).symm⟩

/-- The holomorphic class map in ordinary coordinates is unramified
whenever the stabilizer acts without pseudoreflections. -/
theorem coordinate_derivative (hr : ParamStable r)
    (p : (openParam O.U O.op).Pts) (x : C.D.Pts) (hx : O.w p = C.c x)
    (hs : ∀ g, O.act g p = p → NoReflection (fderiv ℂ (O.actionMap g) p.val))
    {f : Coord n → Coord C.D.dim} (ha : AnalyticAt ℂ f p.val)
    (he : ∀ᶠ z in 𝓝 p.val, ∃ y : (openParam O.U O.op).Pts, ∃ u : C.D.Pts,
        y.val = z ∧ u.val = f z ∧ O.w y = C.c u) :
    Function.Injective (fderiv ℂ f p.val) := by
  let _ := O.grp
  let _ := O.finite
  have dim : finrank ℂ (Coord n) = finrank ℂ (Coord C.D.dim) := by
    rw [O.dimension_eq C hr (x := x) ⟨p,hx⟩]
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp he
  apply no_branch dim ha (ho.mem_nhds hm) O.actionMap
    (fun g => O.analytic_actionMap g p) (O.actionMap_one p) (O.actionMap_mul p)
  · intro y hy z hz heq
    obtain ⟨q,u,hq,hu,hqu⟩ := hU hy
    obtain ⟨v,w,hv,hw,hvw⟩ := hU hz
    have huw : u = w := Subtype.ext (hu.trans (heq.trans hw.symm))
    obtain ⟨g,hg⟩ := (O.orbits q v).mp (hqu.trans ((congrArg C.c huw).trans hvw.symm))
    exact ⟨g,by rw [← hq,O.actionMap_apply,hg,hv]⟩
  · intro g hg
    exact hs g (Subtype.ext ((O.actionMap_apply g p).symm.trans hg))

end OrbitChart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
