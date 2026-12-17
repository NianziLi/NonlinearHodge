import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonMarking

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


variable {s : S} (T : Marking L A s)
    (H : D ≃ SmoothPart L (curveCoordinates A))
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts)

theorem readout_forward (p : D → S) (ho : ∀ z, (H z).val.1 = p z)
    (hp : BasePlot A C.D (fun t => p (C.c t)))
    (hx : p (C.c x) = s) (hy : (B.c y).1 = s)
    (h : AnalyticReadout T H C B x y) :
    ∃ F : Coord C.D.dim → Coord B.D.dim, F x.val = y.val ∧
      ContDiffAt ℝ ω F x.val ∧ Presents H C B x F := by
  obtain ⟨P,e,a,b,t,r,hP,ht,hr,hh,hw⟩ := joint_family T C B x y p hp hx hy
  obtain ⟨G,hG,hg,hval⟩ := h
  obtain ⟨m,hm,hreg,hmr⟩ := chart_analytic hP B y hh t (congrArg Subtype.val hr.symm)
  let k := fun z => e.symm (z,G z)
  have hk : k x.val = t.val := by rw [show k x.val = e.symm (x.val,G x.val) from rfl,hG,← ht,e.symm_apply_apply]
  have dk : ContDiffAt ℝ ω k x.val :=
    (e.symm.contDiff.restrict_scalars ℝ).contDiffAt.comp _
      (contDiffAt_id.prodMk hg)
  have hn : Tendsto k (𝓝 x.val) (𝓝 t.val) := hk ▸ dk.continuousAt.tendsto
  refine ⟨m ∘ k,by rw [Function.comp_apply,hk,hm],?_,?_⟩
  · rw [← hk] at hreg
    exact hreg.comp _ dk
  filter_upwards [hval, hn.eventually hmr] with z hz hz'
  obtain ⟨u,v,hU,hu,hv,hV⟩ := hz
  obtain ⟨t',w,hk',hw',he⟩ := hz'
  obtain ⟨ee,ha,hb,hr'⟩ := hw t'
  have em : ((a t').val,(b t').val) = (u.val,v.val) := by
    rw [← ee,hk',hu,hv]
    exact e.apply_symm_apply _
  have ea : a t' = u := Subtype.ext (congrArg Prod.fst em)
  have eb : b t' = v := Subtype.ext (congrArg Prod.snd em)
  let Y : Part L A T.U := ⟨H (C.c u),hU⟩
  have eq : (T.τ ⟨chartPoint B (b t'),hb⟩).2 = (T.τ Y).2 := by
    let y' := (T.τ Y).2
    have h' : (⟨chartPoint B (b t'),hb⟩ : Part L A T.U) =
        ⟨y'.val,by rw [y'.property];exact T.center⟩ :=
      Subtype.ext ((congrArg (chartPoint B) eb).trans hV)
    rw [h',T.normal]
  have ef : (⟨p (C.c (a t')),ha⟩ : T.U) = (T.τ Y).1 := by
    apply Subtype.ext
    rw [T.base_eq]
    change p (C.c (a t')) = (H (C.c u)).val.1
    rw [ea,ho]
  rw [ef,eq,Prod.mk.eta,T.τ.symm_apply_apply] at hr'
  exact ⟨u,w,hu,hw',hr'.symm.trans (Subtype.ext he.symm)⟩


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
