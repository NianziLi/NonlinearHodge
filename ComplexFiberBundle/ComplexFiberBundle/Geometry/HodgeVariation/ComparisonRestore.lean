import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonCharacter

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


variable {s : S} (T : Marking L A s) (n : WithTop ℕ∞)

/-- Restore the actual de Rham point from its base and its character
in the chosen product. The parameter need not be centered over s. -/
theorem restore_character {P : Parameter} (hP : IsOpen P.region)
    (p : P.Pts → ↥T.U) (hp : BasePlot A P (fun t => (p t).val))
    (q : P.Pts → FiberSpace L (curveCoordinates A) s)
    (x : P.Pts) (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts)
    (hy : chartPoint R y = (q x).val)
    (g : Coord P.dim → Coord R.D.dim) (hg : g x.val = y.val)
    (dg : ContDiffAt ℝ n g x.val)
    (eg : ∀ᶠ w in 𝓝 x.val, ∃ (a : P.Pts) (b : R.D.Pts),
      a.val = w ∧ b.val = g w ∧ chartPoint R b = (q a).val)
    (B : QuotientChart L (curveCoordinates A)) (z : B.D.Pts)
    (hz : chartPoint B z = (T.τ.symm (p x,q x)).val) :
    ∃ F : Coord P.dim → Coord B.D.dim,
      F x.val = z.val ∧ ContDiffAt ℝ n F x.val ∧
      ∀ᶠ w in 𝓝 x.val, ∃ (a : P.Pts) (b : B.D.Pts),
        a.val = w ∧ b.val = F w ∧ chartPoint B b = (T.τ.symm (p a,q a)).val := by
  have hR : ChartPlot (Classifying L (curveCoordinates A)) R.D R.c :=
    ChartPlot.of_saturated (classifying_stable L _) R.saturated
      (fun t => R.regular (classifying_stable L _) ⟨t,rfl⟩)
  have hq := projection_base (q := chartPoint R) hR
  have hm : (R.c y).1 ∈ T.U := by
    change (chartPoint R y).val.1 ∈ T.U
    rw [hy,(q x).property]
    exact T.center
  obtain ⟨W,e,a,b,t,hW,ha,hb,hta,htb,hw⟩ :=
    pair_domain hP R.openD isOpen_univ (T.openU.preimage hq.1) x y (mem_univ _) hm
  let β := fun u : W.Pts => (⟨chartPoint R (b u),(hw u).2.2⟩ : Part L A T.U)
  let r := fun u : W.Pts => (T.τ.symm (p (a u),(T.τ (β u)).2)).val
  have hβ := (T.forward W β (ChartPlot.precomp hR hb)).2
  have hr := T.inverse W (fun u => p (a u)) (fun u => (T.τ (β u)).2) (hp.precomp ha) hβ
  have eq (u : W.Pts) (h : chartPoint R (b u) = (q (a u)).val) :
      r u = (T.τ.symm (p (a u),q (a u))).val := by
    have he : β u =
      ⟨(q (a u)).val,by rw [(q (a u)).property]; exact T.center⟩ := Subtype.ext h
    dsimp only [r]
    rw [he,T.normal]
  have he : chartPoint B z = r t := by
    rw [eq t (by rw [hta,htb,hy]),hta,hz]
  obtain ⟨m,hm',dm,em⟩ := chart_analytic hW B z hr t (congrArg Subtype.val he)
  let k := fun z => e.symm (z,g z)
  have hk : k x.val = t.val := by
    have ht := (hw t).1
    rw [hta,htb] at ht
    rw [show k x.val = e.symm (x.val,g x.val) from rfl,hg,← ht,e.symm_apply_apply]
  have dk : ContDiffAt ℝ n k x.val :=
    (e.symm.contDiff.restrict_scalars ℝ).contDiffAt.comp _
      (contDiffAt_id.prodMk dg)
  have hn : Tendsto k (𝓝 x.val) (𝓝 t.val) := hk ▸ dk.continuousAt.tendsto
  refine ⟨m ∘ k,by rw [Function.comp_apply,hk,hm'],?_,?_⟩
  · rw [← hk] at dm
    exact (dm.of_le le_top).comp _ dk
  filter_upwards [eg, hn.eventually em] with w hw' hm''
  obtain ⟨u,v,hu,hv,hV⟩ := hw'
  obtain ⟨t',w',hk',hw',he⟩ := hm''
  have ee : ((a t').val,(b t').val) = (u.val,v.val) := by
    rw [← (hw t').1,hk',hu,hv]
    exact e.apply_symm_apply _
  have ea : a t' = u := Subtype.ext (congrArg Prod.fst ee)
  have eb : b t' = v := Subtype.ext (congrArg Prod.snd ee)
  have hr' := eq t' (by rw [ea,eb,hV])
  rw [ea] at hr'
  exact ⟨u,w',hu,hw',(Subtype.ext he).trans hr'⟩

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
