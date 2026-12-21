import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffSmoothMarkedClasses
import Mathlib.Tactic.Linarith

open Filter Topology Set TopologicalSpace
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

/-- A disk with values in a marked curve, tested in every adapted chart. -/
def DiskAt {S : Type v} [TopologicalSpace S] (C : Curve.{u,v} S)
    (f : ℂ → S) (z : ℂ) : Prop :=
  ContinuousAt f z ∧ ∀ e : OpenPartialHomeomorph C.X ℂ,
    Adapted e (C.mark (f z)) → AnalyticAt ℂ (e ∘ C.mark ∘ f) z

/-- Transferring a holomorphic germ between adapted charts requires
only continuity of the underlying map, including when it has critical points. -/
private theorem transfer_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] {F : X → Y} (hF : Continuous F)
    (h : HolomorphicMap F) {x : X}
    {e : OpenPartialHomeomorph X ℂ} {d : OpenPartialHomeomorph Y ℂ}
    (he : Adapted e x) (hd : Adapted d (F x)) :
    AnalyticAt ℂ (d ∘ F ∘ e.symm) (e x) := by
  have ha := hd.2.2.comp_of_eq (h x) (by
    rw [Function.comp_apply,Function.comp_apply,(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
  have hb := ha.comp_of_eq he.2.1 (by rw [Function.comp_apply,e.left_inv he.1])
  apply hb.congr
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he.1] using (e.continuousAt_symm (e.map_source he.1)).tendsto
  filter_upwards [ht ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)),
    (hF.continuousAt.tendsto.comp ht)
      ((chartAt ℂ (F x)).open_source.mem_nhds (mem_chart_source ℂ (F x)))] with w hw hv
  simp only [Function.comp_apply,
    (chartAt ℂ x).left_inv (show e.symm w ∈ (chartAt ℂ x).source from hw),
    (chartAt ℂ (F x)).left_inv (show F (e.symm w) ∈ (chartAt ℂ (F x)).source from hv)]

private theorem source_disk {S : Type v} [TopologicalSpace S]
    {C D : Curve.{u,v} S} {f : S → S} (hf : Continuous f)
    (hh : HolomorphicMap (D.mark ∘ f ∘ C.mark.symm))
    {e : OpenPartialHomeomorph C.X ℂ} {w : ℂ} (hw : w ∈ e.target)
    (he : Adapted e (e.symm w)) :
    DiskAt D (fun y => f (C.mark.symm (e.symm y))) w := by
  refine ⟨hf.continuousAt.comp
    (C.mark.symm.continuous.continuousAt.comp (e.continuousAt_symm hw)),?_⟩
  intro d hd
  have H := transfer_map (D.mark.continuous.comp (hf.comp C.mark.symm.continuous))
    hh he (d := d) hd
  rw [e.right_inv hw] at H
  exact H

/-- Control oscillation on a fixed source disk, then compare both moving
coordinates, of the varying point and the fixed reference point, to its center. -/
theorem moving_evaluation {S : Type v} [MetricSpace S]
    {A B ι : Type*} [TopologicalSpace A] {C : A → Curve.{u,v} S} {D : B → Curve.{u,v} S}
    (hc : MovingCharts C) {p : Filter ι} [p.NeBot] {a : ι → A} {a₀ : A}
    (ha : Tendsto a p (𝓝 a₀)) (b : ι → B) (f : ι → S → S)
    (hf : ∀ᶠ i in p, Continuous (f i) ∧
      HolomorphicMap ((D (b i)).mark ∘ f i ∘ (C (a i)).mark.symm))
    (h : ∀ (g : ι → ℂ → S) (z : ℂ) (r : ℝ), 0 < r →
      (∀ᶠ i in p, ∀ w ∈ Metric.closedBall z r, DiskAt (D (b i)) (g i) w) →
      ∀ ε > (0:ℝ), ∃ t > (0:ℝ), ∀ᶠ i in p, ∀ w ∈ Metric.ball z t,
        dist (g i w) (g i z) < ε)
    (s t : S) (hs : Tendsto (fun i => f i s) p (𝓝 t)) :
    Tendsto (fun w : ι × S => f w.1 w.2) (p ×ˢ 𝓝 s) (𝓝 t) := by
  obtain ⟨e,he,hl⟩ := hc a₀ s
  let z := coordinate C e (a₀,s)
  have hlz : lift C e (a₀,z) = s :=
    (congrArg (C a₀).mark.symm ((e a₀).left_inv he.self_of_nhds.1.1)).trans
      ((C a₀).mark.symm_apply_apply s)
  have hm : Tendsto (fun w : A × ℂ => (w.1,lift C e w)) (𝓝 (a₀,z)) (𝓝 (a₀,s)) := by
    rw [← hlz]
    exact (continuousAt_fst.prodMk hl.self_of_nhds.2).tendsto
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (hl.and (hm.eventually he))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hV
  let g := fun (i : ι) (w : ℂ) => f i (lift C e (a i,w))
  have hd : ∀ᶠ i in p, ∀ w ∈ Metric.closedBall z (r/2), DiskAt (D (b i)) (g i) w := by
    filter_upwards [ha hU,hf] with i hi hfi
    intro w hw
    have hw' := hball (Metric.closedBall_subset_ball (half_lt_self hr) hw)
    obtain ⟨⟨ht,_⟩,hu,_⟩ := hsub (show (a i,w) ∈ U ×ˢ V from ⟨hi,hw'⟩)
    have hu' : Adapted (e (a i)) ((C (a i)).mark (lift C e (a i,w))) := hu
    simp only [lift,Homeomorph.apply_symm_apply] at hu'
    exact source_disk hfi.1 hfi.2 (e := e (a i)) ht hu'
  have hfix : Tendsto (fun i => (a i,s)) p (𝓝 (a₀,s)) :=
    ha.prodMk_nhds tendsto_const_nhds
  have hvar : Tendsto (fun w : ι × S => (a w.1,w.2)) (p ×ˢ 𝓝 s) (𝓝 (a₀,s)) :=
    (ha.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hcoord : Tendsto (coordinate C e) (𝓝 (a₀,s)) (𝓝 z) :=
    he.self_of_nhds.2.tendsto
  have eq (i : ι) (x : S) (hx : Adapted (e (a i)) ((C (a i)).mark x)) :
      g i (coordinate C e (a i,x)) = f i x := by
    simp only [g,lift,coordinate,(e (a i)).left_inv hx.1,Homeomorph.symm_apply_apply]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨ρ,hρ,hosc⟩ := h g z (r/2) (half_pos hr) hd (ε/3) hthird
  have center : ∀ᶠ i in p, dist (g i z) t < 2 * (ε/3) := by
    filter_upwards [hosc,hfix.eventually he,
      (hcoord.comp hfix) (Metric.ball_mem_nhds z hρ),
      (Metric.tendsto_nhds.mp hs _ hthird)] with i hi hi' hi'' ht
    have H := hi _ hi''
    change dist (g i (coordinate C e (a i,s))) (g i z) < ε/3 at H
    rw [eq i s hi'.1,dist_comm] at H
    linarith [dist_triangle (g i z) (f i s) t]
  have fst : Tendsto Prod.fst (p ×ˢ 𝓝 s) p := tendsto_fst
  filter_upwards [fst.eventually hosc,fst.eventually center,hvar.eventually he,
    (hcoord.comp hvar) (Metric.ball_mem_nhds z hρ)] with w hw hct hw' hw''
  have H := hw _ hw''
  change dist (g w.1 (coordinate C e (a w.1,w.2))) (g w.1 z) < ε/3 at H
  rw [eq w.1 w.2 hw'.1] at H
  change dist (f w.1 w.2) t < ε
  linarith [dist_triangle (f w.1 w.2) (g w.1 z) t]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
