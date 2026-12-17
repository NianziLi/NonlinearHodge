import ComplexFiberBundle.Geometry.HodgeVariation.RightDolbeault

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)

/-- A smooth solution in a right-translated identity chart. The coefficient
is that of the reference frame. -/
def BarFrameAt (B : ℂ → Coord L.dim) (g : ℂ → G) (z : ℂ) : Prop :=
  ContinuousAt g z ∧
  ContDiffAt ℝ ∞ (fun w => L.coord 1 (g w * (g z)⁻¹)) z ∧
  dbar (fun w => L.coord 1 (g w * (g z)⁻¹)) z 1 = -B z

theorem BarFrameAt.component {L : LieCharts G} {B : ℂ → Coord L.dim} {g : ℂ → G} {z : ℂ}
    (h : L.BarFrameAt B g z) (i : Fin L.dim) :
    dbar (fun w => L.coord 1 (g w * (g z)⁻¹) i) z 1 = -B z i := by
  rw [dbar_coordinate (h.2.1.differentiableAt (by simp)) i,h.2.2]
  rfl

/-- Pull a solution of the semilinear coordinate equation back to the
group, and compute its right logarithmic (0,1)-derivative. -/
theorem bar_frame_of_solution {B : ℂ → Coord L.dim} {p : ℂ} {f : ℂ → Coord L.dim}
    (hp : f p = L.coord 1 1)
    (hf : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z ∧
      ∀ i, dbar (fun w => f w i) z 1 = L.barField B (z,f z) i) :
    let g := (L.coord 1).symm ∘ f
    g p = 1 ∧ ∀ᶠ z in 𝓝 p, g z ∈ (L.coord 1).source ∧
      ContDiffAt ℝ ∞ (L.coord 1 ∘ g) z ∧ L.BarFrameAt B g z := by
  let e := L.coord 1
  let g := e.symm ∘ f
  have ht : f p ∈ e.target := by rw [hp]; exact e.map_source (L.mem 1)
  have h1 : g p = 1 := by change e.symm (f p) = 1; rw [hp]; exact e.left_inv (L.mem 1)
  have hc := hf.self_of_nhds.1.continuousAt
  have hg : ContinuousAt g p := (e.continuousAt_symm ht).comp hc
  have hi : ContinuousAt (fun z => (g z)⁻¹) p := L.contInv.continuousAt.comp hg
  have hs : (g p)⁻¹ ∈ e.source := by rw [h1,inv_one]; exact L.mem 1
  have hpair : Tendsto (fun z => (f z,e ((g z)⁻¹))) (𝓝 p) (𝓝 (e 1,e 1)) := by
    have ht' := (hc.prodMk ((e.continuousAt hs).comp (f := fun w => (g w)⁻¹) hi)).tendsto
    simpa only [Function.comp_apply,hp,h1,inv_one] using ht'
  refine ⟨h1,?_⟩
  filter_upwards [hf,hc (e.open_target.mem_nhds ht),hi (e.open_source.mem_nhds hs),
    hpair.eventually L.product_smooth_near] with z hz htz hiz hm
  change f z ∈ e.target at htz
  change ((g z)⁻¹) ∈ e.source at hiz
  have hcz := hz.1.continuousAt
  refine ⟨e.map_target htz,?_,(e.continuousAt_symm htz).comp hcz,?_,?_⟩
  · apply hz.1.congr_of_eventuallyEq
    filter_upwards [hcz (e.open_target.mem_nhds htz)] with w hw
    exact e.right_inv hw
  · have h := (hm.restrict_scalars ℝ).comp z
      (f := fun w => (f w,e ((g z)⁻¹))) (hz.1.prodMk contDiffAt_const)
    apply h.congr_of_eventuallyEq
    filter_upwards with w
    change e (g w * (g z)⁻¹) = e (g w * e.symm (e ((g z)⁻¹)))
    rw [e.left_inv hiz]
  · apply L.dbar_right (hz.1.differentiableAt (by simp)) htz hiz (B := B)
    funext i
    exact (dbar_coordinate (hz.1.differentiableAt (by simp)) i).symm.trans (hz.2 i)

theorem bar_frame_of_local_dbar
    (solve : ∀ (F : ℂ × Coord L.dim → Coord L.dim) (p : ℂ) (y : Coord L.dim),
      (∀ᶠ z in 𝓝 (p,y), ContDiffAt ℝ ∞ F z) →
        ∃ f : ℂ → Coord L.dim, f p = y ∧
          ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z ∧ ∀ i, dbar (fun w => f w i) z 1 = F (z,f z) i)
    {B : ℂ → Coord L.dim} {p : ℂ} (hB : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ B z) :
    ∃ g : ℂ → G, g p = 1 ∧ ∀ᶠ z in 𝓝 p, g z ∈ (L.coord 1).source ∧
      ContDiffAt ℝ ∞ (L.coord 1 ∘ g) z ∧ L.BarFrameAt B g z := by
  obtain ⟨f,hp,hf⟩ := solve (L.barField B) p (L.coord 1 1) (L.barField_smooth hB)
  exact ⟨_,L.bar_frame_of_solution hp hf⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
