import NonlinearBKNMorphism.Geometry.HodgeVariation.CompactFiberComparisons
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

/-- Joint continuity gives locally uniform convergence on a fixed open
disc. Apply the complex Weierstrass theorem there. -/
theorem analytic_limit {R : Type*} [TopologicalSpace R] {f : R → ℂ → ℂ}
    {p : Set R} {r : R} {z : ℂ} (h : ∃ᶠ i in 𝓝 r, i ∈ p)
    (hf : ∀ᶠ y : R × ℂ in 𝓝 (r,z),
      ContinuousAt (fun x : R × ℂ => f x.1 x.2) y ∧
        (y.1 ∈ p → AnalyticAt ℂ (f y.1) y.2)) :
    AnalyticAt ℂ (f r) z := by
  let _ : (𝓝[p] r).NeBot := frequently_mem_iff_neBot.mp h
  obtain ⟨U,V,hU,hr,hV,hz,hs⟩ := mem_nhds_prod_iff'.mp hf
  have he (i : R) (hi : i ∈ U) (w : ℂ) (hw : w ∈ V) :
      ContinuousAt (fun x : R × ℂ => f x.1 x.2) (i,w) ∧ (i ∈ p → AnalyticAt ℂ (f i) w) :=
    hs (show (i,w) ∈ U ×ˢ V from ⟨hi,hw⟩)
  have huv : TendstoLocallyUniformlyOn f (f r) (𝓝[p] r) V := by
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro w hw
    have hk : ContinuousAt (fun t : R × ℂ => (r,t.2)) (r,w) := continuousAt_const.prodMk continuousAt_snd
    have h₁ : ContinuousAt (fun x : R × ℂ => f r x.2) (r,w) :=
      (he r hr w hw).1.comp (f := fun t : R × ℂ => (r,t.2)) (g := fun z : R × ℂ => f z.1 z.2) hk
    have h₂ := h₁.prodMk (he r hr w hw).1
    apply h₂.tendsto.mono_right (nhds_le_uniformity _ ) |>.mono_left
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have hd : ∀ᶠ i in 𝓝[p] r, DifferentiableOn ℂ (f i) V := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hr),self_mem_nhdsWithin] with i hi hip
    intro w hw
    exact ((he i hi w hw).2 hip).differentiableAt.differentiableWithinAt
  exact (huv.differentiableOn hd hV).analyticAt (hV.mem_nhds hz)

section Coordinates
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Rewriting an analytic map from one pair of local coordinates to
another. The two comparison germs suffice. -/
theorem transfer {f : X ≃ₜ Y} {x : X}
    {a u : OpenPartialHomeomorph X ℂ} {b v : OpenPartialHomeomorph Y ℂ}
    (ha : x ∈ a.source) (hb : f x ∈ b.source) (hu : x ∈ u.source)
    (hc : AnalyticAt ℂ (a ∘ u.symm) (u x))
    (hd : AnalyticAt ℂ (v ∘ b.symm) (b (f x)))
    (hf : AnalyticAt ℂ (b ∘ f ∘ a.symm) (a x)) :
    AnalyticAt ℂ (v ∘ f ∘ u.symm) (u x) := by
  have h₁ := hd.comp_of_eq hf (by rw [Function.comp_apply,Function.comp_apply,a.left_inv ha])
  have h₂ := h₁.comp_of_eq hc (by rw [Function.comp_apply,u.left_inv hu])
  apply h₂.congr
  have h₃ : Tendsto u.symm (𝓝 (u x)) (𝓝 x) := by
    simpa only [u.left_inv hu] using (u.continuousAt_symm (u.map_source hu)).tendsto
  filter_upwards [h₃ (a.open_source.mem_nhds ha),
    (f.continuous.continuousAt.tendsto.comp h₃) (b.open_source.mem_nhds hb)] with z hz hz'
  simp only [Function.comp_apply,a.left_inv (show u.symm z ∈ a.source from hz),
    b.left_inv (show f (u.symm z) ∈ b.source from hz')]

variable [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

def Adapted (a : OpenPartialHomeomorph X ℂ) (x : X) : Prop :=
  x ∈ a.source ∧
  AnalyticAt ℂ ((chartAt ℂ x) ∘ a.symm) (a x) ∧
  AnalyticAt ℂ (a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

theorem adapted_iff {f : X ≃ₜ Y} {x : X}
    {a : OpenPartialHomeomorph X ℂ} {b : OpenPartialHomeomorph Y ℂ}
    (ha : Adapted a x) (hb : Adapted b (f x)) :
    AnalyticAt ℂ (b ∘ f ∘ a.symm) (a x) ↔
      AnalyticAt ℂ ((chartAt ℂ (f x)) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
  ⟨transfer ha.1 hb.1 (mem_chart_source ℂ x) ha.2.2 hb.2.1,
    transfer (mem_chart_source ℂ x) (mem_chart_source ℂ (f x)) ha.1 ha.2.1 hb.2.2⟩

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
