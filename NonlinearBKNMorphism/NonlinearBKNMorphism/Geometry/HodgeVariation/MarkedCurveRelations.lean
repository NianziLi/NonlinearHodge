import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedIsotopyRigidity

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
  {o : SurfaceOrientation S}

namespace MarkedMaps

def reverse (a : DirectDiffeo o) : DirectDiffeo o where
  e := a.e.symm
  smooth := a.inverse_smooth
  inverse_smooth := a.smooth
  preserves p hp := by
    have hs := a.inverse_smooth.contMDiffAt.comp (0 : Plane) hp
    have h := a.preserves (fun z => a.e.symm (p z)) hs
    simpa only [a.e.apply_symm_apply] using h.symm

def chain (a b : DirectDiffeo o) : DirectDiffeo o where
  e := a.e.trans b.e
  smooth := b.smooth.comp a.smooth
  inverse_smooth := a.inverse_smooth.comp b.inverse_smooth
  preserves p hp := by
    exact (b.preserves _ (a.smooth.contMDiffAt.comp _ hp)).trans (a.preserves _ hp)

theorem onRight {H : ℝ → S → S} (hH : SmoothOnCylinder H)
    {f : S → S} (hf : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ f) :
    SmoothOnCylinder (fun t s => H t (f s)) := by
  unfold SmoothOnCylinder at *
  have k : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Plane))) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Plane))) ∞
      (fun z : ℝ × S => (z.1, f z.2)) := contMDiff_fst.prodMk (hf.comp contMDiff_snd)
  exact hH.comp k.contMDiffOn (fun _ h => h)

theorem reverse_class {a : DirectDiffeo o}
    (ha : isotopyClass o a = isotopyClass o (unitMark o)) :
    isotopyClass o (reverse a) = isotopyClass o (unitMark o) := by
  let R : Quot (SmoothlyIsotopic o) → Quot (SmoothlyIsotopic o) :=
    Quot.map reverse (by
      intro c d h
      obtain ⟨H,h0,h1,hs,hi⟩ := h
      exact ⟨fun t => reverse (H t),congrArg reverse h0,congrArg reverse h1,hi,hs⟩)
  exact congrArg R ha

theorem chain_class {a b : DirectDiffeo o}
    (ha : isotopyClass o a = isotopyClass o (unitMark o))
    (hb : isotopyClass o b = isotopyClass o (unitMark o)) :
    isotopyClass o (chain a b) = isotopyClass o (unitMark o) := by
  let R : Quot (SmoothlyIsotopic o) → Quot (SmoothlyIsotopic o) :=
    Quot.map (fun c => chain c b) (by
      intro c d h
      obtain ⟨H,h0,h1,hs,hi⟩ := h
      exact ⟨fun t => chain (H t) b,congrArg (fun u => chain u b) h0,
        congrArg (fun u => chain u b) h1,b.smooth.comp_contMDiffOn hs,onRight hi b.inverse_smooth⟩)
  exact (congrArg R ha).trans hb

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem Respects.refl (o : SurfaceOrientation S) (m : S ≃ₜ X) :
    Respects o m m (Homeomorph.refl X) := ⟨unitMark o,rfl,fun _ => rfl⟩

theorem Respects.symm {m : S ≃ₜ X} {n : S ≃ₜ Y} {h : X ≃ₜ Y} (r : Respects o m n h) :
    Respects o n m h.symm := by
  obtain ⟨a,ha,he⟩ := r
  refine ⟨reverse a,reverse_class ha,?_⟩
  intro s
  apply h.injective
  change h (h.symm (n s)) = h (m (a.e.symm s))
  rw [h.apply_symm_apply,he,a.e.apply_symm_apply]

theorem Respects.trans {m : S ≃ₜ X} {n : S ≃ₜ Y} {r : S ≃ₜ Z} {h : X ≃ₜ Y} {k : Y ≃ₜ Z}
    (rh : Respects o m n h) (rk : Respects o n r k) : Respects o m r (h.trans k) := by
  obtain ⟨a,ha,he⟩ := rh
  obtain ⟨b,hb,hf⟩ := rk
  refine ⟨chain a b,chain_class ha hb,?_⟩
  intro s
  exact (congrArg k (he s)).trans (hf (a.e s))

variable [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [ChartedSpace ℂ Z]

theorem hol_refl (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    HolomorphicMap (Homeomorph.refl X) := by
  intro x
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  apply (analyticAt_id (𝕜 := ℂ)).congr
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
  exact (e.right_inv hy).symm

theorem hol_trans {h : X ≃ₜ Y} {k : Y ≃ₜ Z}
    (hh : HolomorphicMap h) (hk : HolomorphicMap k) : HolomorphicMap (h.trans k) := by
  intro x
  let e := chartAt ℂ x
  let a := chartAt ℂ (h x)
  let b := chartAt ℂ (k (h x))
  have he : x ∈ e.source := mem_chart_source ℂ x
  have ha : h x ∈ a.source := mem_chart_source ℂ (h x)
  have hk' : AnalyticAt ℂ (b ∘ k ∘ a.symm) ((a ∘ h ∘ e.symm) (e x)) := by
    simp only [Function.comp_apply,e.left_inv he]
    exact hk (h x)
  have ht : Tendsto (h ∘ e.symm) (𝓝 (e x)) (𝓝 (h x)) := by
    simpa only [Function.comp_apply,e.left_inv he] using
      (h.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source he))).tendsto
  apply (hk'.comp (hh x)).congr
  filter_upwards [ht.eventually (a.open_source.mem_nhds ha)] with w hw
  change b (k (a.symm (a (h (e.symm w))))) = b (k (h (e.symm w)))
  change h (e.symm w) ∈ a.source at hw
  rw [a.left_inv hw]

end MarkedMaps
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
