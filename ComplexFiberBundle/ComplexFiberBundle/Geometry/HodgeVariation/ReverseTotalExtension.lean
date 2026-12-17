import ComplexFiberBundle.Geometry.HodgeVariation.InverseTotalMap

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

set_option maxHeartbeats 2400000

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}
  {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace K Y] [ChartedSpace L Z]


/-- Invert the total comparison along a local right inverse to its base
map. The fiberwise inverse, the inverse marking and the holomorphic
total map are all determined by the original comparison. -/
theorem reverse_total [CompactSpace S]
    (H : TotalExtension W V K L o m n f) (hi : HasInverse H)
    (hq : ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 q)
    (hn : Continuous (fun z : T × S => (n z.1 z.2).val))
    (g : T → B) (gy : g y = x)
    (ha : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,W) 1 g t)
    (hs : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ g t)
    (he : ∀ᶠ t in 𝓝 y, H.E.base (g t) = t) :
    Nonempty (TotalExtension V W L K o n m f.symm) := by
  have hg : ∀ᶠ t in 𝓝 y, g t ∈ H.E.U ∧ H.E.base (g t) = t := by
    have ht := ha.self_of_nhds.continuousAt.tendsto
    rw [gy] at ht
    exact (ht.eventually (H.E.U.isOpen.mem_nhds H.E.mem)).and he
  have hv := H.uniform_inverse g hi hq hn gy ha hg
  obtain ⟨U,hU,ho,hy⟩ := _root_.eventually_nhds_iff.mp (hg.and (ha.and (hs.and hv)))
  let D : Opens T := ⟨U,ho⟩
  let b (t : D) : H.E.U := ⟨g t.val,(hU _ t.property).1.1⟩
  have eb (t : D) : H.E.base (b t).val = t.val := (hU _ t.property).1.2
  have hb : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ b := by
    apply (ContMDiff.subtypeVal_comp_iff H.E.U b).mp
    intro t
    exact (contMDiffAt_subtype_iff (U := D) (f := g) (x := t)).mpr (hU _ t.property).2.2.1
  let r (t : D) : Fiber q t.val ≃ₜ Fiber p (g t.val) := H.reverseIso (b t) t.val (eb t)
  have hr (t : D) (w : Fiber q t.val) : H.map (r t w).val = w.val :=
    (H.reverse_fiber (b t) t.val (eb t)).2.2.1 w
  have hm (t : D) (w : Fiber q t.val) : p (r t w).val ∈ H.E.U :=
    (r t w).property.symm ▸ (b t).property
  let E : Extension V W o n m f.symm := {
    U := D
    mem := hy
    base := g
    center := gy
    analytic := fun t ht => (hU t ht).2.1
    iso := r
    hol := fun t => (H.reverse_fiber (b t) t.val (eb t)).1
    inv := fun t => (H.reverse_fiber (b t) t.val (eb t)).2.1
    atCenter := by
      intro w
      let t : D := ⟨y,hy⟩
      have hp : p (r t w).val = p (f.symm w).val :=
        (r t w).property.trans (gy.trans (f.symm w).property.symm)
      exact H.same_fiber (hm t w) hp ((hr t w).trans (H.reverse_center w).symm)
    motion := fun t => MarkedMaps.reverse (H.E.motion (b t))
    change := fun t => (H.reverse_fiber (b t) t.val (eb t)).2.2.2
    smooth := H.E.inverseSmooth.comp ((hb.comp contMDiff_fst).prodMk contMDiff_snd)
    inverseSmooth := H.E.smooth.comp ((hb.comp contMDiff_fst).prodMk contMDiff_snd)
  }
  refine ⟨⟨E,H.inverseMap g,?_,?_⟩⟩
  · intro z hz
    exact (hU _ hz).2.2.2 ⟨z,rfl⟩
  · intro t w
    have ht : g (q w.val) ∈ H.E.U ∧ H.E.base (g (q w.val)) = q w.val := by
      rw [w.property]
      exact (hU _ t.property).1
    obtain ⟨hp,he'⟩ := H.inverse_spec g w.val ht.1 ht.2
    have hp' : p (r t w).val = p (H.inverseMap g w.val) :=
      (r t w).property.trans ((congrArg g w.property.symm).trans hp.symm)
    exact (H.same_fiber (hm t w) hp' ((hr t w).trans he'.symm)).symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
