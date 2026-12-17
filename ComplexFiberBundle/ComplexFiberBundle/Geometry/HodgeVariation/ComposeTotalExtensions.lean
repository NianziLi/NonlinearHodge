import ComplexFiberBundle.Geometry.HodgeVariation.TotalLocalInjection

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  {P Q R : Patch.{u,v} V o} [ChartedSpace L P.X] [ChartedSpace L Q.X] [ChartedSpace L R.X]
  {x : P.D} {y : Q.D} {z : R.D} {f : Fiber P.p x ≃ₜ Fiber Q.p y} {g : Fiber Q.p y ≃ₜ Fiber R.p z}


set_option maxHeartbeats 2400000
theorem compose_total (H : TotalExtension V V L L o P.m Q.m f)
    (K : TotalExtension V V L L o Q.m R.m g)
    (hs : ∀ᶠ b in 𝓝 x, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ H.E.base b) :
    Nonempty (TotalExtension V V L L o P.m R.m (f.trans g)) := by
  have ht : Tendsto H.E.base (𝓝 x) (𝓝 y) := by
    simpa only [H.E.center] using (H.E.analytic x H.E.mem).continuousAt.tendsto
  have he : ∀ᶠ u in 𝓝 x, u ∈ H.E.U ∧ H.E.base u ∈ K.E.U ∧
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ H.E.base u :=
    Filter.Eventually.and (H.E.U.isOpen.mem_nhds H.E.mem)
      ((ht.eventually (K.E.U.isOpen.mem_nhds K.E.mem)).and hs)
  obtain ⟨A,hA,hopen,hx⟩ := _root_.eventually_nhds_iff.mp he
  let U : Opens P.D := ⟨A,hopen⟩
  let i := fun b : U => (⟨b.val,(hA b.val b.property).1⟩ : H.E.U)
  let j := fun b : U => (⟨H.E.base b.val,(hA b.val b.property).2.1⟩ : K.E.U)
  have hi : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ i := by
    apply (ContMDiff.subtypeVal_comp_iff H.E.U _).mp
    exact contMDiff_subtype_val
  have hj : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff K.E.U _).mp
    intro b
    exact (hA b.val b.property).2.2.comp b (contMDiff_subtype_val b)
  let iso := fun b : U => (H.E.iso (i b)).trans (K.E.iso (j b))
  have hmap (b : U) (w : Fiber P.p b.val) :
      K.map (H.map w.val) = (iso b w).val := by
    rw [H.agrees (i b) w]
    exact K.agrees (j b) _
  have hcenter (w : Fiber P.p x) :
      (iso ⟨x,hx⟩ w).val = (f.trans g w).val := by
    rw [← hmap ⟨x,hx⟩ w,H.agrees ⟨x,H.E.mem⟩ w,H.E.atCenter w,
       K.agrees ⟨y,K.E.mem⟩ (f w),K.E.atCenter (f w)]
    rfl
  refine ⟨{
    E := {
      U := U
      mem := hx
      base := K.E.base ∘ H.E.base
      center := (congrArg K.E.base H.E.center).trans K.E.center
      analytic := fun b hb => (K.E.analytic _ (hA b hb).2.1).comp b
        (H.E.analytic _ (hA b hb).1)
      iso := iso
      hol := fun b => MarkedMaps.hol_trans (H.E.hol (i b)) (K.E.hol (j b))
      inv := fun b => MarkedMaps.hol_trans (K.E.inv (j b)) (H.E.inv (i b))
      atCenter := hcenter
      motion := fun b => MarkedMaps.chain (H.E.motion (i b)) (K.E.motion (j b))
      change := ?_
      smooth := K.E.smooth.comp ((hj.comp contMDiff_fst).prodMk
        (H.E.smooth.comp ((hi.comp contMDiff_fst).prodMk contMDiff_snd)))
      inverseSmooth := H.E.inverseSmooth.comp ((hi.comp contMDiff_fst).prodMk
        (K.E.inverseSmooth.comp ((hj.comp contMDiff_fst).prodMk contMDiff_snd)))
    }
    map := K.map ∘ H.map
    hol := ?_
    agrees := hmap }⟩
  · intro b s
    exact (congrArg (K.E.iso (j b)) (H.E.change (i b) s)).trans
      (K.E.change (j b) _)
  · intro w hw
    let b : U := ⟨P.p w,hw⟩
    have hq : Q.p (H.map w) ∈ K.E.U := by
      have he := H.agrees (i b) ⟨w,rfl⟩
      change H.map w = _ at he
      rw [he,(H.E.iso (i b) _).property]
      exact (j b).property
    exact (K.hol _ hq).comp w (H.hol w (i b).property)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
