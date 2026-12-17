import ComplexFiberBundle.Geometry.HodgeVariation.ClosedBiholomorphicFibers
import ComplexFiberBundle.Geometry.HodgeVariation.CompactAutomorphismBound

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S]
  [CompactSpace S] [T2Space S] {g : ℕ} {A : Type*} [MetricSpace A]
  (C : A → Curve.{u,v} S) (hg : HasGenus S g) (h2 : 2 ≤ g) (hc : MovingCharts C)

omit [ChartedSpace Plane S] [MetricSpace A] in
private theorem marked_at_center (a : A) (m : S ≃ₜ S)
    (hf : HolomorphicMap ((C a).mark ∘ m ∘ (C a).mark.symm))
    (hk : ContinuousMap.Homotopic
      (⟨fun s => (C a).mark (m s),(C a).mark.continuous.comp m.continuous⟩ : C(S,(C a).X))
      (⟨(C a).mark,(C a).mark.continuous⟩ : C(S,(C a).X)))
    (hg : HasGenus S g) (h2 : 2 ≤ g) : m = Homeomorph.refl S := by
  let e := (C a).mark
  let _ : T2Space (C a).X := e.symm.isEmbedding.t2Space
  let _ : CompactSpace (C a).X := e.compactSpace
  let k := (e.symm.trans m).trans e
  have hh : ContinuousMap.Homotopic
      (⟨fun s => k (e s),k.continuous.comp e.continuous⟩ : C(S,(C a).X))
      (⟨e,e.continuous⟩ : C(S,(C a).X)) := by
    have he : (⟨fun s => k (e s),k.continuous.comp e.continuous⟩ : C(S,(C a).X)) =
        ⟨fun s => e (m s),e.continuous.comp m.continuous⟩ := by
      apply ContinuousMap.ext
      intro s
      change e (m (e.symm (e s))) = e (m s)
      rw [Homeomorph.symm_apply_apply]
    rw [he]
    exact hk
  have h := markedRigidityOfSurfaceGenus (C a).atlas hg h2 e e k (Homeomorph.refl _) hf
    (MarkedMaps.hol_refl _) hh (ContinuousMap.Homotopic.refl _)
  ext s
  apply e.injective
  have hv := DFunLike.congr_fun h (e s)
  change e (m (e.symm (e s))) = e s at hv
  rw [Homeomorph.symm_apply_apply] at hv
  exact hv

open IsomSpace

include hg h2 hc in
/-- The two parameters may approach the center independently. Only the
individual marked comparisons are used, with no parameter regularity. -/
theorem marked_center_near (t : A) (U : Set C(S,S)) (hU : U ∈ 𝓝 (ContinuousMap.id S)) :
    ∀ᶠ p : A × A in 𝓝 (t,t), ∀ σ : S ≃ₜ S,
      HolomorphicMap ((C p.2).mark ∘ σ ∘ (C p.1).mark.symm) →
      HolomorphicMap ((C p.1).mark ∘ σ.symm ∘ (C p.2).mark.symm) →
      (⟨σ,σ.continuous⟩ : C(S,S)).Homotopic (ContinuousMap.id S) →
      (⟨σ,σ.continuous⟩ : C(S,S)) ∈ U := by
  let Z := Envelope C C
  let M := induced C C hg h2 hc hc
  let H : C(Z × S,S) := ⟨fun w => M w.1 w.2,(joint C C hg h2 hc hc).1⟩
  let e := (C t).mark
  let E : C(S,(C t).X) := ⟨e,e.continuous⟩
  let K : C(Z × S,(C t).X) := E.comp H
  let bad := {z : Z | HolomorphicMap (IsomSpace.lift C C hg h2 hc hc z) ∧
    (K.curry z).Homotopic E ∧ H.curry z ∉ interior U}
  let B := (fun w : Z => w.val.1) '' closure bad
  have hB : IsClosed B := IsomSpace.closed_projection C C _ isClosed_closure
  have ht : (t,t) ∈ Bᶜ := by
    rintro ⟨z,hz,he⟩
    have hf := closure_minimal
      (show bad ⊆ {w | HolomorphicMap (IsomSpace.lift C C hg h2 hc hc w)} from
        fun _ hw => hw.1) (IsomSpace.forward_closed C C hg h2 hc hc) hz
    change HolomorphicMap ((C z.val.1.2).mark ∘ M z ∘ (C z.val.1.1).mark.symm) at hf
    change z.val.1 = (t,t) at he
    rw [he] at hf
    have hfr : ∃ᶠ w in 𝓝 z, w ∈ bad := mem_closure_iff_frequently.mp hz
    have hk := K.curry.continuous.continuousAt (x := z) |>.eventually
      (FiniteCentralGroup.homotopic_near (K.curry z))
    obtain ⟨w,hw,he'⟩ := (hfr.and_eventually hk).exists
    have hm : M z = Homeomorph.refl S :=
      marked_at_center C t (M z) hf (he'.symm.trans hw.2.1) hg h2
    have hm' : H.curry z = ContinuousMap.id S := by
      apply ContinuousMap.ext
      intro s
      exact DFunLike.congr_fun hm s
    have hhz : H.curry z ∈ interior U := hm'.symm ▸ mem_interior_iff_mem_nhds.mpr hU
    obtain ⟨v,hv,hv'⟩ := (hfr.and_eventually
      (H.curry.continuous.continuousAt.eventually (isOpen_interior.mem_nhds hhz))).exists
    exact hv.2.2 hv'
  filter_upwards [hB.isOpen_compl.mem_nhds ht] with p hp
  intro σ hσ hσ' hhom
  let w : Z := ⟨(p,σ,σ.symm),subset_closure
    ⟨σ.continuous,σ.symm.continuous,hσ,hσ',σ.apply_symm_apply,σ.symm_apply_apply⟩⟩
  by_contra hn
  exact hp ⟨w,subset_closure ⟨hσ,(ContinuousMap.Homotopic.refl E).comp hhom,
    fun h => hn (interior_subset h)⟩,rfl⟩

variable {ι : Type*} {p : Filter ι} {a b : ι → A} {t : A}
  (ha : Tendsto a p (𝓝 t)) (hb : Tendsto b p (𝓝 t))
  (σ : ι → S ≃ₜ S)
  (hf : ∀ᶠ i in p, HolomorphicMap ((C (b i)).mark ∘ σ i ∘ (C (a i)).mark.symm))
  (hi : ∀ᶠ i in p, HolomorphicMap ((C (a i)).mark ∘ (σ i).symm ∘ (C (b i)).mark.symm))
  (hm : ∀ᶠ i in p, (⟨σ i,(σ i).continuous⟩ : C(S,S)).Homotopic (ContinuousMap.id S))

include hg h2 hc ha hb hf hi hm

theorem marked_center_limit :
    Tendsto (fun i => (⟨σ i,(σ i).continuous⟩ : C(S,S))) p (𝓝 (ContinuousMap.id S)) := by
  intro U hU
  change ∀ᶠ i in p, (⟨σ i,(σ i).continuous⟩ : C(S,S)) ∈ U
  filter_upwards [(ha.prodMk_nhds hb).eventually (marked_center_near C hg h2 hc t U hU),
    hf,hi,hm] with i h h₁ h₂ h₃ using h (σ i) h₁ h₂ h₃

theorem marked_center_joint (s : S) :
    Tendsto (fun w : ι × S => σ w.1 w.2) (p ×ˢ 𝓝 s) (𝓝 s) := by
  have h := marked_center_limit C hg h2 hc ha hb σ hf hi hm
  have he := ((h.comp (tendsto_fst : Tendsto (@Prod.fst ι S) (p ×ˢ 𝓝 s) p))).prodMk_nhds
    (tendsto_snd : Tendsto (@Prod.snd ι S) (p ×ˢ 𝓝 s) (𝓝 s))
  exact continuous_eval.continuousAt.tendsto.comp he

theorem marked_center_mapsTo (s : S) (U : Set S) (hU : U ∈ 𝓝 s) :
    ∃ V ∈ 𝓝 s, ∀ᶠ i in p, MapsTo (σ i) V U := by
  obtain ⟨B,hB,V,hV,h⟩ := mem_prod_iff.mp
    (marked_center_joint C hg h2 hc ha hb σ hf hi hm s hU)
  refine ⟨V,hV,?_⟩
  filter_upwards [hB] with i hBi
  exact fun x hx => h (mk_mem_prod hBi hx)

theorem marked_center_sequence {s : S} {x : ι → S} (hx : Tendsto x p (𝓝 s)) :
    Tendsto (fun i => σ i (x i)) p (𝓝 s) :=
  (marked_center_joint C hg h2 hc ha hb σ hf hi hm s).comp (tendsto_id.prodMk hx)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
