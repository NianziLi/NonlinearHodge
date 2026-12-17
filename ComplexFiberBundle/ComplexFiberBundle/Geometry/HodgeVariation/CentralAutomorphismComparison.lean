import ComplexFiberBundle.Geometry.HodgeVariation.UniqueFromKodairaSpencer
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
open MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

set_option maxHeartbeats 2400000

universe u v

variable {S : Type v} [TopologicalSpace S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : Opens V}
  {C : A → Curve.{u,v} S} {a : A}

open Presentation
variable {G : Type*}
  (P : Presentation C a)
  (d : G → A → A) (h : G → A → S ≃ₜ S)

/-- An individual automorphism of the central fiber extends to
isomorphisms of nearby fibers. The extensions indexed by G are not
assumed to exhaust any noncentral fiber comparisons. The inverse family
on the reference surface is continuous along the central fiber.
Only germs at the center are used. -/
structure Extensions (C : A → Curve.{u,v} S) (a : A)
    (d : G → A → A) (h : G → A → S ≃ₜ S) : Prop where
  fix : ∀ k, d k a = a
  cont : ∀ k, ContinuousAt (d k) a
  inv : ∀ k s, ContinuousAt (fun w : A × S => (h k w.1).symm w.2) (a,s)
  hol : ∀ k, ∀ᶠ b in 𝓝 a, HolomorphicMap ((C b).mark ∘ (h k b).symm ∘ (C (d k b)).mark.symm)
  center : ∀ f : S ≃ₜ S, HolomorphicMap ((C a).mark ∘ f ∘ (C a).mark.symm) →
    HolomorphicMap ((C a).mark ∘ f.symm ∘ (C a).mark.symm) → ∃ k, h k a = f


variable [CompactSpace S] [T2Space S] [FiniteDimensional ℂ V]
  {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)

include hg h2 in
/-- An extension of a central automorphism is unique as a germ.
Even comparison maps indexed by an arbitrary filter are forced
to agree with it once they converge continuously to this automorphism. -/
theorem determines (hi : P.InjectiveKS) (extn : Extensions C a d h)
    (k : G) {ι : Type*} {q : Filter ι} {b c : ι → A} (f : ι → S ≃ₜ S)
    (hb : Tendsto b q (𝓝 a)) (hc : Tendsto c q (𝓝 a))
    (hf : ∀ s : S, Tendsto (fun w : ι × S => f w.1 w.2)
      (q ×ˢ 𝓝 s) (𝓝 (h k a s))) :
    ∀ᶠ w in q, HolomorphicMap ((C (c w)).mark ∘ f w ∘ (C (b w)).mark.symm) →
      d k (b w) = c w ∧ h k (b w) = f w := by
  by_contra hn
  let E := {w : ι | ¬ (HolomorphicMap ((C (c w)).mark ∘ f w ∘ (C (b w)).mark.symm) →
    d k (b w) = c w ∧ h k (b w) = f w)}
  have hl : (q ⊓ 𝓟 E).NeBot := frequently_iff_neBot.mp
    (show ∃ᶠ w in q, w ∈ E from not_eventually.mp hn)
  let p := Ultrafilter.of (q ⊓ 𝓟 E)
  have hp : (p : Filter ι) ≤ q ⊓ 𝓟 E := Ultrafilter.of_le _
  have hs : Tendsto id (p : Filter ι) q := hp.trans inf_le_left
  have he : ∀ᶠ w in (p : Filter ι), w ∈ E := le_principal_iff.mp (hp.trans inf_le_right)
  have h₁ : Tendsto b (p : Filter ι) (𝓝 a) := hb.comp hs
  have h₂ : Tendsto c (p : Filter ι) (𝓝 a) := hc.comp hs
  have h₃ : Tendsto (fun w => d k (b w)) (p : Filter ι) (𝓝 a) := by
    simpa only [extn.fix,Function.comp_def] using (extn.cont k).tendsto.comp h₁
  let F := fun w => (h k (b w)).symm.trans (f w)
  have hj' (s : S) : Tendsto (fun w : ι × S => F w.1 w.2)
      ((p : Filter ι) ×ˢ 𝓝 s) (𝓝 s) := by
    have hv := (extn.inv k s).tendsto.comp
      ((h₁.comp (tendsto_fst (g := 𝓝 s))).prodMk_nhds tendsto_snd)
    have hj := (hf _).comp ((hs.comp tendsto_fst).prodMk hv)
    change Tendsto (fun w : ι × S => F w.1 w.2)
      ((p : Filter ι) ×ˢ 𝓝 s) (𝓝 (h k a ((h k a).symm s))) at hj
    rwa [Homeomorph.apply_symm_apply] at hj
  have hhol : ∀ᶠ w in (p : Filter ι),
      HolomorphicMap ((C (c w)).mark ∘ F w ∘ (C (d k (b w))).mark.symm) := by
    filter_upwards [he,h₁.eventually (extn.hol k)] with w hw h₄
    have hw' : HolomorphicMap ((C (c w)).mark ∘ f w ∘ (C (b w)).mark.symm) :=
      (not_imp.mp hw).1
    have H := MarkedMaps.hol_trans
      (h := ((C (d k (b w))).mark.symm.trans (h k (b w)).symm).trans (C (b w)).mark)
      (k := ((C (b w)).mark.symm.trans (f w)).trans (C (c w)).mark)
      h₄ hw'
    change HolomorphicMap (fun s => (C (c w)).mark
      (f w ((C (b w)).mark.symm ((C (b w)).mark
        ((h k (b w)).symm ((C (d k (b w))).mark.symm s)))))) at H
    simpa only [F,Function.comp_def,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
      using H
  let M : Approach C a p := ⟨fun w => d k (b w),c,F,h₃,h₂,hhol,hj'⟩
  obtain ⟨w,hw,heq,hF⟩ := (he.and (M.rigidity P hg h2 hi)).exists
  apply hw
  refine fun _ => ⟨heq.symm,Homeomorph.ext fun s => ?_⟩
  have h₄ : f w ((h k (b w)).symm (h k (b w) s)) = h k (b w) s :=
    DFunLike.congr_fun hF (h k (b w) s)
  rw [Homeomorph.symm_apply_apply] at h₄
  exact h₄.symm

variable [ChartedSpace Plane S] (hc : MovingCharts C)

open IsomSpace

/-- At any central isomorphism the comparison space locally agrees
with a chosen family of extensions. -/
theorem nearby (hi : P.InjectiveKS) (extn : Extensions C a d h)
    (z : Envelope C C) (hz : z.val.1 = (a,a))
    (hf : HolomorphicMap (IsomSpace.lift C C hg h2 hc hc z))
    (hi' : HolomorphicMap (IsomSpace.lift C C hg h2 hc hc z).symm) :
    ∃ k, ∀ᶠ w in 𝓝 z,
      HolomorphicMap (IsomSpace.lift C C hg h2 hc hc w) →
      d k w.val.1.1 = w.val.1.2 ∧ h k w.val.1.1 = induced C C hg h2 hc hc w := by
  let b := fun w : Envelope C C => w.val.1.1
  let c := fun w : Envelope C C => w.val.1.2
  let f := induced C C hg h2 hc hc
  have hb : Continuous b := continuous_subtype_val.fst.fst
  have hc' : Continuous c := continuous_subtype_val.fst.snd
  have hb₀ : b z = a := congrArg Prod.fst hz
  have hc₀ : c z = a := congrArg Prod.snd hz
  change HolomorphicMap ((C (c z)).mark ∘ f z ∘ (C (b z)).mark.symm) at hf
  change HolomorphicMap ((C (b z)).mark ∘ (f z).symm ∘ (C (c z)).mark.symm) at hi'
  rw [hb₀,hc₀] at hf hi'
  obtain ⟨k,hk⟩ := extn.center (f z) hf hi'
  refine ⟨k,?_⟩
  refine determines P d h hg h2 hi extn k f
    (show Tendsto b (𝓝 z) (𝓝 a) by rw [← hb₀]; exact hb.continuousAt)
    (show Tendsto c (𝓝 z) (𝓝 a) by rw [← hc₀]; exact hc'.continuousAt) ?_
  intro s
  rw [hk,← nhds_prod_eq]
  exact (joint C C hg h2 hc hc).1.continuousAt

include hg h2 hc in
/-- After shrinking at the center, every unmarked biholomorphism
between fibers comes from an extension of a central automorphism. -/
theorem shrink (hi : P.InjectiveKS) (extn : Extensions C a d h) :
    ∃ U ∈ 𝓝 a, IsOpen U ∧ ∀ b ∈ U, ∀ c ∈ U, ∀ f : (C b).X ≃ₜ (C c).X,
      HolomorphicMap f → HolomorphicMap f.symm →
      ∃ k, d k b = c ∧ ∀ s, (C c).mark.symm (f ((C b).mark s)) = h k b s := by
  let Z := Envelope C C
  let bad := {w : Z | HolomorphicMap (IsomSpace.lift C C hg h2 hc hc w) ∧
    HolomorphicMap (IsomSpace.lift C C hg h2 hc hc w).symm ∧
    ¬ ∃ k, d k w.val.1.1 = w.val.1.2 ∧ h k w.val.1.1 = induced C C hg h2 hc hc w}
  let B := (fun w : Z => w.val.1) '' closure bad
  have hB : IsClosed B := closed_projection C C _ isClosed_closure
  have ha : (a,a) ∈ Bᶜ := by
    rintro ⟨z,hz,he⟩
    have hf := closure_minimal
      (show bad ⊆ {w | HolomorphicMap (IsomSpace.lift C C hg h2 hc hc w)} from
        fun _ hw => hw.1) (forward_closed C C hg h2 hc hc) hz
    have hi' := closure_minimal
      (show bad ⊆ {w | HolomorphicMap (IsomSpace.lift C C hg h2 hc hc w).symm} from
        fun _ hw => hw.2.1) (backward_closed C C hg h2 hc hc) hz
    obtain ⟨k,hk⟩ := nearby P d h hg h2 hc hi extn z he hf hi'
    have hfr : ∃ᶠ w in 𝓝 z, w ∈ bad := mem_closure_iff_frequently.mp hz
    obtain ⟨w,hw,hk'⟩ := (hfr.and_eventually hk).exists
    exact hw.2.2 ⟨k,hk' hw.1⟩
  have ho := hB.isOpen_compl.mem_nhds ha
  rw [nhds_prod_eq] at ho
  obtain ⟨U,hU,V',hV,hUV⟩ := mem_prod_iff.mp ho
  refine ⟨interior (U ∩ V'),interior_mem_nhds.mpr (inter_mem hU hV),isOpen_interior,
    fun b hb c hc' f hf hi' => ?_⟩
  let w := point C C b c f hf hi'
  have h₀ : w ∉ bad := fun hw =>
    hUV (Set.mk_mem_prod (interior_subset hb).1 (interior_subset hc').2)
      ⟨w,subset_closure hw,rfl⟩
  have h₁ : ∃ k, d k b = c ∧ h k b = induced C C hg h2 hc hc w := by
    by_contra h₂
    apply h₀
    have hdec : (IsomSpace.lift C C hg h2 hc hc w : (C b).X ≃ₜ (C c).X) = f :=
      IsomSpace.decode C C hg h2 hc hc b c f hf hi'
    refine ⟨?_,?_,h₂⟩
    · rw [hdec]
      exact hf
    · rw [hdec]
      exact hi'
  obtain ⟨k,hk,hk'⟩ := h₁
  exact ⟨k,hk,fun s => (DFunLike.congr_fun hk' s).symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
end
