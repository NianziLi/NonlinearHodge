import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Properness of the map to the base and squared fibre radius

On a compact subset of a bundle frame, the positive Hermitian form has
a uniform lower bound on the unit sphere. This gives a compact set of
frame coordinates containing each bounded radial sublevel. The argument
also applies in rank zero and does not require compactness of the base.
-/

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace NonlinearBKNMorphism.Subfibrations.Calabi

variable {B V S T : Type*} [TopologicalSpace B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [TopologicalSpace T]

theorem frame_lower {K : Set B} (hK : IsCompact K) (M : B → V →L[ℂ] V)
    (hc : ∀ x ∈ K, ContinuousAt M x)
    (hp : ∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < (inner ℂ (M x v) v).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ v : V, δ * ‖v‖ ^ 2 ≤ (inner ℂ (M x v) v).re := by
  let _ : ProperSpace V := FiniteDimensional.proper ℂ V
  let L := K ×ˢ Metric.sphere (0 : V) 1
  have hL : IsCompact L := hK.prod (isCompact_sphere _ _)
  let Q : B × V → ℝ := fun z => (inner ℂ (M z.1 z.2) z.2).re
  have hC : ContinuousOn Q L := by
    intro z hz
    exact (Complex.continuous_re.continuousAt.comp
      ((((hc z.1 hz.1).comp continuousAt_fst).clm_apply continuousAt_snd).inner
        continuousAt_snd)).continuousWithinAt
  have hP : ∀ z ∈ L, 0 < Q z := by
    intro z hz
    apply hp z.1 hz.1
    have hn : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
    exact norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  obtain ⟨δ,hδ,hb⟩ := hL.exists_forall_le' hC hP
  refine ⟨δ,hδ,fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := (‖v‖ : ℂ)⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp [w, norm_smul, hn]
  have he : (‖v‖ : ℂ) • w = v :=
    smul_inv_smul₀ (by exact_mod_cast hn) v
  have hq : Q (x,w) * ‖v‖ ^ 2 = (inner ℂ (M x v) v).re := by
    calc
      _ = (inner ℂ (M x ((‖v‖ : ℂ) • w)) ((‖v‖ : ℂ) • w)).re := by
        rw [map_smul, inner_smul_left, inner_smul_right]
        simp [Q]
        ring
      _ = _ := by rw [he]
  exact (mul_le_mul_of_nonneg_right (hb (x,w) ⟨hx,hw⟩) (sq_nonneg _)).trans_eq hq

/-- Local bundle frames suffice for the properness of the squared radius
paired with the projection. No global choice of a trivialization enters. -/
theorem proper_of_frames (p : T → S) (r : T → ℝ) (hp : Continuous p) (hr : Continuous r)
    (h : ∀ s : S, ∃ (c : OpenPartialHomeomorph S B)
      (e : OpenPartialHomeomorph T (B × V)) (M : B → V →L[ℂ] V),
      s ∈ c.source ∧ e.source = p ⁻¹' c.source ∧ e.target = c.target ×ˢ univ ∧
      (∀ t ∈ e.source, (e t).1 = c (p t)) ∧
      (∀ t ∈ e.source, r t = (inner ℂ (M (e t).1 (e t).2) (e t).2).re) ∧
      (∀ x ∈ c.target, ContinuousAt M x) ∧
      (∀ x ∈ c.target, ∀ v : V, v ≠ 0 → 0 < (inner ℂ (M x v) v).re)) :
    IsProperMap (fun x => (p x, r x)) := by
  let _ : ProperSpace V := FiniteDimensional.proper ℂ V
  have hc : Continuous (fun x => (p x, r x)) := hp.prodMk hr
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  obtain ⟨R,hR⟩ := (hK.image continuous_snd).bddAbove
  let P := fun L : Set S => ∃ D : Set T, IsCompact D ∧ ∀ t, p t ∈ L → r t ≤ R → t ∈ D
  have hL : P (Prod.fst '' K) := by
    refine (hK.image continuous_fst).induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅,isCompact_empty,fun _ ht => False.elim ht⟩
    · rintro _ _ hsub ⟨D,hD,hb⟩
      exact ⟨D,hD,fun t ht => hb t (hsub ht)⟩
    · rintro _ _ ⟨D,hD,hd⟩ ⟨F,hF,hf⟩
      exact ⟨D ∪ F,hD.union hF,fun t ht htr =>
        ht.imp (fun h => hd t h htr) (fun h => hf t h htr)⟩
    intro s _
    obtain ⟨c,e,M,hs,he,he',hec,her,hM,hpos⟩ := h s
    obtain ⟨L,hLs,hsub,hL⟩ := local_compact_nhds (c.open_source.mem_nhds hs)
    refine ⟨L,mem_nhdsWithin_of_mem_nhds hLs,?_⟩
    have hcl := hL.image_of_continuousOn (c.continuousOn.mono hsub)
    have hsub' : c '' L ⊆ c.target := image_subset_iff.mpr fun _ hx => c.map_source (hsub hx)
    obtain ⟨δ,hδ,hb⟩ := frame_lower hcl M (fun x hx => hM x (hsub' hx))
      (fun x hx => hpos x (hsub' hx))
    let D := Metric.closedBall (0 : V) (Real.sqrt (R / δ))
    have hD : IsCompact D := isCompact_closedBall _ _
    have heD : (c '' L) ×ˢ D ⊆ e.target := by
      rw [he']
      exact prod_mono hsub' (subset_univ _)
    refine ⟨e.symm '' ((c '' L) ×ˢ D),
      (hcl.prod hD).image_of_continuousOn (e.symm.continuousOn.mono heD),?_⟩
    intro t ht htr
    have hte : t ∈ e.source := by rw [he]; exact hsub ht
    have ha : (e t).1 ∈ c '' L := ⟨p t,ht,(hec t hte).symm⟩
    refine ⟨e t,⟨ha,?_⟩,e.left_inv hte⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' hδ]
    exact (hb _ ha _).trans ((her t hte).symm.le.trans htr)
  obtain ⟨D,hD,hb⟩ := hL
  apply hD.of_isClosed_subset (hK.isClosed.preimage hc)
  intro t ht
  exact hb t ⟨_,ht,rfl⟩ (hR ⟨_,ht,rfl⟩)

/-- A continuous change of the nonnegative radius tending to infinity
preserves joint properness with the base projection. -/
theorem proper_radius {p : T → S} {r : T → ℝ}
    (h : IsProperMap (fun x => (p x, r x))) (hr : ∀ x, 0 ≤ r x)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ici 0)) (ht : Tendsto ρ atTop atTop) :
    IsProperMap (fun x => (p x, ρ (r x))) := by
  have hc : Continuous (fun x => (p x, ρ (r x))) :=
    h.continuous.fst.prodMk (hρ.comp_continuous h.continuous.snd hr)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  obtain ⟨A,hA⟩ := (hK.image continuous_snd).bddAbove
  obtain ⟨D,hD⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop A))
  apply (h.isCompact_preimage ((hK.image continuous_fst).prod
    (isCompact_Icc (a := (0:ℝ)) (b := D)))).of_isClosed_subset (hK.isClosed.preimage hc)
  intro x hx
  have hle : ρ (r x) ≤ A := hA ⟨_,hx,rfl⟩
  exact ⟨⟨_,hx,rfl⟩, hr x, le_of_not_gt fun h' => hle.not_gt (hD _ h'.le)⟩

end NonlinearBKNMorphism.Subfibrations.Calabi

