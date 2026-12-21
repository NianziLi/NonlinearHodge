import NonlinearBKNMorphism.Analysis.ODE.SmoothLocalOdeEvolution
import Mathlib.Topology.Order.IntermediateValue

open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Nonlinear harmonic bundles, proof of Theorem 6.32 near line 2851.
   This is the real-coordinate local flow step for the Cauchy–Riemann
   defect argument. We specialize the smooth Picard evolution to an
   autonomous field and continue uniqueness along the common interval. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smoothOnTimeProduct {U : Set E} {X : E → E}
    (hX : ContDiffOn ℝ ∞ X U) (K : Set ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => X p.2) (K ×ˢ U) := by
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × E => p.2) (K ×ˢ U) :=
    contDiff_snd.contDiffOn
  exact hX.comp hp (fun _ h => h.2)

variable [FiniteDimensional ℝ E]

-- At each coincidence time, apply the local evolution theorem inside K.
-- Thus its uniqueness interval is contained in both solution domains.
private theorem eqOnOfAutonomousSolutions {U : Set E} {X : E → E}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    {K : Set ℝ} (hK : IsOpen K) (hc : IsPreconnected K) (h0 : (0 : ℝ) ∈ K)
    (z w : ℝ → E) (heq : z 0 = w 0)
    (hz : ∀ t ∈ K, z t ∈ U ∧ HasDerivAt z (X (z t)) t)
    (hw : ∀ t ∈ K, w t ∈ U ∧ HasDerivAt w (X (w t)) t) :
    EqOn z w K := by
  classical
  let A : Set ℝ := {t | t ∈ K ∧ z t = w t}
  let B : Set ℝ := {t | t ∈ K ∧ z t ≠ w t}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨hs, he⟩
    obtain ⟨a, b, V, P, hsI, _, hzV, hsub, _, hsol⟩ :=
      NzLean.HolomorphicConnections.smoothLocalOdeEvolution
        (K ×ˢ U) (hK.prod hU) (fun p => X p.2)
        (smoothOnTimeProduct hX K) s (z s) ⟨hs, (hz s hs).1⟩
    have hi : Ioo a b ⊆ K := by
      intro r hr
      exact (hsub (show (r, z s) ∈ Ioo a b ×ˢ V from ⟨hr, hzV⟩)).1
    have hu := (hsol s hsI (z s) hzV).2.2
    have hez : EqOn z (fun r => P (s, r, z s)) (Ioo a b) := by
      refine hu z rfl ?_
      intro r hr
      have hrK := hi hr
      exact ⟨⟨hrK, (hz r hrK).1⟩, (hz r hrK).2⟩
    have hew : EqOn w (fun r => P (s, r, z s)) (Ioo a b) := by
      refine hu w he.symm ?_
      intro r hr
      have hrK := hi hr
      exact ⟨⟨hrK, (hw r hrK).1⟩, (hw r hrK).2⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hsI) fun r hr =>
      ⟨hi hr, (hez hr).trans (hew hr).symm⟩
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨hs, hne⟩
    have hd : Tendsto (fun r => dist (z r) (w r)) (𝓝 s)
        (𝓝 (dist (z s) (w s))) :=
      (hz s hs).2.continuousAt.dist (hw s hs).2.continuousAt
    have hpos : ∀ᶠ d in 𝓝 (dist (z s) (w s)), 0 < d :=
      isOpen_Ioi.mem_nhds
        (show dist (z s) (w s) ∈ Ioi (0 : ℝ) from dist_pos.mpr hne)
    filter_upwards [hK.mem_nhds hs, hd.eventually hpos] with r hr hp
    exact ⟨hr, dist_pos.mp hp⟩
  have hcover : K ⊆ A ∪ B := by
    intro r hr
    by_cases h : z r = w r
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr ⟨hr, h⟩
  intro t ht
  by_contra hne
  obtain ⟨r, _, hrA, hrB⟩ := hc A B hA hB hcover
    ⟨0, h0, h0, heq⟩ ⟨t, ht, ht, hne⟩
  exact hrB.2 hrA.2

/-- A smooth real autonomous field admits a jointly smooth local flow,
unique on the intersection with every other open solution interval.
The ambient representatives of the field and flow are constrained only
on their indicated open domains. -/
theorem exists_smooth_autonomous_local_flow
    (U : Set E) (hU : IsOpen U) (X : E → E) (hX : ContDiffOn ℝ ∞ X U)
    (x₀ : E) (hx₀ : x₀ ∈ U) :
    ∃ (ε : ℝ) (D : Set E) (ψ : ℝ × E → E),
      0 < ε ∧ IsOpen D ∧ x₀ ∈ D ∧ D ⊆ U ∧
      MapsTo ψ (Ioo (-ε) ε ×ˢ D) U ∧
      ContDiffOn ℝ ∞ ψ (Ioo (-ε) ε ×ˢ D) ∧
      ∀ x ∈ D, ψ (0, x) = x ∧
        (∀ t ∈ Ioo (-ε) ε,
          HasDerivAt (fun r : ℝ => ψ (r, x)) (X (ψ (t, x))) t) ∧
        ∀ J : Set ℝ, IsOpen J → J.OrdConnected → (0 : ℝ) ∈ J →
          ∀ z : ℝ → E, ContDiffOn ℝ 1 z J → MapsTo z J U → z 0 = x →
            (∀ t ∈ J, HasDerivAt z (X (z t)) t) →
            EqOn z (fun t => ψ (t, x)) (J ∩ Ioo (-ε) ε) := by
  obtain ⟨a, b, V, P, hab, hV, hxV, hsub, hP, hsol⟩ :=
    NzLean.HolomorphicConnections.smoothLocalOdeEvolution
      ((univ : Set ℝ) ×ˢ U) (isOpen_univ.prod hU) (fun p => X p.2)
      (smoothOnTimeProduct hX univ) 0 x₀ ⟨mem_univ _, hx₀⟩
  let ε : ℝ := min (-a) b
  have hε : 0 < ε := lt_min (neg_pos.mpr hab.1) hab.2
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hleft : a ≤ -ε := by
    simpa only [neg_neg] using
      neg_le_neg (show ε ≤ -a from min_le_left (-a) b)
  have hsmall : Ioo (-ε) ε ⊆ Ioo a b := by
    intro t ht
    exact ⟨lt_of_le_of_lt hleft ht.1,
      lt_of_lt_of_le ht.2 (min_le_right (-a) b)⟩
  let ψ : ℝ × E → E := fun p => P (0, p)
  refine ⟨ε, V, ψ, hε, hV, hxV, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (hsub (show ((0 : ℝ), y) ∈ Ioo a b ×ˢ V from ⟨hab, hy⟩)).2
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ((hsol 0 hab y hy).2.1 t (hsmall ht)).1.2
  · have hp : ContDiff ℝ ∞ (fun p : ℝ × E => ((0 : ℝ), p)) := by
      fun_prop
    have hm : MapsTo (fun p : ℝ × E => ((0 : ℝ), p))
        (Ioo (-ε) ε ×ˢ V) (Ioo a b ×ˢ (Ioo a b ×ˢ V)) := by
      intro p h
      exact ⟨hab, hsmall h.1, h.2⟩
    exact hP.comp hp.contDiffOn hm
  · intro x hx
    have hout := hsol 0 hab x hx
    refine ⟨hout.1, ?_, ?_⟩
    · intro t ht
      exact (hout.2.1 t (hsmall ht)).2
    · intro J hJ hJord hJ0 z _ hzU hz0 hdz
      have hI : (Ioo (-ε) ε).OrdConnected := ordConnected_Ioo
      have hpre : IsPreconnected (J ∩ Ioo (-ε) ε) := by
        apply isPreconnected_of_forall_pair
        intro s hs t ht
        refine ⟨uIcc s t, ?_, left_mem_uIcc, right_mem_uIcc, isPreconnected_uIcc⟩
        intro r hr
        exact ⟨hJord.uIcc_subset hs.1 ht.1 hr, hI.uIcc_subset hs.2 ht.2 hr⟩
      refine eqOnOfAutonomousSolutions hU hX (hJ.inter isOpen_Ioo) hpre
        ⟨hJ0, hzero⟩ z (fun t => ψ (t, x)) (hz0.trans hout.1.symm) ?_ ?_
      · intro t ht
        exact ⟨hzU ht.1, hdz t ht.1⟩
      · intro t ht
        have h := hout.2.1 t (hsmall ht.2)
        exact ⟨h.1.2, h.2⟩

end ComplexFiberBundle.Geometry.HodgeVariation
