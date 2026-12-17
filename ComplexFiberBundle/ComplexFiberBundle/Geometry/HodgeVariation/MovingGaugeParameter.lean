import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetLimit

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open CompactJet

variable {A α : Type*} [Group A] [Fintype α] {W : α → Set ℂ}
    {μ : ∀ a, Measure (W a)} {n : ℕ}

open GaugeIso

/-- On a fixed compact part of a moving holomorphic chart, joint convergence
of the chart maps controls every Sobolev row of their coordinate differences. -/
theorem moving_coordinate_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {F : ℕ → ℂ → V} {f : ℂ → V} {D K : Set ℂ}
    (ℓ : V →L[ℂ] ℂ) (hD : IsOpen D) (hK : IsCompact K) (hs : K ⊆ D)
    (hc : ∀ z ∈ D, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)))
    (hh : ∀ z ∈ D, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, DifferentiableAt ℂ (F p.1) p.2)
    (r : Index n) :
    TendstoUniformlyOn (fun m => spatial (dirs r) (ℓ ∘ (F m - f))) (fun _ => 0) atTop K := by
  have hlim := joint_locally_uniform hD hc
  have hf : DifferentiableOn ℂ f D := fun _ hz =>
    (holomorphic_limit hD hlim hh hz).differentiableWithinAt
  have hu : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝ˢ K, AnalyticAt ℂ (F p.1) p.2 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro z hz
    obtain ⟨U,ho,hu,_,hd⟩ := eventual_holomorphic_near hh hD (hs hz)
    exact eventually_prod_iff.mpr ⟨_,hd,_,ho.mem_nhds hu,fun {_} hm {_} hx =>
      (hm.analyticOnNhd ho) _ hx⟩
  have ha : ∀ᶠ m in atTop, ∀ z ∈ K, AnalyticAt ℂ (F m) z := by
    obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp hu
    exact ha.mono fun _ hm _ hz => he hm (subset_of_mem_nhdsSet hb hz)
  exact spatial_local_limit ℓ hD hK hs (fun _ hz => hf.analyticOnNhd hD _ (hs hz))
    ha (fun k _ => holomorphic_jet_limit hD hlim hh k) r

variable (C : GaugeCoordinates A μ n)

/-- A sequence may be normalized by a different central stabilizer at each
index. The identity-chart condition only concerns the normalized maps. -/
def GaugeCoordinates.Small (C : GaugeCoordinates A μ n) (u : ℕ → A) : Prop :=
  (∀ᶠ m in atTop, u m ∈ C.dom) ∧ ∀ a (r : Index n), TendstoUniformlyOn
    (fun m => spatial (dirs r) (C.coord (u m) a)) (fun _ => 0) atTop (W a)

theorem GaugeCoordinates.small_of_moving {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {u : ℕ → A}
    (hu : ∀ᶠ m in atTop, u m ∈ C.dom)
    (F : α → ℕ → ℂ → V) (f : α → ℂ → V) (ℓ : α → V →L[ℂ] ℂ) (D : α → Set ℂ)
    (ho : ∀ a, IsOpen (D a)) (hw : ∀ a, IsCompact (W a)) (hs : ∀ a, W a ⊆ D a)
    (hc : ∀ a z, z ∈ D a → Tendsto (fun p : ℕ × ℂ => F a p.1 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (f a z)))
    (hh : ∀ a z, z ∈ D a → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      DifferentiableAt ℂ (F a p.1) p.2)
    (he : ∀ a, ∀ᶠ m in atTop, ∀ z ∈ W a,
      C.coord (u m) a =ᶠ[𝓝 z] ℓ a ∘ (F a m - f a)) :
    C.Small u := by
  refine ⟨hu,fun a r => ?_⟩
  apply (moving_coordinate_limit (ℓ a) (ho a) (hw a) (hs a) (hc a) (hh a) r).congr
  filter_upwards [he a] with m hm
  intro z hz
  exact (spatial_congr (hm z hz) _).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
