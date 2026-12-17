import ComplexFiberBundle.Geometry.HodgeVariation.TangentWindowChange

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open PlanarDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

namespace TangentLimit

def LocalLimit (j : CurveAtlas X ι) (v : ℕ → TangentField j) (μ : BeltramiRep j)
    (i : ι) (K : Set ℂ) (g : ℂ → ℂ) : Prop :=
  (∀ z ∈ K, ContDiffAt ℝ ∞ g z ∧ ScalarBar g z (μ.v i z)) ∧ Converges K (rep v i) g

def Approx (v : ℕ → TangentField j) (m : ℕ → BeltramiRep j) (μ : BeltramiRep j) : Prop :=
  (∀ n i z, z ∈ (j.e i).target → ScalarBar ((v n).v i) z ((m n).v i z)) ∧
    ∀ i K, IsCompact K → K ⊆ (j.e i).target → Converges K (fun n => (m n).v i) (μ.v i)

theorem select_local {v : ℕ → TangentField j} {m : ℕ → BeltramiRep j} {μ : BeltramiRep j}
    (h : Approx v m μ) (hb : Bounded v) (i : ι) {K : Set ℂ}
    (hK : IsCompact K) (hi : K ⊆ (j.e i).target) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    ∃ (τ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono τ ∧ LocalLimit j (v ∘ σ ∘ τ) μ i K g := by
  refine compact_selection (j.e i).open_target hK hi (rep v i ∘ σ) (fun n => (m (σ n)).v i)
    (μ.v i) (fun n => (v (σ n)).smooth i) (μ.smooth i) ?_ (fun n => h.1 (σ n) i) ?_
  · intro D hD hd
    obtain ⟨A,hA⟩ := hb i D hD hd
    exact ⟨A,fun n => hA (σ n)⟩
  · intro D hD hd
    have H := h.2 i D hD hd
    unfold Converges at H
    exact H.comp hσ

theorem finite_selection {v : ℕ → TangentField j} {m : ℕ → BeltramiRep j} {μ : BeltramiRep j}
    (h : Approx v m μ) (hb : Bounded v) {k : ℕ}
    (i : Fin k → ι) (W : Fin k → Set ℂ)
    (hW : ∀ a, IsCompact (W a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target) :
    ∃ (σ : ℕ → ℕ) (g : Fin k → ℂ → ℂ), StrictMono σ ∧
      ∀ a, LocalLimit j (v ∘ σ) μ (i a) (W a) (g a) := by
  let P (a : Fin k) (σ : ℕ → ℕ) := ∃ g, LocalLimit j (v ∘ σ) μ (i a) (W a) g
  have hc (a) (σ τ : ℕ → ℕ) (h : P a σ) (ht : StrictMono τ) : P a (σ ∘ τ) := by
    obtain ⟨g,hg,hd⟩ := h
    exact ⟨g,hg,hd.comp ht⟩
  have hp (a) (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ τ, StrictMono τ ∧ P a (σ ∘ τ) := by
    obtain ⟨τ,g,ht,hg⟩ := select_local h hb (i a) (hW a) (hw a) σ hσ.tendsto_atTop
    exact ⟨τ,ht,g,hg⟩
  obtain ⟨σ,hσ,H⟩ := refine_sequence P hc hp
  unfold P at H
  choose g hg using H
  exact ⟨σ,g,hσ,hg⟩

open CurveStokes

/-- The limits on finitely many windows prescribe the value on every
additional chart. Any subsequence has a further subsequence converging
to this prescribed function on each compact subset. -/
theorem bounded_limit {v : ℕ → TangentField j} {m : ℕ → BeltramiRep j} {μ : BeltramiRep j}
    (h : Approx v m μ) (hb : Bounded v) {k : ℕ}
    (i : Fin k → ι) (W : Fin k → Set ℂ)
    (hW : ∀ a, IsCompact (W a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a)) :
    ∃ (σ : ℕ → ℕ) (V : TangentField j), StrictMono σ ∧
      (∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z)) ∧
      ∀ i K, IsCompact K → K ⊆ (j.e i).target → Converges K (rep (v ∘ σ) i) (V.v i) := by
  obtain ⟨σ,g,hσ,hg⟩ := finite_selection h hb i W hW hw
  choose r hr hr' using hc
  let V (q : ι) (z : ℂ) :=
    let a := r ((j.e q).symm z)
    g a (overlap j q (i a) z) * weight j q (i a) z
  have recover (q : ι) (K : Set ℂ) (hK : IsCompact K) (hi : K ⊆ (j.e q).target)
      (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
      ∃ t : ℕ → ℕ, (∀ z ∈ K, ContDiffAt ℝ ∞ (V q) z ∧ ScalarBar (V q) z (μ.v q z)) ∧
        Converges K (rep (v ∘ σ ∘ p ∘ t) q) (V q) := by
    obtain ⟨D,hD,hKD,hDU⟩ := exists_compact_between hK (j.e q).open_target hi
    obtain ⟨t,u,ht,hu,cu⟩ := select_local h hb q hD hDU (σ ∘ p) (hσ.tendsto_atTop.comp hp)
    have hcu : ContinuousOn u D := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
    have he (z : ℂ) (hz : z ∈ interior D) : u z = V q z := by
      let a := r ((j.e q).symm z)
      have hcg := (hg a).2
      unfold Converges at hcg
      exact matching (v ∘ σ ∘ p ∘ t) q (i a) hD (hW a) hDU (hw a) hcu
        (g := g a) (fun y hy => ((hg a).1 y hy).1.continuousAt.continuousWithinAt)
        cu (hcg.comp (hp.comp ht.tendsto_atTop)) hz (hr _) (hr' _)
    refine ⟨t,?_,?_⟩
    · intro z hz
      have e : V q =ᶠ[𝓝 z] u :=
        (isOpen_interior.eventually_mem (hKD hz)).mono fun y hy => (he y hy).symm
      obtain ⟨hu',D',h₁,h₂⟩ := hu z (interior_subset (hKD hz))
      exact ⟨hu'.congr_of_eventuallyEq e,D',h₁.congr_of_eventuallyEq e,h₂⟩
    · have c := cu.restrict hD (hKD.trans interior_subset)
        (fun n => cont _ _ hDU) hcu
      unfold Converges at c ⊢
      refine c.congr ?_
      intro n
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      simp only [Pi.sub_apply,he z (hKD hz)]
      rfl
  have hV (q) (z) (hz : z ∈ (j.e q).target) :
      ContDiffAt ℝ ∞ (V q) z ∧ ScalarBar (V q) z (μ.v q z) := by
    obtain ⟨K,hK,hzK,hi⟩ := exists_compact_subset (j.e q).open_target hz
    obtain ⟨_,H,_⟩ := recover q K hK hi id tendsto_id
    exact H z (interior_subset hzK)
  have H (q) (K) (hK : IsCompact K) (hi : K ⊆ (j.e q).target) :
      Converges K (rep (v ∘ σ) q) (V q) := by
    apply tendsto_of_subseq_tendsto
    intro p hp
    obtain ⟨t,_,ht⟩ := recover q K hK hi p hp
    exact ⟨t,ht⟩
  refine ⟨σ,⟨V,fun q z hz => (hV q z hz).1,?_⟩,hσ,fun q z hz => (hV q z hz).2,H⟩
  intro s q x hs hq
  obtain ⟨D,hD,hxD,hd⟩ := exists_compact_subset (j.e s).open_target ((j.e s).map_source hs)
  obtain ⟨K,hK,hxK,hk⟩ := exists_compact_subset (j.e q).open_target ((j.e q).map_source hq)
  have e := matching (v ∘ σ) q s hK hD hk hd
    (f := V q) (g := V s)
    (fun z hz => (hV q z (hk hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => (hV s z (hd hz)).1.continuousAt.continuousWithinAt)
    (H q K hK hk) (H s D hD hd) hxK
    (by rwa [(j.e q).left_inv hq]) (by rwa [(j.e q).left_inv hq])
  change V q (j.e q x) =
    V s (j.e s ((j.e q).symm (j.e q x))) * j.jac s q ((j.e q).symm (j.e q x)) at e
  rw [(j.e q).left_inv hq,mul_comm] at e
  exact e.symm

end TangentLimit

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
