import ComplexFiberBundle.Geometry.HodgeVariation.DeRhamHiggsAtlas

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    {c : X → OpenPartialHomeomorph X ℂ} {L : LieCharts G}


namespace HolomorphicHiggsAtlas
/-- Isomorphism on the common refinement indexed by i. Both open sets
at i contain i, and therefore their intersections cover the curve. -/
def Iso (P Q : HolomorphicHiggsAtlas c L) : Prop :=
  ∃ k : X → X → G, ∀ i x, x ∈ P.U i → x ∈ Q.U i →
    L.HolInGroup (k i ∘ (c i).symm) (c i x) ∧
    Q.Φ i (c i x) = L.frameAd (k i x) (P.Φ i (c i x)) ∧
    ∀ j, x ∈ P.U j → x ∈ Q.U j → k i x * P.t i j x = Q.t i j x * k j x

abbrev Classes (c : X → OpenPartialHomeomorph X ℂ) (L : LieCharts G) :=
  Quot (Iso (c := c) (L := L))

variable {D Δ : Type*} [Group Δ] [MulAction Δ D] {π : D → X}

/-- Pointwise changes of frame given by local deck transformations
glue to an isomorphism on that common refinement. -/
theorem iso_of_local {P Q : HolomorphicHiggsAtlas c L}
    (hfree : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    {M : Δ →* G} {τ σ : X → ℂ → D} {g h : X → ℂ → G}
    (p : FromSheets P π M τ g) (q : FromSheets Q π M σ h)
    (hl : ∀ i x, x ∈ P.U i → x ∈ Q.U i → ∃ γ : Δ,
      let k := fun w => (h i w)⁻¹ * (M γ * g i w)
      (∀ᶠ w in 𝓝 (c i x), σ i w = γ • τ i w) ∧ L.HolInGroup k (c i x) ∧
      Q.Φ i (c i x) = L.frameAd (k (c i x)) (P.Φ i (c i x))) : Iso P Q := by
  classical
  choose! r hr using hl
  let k := fun i x => (h i (c i x))⁻¹ * (M (r i x) * g i (c i x))
  have eq (i x : X) (hi : x ∈ P.U i) (hi' : x ∈ Q.U i) :
      σ i (c i x) = r i x • τ i (c i x) := (hr i x hi hi').1.self_of_nhds
  refine ⟨k,fun i x hi hi' => ⟨?_,(hr i x hi hi').2.2,?_⟩⟩
  · let K := fun z => (h i z)⁻¹ * (M (r i x) * g i z)
    have he : (k i ∘ (c i).symm) =ᶠ[𝓝 (c i x)] K := by
      have hm := (c i).map_source (P.dom i hi)
      have hV : (c i).symm (c i x) ∈ P.U i ∩ Q.U i := by
        rw [(c i).left_inv (P.dom i hi)]
        exact ⟨hi,hi'⟩
      filter_upwards [(hr i x hi hi').1,(c i).open_target.mem_nhds hm,
        (c i).continuousAt_symm hm (((P.op i).inter (Q.op i)).mem_nhds hV)] with z hz ht hu
      let y := (c i).symm z
      have hey : c i y = z := (c i).right_inv ht
      have e : r i y = r i x := by
        have hs := hfree (τ i (c i y)) (σ i (c i y)) ((q.1 i y hu.2).trans (p.1 i y hu.1).symm)
        apply hs.unique (eq i y hu.1 hu.2).symm
        rw [hey]
        exact hz.symm
      change (h i (c i y))⁻¹ * (M (r i y) * g i (c i y)) = _
      rw [e,hey]
    have hK : L.HolInGroup K (c i x) := (hr i x hi hi').2.1
    refine ⟨hK.1.congr_of_eventuallyEq he,?_⟩
    rw [he.self_of_nhds]
    exact hK.2.congr_of_eventuallyEq (he.fun_comp _)
  · intro j hj hj'
    obtain ⟨a,ha,ea⟩ := p.2 i j x hi hj
    obtain ⟨b,hb,eb⟩ := q.2 i j x hi' hj'
    have e : r i x * a = b * r j x := by
      have hs := hfree (τ j (c j x)) (σ i (c i x)) ((q.1 i x hi').trans (p.1 j x hj).symm)
      exact hs.unique (by rw [mul_smul,← ha,← eq i x hi hi'])
        (by rw [mul_smul,← eq j x hj hj',← hb])
    rw [ea,eb]
    simp only [k,mul_assoc,mul_inv_cancel_left]
    rw [← mul_assoc (M (r i x)),← mul_assoc (M b),← map_mul,← map_mul,e]

end HolomorphicHiggsAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
