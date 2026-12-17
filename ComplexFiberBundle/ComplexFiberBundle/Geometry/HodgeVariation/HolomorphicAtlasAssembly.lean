import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicHiggsAtlas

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


variable {D Δ : Type*} [TopologicalSpace D] [Group Δ] [MulAction Δ D] {π : D → X}

omit [TopologicalSpace D] in
/-- Sheet comparison by a single deck transformation near each overlap
point yields genuine transition functions satisfying the cocycle law. -/
theorem assemble_holomorphic_atlas
    (hπ : ∀ (γ : Δ) d, π (γ • d) = π d)
    (hfree : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    (M : Δ →* G) (τ : X → ℂ → D) (g : X → ℂ → G)
    (U : X → Set X) (op : ∀ i, IsOpen (U i)) (mem : ∀ i, i ∈ U i)
    (dom : ∀ i, U i ⊆ (c i).source)
    (lift : ∀ i x, x ∈ U i → π (τ i (c i x)) = x)
    (Φ : X → ℂ → Coord L.dim) (an : ∀ i x, x ∈ U i → AnalyticAt ℂ (Φ i) (c i x))
    (hl : ∀ i j x, x ∈ U i → x ∈ U j → ∃ γ : Δ,
      let φ := c j ∘ (c i).symm
      let t := fun z => (g i z)⁻¹ * (M γ * g j (φ z))
      (∀ᶠ z in 𝓝 (c i x), τ i z = γ • τ j (φ z)) ∧ L.HolInGroup t (c i x) ∧
      Φ i (c i x) = L.frameAd (t (c i x)) (deriv φ (c i x) • Φ j (φ (c i x)))) :
    ∃ A : HolomorphicHiggsAtlas c L, A.U = U ∧ A.Φ = Φ ∧ FromSheets A π M τ g := by
  classical
  choose! r hr using hl
  let t := fun i j x => (g i (c i x))⁻¹ * (M (r i j x) * g j (c j x))
  have eq (i j x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      τ i (c i x) = r i j x • τ j (c j x) := by
    simpa only [Function.comp_apply,(c i).left_inv (dom i hi)] using
      (hr i j x hi hj).1.self_of_nhds
  refine ⟨⟨U,op,mem,dom,t,Φ,?_,?_,an,?_⟩,rfl,rfl,lift,?_⟩
  · intro i j k x hi hj hk
    have h := deck_product hfree hπ (eq i j x hi hj) (eq j k x hj hk) (eq i k x hi hk)
    simp only [t,← h,map_mul,mul_assoc,mul_inv_cancel_left]
  · intro i j x hi hj
    let φ := c j ∘ (c i).symm
    let T := fun z => (g i z)⁻¹ * (M (r i j x) * g j (φ z))
    have he : (t i j ∘ (c i).symm) =ᶠ[𝓝 (c i x)] T := by
      have hm := (c i).map_source (dom i hi)
      have hV : (c i).symm (c i x) ∈ U i ∩ U j := by
        rw [(c i).left_inv (dom i hi)]
        exact ⟨hi,hj⟩
      filter_upwards [(hr i j x hi hj).1,(c i).open_target.mem_nhds hm,
        (c i).continuousAt_symm hm (((op i).inter (op j)).mem_nhds hV)] with z hz ht hu
      let y := (c i).symm z
      have hey : c i y = z := (c i).right_inv ht
      have e : r i j y = r i j x := by
        have he := eq i j y hu.1 hu.2
        have hs := hfree (τ j (c j y)) (τ i (c i y)) ((lift i y hu.1).trans (lift j y hu.2).symm)
        apply hs.unique he.symm
        rw [hey]
        exact hz.symm
      change (g i (c i y))⁻¹ * (M (r i j y) * g j (c j y)) = _
      rw [e,hey]
      rfl
    have hT : L.HolInGroup T (c i x) := (hr i j x hi hj).2.1
    refine ⟨hT.1.congr_of_eventuallyEq he,?_⟩
    rw [he.self_of_nhds]
    exact hT.2.congr_of_eventuallyEq (he.fun_comp _)
  · intro i j x hi hj
    simpa only [Function.comp_apply,(c i).left_inv (dom i hi),t] using (hr i j x hi hj).2.2
  · intro i j x hi hj
    exact ⟨r i j x,eq i j x hi hj,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
