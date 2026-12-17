import ComplexFiberBundle.Geometry.HodgeVariation.ParametricDivision
import ComplexFiberBundle.Geometry.HodgeVariation.BlockSection

noncomputable section
open Set Filter Topology
open scoped ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {P E X ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {D : Charts X (Fin 2 → ℝ) κ₀}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {u : Coord n → FixedTensor ι E Z} {σ τ : ℂ × Coord n → P} {x : ℂ × Coord n}

/-- In smooth principal coordinates two local holomorphic sections of
the block structure have a jointly holomorphic ratio. -/
theorem division (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hp : ∀ᶠ y in 𝓝 x, fixedPair A H e F (u y.2))
    (hs : ∀ᶠ y in 𝓝 x, SectionAt A u σ y)
    (ht : ∀ᶠ y in 𝓝 x, SectionAt A u τ y)
    (he : ∀ᶠ y in 𝓝 x, A.π (σ y) = A.π (τ y)) :
    ∃ g : ℂ × Coord n → G, (∀ᶠ y in 𝓝 x, τ y = A.R (g y) (σ y)) ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
        ∀ k, g y ∈ (H.c k).source → DifferentiableAt ℂ (H.c k ∘ g) y := by
  obtain ⟨T⟩ := pr.patches (A.π (σ x))
  let g := fun y => (T.ρ (σ y))⁻¹ * T.ρ (τ y)
  have hU : ∀ᶠ y in 𝓝 x, A.π (σ y) ∈ T.V ∧ A.π (τ y) ∈ T.V := by
    have h₁ := hs.self_of_nhds.1.eventually ((T.op.preimage A.cπ).eventually_mem
      (show σ x ∈ A.π ⁻¹' T.V from T.mem))
    filter_upwards [h₁,he] with y hy hy'
    exact ⟨hy,by rw [← hy']; exact hy⟩
  have hrel : ∀ᶠ y in 𝓝 x, τ y = A.R (g y) (σ y) := by
    filter_upwards [hU,he] with y hy hy'
    have h := pr.act (T.ρ (σ y)) (g y) (T.σ (A.π (σ y)))
    rw [T.trivial _ hy.1] at h
    unfold g at h
    rw [mul_inv_cancel_left,hy',T.trivial _ hy.2] at h
    exact h.symm
  refine ⟨g,hrel,?_⟩
  filter_upwards [hU,hp,hs,ht,hrel.eventually_nhds] with y hy hy₀ hy₁ hy₂ hy₃
  obtain ⟨i,hi⟩ := A.cover (σ y)
  obtain ⟨j,hj⟩ := A.cover (τ y)
  have hσ := T.read_group (s := σ) (z := y) hy.1 hi hy₁.1 ((hy₁.2 i hi).1.differentiableAt (by simp))
  have hτ := T.read_group (s := τ) (z := y) hy.2 hj hy₂.1 ((hy₂.2 j hj).1.differentiableAt (by simp))
  have hg : RealGroupAt H g y := (hσ.inv hc).mul hτ hc
  exact ⟨hg.1,fixedPair.division_at pr hc hy₀ hg hy₁.1
    (fun l hl => ⟨(hy₁.2 l hl).1.differentiableAt (by simp),(hy₁.2 l hl).2⟩)
    (t := τ) (fun l hl => ⟨(hy₂.2 l hl).1.differentiableAt (by simp),(hy₂.2 l hl).2⟩)
    hy₃⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
