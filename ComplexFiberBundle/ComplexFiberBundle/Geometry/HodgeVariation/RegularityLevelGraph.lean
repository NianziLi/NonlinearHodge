import ComplexFiberBundle.Geometry.HodgeVariation.SplitEquationGraph

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G H N P : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    {F : (G × H) × N → N} {F₁ : H × P → P} {j : P →L[ℂ] N}
    {A : G × (H × P) → (G × H) × N}


/-- In split coordinates, F is the equation in the lower regularity
space. F₁ is the same equation on the more regular transverse space.
Only compatibility of solutions, near zero, is needed. -/
structure Levels (F : (G × H) × N → N) (F₁ : H × P → P)
    (j : P →L[ℂ] N) : Prop where
  low : Equation F
  high : Equation F₁
  compatible : ∀ᶠ p : H × P in 𝓝 0, F₁ p = 0 → F ((0,p.1),j p.2) = 0

/-- Only the higher-regularity correction appears in the slice map. -/
def slice (j : P →L[ℂ] N) (φ : H → P) (y : H) : (G × H) × N :=
  ((0,y),j (φ y))

theorem two_graphs (h : Levels F F₁ j) :
    ∃ (ψ : G × H → N) (φ : H → P),
      (ψ 0 = 0 ∧ ContDiffAt ℂ 1 ψ 0 ∧ HasFDerivAt ψ (0 : G × H →L[ℂ] N) 0 ∧
        (∀ᶠ p in 𝓝 0, F (p,ψ p) = 0) ∧ ∀ᶠ x in 𝓝 0, F x = 0 → x.2 = ψ x.1) ∧
      (φ 0 = 0 ∧ ContDiffAt ℂ 1 φ 0 ∧ HasFDerivAt φ (0 : H →L[ℂ] P) 0 ∧
        (∀ᶠ p in 𝓝 0, F₁ (p,φ p) = 0) ∧ ∀ᶠ x in 𝓝 0, F₁ x = 0 → x.2 = φ x.1) ∧
      ∀ᶠ y in 𝓝 0, F (slice (G := G) j φ y) = 0 ∧ j (φ y) = ψ (0,y) := by
  obtain ⟨ψ,hψ⟩ := graph h.low
  obtain ⟨φ,hφ⟩ := graph h.high
  refine ⟨ψ,φ,hψ,hφ,?_⟩
  have hs : ContinuousAt (fun y => (y,φ y)) 0 :=
    continuousAt_id.prodMk hφ.2.1.continuousAt
  have hd : ContinuousAt (slice (G := G) j φ) 0 :=
    (continuousAt_const.prodMk continuousAt_id).prodMk
      (j.continuous.continuousAt.comp hφ.2.1.continuousAt)
  have h₁ : Tendsto (fun y => (y,φ y)) (𝓝 0) (𝓝 (0 : H × P)) := by
    have he : ((0 : H),φ 0) = 0 := Prod.ext rfl hφ.1
    simpa only [ContinuousAt,he] using hs
  have h₂ : Tendsto (slice (G := G) j φ) (𝓝 0) (𝓝 0) := by
    have he : slice (G := G) j φ 0 = 0 := by simp [slice,hφ.1]
    simpa only [ContinuousAt,he] using hd
  filter_upwards [hφ.2.2.2.1,h₁.eventually h.compatible,
    h₂.eventually hψ.2.2.2.2] with y hy hq hr
  exact ⟨hq hy,hr (hq hy)⟩

/-- In real coordinates for the symmetry group, the action takes
higher-regularity transverse data to lower-regularity configurations.
Its stated derivative only specifies the infinitesimal orbit map. -/
structure Action (F : (G × H) × N → N) (F₁ : H × P → P)
    (j : P →L[ℂ] N) (A : G × (H × P) → (G × H) × N) : Prop where
  smooth : ContDiffAt ℝ 1 A 0
  unit : ∀ᶠ p : H × P in 𝓝 0, A (0,p) = ((0,p.1),j p.2)
  tangent : ∀ g, fderiv ℝ A 0 (g,0) = ((g,0),0)
  preserves : ∀ᶠ p in 𝓝 0, F₁ p.2 = 0 → F (A p) = 0

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
