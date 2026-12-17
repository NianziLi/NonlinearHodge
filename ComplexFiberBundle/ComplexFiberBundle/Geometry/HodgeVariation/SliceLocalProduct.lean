import ComplexFiberBundle.Geometry.HodgeVariation.SliceProjection
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : Type*} {O : Set E} {R : E → X → Prop} {q : X}

/-- A local orbit product at a representative. The first factor models
the group near the identity. A finite-dimensional slice parametrizes
classes, possibly with repetitions. R relates the Sobolev arrays of
individual representatives to their points in the quotient. -/
structure LocalProduct (O : Set E) (R : E → X → Prop) (q : X) where
  GroupModel : Type
  ng : NormedAddCommGroup GroupModel
  rg : NormedSpace ℝ GroupModel
  cg : CompleteSpace GroupModel
  d : ℕ
  act : GroupModel × (Fin d → ℂ) → E
  chart : Immersion O act
  label : (Fin d → ℂ) → X
  origin : label 0 = q
  cover : ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 0, (∃ x, R y x) → y ∈ act '' U
  quotient : ∀ᶠ v in 𝓝 0, ∀ x, R (act v) x → label v.2 = x

/-- A local slice parametrization need not be injective. In particular a
holomorphic invariant on a finite quotient is tested on its full slice. -/
def LocalProduct.Hol (P : LocalProduct O R q) (f : X → Option ℂ) : Prop :=
  ∃ u : (Fin P.d → ℂ) → ℂ, DifferentiableAt ℂ u 0 ∧
    ∀ᶠ z in 𝓝 0, f (P.label z) = some (u z)

theorem LocalProduct.lift (P : LocalProduct O R q) (ho : ∀ y ∈ O, Complex.I • y ∈ O) :
    ∃ p : E → Fin P.d → ℂ, p 0 = 0 ∧ DifferentiableAt ℂ p 0 ∧
      (∀ᶠ y in 𝓝 0, ∀ x, R y x → P.label (p y) = x) ∧
      ∀ y ∈ O, fderiv ℂ p 0 y = 0 := by
  let _ := P.ng
  let _ := P.rg
  let _ := P.cg
  obtain ⟨p,hp,hd,hleft,hker⟩ := P.chart.projection ho
  refine ⟨p,hp,hd,?_,hker⟩
  filter_upwards [P.cover _ (hleft.and P.quotient)] with y hy
  intro x hx
  obtain ⟨v,⟨hl,hq⟩,rfl⟩ := hy ⟨x,hx⟩
  rw [hl]
  exact hq x hx

theorem LocalProduct.Hol.extend {P : LocalProduct O R q} {f : X → Option ℂ}
    (hf : P.Hol f) (ho : ∀ y ∈ O, Complex.I • y ∈ O) :
    ∃ g : E → ℂ, DifferentiableAt ℂ g 0 ∧
      (∀ᶠ y in 𝓝 0, ∀ x, R y x → f x = some (g y)) ∧
      ∀ y ∈ O, fderiv ℂ g 0 y = 0 := by
  obtain ⟨p,hp,hd,hl,hk⟩ := P.lift ho
  obtain ⟨u,hu,he⟩ := hf
  have hu' : DifferentiableAt ℂ u (p 0) := hp.symm ▸ hu
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hp] using hd.continuousAt
  refine ⟨u ∘ p,hu'.comp 0 hd,?_,?_⟩
  · filter_upwards [hl,ht.eventually he] with y h₁ h₂
    intro x hx
    rw [← h₁ x hx]
    exact h₂
  · intro y hy
    rw [fderiv_comp 0 hu' hd,ContinuousLinearMap.comp_apply,hk y hy,map_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
