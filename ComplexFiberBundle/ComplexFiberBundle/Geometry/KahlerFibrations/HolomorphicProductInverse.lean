import ComplexFiberBundle.Geometry.KahlerFibrations.ManifoldCorrection
import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameManifold

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ProductCorrection

/-- The real derivative of a local inverse is the inverse of a complex-linear
map, hence commutes with multiplication by i. -/
private theorem complexInverse {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,E) g (f x))
    (hl : g ∘ f =ᶠ[𝓝 x] id) (hr : f ∘ g =ᶠ[𝓝 (f x)] id) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x := by
  obtain ⟨hgr,hI⟩ := realTangent hg
  have dleft (v : E) : tangentD ℝ F E g (f x) (tangentD ℝ E F f x v) = v := by
    rw [Axes.chain hgr hf,Axes.germ hl,Axes.dId]
  have dright : Function.LeftInverse (tangentD ℝ E F f x) (tangentD ℝ F E g (f x)) := by
    intro w
    have h₀ : g (f x) = x := hl.self_of_nhds
    have t := Axes.chain (f := g) (g := f) (x := f x) (by rw [h₀]; exact hf) hgr w
    rwa [h₀,Axes.germ hr,Axes.dId] at t
  apply ofRealTangent hf
  intro v
  apply dright.injective
  rw [hI,dleft,dleft]

/-- In a smooth product over a base open set, holomorphicity of the product
map forces the inverse fiber coordinate to be holomorphic as well. -/
theorem holomorphicProductInverse
    {S : ComplexManifold.{0}}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] {X : ComplexManifold.{0}}
    {f : X.carrier → S.carrier} {j : S.carrier → Y → X.carrier} {r : X.carrier → Y} {U : Set S.carrier}
    (hU : IsOpen U)
    (hf : ∀ x, f x ∈ U → MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) f x)
    (hj : ∀ s ∈ U, ∀ y, ContMDiffAt ((𝓘(ℂ,S.model)).prod (𝓘(ℂ,Coord n))) 𝓘(ℂ,X.model) ∞
      (fun z : S.carrier × Y => j z.1 z.2) (s,y))
    (hr : ∀ x, f x ∈ U → ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,Coord n) ∞ r x)
    (hov : ∀ s ∈ U, ∀ y, f (j s y) = s)
    (hl : ∀ s ∈ U, ∀ y, r (j s y) = y)
    (hi : ∀ x, f x ∈ U → j (f x) (r x) = x) :
    ∀ x, f x ∈ U → ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,Coord n) ∞ r x := by
  let u := fun x => (f x,r x)
  let v := fun z : S.carrier × Y => j z.1 z.2
  let : ChartedSpace (S.model × Coord n) (S.carrier × Y) := prodChartedSpace S.model S.carrier (Coord n) Y
  intro x hx
  apply (analytic_of_hol_near ?_).of_le (by simp)
  filter_upwards [(hf x hx).continuousAt.eventually (hU.eventually_mem hx)] with z hz
  have du : MDifferentiableAt 𝓘(ℝ,X.model) 𝓘(ℝ,S.model × Coord n) u z := by
    rw [modelWithCornersSelf_prod]
    exact (realTangent (hf z hz)).1.prodMk ((hr z hz).mdifferentiableAt (by simp))
  have dv : MDifferentiableAt 𝓘(ℂ,S.model × Coord n) 𝓘(ℂ,X.model) v (u z) := by
    rw [modelWithCornersSelf_prod]
    exact (hj _ hz _).mdifferentiableAt (by simp)
  have h₁ : v ∘ u =ᶠ[𝓝 z] id := by
    filter_upwards [(hf z hz).continuousAt.eventually (hU.eventually_mem hz)] with w hw
    exact hi w hw
  have h₂ : u ∘ v =ᶠ[𝓝 (u z)] id := by
    filter_upwards [(continuous_fst.tendsto (u z)).eventually (hU.eventually_mem hz)] with w hw
    exact Prod.ext (hov w.1 hw w.2) (hl w.1 hw w.2)
  have d := complexInverse du dv h₁ h₂
  rw [modelWithCornersSelf_prod] at d
  exact d.snd

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
