import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGauge
import ComplexFiberBundle.Geometry.HodgeVariation.FlatConnectionFamilies

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


/-- Velocities in the given real atlas of the principal bundle. -/
def Velocity (A : Atlas P E S G ι) (i : ι) (p : P) (γ : ℝ → P) (w : E) : Prop :=
  γ 0 = p ∧ ContinuousAt γ 0 ∧ HasDerivAt (A.c i ∘ γ) w 0

/-- Differential of the actual transition induced by the isomorphism. -/
def transport (A : Atlas P E S G ι) (B : Atlas Q F S G ν)
    (i : ι) (j : ν) (e : P ≃ₜ Q) (p : P) :=
  fderiv ℝ (fun z => B.c j (e ((A.c i).symm z))) (A.c i p)

variable {i : ι} {j : ν} {p : P} {γ : ℝ → P} {w : E}

omit [Group G] [TopologicalSpace G] in
theorem tensor.pushed (he : tensor A B u v e) (hi : p ∈ (A.c i).source)
    (hj : e p ∈ (B.c j).source) (h : Velocity A i p γ w) :
    Velocity B j (e p) (e ∘ γ) (transport A B i j e p w) := by
  obtain ⟨hp,hc,hd⟩ := h
  refine ⟨congrArg e hp,e.continuous.continuousAt.comp hc,?_⟩
  let f := fun z => B.c j (e ((A.c i).symm z))
  have eq : A.c i (γ 0) = A.c i p := congrArg _ hp
  have df : DifferentiableAt ℝ f ((A.c i ∘ γ) 0) := by
    rw [Function.comp_apply,eq]
    exact (he i j _ ((A.c i).map_source hi) (by rw [(A.c i).left_inv hi]; exact hj)).1.differentiableAt (by simp)
  have hf := df.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have heq : B.c j ∘ e ∘ γ =ᶠ[𝓝 0] f ∘ (A.c i ∘ γ) := by
    filter_upwards [hc.eventually ((A.c i).open_source.eventually_mem (hp.symm ▸ hi))] with t ht
    simp only [Function.comp_apply,f,(A.c i).left_inv ht]
  change HasDerivAt (B.c j ∘ e ∘ γ) (fderiv ℝ f (A.c i p) w) 0
  rw [← eq]
  exact hf.congr_of_eventuallyEq heq

omit [Group G] [TopologicalSpace G] in
theorem tensor.eval (he : tensor A B u v e) (hi : p ∈ (A.c i).source)
    (hj : e p ∈ (B.c j).source) (w : E) :
    transport A B i j e p (u.J i (A.c i p) w) =
      v.J j (B.c j (e p)) (transport A B i j e p w) ∧
    u.Φ i (A.c i p) w = v.Φ j (B.c j (e p)) (transport A B i j e p w) := by
  have h := (he i j _ ((A.c i).map_source hi) (by rw [(A.c i).left_inv hi]; exact hj)).2 w
  simpa only [transport,(A.c i).left_inv hi] using h

/-- Tangency to the compact reduction by curves in the reduction. -/
def InReduction (A : Atlas P E S G ι) (R : Set P) (i : ι) (p : P) (w : E) : Prop :=
  ∃ γ : ℝ → P, Velocity A i p γ w ∧ ∀ᶠ t in 𝓝 0, γ t ∈ R

omit [Group G] [TopologicalSpace G] in
theorem tensor.tangent (he : tensor A B u v e) (hi : p ∈ (A.c i).source)
    (hj : e p ∈ (B.c j).source) {R : Set P} {T : Set Q}
    (hr : MapsTo e R T) (h : InReduction A R i p w) :
    InReduction B T j (e p) (transport A B i j e p w) := by
  obtain ⟨γ,hγ,hR⟩ := h
  exact ⟨_,he.pushed hi hj hγ,hR.mono (fun _ h => hr h)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
