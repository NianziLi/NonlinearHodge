import ComplexFiberBundle.Geometry.HodgeVariation.SobolevParameterDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.ParameterTensorJet
import ComplexFiberBundle.Geometry.HodgeVariation.SemiHarmonicOrbitJets
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
open TensorJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S E G ν : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z F : Type*} {m : ℕ} 
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ} {i : ν} {z : ℂ} {A : Atlas Q E S G ν}
    {K : ν → (Fin m → ℂ) × E → (Fin m → ℂ) →L[ℝ] E} {R : ν → (Fin m → ℂ) × E → E →L[ℝ] E}
    {θ : ν → (Fin m → ℂ) × E → E →L[ℝ] Z}

/-- All ordered spatial derivatives up to order n. -/
abbrev Index (n : ℕ) := (r : Fin (n+1)) × (Fin r.val → Bool)

def dirs {n : ℕ} (r : Index n) : List ℂ :=
  List.ofFn fun k => if r.2 k then (1 : ℂ) else Complex.I

def coefficient (R : ν → (Fin m → ℂ) × E → E →L[ℝ] E)
    (θ : ν → (Fin m → ℂ) × E → E →L[ℝ] Z)
    (i : ν) (a : ℂ → E) (u : E) (l : E × Z →L[ℝ] ℂ) (p : (Fin m → ℂ) × ℂ) :=
  l (R i (p.1,a p.2) u,θ i (p.1,a p.2) u)

variable (h : HolomorphicPair A F U K R θ) {a : ℂ → E} (u : E) (l : E × Z →L[ℝ] ℂ)
    (hb : b ∈ U) (ha : ContDiffAt ℝ ∞ a z) (hz : a z ∈ (A.c i).target)

include h hb ha hz in
theorem smooth_coeff : ContDiffAt ℝ ∞ (coefficient R θ i a u l) (b,z) := by
  let e := fun p : (Fin m → ℂ) × ℂ => (p.1,a p.2)
  have he : ContDiffAt ℝ ∞ e (b,z) := contDiffAt_fst.prodMk
    (ha.comp (f := Prod.snd) (b,z) contDiffAt_snd)
  obtain ⟨h₁,h₂⟩ := (h.smooth b hb i (a z) hz).2
  exact l.contDiff.contDiffAt.comp (b,z)
    (((h₁.comp (f := e) (b,z) he).clm_apply (contDiffAt_const (c := u))).prodMk
    ((h₂.comp (f := e) (b,z) he).clm_apply (contDiffAt_const (c := u))))

include h hb ha hz in
theorem parameter_coeff (v : Fin m → ℂ) :
    parameter (coefficient R θ i a u l) b v z =
      l (speed A R θ b v i ⟨a z,hz⟩ u) := by
  let e := fun p : (Fin m → ℂ) × ℂ => (p.1,a p.2)
  have he := (ContinuousLinearMap.fst ℝ (Fin m → ℂ) ℂ).hasFDerivAt.prodMk
    ((ha.differentiableAt (by simp)).hasFDerivAt.comp
      (f := Prod.snd) (b,z) (ContinuousLinearMap.snd ℝ (Fin m → ℂ) ℂ).hasFDerivAt)
  obtain ⟨h₁,h₂⟩ := (h.smooth b hb i (a z) hz).2
  have d₁ := ((h₁.differentiableAt (by simp)).hasFDerivAt.comp (f := e) (b,z) he).clm_apply
    (hasFDerivAt_const u (b,z))
  have d₂ := ((h₂.differentiableAt (by simp)).hasFDerivAt.comp (f := e) (b,z) he).clm_apply
    (hasFDerivAt_const u (b,z))
  have de := l.hasFDerivAt.comp (b,z) (d₁.prodMk d₂)
  change fderiv ℝ (l ∘ fun p => (((R i ∘ e) p) u,((θ i ∘ e) p) u)) (b,z) (v,0) = _
  rw [de.fderiv]
  simp [speed]

variable {L : Set ℂ} [CompactSpace L]

include h in
theorem single_chart (μ : Measure L) [IsFiniteMeasure μ] (n : ℕ)
    (hs : ∀ z ∈ L, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ a w ∧ a w ∈ (A.c i).target) :
    ∃ Y : (Fin m → ℂ) → PiLp 2 (fun _ : Index n => Lp ℂ 2 μ),
      ∀ t ∈ U, DifferentiableAt ℝ Y t ∧
        (∀ r, ∀ᵐ z : L ∂μ, Y t r z = spatial (dirs r)
          (fun w => l (R i (t,a w) u,θ i (t,a w) u)) z.val) ∧
        ∀ v r, ∀ᵐ z : L ∂μ, fderiv ℝ Y t v r z = spatial (dirs r)
          (fun w => l (variation (R i) t v (a w) u,variation (θ i) t v (a w) u)) z.val := by
  have hf : ∀ t ∈ U, ∀ z ∈ L, ∀ᶠ w in 𝓝 z,
      ContDiffAt ℝ ∞ (coefficient R θ i a u l) (t,w) := by
    intro t ht z hz
    filter_upwards [hs z hz] with w hw
    exact smooth_coeff h u l ht hw.1 hw.2
  obtain ⟨Y,hy⟩ := hasDeriv_square hf μ (@dirs n) h.op
  refine ⟨Y,fun t ht => ⟨(hy t ht).1,(hy t ht).2.1,?_⟩⟩
  intro v r
  filter_upwards [(hy t ht).2.2 v r] with z hz
  apply hz.trans
  have he : parameter (coefficient R θ i a u l) t v =ᶠ[𝓝 z.val]
      (fun w => l (variation (R i) t v (a w) u,variation (θ i) t v (a w) u)) := by
    filter_upwards [hs z.val z.property] with w hw
    exact parameter_coeff h u l ht hw.1 hw.2 v
  exact spatial_congr he _

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
