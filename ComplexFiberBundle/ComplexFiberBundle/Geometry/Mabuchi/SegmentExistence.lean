import ComplexFiberBundle.Geometry.Mabuchi.OrbitVolumeRatio
import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential
import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import ComplexFiberBundle.Geometry.Mabuchi.GlobalScalarCurvature

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection OrbitMinimum

namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- A smooth perturbed geodesic with prescribed endpoint metrics and potentials.
The differential equation is required only on the open segment. -/
structure DeltaPath (Ω P Q : Forms n Y) (p q : Y → ℝ) (δ : ℝ)
    (U : ℝ → Y → ℝ) (ρ : ℝ → Forms n Y) : Prop where
  hU : SmoothAlong (n := n) univ U
  hρ : ∀ t, Kahler (ρ t)
  hr : Aubin.Regular ρ
  he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
    ρ t c z a b = Ω c z a b + ddc (U t) c z a b
  h0 : U 0 = p
  h1 : U 1 = q
  hP : ρ 0 = P
  hQ : ρ 1 = Q
  hδ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y,
    (timePotential (timePotential U) t y -
      (1/2 : ℝ) * gradientAction (ρ t) (timePotential U t) (timePotential U t) y) *
        volumeRatio Ω (ρ t) y = δ

/-- Positive perturbations of arbitrarily small size suffice. -/
def DeltaPathsExist (Ω : Forms n Y) : Prop :=
  ∀ (P Q : Forms n Y) (p q : Y → ℝ),
    RepresentsForm Ω P p → RepresentsForm Ω Q q → ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ℝ) (U : ℝ → Y → ℝ) (ρ : ℝ → Forms n Y),
        0 < δ ∧ δ < ε ∧ DeltaPath Ω P Q p q δ U ρ

/-- The endpoint error constant may depend on the prescribed endpoints.
It is uniform over positive perturbations and over all solutions. -/
def DeltaIntegralOrder (Ω : Forms n Y) (r : ℝ) : Prop :=
  ∀ (P Q : Forms n Y) (p q : Y → ℝ),
    RepresentsForm Ω P p → RepresentsForm Ω Q q →
      ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ) (U : ℝ → Y → ℝ) (ρ : ℝ → Forms n Y),
        0 < δ → DeltaPath Ω P Q p q δ U ρ →
          ((∫ y, (r - globalScalar P y) * timePotential U 0 y ∂kahlerVolume P) ≤
            (∫ y, (r - globalScalar Q y) * timePotential U 1 y ∂kahlerVolume Q) + K * δ) ∧
          ((∫ y, timePotential U 1 y ∂kahlerVolume Q) ≤
            (∫ y, timePotential U 0 y ∂kahlerVolume P) + K * δ)


private theorem cutoff_time {s : Set ℝ} (ho : IsOpen s) (hs : Icc (0 : ℝ) 1 ⊆ s) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, τ t ∈ s) ∧ ∀ t ∈ Icc (0 : ℝ) 1, τ =ᶠ[𝓝 t] id := by
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp
    (ho.mem_nhds (hs (left_mem_Icc.mpr zero_le_one)))
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp
    (ho.mem_nhds (hs (right_mem_Icc.mpr zero_le_one)))
  let ε := min a b
  have hε : 0 < ε := lt_min ha hb
  let m := (1 / 2 : ℝ)
  let χ : ContDiffBump m :=
    ⟨m + ε / 2, m + ε, by unfold m; positivity, by linarith⟩
  let τ := fun t => m + χ t * (t - m)
  have hmem (t : ℝ) (ht : |t - m| < m + ε) : t ∈ s := by
    obtain ⟨hl,hr⟩ := abs_lt.mp ht
    unfold m at hl hr
    by_cases ht0 : 0 ≤ t
    · by_cases ht1 : t ≤ 1
      · exact hs ⟨ht0,ht1⟩
      · apply hb'
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        have he : ε ≤ b := min_le_right a b
        constructor <;> linarith
    · apply ha'
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      have he : ε ≤ a := min_le_left a b
      constructor <;> linarith
  refine ⟨τ,contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro t
    by_cases ht : χ t = 0
    · simpa only [τ,ht,zero_mul,add_zero] using hs (show m ∈ Icc (0 : ℝ) 1 by
        unfold m; constructor <;> norm_num)
    · have hh : t ∈ Function.support (χ : ℝ → ℝ) := ht
      rw [χ.support_eq,Metric.mem_ball,Real.dist_eq] at hh
      apply hmem
      simp only [τ,add_sub_cancel_left,abs_mul,abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt hh
  · intro t ht
    have h : t ∈ Metric.ball m χ.rIn := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      change -(m + ε / 2) < t - m ∧ t - m < m + ε / 2
      unfold m
      constructor <;> linarith [ht.1,ht.2]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball h] with w hw
    change χ w = 1 at hw
    simp [τ,hw]

private theorem time_eq {Z : Type} {U V : ℝ → Z → ℝ} {t : ℝ} (he : U =ᶠ[𝓝 t] V) :
    timePotential U t = timePotential V t := by
  funext y
  exact (show (fun s => U s y) =ᶠ[𝓝 t] fun s => V s y from
    he.mono fun _ hs => congrFun hs y).deriv_eq

/-- Smoothness of the family and positivity of the forms are needed only
on an open time neighborhood of the closed segment. A smooth change of
time extends both families without changing any germ on the segment. -/
theorem extend_delta_path {Ω P Q : Forms n Y} {p q : Y → ℝ} {δ : ℝ}
    {U : ℝ → Y → ℝ} {ρ : ℝ → Forms n Y} {s : Set ℝ} (ho : IsOpen s)
    (hs : Icc (0 : ℝ) 1 ⊆ s) (hU : SmoothAlong (n := n) s U)
    (hρ : ∀ t ∈ s, Kahler (ρ t))
    (hr : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord n => ρ p.1 c p.2) (s ×ˢ c.dom))
    (he : ∀ t ∈ s, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (h0 : U 0 = p) (h1 : U 1 = q) (hP : ρ 0 = P) (hQ : ρ 1 = Q)
    (hδ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y,
      (timePotential (timePotential U) t y -
        (1/2 : ℝ) * gradientAction (ρ t) (timePotential U t) (timePotential U t) y) *
          volumeRatio Ω (ρ t) y = δ) :
    ∃ V σ, DeltaPath Ω P Q p q δ V σ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, V =ᶠ[𝓝 t] U ∧ σ =ᶠ[𝓝 t] ρ := by
  obtain ⟨τ,hτ,hmem,heq⟩ := cutoff_time ho hs
  have e0 : τ 0 = 0 := (heq 0 (left_mem_Icc.mpr zero_le_one)).self_of_nhds
  have e1 : τ 1 = 1 := (heq 1 (right_mem_Icc.mpr zero_le_one)).self_of_nhds
  let F := fun x : ℝ × Coord n => (τ x.1,x.2)
  have hF : ContDiff ℝ ∞ F := (hτ.comp contDiff_fst).prodMk contDiff_snd
  have hm (c : Patch n Y) : MapsTo F (univ ×ˢ c.dom) (s ×ˢ c.dom) :=
    fun x hx => ⟨hmem x.1,hx.2⟩
  refine ⟨U ∘ τ,ρ ∘ τ,?_,fun t ht => ⟨(heq t ht).mono fun _ h => congrArg U h,
    (heq t ht).mono fun _ h => congrArg ρ h⟩⟩
  refine ⟨fun c => (hU c).comp hF.contDiffOn (hm c),
    fun t => hρ _ (hmem t),fun c => (hr c).comp hF.contDiffOn (hm c),
    fun t => he _ (hmem t),?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,e0] using h0
  · simpa only [Function.comp_apply,e1] using h1
  · simpa only [Function.comp_apply,e0] using hP
  · simpa only [Function.comp_apply,e1] using hQ
  intro t ht y
  have ht' := heq t (Ioo_subset_Icc_self ht)
  have et : τ t = t := ht'.self_of_nhds
  have hu : U ∘ τ =ᶠ[𝓝 t] U := ht'.mono fun _ ha => congrArg U ha
  have hu' : timePotential (U ∘ τ) =ᶠ[𝓝 t] timePotential U :=
    hu.eventuallyEq_nhds.mono fun _ hz => time_eq hz
  rw [time_eq hu',time_eq hu,show (ρ ∘ τ) t = ρ t from congrArg ρ et]
  exact hδ t ht y

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
