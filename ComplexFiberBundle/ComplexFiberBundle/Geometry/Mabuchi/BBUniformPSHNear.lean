import ComplexFiberBundle.Geometry.Mabuchi.BBUniformPSH
import ComplexFiberBundle.Geometry.Mabuchi.StripQuadratic

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {ψ : Y → ℝ}

/-- With smooth approximants at all real times, the local weights are
smooth and plurisubharmonic on a neighborhood of the closed strip,
including points beyond both time ends. -/
theorem uniform_psh_near {U : ℝ → Y → ℝ} {V : ℕ → ℝ → Y → ℝ}
    (hall : ∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (V j)) p)
    (hs : StripApproximation Ω U V) (c : Patch n Y) (K : Set (Coord n))
    (hK : IsCompact K) (hsub : K ⊆ c.dom) (hψ : SmoothPotential (n:=n) ψ)
    (hcurv : ∀ x ∈ K, curv (ψ ∘ c.param) x = Ω c x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : StripPoint n → ℝ, (∀ p ∈ Icc (0:ℝ) 1 ×ˢ K,
      |H p - (localPath c U p + ψ (c.param p.2))| ≤ ε) ∧
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, ∀ᶠ q in 𝓝 p,
        ContDiffAt ℝ ∞ H q ∧ ∀ a b w, 0 ≤ mixedValue 0 H q a b w := by
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (hs.compact c K hK hsub).value ε hε).exists
  let H := fun q : StripPoint n => localPath c (V j) q + (ψ ∘ c.param) q.2
  have smooth (p : StripPoint n) (hz : p.2 ∈ c.dom) : ContDiffAt ℝ ∞ H p :=
    (hall j c p hz).add (((hψ.2 c).contDiffAt (c.openDom.mem_nhds hz)).comp p
      (f:=Prod.snd) contDiffAt_snd)
  refine ⟨H,?_,?_⟩
  · intro p hp
    have he := hj p hp
    rw [dist_comm,Real.dist_eq] at he
    simpa only [H,Function.comp_apply,add_sub_add_right_eq_sub] using he.le
  intro p hp
  have hz := hsub hp.2
  have hh : ContinuousAt (fderiv ℝ (fderiv ℝ H)) p :=
    (((smooth p hz).fderiv_right (m:=∞) (by simp)).fderiv_right
      (m:=∞) (by simp)).continuousAt
  have hl : ContinuousAt (fun _ : StripPoint n => (0 : Bilinear n)) p := continuousAt_const
  have hpos := strict_mixed_near hl hh (by
    intro a b w hne
    change 0 < mixedValue 0 H p a b w
    unfold H
    rw [mixedValue_potential (hall j c p hz) ((hψ.2 c).contDiffAt (c.openDom.mem_nhds hz))]
    unfold mixedValue
    rw [hcurv p.2 hp.2]
    exact hs.strict j c p ⟨hp.1,hz⟩ a b w hne)
  filter_upwards [hpos,continuousAt_snd.tendsto (c.openDom.mem_nhds hz)] with q hq hz'
  refine ⟨smooth q hz',?_⟩
  intro a b w
  by_cases hne : a ≠ 0 ∨ b ≠ 0 ∨ w ≠ 0
  · exact (hq a b w hne).le
  push Not at hne
  obtain ⟨rfl,rfl,rfl⟩ := hne
  simp [mixedValue,show ((0:ℝ),(0:Coord n)) = 0 from rfl]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
