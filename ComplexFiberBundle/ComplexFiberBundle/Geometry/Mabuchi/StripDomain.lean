import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback

noncomputable section
open Filter Set Topology Metric
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000

variable {n : ℕ}

/-- Pairs of center and shift for the two translated points in a closed strip. -/
def stripDomain (z : Coord n) (r p : ℝ) :
    Set ((ℝ × Coord n) × (ℝ × Coord n)) :=
  {q | q.1.2 ∈ closedBall z (2*r) ∧ q.2.1 ∈ Icc (-1:ℝ) 1 ∧ ‖q.2.2‖ ≤ r ∧
    q.1.1 + q.2.1 ∈ Icc (0:ℝ) 1 ∧ q.1.1 - q.2.1 ∈ Icc (0:ℝ) 1 ∧
      (p = 1 → q.2.1 = 0)}

variable {z : Coord n} {r : ℝ} {x d : ℝ × Coord n}

theorem stripDomain_eventually (hz : dist x.2 z < 2*r) (hd : ‖d.2‖ < r)
    (hp : x.1 + d.1 ∈ Ioo (0:ℝ) 1) (hm : x.1 - d.1 ∈ Ioo (0:ℝ) 1) (p : ℝ) :
    ∀ᶠ q in 𝓝 (x,d), (p = 1 → q.2.1 = 0) → q ∈ stripDomain z r p := by
  have hu : ∀ᶠ q in 𝓝 (x,d), q.1.2 ∈ ball z (2*r) :=
    (continuousAt_fst.snd).eventually (isOpen_ball.mem_nhds hz)
  have hv : ∀ᶠ q in 𝓝 (x,d), ‖q.2.2‖ < r :=
    continuousAt_snd.snd.norm.eventually (gt_mem_nhds hd)
  have ha : ∀ᶠ q in 𝓝 (x,d), q.1.1 + q.2.1 ∈ Ioo (0:ℝ) 1 :=
    (continuousAt_fst.fst.add continuousAt_snd.fst).eventually (isOpen_Ioo.mem_nhds hp)
  have hb : ∀ᶠ q in 𝓝 (x,d), q.1.1 - q.2.1 ∈ Ioo (0:ℝ) 1 :=
    (continuousAt_fst.fst.sub continuousAt_snd.fst).eventually (isOpen_Ioo.mem_nhds hm)
  filter_upwards [hu,hv,ha,hb] with q h₁ h₂ h₃ h₄
  exact fun h => ⟨ball_subset_closedBall h₁,⟨by linarith [h₃.1,h₄.2],by linarith [h₃.2,h₄.1]⟩,
    h₂.le,Ioo_subset_Icc_self h₃,Ioo_subset_Icc_self h₄,h⟩

theorem stripDomain_time {p : ℝ} (hx : (x,d) ∈ stripDomain z r p) :
    x.1 ∈ Icc (0:ℝ) 1 := by
  rcases hx with ⟨_,_,_,⟨h₁,h₂⟩,⟨h₃,h₄⟩,_⟩
  dsimp only at *
  constructor <;> linarith

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
