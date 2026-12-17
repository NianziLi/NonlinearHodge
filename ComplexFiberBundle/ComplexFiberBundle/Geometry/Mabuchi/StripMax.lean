import ComplexFiberBundle.Geometry.Mabuchi.RegularizedHessian
import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

theorem Mixed.smoothMax {c : Patch n Y} {p : ℝ × Coord n}
    {a b : ℝ × Coord n → ℝ} (ha : Mixed Ω c a p) (hb : Mixed Ω c b p)
    (hsa : ContDiffAt ℝ ∞ a p) (hsb : ContDiffAt ℝ ∞ b p)
    {ε : ℝ} (he : 0 < ε) :
    Mixed Ω c (fun q => WeakGeodesic.smoothMax ε (a q) (b q)) p := by
  intro r s w
  have ht := chi_deriv_mem ε (b p - a p)
  have hn (q : ℝ × Coord n) := mul_nonneg (chi_second_nonneg he (b p - a p))
    (sq_nonneg (fderiv ℝ (fun x => b x - a x) p q))
  rw [smoothMax_hessian ε hsa hsb (r,w), smoothMax_hessian ε hsa hsb (s,Complex.I • w)]
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (ha r s w),mul_nonneg ht.1 (hb r s w),
    hn (r,w),hn (s,Complex.I • w)]

theorem Mixed.sub_const {c : Patch n Y} {p : ℝ × Coord n} {a : ℝ × Coord n → ℝ}
    (ha : Mixed Ω c a p) (hs : ContDiffAt ℝ ∞ a p) (r : ℝ) :
    Mixed Ω c (fun q => a q - r) p := by
  have h : fderiv ℝ (fderiv ℝ (fun q => a q - r)) p = fderiv ℝ (fderiv ℝ a) p := by
    simpa only [zero_apply,zero_add,sub_eq_add_neg] using
      affine_hess a hs (0 : ℝ × Coord n →L[ℝ] ℝ) (-r)
  intro x y w
  rw [h]
  exact ha x y w

theorem convexOn_smoothMax {A B : ℝ → ℝ} {s : Set ℝ}
    (ha : ConvexOn ℝ s A) (hb : ConvexOn ℝ s B) {ε : ℝ} (he : 0 < ε) :
    ConvexOn ℝ s (fun t => smoothMax ε (A t) (B t)) := by
  refine ⟨ha.1,?_⟩
  intro x hx y hy r t hr ht h
  apply (smoothMax_mono he (ha.2 hx hy hr ht h) (hb.2 hx hy hr ht h)).trans
  have hk := (chi_convex he).2 (mem_univ (B x - A x)) (mem_univ (B y - A y)) hr ht h
  simp only [smul_eq_mul,smoothMax] at hk ⊢
  rw [show r * B x + t * B y - (r * A x + t * A y) =
    r * (B x - A x) + t * (B y - A y) by ring]
  linarith only [hk]

variable {a b : ℝ → Y → ℝ} {ε : ℝ}

/-- Inserting the left branch costs at most ε on that branch and
preserves every lower bound already enjoyed by the right branch. -/
theorem subgeodesic_max (ha : Subgeodesic Ω u v a) (hb : Subgeodesic Ω u v b)
    (he : 0 < ε) : Subgeodesic Ω u v (fun t y => smoothMax ε (a t y - ε) (b t y)) := by
  have hu (t : ℝ) (y : Y) : smoothMax ε (a t y - ε) (b t y) ≤ max (a t y) (b t y) := by
    simpa only [sub_add_cancel] using smoothMax_le he (a t y - ε) (b t y)
  refine ⟨fun y => (hu _ _).trans (max_le (ha.start y) (hb.start y)),
    fun y => (hu _ _).trans (max_le (ha.finish y) (hb.finish y)),?_,?_,?_⟩
  · intro y
    have h : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => a t y - ε) := by
      refine ⟨(ha.convex y).1,?_⟩
      intro x hx z hz r s hr hs hr'
      have h₁ := (ha.convex y).2 hx hz hr hs hr'
      simp only [smul_eq_mul] at h₁ ⊢
      linarith only [h₁,congrArg (fun p => p * ε) hr']
    exact convexOn_smoothMax h (hb.convex y) he
  · intro c p hp
    have ho := (isOpen_Ioo.prod c.openDom).mem_nhds hp
    exact (smoothMax_contDiffAt ε (((ha.smooth c).contDiffAt ho).sub contDiffAt_const)
      ((hb.smooth c).contDiffAt ho)).contDiffWithinAt
  · intro c p hp
    have ho := (isOpen_Ioo.prod c.openDom).mem_nhds hp
    have hsa := (ha.smooth c).contDiffAt ho
    exact ((ha.mixed c p hp).sub_const hsa ε).smoothMax (hb.mixed c p hp)
      (hsa.sub contDiffAt_const) ((hb.smooth c).contDiffAt ho) he

theorem subgeodesic_max_exists (ha : Subgeodesic Ω u v a) (hb : Subgeodesic Ω u v b)
    (he : 0 < ε) : ∃ d, Subgeodesic Ω u v d ∧
      ∀ t y, max (a t y) (b t y) - ε ≤ d t y ∧ d t y ≤ max (a t y) (b t y) := by
  refine ⟨_,subgeodesic_max ha hb he,?_⟩
  intro t y
  refine ⟨?_,by simpa only [sub_add_cancel] using smoothMax_le he (a t y - ε) (b t y)⟩
  apply le_trans _ (smoothMax_bound he (a t y - ε) (b t y)).1
  rw [sub_le_iff_le_add]
  exact max_le (sub_le_iff_le_add.mp (le_max_left _ _))
    ((le_max_right _ _).trans (le_add_of_nonneg_right he.le))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
