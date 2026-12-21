import NonlinearBKNMorphism.Analysis.HarmonicMaps.InteriorGradient
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicTargetMap
import Mathlib.Tactic.Choose

/-! Riemannian coordinate data for the local compactness step of Li–Sheng,
Theorem 5.16. A moving orthonormal frame writes the inverse metric as a sum
of squares. The coordinate connection is specified by the Koszul formula.
The tension below is the library's trace of the covariant Hessian. -/

set_option maxHeartbeats 2700000

noncomputable section

open Set Metric
open NonlinearHodge.PaperGeometry.HarmonicReduction

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mean_dist {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {f : E → G} {K : ℝ} (hs : Convex ℝ S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ K) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    dist (f x) (f y) ≤ K * dist x y := by
  have h := hs.norm_image_sub_le_of_norm_fderiv_le hf hb hx hy
  simpa only [← dist_eq_norm, dist_comm y x, dist_comm (f y) (f x)] using h

def frameInner (co : E → ι → E →L[ℝ] ℝ) (x u v : E) : ℝ :=
  ∑ i, co x i u * co x i v

/-- Coordinate description of a Riemannian metric and its Levi-Civita connection.
The frame and dual coframe are inverse at each point of the chart. -/
structure MovingFrame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (U : Set E) where
  vec : E → ι → E
  co : E → ι → E →L[ℝ] ℝ
  expand : ∀ x ∈ U, ∀ v : E, (∑ i, co x i v • vec x i) = v
  dual : ∀ x ∈ U, ∀ i j, co x i (vec x j) = if i = j then 1 else 0
  vecDiff : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 1 (fun y => vec y i) x
  coDiff : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 1 (fun y => co y i) x
  conn : E → E →L[ℝ] E →L[ℝ] E
  connCont : ∀ x ∈ U, ContinuousAt conn x
  koszul : ∀ x ∈ U, ∀ u v w : E,
    2 * frameInner co x (conn x u v) w =
      fderiv ℝ (fun y => frameInner co y v w) x u +
      fderiv ℝ (fun y => frameInner co y u w) x v -
      fderiv ℝ (fun y => frameInner co y u v) x w

variable [DecidableEq ι] [DecidableEq κ] {U : Set E} {W : Set F}

def frameLength (A : MovingFrame E ι U) (x v : E) : ℝ :=
  Real.sqrt (∑ i, (A.co x i v) ^ 2)

def localTension (A : MovingFrame E ι U) (B : MovingFrame F κ W)
    (f : E → F) (x : E) : F :=
  tension (A.vec x) (fun i j => if i = j then 1 else 0)
    (fun u v => A.conn x u v) (fun u v => B.conn (f x) u v) f x

/-- The Hilbert–Schmidt differential norm plus the length of the tension. -/
def jetSize (A : MovingFrame E ι U) (B : MovingFrame F κ W)
    (f : E → F) (x : E) : ℝ :=
  Real.sqrt (∑ i, frameLength B (f x) (fderiv ℝ f x (A.vec x i)) ^ 2) +
    frameLength B (f x) (localTension A B f x)

private theorem bound_family {G : Type*} [NormedAddCommGroup G]
    {S : Set E} (hs : IsCompact S) (f : ι → E → G)
    (hc : ∀ i, ContinuousOn (f i) S) :
    ∃ C : ℝ, ∀ x ∈ S, ∀ i, ‖f i x‖ ≤ C := by
  choose c h using fun i => hs.exists_bound_of_continuousOn (hc i)
  refine ⟨∑ i, |c i|, ?_⟩
  intro x hx i
  exact (h i x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)))

private theorem frame_bounds (A : MovingFrame E ι U) {S : Set E}
    (hs : IsCompact S) (hu : S ⊆ U) :
    ∃ K : ℝ, 0 < K ∧
      (∀ x ∈ S, ∀ i, ‖A.vec x i‖ ≤ K) ∧
      (∀ x ∈ S, ∀ i, ‖A.co x i‖ ≤ K) ∧
      (∀ x ∈ S, ∀ i, ‖fderiv ℝ (fun y => A.vec y i) x‖ ≤ K) ∧
      (∀ x ∈ S, ‖A.conn x‖ ≤ K) := by
  obtain ⟨a, ha⟩ := bound_family hs (fun i x => A.vec x i)
    (fun i x hx => (A.vecDiff x (hu hx) i).continuousAt.continuousWithinAt)
  obtain ⟨b, hb⟩ := bound_family hs (fun i x => A.co x i)
    (fun i x hx => (A.coDiff x (hu hx) i).continuousAt.continuousWithinAt)
  obtain ⟨c, hc⟩ := bound_family hs (fun i x => fderiv ℝ (fun y => A.vec y i) x)
    (fun i x hx => ((A.vecDiff x (hu hx) i).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt)
  obtain ⟨d, hconn⟩ := bound_family hs (fun (_ : Unit) x => A.conn x)
    (fun _ x hx => (A.connCont x (hu hx)).continuousWithinAt)
  have hd (x : E) (hx : x ∈ S) : ‖A.conn x‖ ≤ d := hconn x hx ()
  refine ⟨max 1 (max a (max b (max c d))), zero_lt_one.trans_le (le_max_left _ _),
    ?_, ?_, ?_, ?_⟩
  · exact fun x hx i => (ha x hx i).trans
      (le_max_of_le_right (le_max_left _ _))
  · exact fun x hx i => (hb x hx i).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · exact fun x hx i => (hc x hx i).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  · exact fun x hx => (hd x hx).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

private theorem sum_bound {G : Type*} [NormedAddCommGroup G]
    {v : ι → G} {C : ℝ} (h : ∀ i, ‖v i‖ ≤ C) :
    ‖∑ i, v i‖ ≤ (Fintype.card ι : ℝ) * C := by
  calc
    _ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem entry_le (v : ι → ℝ) (i : ι) :
    |v i| ≤ Real.sqrt (∑ j, v j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem coordinate_bound (A : MovingFrame E ι U) {x u : E}
    (hx : x ∈ U) {K C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, ‖A.vec x i‖ ≤ K)
    (h : frameLength A x u ≤ C) : ‖u‖ ≤ (Fintype.card ι : ℝ) * (C * K) := by
  calc
    ‖u‖ = ‖∑ i, A.co x i u • A.vec x i‖ := by rw [A.expand x hx u]
    _ ≤ _ := by
      apply sum_bound
      intro i
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((entry_le (fun j => A.co x j u) i).trans h) (hv i)
        (norm_nonneg _) hC

private theorem bil_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] G →L[ℝ] G) {K H : ℝ} (hK : 0 ≤ K) (hL : ‖L‖ ≤ K)
    (v : G) (hv : ‖v‖ ≤ H) : ‖L v v‖ ≤ K * H * H := by
  have hH := (norm_nonneg _).trans hv
  have h₁ := (L.le_opNorm v).trans (mul_le_mul hL hv (norm_nonneg _) hK)
  exact ((L v).le_opNorm v).trans
    (mul_le_mul h₁ hv (norm_nonneg _) (mul_nonneg hK hH))

private theorem trace_identity (A : MovingFrame E ι U) (B : MovingFrame F κ W)
    (f : E → F) (x : E) :
    secondTrace (A.vec x) f x = localTension A B f x +
      ∑ i, (fderiv ℝ f x (A.conn x (A.vec x i) (A.vec x i)) -
        B.conn (f x) (fderiv ℝ f x (A.vec x i)) (fderiv ℝ f x (A.vec x i))) := by
  have h : localTension A B f x = ∑ i,
      covariantHessian (fun u v => A.conn x u v) (fun u v => B.conn (f x) u v)
        f x (A.vec x i) (A.vec x i) := by
    unfold localTension tension
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  rw [h, ← Finset.sum_add_distrib]
  unfold secondTrace
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [covariantHessian]
  abel

/-- Compact source and target coordinate sets give uniform bounds for the
ordinary coordinate differential and the principal part of the equation. -/
theorem metric_chart_bounds (A : MovingFrame E ι U) (B : MovingFrame F κ W)
    {S : Set E} {T : Set F} (hs : IsCompact S) (hconv : Convex ℝ S) (hu : S ⊆ U)
    (ht : IsCompact T) (hw : T ⊆ W) (C : ℝ) :
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ FrameBounds A.vec S K ∧
      ∀ (f : E → F) (x : E), x ∈ S → f x ∈ T → jetSize A B f x ≤ C →
        ‖fderiv ℝ f x‖ ≤ H ∧ ‖secondTrace (A.vec x) f x‖ ≤ H := by
  obtain ⟨K, hK, he, hco, hde, hconn⟩ := frame_bounds A hs hu
  obtain ⟨L, hL, htvec, _, _, htconn⟩ := frame_bounds B ht hw
  have hV : FrameBounds A.vec S K := by
    refine ⟨he, ?_, ?_⟩
    · intro x hx y hy i
      have h := mean_dist (f := fun z => A.vec z i) hconv
        (fun z hz => (A.vecDiff z (hu hz) i).differentiableAt (by norm_num))
        (fun z hz => hde z hz i) hx hy
      simpa only [dist_eq_norm] using h
    · intro x hx v
      refine ⟨fun i => A.co x i v, A.expand x (hu hx) v, ?_⟩
      intro i
      rw [← Real.norm_eq_abs]
      exact ((A.co x i).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hco x hx i) (norm_nonneg _))
  let c := max C 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  let H := (Fintype.card κ : ℝ) * (c * L)
  let J := (Fintype.card ι : ℝ) * (K * H)
  let P := J * (K * K * K) + L * H * H
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine ⟨K, 1 + J + (H + (Fintype.card ι : ℝ) * P), hK, by positivity, hV, ?_⟩
  intro f x hx hfx hsize
  let D := fderiv ℝ f x
  have hsize' : jetSize A B f x ≤ c := hsize.trans (le_max_left _ _)
  have hτ : frameLength B (f x) (localTension A B f x) ≤ c :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hsize'
  have hroot : Real.sqrt (∑ i, frameLength B (f x) (D (A.vec x i)) ^ 2) ≤ c :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hsize'
  have hτ' : ‖localTension A B f x‖ ≤ H :=
    coordinate_bound B (hw hfx) hc.le (htvec _ hfx) hτ
  have hd (i : ι) : ‖D (A.vec x i)‖ ≤ H := by
    apply coordinate_bound B (hw hfx) hc.le (htvec _ hfx)
    exact (le_abs_self _).trans ((entry_le
      (fun j => frameLength B (f x) (D (A.vec x j))) i).trans hroot)
  have hD : ‖D‖ ≤ J := by
    apply ContinuousLinearMap.opNorm_le_bound _ hJ
    intro v
    have hex : (∑ i, A.co x i v • D (A.vec x i)) = D v := by
      have h := congrArg D (A.expand x (hu hx) v)
      simpa only [map_sum, map_smul] using h
    calc
      ‖D v‖ = ‖∑ i, A.co x i v • D (A.vec x i)‖ := by rw [hex]
      _ ≤ (Fintype.card ι : ℝ) * ((K * ‖v‖) * H) := by
        apply sum_bound
        intro i
        rw [norm_smul]
        have ht' := ((A.co x i).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hco x hx i) (norm_nonneg _))
        exact mul_le_mul ht' (hd i) (norm_nonneg _) (by positivity)
      _ = J * ‖v‖ := by dsimp only [J]; ring
  have hrest (i : ι) : ‖D (A.conn x (A.vec x i) (A.vec x i)) -
      B.conn (f x) (D (A.vec x i)) (D (A.vec x i))‖ ≤ P := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (D.le_opNorm _).trans (mul_le_mul hD
        (bil_bound _ hK.le (hconn x hx) _ (he x hx i)) (norm_nonneg _) hJ)
    · exact bil_bound _ hL.le (htconn _ hfx) _ (hd i)
  constructor
  · exact hD.trans (by linarith [show 0 ≤ (Fintype.card ι : ℝ) * P by positivity])
  rw [trace_identity A B f x]
  exact (norm_add_le _ _).trans ((add_le_add hτ' (sum_bound hrest)).trans
    (by linarith))

end ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

end