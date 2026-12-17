import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofData
import ComplexFiberBundle.Geometry.Mabuchi.RoofPlaneTest

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f : E → ℝ} {x z h k : E} {r C K : ℝ}

namespace PlaneTest

theorem plane_norm (hk : ‖k‖ = ‖h‖) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 2) :
    ‖s • h + t • k‖ ≤ 3*‖h‖ := by
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul,norm_smul,hk,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg h),
    mul_le_mul_of_nonneg_right ht (norm_nonneg h)]

theorem plane_mem (hr : 0 < r) (hz : z ∈ ball x (3*r)) (hh : ‖h‖ < r/16)
    (hk : ‖k‖ = ‖h‖) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 2) :
    z+s • h+t • k ∈ closedBall x (7*r/2) ∧ z+s • h+t • k ∈ ball x (4*r) := by
  rw [add_assoc,mem_closedBall,mem_ball,dist_eq_norm,add_sub_right_comm]
  rw [mem_ball,dist_eq_norm] at hz
  have h₁ := (norm_add_le (z-x) _).trans (add_le_add_right (plane_norm hk hs ht) _)
  constructor <;> linarith

def line (f : E → ℝ) (z h k : E) (s t : ℝ) := f (z+s • h+t • k)

theorem line_continuous (hr : 0 < r) (hf : Candidate A H x r f)
    (hz : z ∈ ball x (3*r)) (hh : ‖h‖ < r/16) (hk : ‖k‖ = ‖h‖) :
    ContinuousOn (fun p : ℝ × ℝ => line f z h k p.1 p.2) box := by
  refine hf.smooth.continuousOn.comp
    (f := fun p : ℝ × ℝ => z+p.1 • h+p.2 • k) (by fun_prop) ?_
  exact fun _ hp => (plane_mem hr hz hh hk (abs_le.mpr hp.1) (abs_le.mpr hp.2)).2

theorem line_above (hr : 0 < r) (hf : Candidate A H x r f)
    (hA : ∀ y ∈ closedBall x (7*r/2), ‖A y‖ ≤ K)
    (hz : z ∈ ball x (3*r)) (hn : h ≠ 0) (hh : ‖h‖ < r/16)
    (hk : k = Complex.I • h ∨ k = -(Complex.I • h))
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 2) :
    Above (line f z h k) s t (-2*K*‖h‖^2) := by
  let y := z+s • h+t • k
  have hkn : ‖k‖ = ‖h‖ := by rcases hk with rfl|rfl <;> simp [norm_smul]
  have hym : y ∈ closedBall x (7*r/2) ∧ y ∈ ball x (4*r) := plane_mem hr hz hh hkn hs ht
  have hd := hf.smooth.contDiffAt (isOpen_ball.mem_nhds hym.2)
  have hx : (fun u => line f z h k (s+u) t) = (fun u : ℝ => f (y+u • h)) := by
    funext u
    unfold line y
    rw [add_smul]
    congr 1
    abel
  have hy : (fun u => line f z h k s (t+u)) = (fun u : ℝ => f (y+u • k)) := by
    funext u
    simp only [line,y,add_smul,add_assoc]
  unfold Above
  rw [hx,hy]
  refine ⟨_,_,second_line hd h,second_line hd k,?_⟩
  have ha : A y h (Complex.I • h) ≤ K * ‖h‖ ^ 2 := by
    have hl := (A y h).le_opNorm (Complex.I • h)
    have hm := ((A y).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hA y hym.1) (norm_nonneg h))
    rw [norm_smul,Complex.norm_I,one_mul,Real.norm_eq_abs] at hl
    rw [sq,← mul_assoc]
    exact le_trans (le_trans (le_abs_self _) hl) (mul_le_mul_of_nonneg_right hm (norm_nonneg h))
  have he : fderiv ℝ (fderiv ℝ f) y k k =
      fderiv ℝ (fderiv ℝ f) y (Complex.I • h) (Complex.I • h) := by
    rcases hk with rfl|rfl <;> simp
  rw [he]
  linarith only [hf.strict y hym.2 h hn,ha]

/-- A sum over the four reflections in the coordinate axes, tilted by a
quadratic saddle which is negative on the two long sides. -/
def reflected (f : E → ℝ) (z h k : E) (B s t : ℝ) :=
  (line f z h k s t + line f z h (-k) s t) +
    (line f z (-h) k s t + line f z (-h) (-k) s t) + (2*B)*s^2 + (-B)*t^2

theorem reflected_max (hr : 0 < r) (hf : Candidate A H x r f)
    (hA : ∀ y ∈ closedBall x (7*r/2), ‖A y‖ ≤ K)
    (hz : z ∈ ball x (3*r)) (hn : h ≠ 0) (hh : ‖h‖ < r/16)
    (hk : k = Complex.I • h) {B M : ℝ} (hB : 4*K*‖h‖^2 ≤ B)
    (hb : ∀ s t, |s| ≤ 1 → |t| ≤ 2 → (|s| = 1 ∨ |t| = 2) →
      reflected f z h k B s t ≤ M) : 4 * f z ≤ M := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => reflected f z h k B p.1 p.2) box := by
    have hh' : ‖-h‖ < r/16 := by simpa using hh
    have h1 := line_continuous (k := k) hr hf hz hh (by simp [hk,norm_smul])
    have h2 := line_continuous (k := -k) hr hf hz hh (by simp [hk,norm_smul])
    have h3 := line_continuous (k := k) hr hf hz hh' (by simp [hk,norm_smul])
    have h4 := line_continuous (k := -k) hr hf hz hh' (by simp [hk,norm_smul])
    exact (((h1.add h2).add (h3.add h4)).add (by fun_prop)).add (by fun_prop)
  suffices reflected f z h k B 0 0 ≤ M by
    simp only [reflected,line,zero_smul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at this
    linarith
  refine maximum (F := reflected f z h k B) hc ?_ M hb
  intro s t hs ht
  have hh' : ‖-h‖ < r/16 := by simpa using hh
  have h1 := line_above hr hf hA hz hn hh (.inl hk) hs.le ht.le
  have h2 := line_above (k := -k) hr hf hA hz hn hh (.inr (by rw [hk])) hs.le ht.le
  have h3 := line_above (k := k) hr hf hA hz (neg_ne_zero.mpr hn) hh'
    (.inr (by simp [hk])) hs.le ht.le
  have h4 := line_above (k := -k) hr hf hA hz (neg_ne_zero.mpr hn) hh'
    (.inl (by simp [hk])) hs.le ht.le
  refine ⟨_,?_,((h1.add h2).add (h3.add h4)).tilt (2*B) (-B)⟩
  rw [norm_neg]
  linarith only [hB]

end PlaneTest
end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
