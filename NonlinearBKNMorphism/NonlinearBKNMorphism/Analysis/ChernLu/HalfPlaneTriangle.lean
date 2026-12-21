import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Area of a geodesic triangle in the upper half-plane

One side is vertical and the other two are semicircles centred on
the real axis. The angle of the tangent to a semicircle at x is
−arcsin ((x−c)/r). Integrating the hyperbolic area density in vertical
slices gives the angle defect of the triangle.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HalfPlane

open Real Set MeasureTheory
open scoped Interval

structure Arc where
  centre : ℝ
  radius : ℝ
  pos : 0 < radius

namespace Arc

variable (C : Arc)

def abscissa (x : ℝ) : ℝ := (x - C.centre) / C.radius

def height (x : ℝ) : ℝ := C.radius * √(1 - (C.abscissa x) ^ 2)

def turn (x : ℝ) : ℝ := arcsin (C.abscissa x)

theorem height_cont : Continuous C.height := by
  unfold height abscissa
  fun_prop

theorem height_pos {x : ℝ} (h : |C.abscissa x| < 1) : 0 < C.height x := by
  refine mul_pos C.pos (Real.sqrt_pos_of_pos ?_)
  have ha := abs_lt.mp h
  nlinarith

theorem height_le (x : ℝ) : C.height x ≤ C.radius := by
  have he : √(1 - C.abscissa x ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one,by nlinarith [sq_nonneg (C.abscissa x)]⟩
  exact mul_le_of_le_one_right C.pos.le he

theorem turn_deriv {x : ℝ} (h : |C.abscissa x| < 1) :
    HasDerivAt C.turn (C.height x)⁻¹ x := by
  have ha := abs_lt.mp h
  have hd : HasDerivAt C.abscissa (1 / C.radius) x :=
    ((hasDerivAt_id' x).sub_const _).div_const _
  have he := (Real.hasDerivAt_arcsin ha.1.ne' ha.2.ne).comp x hd
  rw [height,mul_inv_rev,← one_div,← one_div C.radius]
  exact he

end Arc

structure Triangle where
  a : ℝ
  b : ℝ
  ab : a < b
  lower : Arc
  upper : Arc
  lo : ∀ x ∈ Icc a b, |lower.abscissa x| < 1
  hi : ∀ x ∈ Icc a b, |upper.abscissa x| < 1
  left : ∀ x ∈ Ico a b, lower.height x < upper.height x
  meet : lower.height b = upper.height b

namespace Triangle

variable (T : Triangle)

def angle : Fin 3 → ℝ :=
  ![π / 2 + T.lower.turn T.a, π / 2 - T.upper.turn T.a,
    T.upper.turn T.b - T.lower.turn T.b]

def closed : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc T.a T.b ∧ p.2 ∈ Icc (T.lower.height p.1) (T.upper.height p.1)}

def inside : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo T.a T.b ∧ p.2 ∈ Ioo (T.lower.height p.1) (T.upper.height p.1)}

theorem open_inside : IsOpen T.inside :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (T.lower.height_cont.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (T.upper.height_cont.comp continuous_fst)))

theorem compact_closed : IsCompact T.closed := by
  refine (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := T.upper.radius))).of_isClosed_subset
    (s := Icc T.a T.b ×ˢ Icc (0 : ℝ) T.upper.radius) ?_ ?_
  · exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (T.lower.height_cont.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (T.upper.height_cont.comp continuous_fst)))
  · intro z hz
    exact ⟨hz.1, (T.lower.height_pos (T.lo _ hz.1)).le.trans hz.2.1,
      hz.2.2.trans (T.upper.height_le _)⟩

theorem subset_closed : T.inside ⊆ T.closed :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

theorem height_pos {p : ℝ × ℝ} (hp : p ∈ T.closed) : 0 < p.2 :=
  (T.lower.height_pos (T.lo _ hp.1)).trans_le hp.2.1

def density (p : ℝ × ℝ) := (p.2 ^ 2)⁻¹

theorem integrable : IntegrableOn density T.inside (volume.prod volume) := by
  have hd : ContinuousOn density T.closed :=
    (continuous_snd.continuousOn.pow 2).inv₀
      (fun _ h => pow_ne_zero _ (T.height_pos h).ne')
  exact (hd.integrableOn_compact T.compact_closed).mono_set T.subset_closed

private theorem vertical {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    (∫ t in Ioo x y, (t ^ 2)⁻¹) = x⁻¹ - y⁻¹ := by
  have hd : ∀ z ∈ [[x,y]], HasDerivAt (fun t : ℝ => -t⁻¹) ((z ^ 2)⁻¹) z := by
    rw [uIcc_of_le hy.le]
    intro z hz
    have h := hx.trans_le hz.1
    have he := (hasDerivAt_inv h.ne').neg
    rw [neg_neg] at he
    exact he
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy.le]
    exact (continuousOn_id.pow 2).inv₀ (fun z hz => pow_ne_zero _ (hx.trans_le hz.1).ne')

private theorem slice (x : ℝ) :
    (∫ t, T.inside.indicator density (x,t)) = (Ioo T.a T.b).indicator
      (fun x => (T.lower.height x)⁻¹ - (T.upper.height x)⁻¹) x := by
  by_cases hx : x ∈ Ioo T.a T.b
  · rw [indicator_of_mem hx]
    have he : (fun t => T.inside.indicator density (x,t)) =
        (Ioo (T.lower.height x) (T.upper.height x)).indicator (fun t => (t ^ 2)⁻¹) := by
      funext t
      simp [indicator,inside,hx.1,hx.2,density]
    rw [he,integral_indicator measurableSet_Ioo]
    exact vertical (T.lower.height_pos (T.lo _ (Ioo_subset_Icc_self hx)))
      (T.left _ ⟨hx.1.le,hx.2⟩)
  · have hne : ¬ (T.a < x ∧ x < T.b) := hx
    simp [indicator,inside,hne]

theorem area :
    (∫ p in T.inside, density p ∂volume.prod volume) = π - ∑ i, T.angle i := by
  rw [← integral_indicator T.open_inside.measurableSet,integral_prod _
    ((integrable_indicator_iff T.open_inside.measurableSet).mpr T.integrable)]
  simp_rw [T.slice]
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le T.ab.le]
  have hd : ∀ x ∈ [[T.a,T.b]], HasDerivAt (fun z => T.lower.turn z - T.upper.turn z)
      ((T.lower.height x)⁻¹ - (T.upper.height x)⁻¹) x := by
    rw [uIcc_of_le T.ab.le]
    intro x hx
    exact (T.lower.turn_deriv (T.lo _ hx)).sub (T.upper.turn_deriv (T.hi _ hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · rw [Fin.sum_univ_three]
    change _ = π - (π / 2 + T.lower.turn T.a + (π / 2 - T.upper.turn T.a) +
      (T.upper.turn T.b - T.lower.turn T.b))
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le T.ab.le]
    exact (T.lower.height_cont.continuousOn.inv₀
      (fun x hx => (T.lower.height_pos (T.lo x hx)).ne')).sub
      (T.upper.height_cont.continuousOn.inv₀
        (fun x hx => (T.upper.height_pos (T.hi x hx)).ne'))

end Triangle
end NonlinearBKNMorphism.ChernLu.Normal.HalfPlane
