import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedAtlas
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedPeriods

/-!
# Changes of homogeneous frame on a ruled surface

A nonsingular two-by-two matrix parametrizes an entire affine piece.
In the target coordinate which is finite at the image we divide by
the corresponding nonvanishing row. The inverse matrix supplies the
local inverse, including across poles in the other coordinate.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

structure Frame where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  regular : a*d-b*c ≠ 0

namespace Frame

variable (M : Frame)

def num (w : ℂ) := M.a*w + M.b
def den (w : ℂ) := M.c*w + M.d
def swap : Frame := ⟨M.c,M.d,M.a,M.b,by
  rw [mul_comm M.c,mul_comm M.d,← neg_sub]
  exact neg_ne_zero.mpr M.regular⟩

def adj : Frame := ⟨M.d,-M.b,-M.c,M.a,by
  rw [mul_comm M.d,neg_mul_neg]
  exact M.regular⟩

theorem nonzero (w : ℂ) : M.num w ≠ 0 ∨ M.den w ≠ 0 := by
  by_contra! h
  exact M.regular (calc
    _ = M.a*M.den w - M.c*M.num w := by unfold den num; ring
    _ = 0 := by rw [h.1,h.2,mul_zero,mul_zero,sub_self])

theorem injective {v w : ℂ} (h : M.num v * M.den w = M.num w * M.den v) :
    v = w := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (M.a*M.d-M.b*M.c)*(v-w) = 0 from ?_)).resolve_left M.regular
  calc
    _ = M.num v * M.den w - M.num w * M.den v := by unfold den num; ring
    _ = 0 := sub_eq_zero.mpr h

def action (x : Coord 2) : Twisted u := raw u (x 0) (M.num (x 1)) (M.den (x 1))

theorem inj_sheet (a : ℂ) :
    InjOn (M.action u) (chart u false a).target := by
  intro x hx y hy h
  have hp : Square.π (x 0) = Square.π (y 0) :=
    congrArg (fun z => (product u z).1) h
  have h₀ : x 0 = y 0 := by
    rw [← Square.chart_symm a] at hp
    exact (Square.chart a).symm.injOn hx hy hp
  unfold action at h
  rw [h₀] at h
  funext k
  fin_cases k
  · exact h₀
  · exact M.injective (raw_cross u h)

def frac (x : Coord 2) : Coord 2 := ![x 0,M.num (x 1)/M.den (x 1)]

theorem frac_hol (x : Coord 2) (h : M.den (x 1) ≠ 0) : DifferentiableAt ℂ M.frac x := by
  apply differentiableAt_pi.mpr
  intro k
  fin_cases k
  · exact differentiableAt_apply (0 : Fin 2) x
  · change DifferentiableAt ℂ (fun y : Coord 2 => M.num (y 1) / M.den (y 1)) x
    have hn : ContDiffAt ℂ ∞ (fun y : Coord 2 => M.num (y 1)) x := by
      unfold num
      fun_prop
    have hd : ContDiffAt ℂ ∞ (fun y : Coord 2 => M.den (y 1)) x := by
      unfold den
      fun_prop
    exact (hn.div hd h).differentiableAt (by simp)

theorem frac_left (x : Coord 2) (h : M.den (x 1) ≠ 0) :
    M.adj.den (M.frac x 1) ≠ 0 ∧ M.adj.frac (M.frac x) = x := by
  have e : M.adj.den (M.frac x 1) * M.den (x 1) = M.a*M.d-M.b*M.c := by
    change (-M.c * (M.num (x 1)/M.den (x 1)) + M.a)*M.den (x 1) = _
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ h]
    unfold num den
    ring
  have hn : M.adj.den (M.frac x 1) ≠ 0 := fun hh => M.regular (by rw [← e,hh,zero_mul])
  refine ⟨hn,?_⟩
  funext k
  fin_cases k
  · rfl
  · change M.adj.num (M.frac x 1) / M.adj.den (M.frac x 1) = x 1
    rw [div_eq_iff hn]
    apply mul_right_cancel₀ h
    rw [mul_assoc (x 1),e]
    change (M.d * (M.num (x 1)/M.den (x 1)) + -M.b)*M.den (x 1) = _
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ h]
    unfold num den
    ring

theorem frac_right (x : Coord 2) (h : M.adj.den (x 1) ≠ 0) :
    M.den (M.adj.frac x 1) ≠ 0 ∧ M.frac (M.adj.frac x) = x := by
  have e := M.adj.frac_left x h
  rw [show M.adj.adj = M by simp [adj]] at e
  exact e

def side (i : Bool) := if i then M.swap else M

theorem read (i : Bool) (x : Coord 2) (h : (M.side i).den (x 1) ≠ 0) :
    M.action u x = param u i ((M.side i).frac x) := by
  rw [param_raw]
  cases i
  · change M.den (x 1) ≠ 0 at h
    change M.action u x = raw u (x 0) (M.num (x 1) / M.den (x 1)) 1
    rw [← scale u _ _ _ (M.den (x 1)) h,mul_div_cancel₀ _ h,mul_one]
    rfl
  · change M.num (x 1) ≠ 0 at h
    change M.action u x = raw u (x 0) 1 (M.den (x 1) / M.num (x 1))
    rw [← scale u _ _ _ (M.num (x 1)) h,mul_div_cancel₀ _ h,mul_one]
    rfl

theorem side_exists (x : Coord 2) : ∃ i, (M.side i).den (x 1) ≠ 0 := by
  rcases M.nonzero (x 1) with ha | hb
  · exact ⟨true,ha⟩
  · exact ⟨false,hb⟩

theorem den_continuous : Continuous (fun x : Coord 2 => M.den (x 1)) :=
  (continuous_const.mul (continuous_apply _)).add continuous_const

local notation "J" => 𝓘(ℂ,Coord 2)

theorem hol : MDifferentiable J J (M.action u) := by
  intro x
  obtain ⟨i,hi⟩ := M.side_exists x
  have hd : MDifferentiableAt J J (M.side i).frac x :=
    mdifferentiableAt_iff_differentiableAt.mpr ((M.side i).frac_hol x hi)
  have hp := (param_smooth u i ((M.side i).frac x)).mdifferentiableAt (by simp)
  apply (hp.comp x hd).congr_of_eventuallyEq
  filter_upwards [(M.side i).den_continuous.continuousAt.eventually_ne hi] with t ht
  exact M.read u i t ht

theorem local_inverse (a : ℂ) (x : Coord 2) (hx : x ∈ (chart u false a).target) :
    ∃ r : Twisted u → Coord 2, r (M.action u x) = x ∧
      MDifferentiableAt J J r (M.action u x) ∧
      ∀ᶠ y in 𝓝 (M.action u x), M.action u (r y) = y := by
  obtain ⟨i,hi⟩ := M.side_exists x
  let N := M.side i
  let e := chart u i a
  have hs : N.frac x ∈ e.target := hx
  have he : M.action u x = e.symm (N.frac x) := M.read u i x hi
  have hm : M.action u x ∈ e.source := he.symm ▸ e.map_target hs
  have hv : e (M.action u x) = N.frac x := by rw [he,e.right_inv hs]
  have hn : N.adj.den (e (M.action u x) 1) ≠ 0 := by
    rw [hv]
    exact (N.frac_left x hi).1
  have hh : MDifferentiableAt J J N.adj.frac (e (M.action u x)) :=
    mdifferentiableAt_iff_differentiableAt.mpr (N.adj.frac_hol _ hn)
  have hd : MDifferentiableAt J J e (M.action u x) :=
    (chart_smooth u i a hm).mdifferentiableAt (by simp)
  refine ⟨N.adj.frac ∘ e,?_,hh.comp _ hd,?_⟩
  · rw [Function.comp_apply,hv]
    exact (N.frac_left x hi).2
  filter_upwards [e.open_source.eventually_mem hm,hd.continuousAt.eventually
    (N.adj.den_continuous.continuousAt.eventually_ne hn)] with y hy hy'
  obtain ⟨h₀,h₁⟩ := N.frac_right (e y) hy'
  exact (M.read u i _ h₀).trans ((congrArg (param u i) h₁).trans (e.left_inv hy))

end Frame
end NonlinearBKNMorphism.Polarized.Jumping.Twisted

