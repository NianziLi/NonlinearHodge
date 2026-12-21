import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernFrameShift
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernConnectionVariation
noncomputable section
open Filter Set MeasureTheory
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle


set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {om : Forms n Y} {H : LineAtlas n Y ι}
  {F : HolFlow n Y} {f : ι → Y → ℝ}

/-- A smooth piece of a path, in one bundle frame over a holomorphic
coordinate patch. A closed walk may use any finite number of such pieces. -/
structure Arc (H : LineAtlas n Y ι) where
  c : Patch n Y
  i : ι
  z : ℝ → Coord n
  smooth : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ z s
  inside : ∀ s ∈ Icc (0:ℝ) 1, z s ∈ c.dom
  frame : ∀ s ∈ Icc (0:ℝ) 1, c.param (z s) ∈ H.U i

def Arc.point (p : Arc H) (s : ℝ) : Y := p.c.param (p.z s)

def Arc.period (p : Arc H) (om : Forms n Y) (F : HolFlow n Y) :=
  ∫ s in (0:ℝ)..1, om p.c (p.z s) (F.W p.c (p.z s)) (deriv p.z s)

/-- In a chart, the integral of the angular connection evaluated on
the base curve with constant circle parameter. -/
def along (g : Coord n → ℝ) (z : ℝ → Coord n) (s : ℝ) :=
  connection g (z s) (deriv z s) 0

theorem along_smooth {g : Coord n → ℝ} {z : ℝ → Coord n} {s : ℝ}
    (hg : ContDiffAt ℝ ∞ g (z s)) (hz : ContDiffAt ℝ ∞ z s) :
    ContDiffAt ℝ ∞ (along g z) s := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ g) (z s) := hg.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (deriv z) s := hz.derivWithin (by simp)
  exact contDiffAt_const.sub (((h₁.comp s hz).clm_apply
    ((contDiffAt_const (c := Complex.I)).smul h₂)).div_const (2:ℝ))

/-- Coordinates of the moved path in the original frame. -/
def Arc.moved (p : Arc H) (F : HolFlow n Y) (t s : ℝ) :=
  motion F p.c t (p.z s)

def Arc.line (p : Arc H) (f : ι → Y → ℝ) (F : HolFlow n Y) (t : ℝ) :=
  ∫ s in (0:ℝ)..1, along (f p.i ∘ p.c.param) (p.moved F t) s

theorem Arc.moved_eq (p : Arc H) (F : HolFlow n Y) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    p.moved F 0 =ᶠ[𝓝 s] p.z := by
  filter_upwards [(p.smooth s hs).continuousAt (p.c.openDom.mem_nhds (p.inside s hs))]
    with r hr
  exact motion_zero F p.c hr

theorem Arc.still (p : Arc H) (F : HolFlow n Y) (f : ι → Y → ℝ) :
    p.line f F 0 = ∫ s in (0:ℝ)..1, along (f p.i ∘ p.c.param) p.z s := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have h := p.moved_eq F hs
  unfold along
  rw [h.deriv_eq,h.self_of_nhds]

theorem Arc.variation (p : Arc H) (F : HolFlow n Y) (hf : Metric H f)
    (hω : ChernEquals H om f) :
    HasDerivAt (p.line f F) (p.period om F +
      speed F f p.i p.c (p.z 1) - speed F f p.i p.c (p.z 0)) 0 := by
  let z := fun u : ℝ × ℝ => p.moved F u.1 u.2
  let g := f p.i ∘ p.c.param
  have hs (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ z (0,s) ∧ ContDiffAt ℝ ∞ g (z (0,s)) := by
    have hx := p.inside s h
    have h₁ := F.smooth p.c p.c 0 (p.z s) hx
      (by rw [F.zero];exact ⟨_,hx,rfl⟩)
    constructor
    · have h₂ : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => (u.1,p.z u.2)) (0,s) :=
        contDiffAt_fst.prodMk ((p.smooth _ h).comp _ contDiffAt_snd)
      have h₃ := h₁.comp ((0:ℝ),s) h₂
      exact h₃
    · have he : z (0,s) = p.z s := (p.moved_eq F h).self_of_nhds
      rw [he]
      exact hf.1 _ _ _ hx (p.frame s h)
  refine (connection_variation z g hs).congr_deriv ?_
  have ht (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      deriv (fun u => z (u,s)) 0 = F.W p.c (p.z s) :=
    (motion_derivative F p.c (p.inside s h)).deriv
  have he (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : z (0,s) = p.z s :=
    (p.moved_eq F h).self_of_nhds
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  rw [ht 1 h₁,he 1 h₁,ht 0 h₀,he 0 h₀]
  apply congrArg (· - speed F f p.i p.c (p.z 0))
  apply congrArg (· + speed F f p.i p.c (p.z 1))
  unfold Arc.period
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s h
  have hd : deriv (fun r => z (0,r)) s = deriv p.z s := (p.moved_eq F h).deriv_eq
  dsimp only
  rw [ht _ h,he _ h,hd]
  exact hω _ _ _ (p.inside s h) (p.frame s h) _ _

/-- Along any compact path, the phase change of a lifted motion is
determined by its derivative. This does not require a global logarithm. -/
theorem integrate_phase {R : ℝ → ℂ} {D : ℝ → ℝ}
    (hd : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ D s)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, ∃ b : ℝ → ℝ,
      HasDerivAt b (D s) s ∧ R =ᶠ[𝓝 s] rot ∘ b) :
    R 1 = R 0 * rot (∫ s in (0:ℝ)..1, D s) := by
  let G := fun u => ∫ s in (0:ℝ)..u, D s
  let Q := fun u => R u * rot (-G u)
  have hG (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt G (D s) s := by
    have hi : IntervalIntegrable D volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.1]
      exact fun u hu => (hd u ⟨hu.1,hu.2.trans hs.2⟩).continuousAt.continuousWithinAt
    obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp
      (((hd s hs).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))
    have hc : ContinuousOn D U := fun _ h => (show ContDiffAt ℝ 1 D _ from hu h).continuousAt.continuousWithinAt
    exact intervalIntegral.integral_hasDerivAt_right hi
      (hc.stronglyMeasurableAtFilter ho _ hx) (hd s hs).continuousAt
  have hQ (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt Q 0 s := by
    rw [uIcc_of_le zero_le_one] at hs
    obtain ⟨b,hb,he⟩ := hr s hs
    have hz : HasDerivAt (fun t => b t - G t) 0 s := by
      have h := hb.sub (hG s hs)
      rw [sub_self] at h
      exact h
    have hc : DifferentiableAt ℝ rot (b s - G s) := by
      unfold rot angleVector
      fun_prop
    have ha := hc.hasFDerivAt.comp_hasDerivAt s hz
    rw [map_zero] at ha
    apply ha.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp only [Q,ht,Function.comp_apply,sub_eq_add_neg,rot_add]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Q) (f' := fun _ => (0:ℂ)) hQ intervalIntegrable_const
  have hh : Q 1 = R 0 := by
    simp only [intervalIntegral.integral_zero] at he
    simpa only [Q,G,intervalIntegral.integral_same,neg_zero,rot_zero,mul_one]
      using (sub_eq_zero.mp he.symm)
  calc
    _ = Q 1 * rot (G 1) := by
      unfold Q
      rw [mul_assoc,← rot_add,neg_add_cancel,rot_zero,mul_one]
    _ = _ := by rw [hh]

/-- The comparison of phases defines a real velocity on each equivalence
class of points with differentiable relative phase. No differentiability
of an individual motion of the circle is assumed here. -/
theorem shift_primitive {Y : Type*} (R : Y → ℝ → ℂ)
    (hn : ∀ y, ∀ᶠ t in 𝓝 (0:ℝ), R y t ≠ 0) :
    ∃ h : Y → ℝ, ∀ x y : Y, ∀ a : ℝ, Shift (R x) (R y) (-a) → h y - h x = a := by
  classical
  let S : Setoid Y :=
    { r := fun x y => ∃ a, Shift (R x) (R y) a
      iseqv := by
        refine ⟨fun x => ⟨0,Shift.refl _⟩,?_,?_⟩
        · rintro x y ⟨a,ha⟩
          exact ⟨_,ha.symm⟩
        · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
          exact ⟨_,ha.trans hb⟩ }
  let π := Quotient.mk S
  let r := fun y => (π y).out
  have hh (y : Y) : ∃ a, Shift (R y) (R (r y)) a := by
    have he : π y = π (r y) := (Quotient.out_eq (π y)).symm
    exact Quotient.exact he
  choose h hh using hh
  refine ⟨h,fun x y a hxy => ?_⟩
  have hq : π x = π y := Quotient.sound (show S.r x y from ⟨_,hxy⟩)
  have he : r x = r y := congrArg Quotient.out hq
  have hx := hh x
  rw [he] at hx
  have ha := ((hxy.trans (hh y)).trans hx.symm).vanish (hn x)
  linarith
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
