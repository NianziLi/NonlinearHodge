import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolomorphicLineFlow
import NonlinearBKNMorphism.Geometry.KahlerFibrations.LocalTimeAction
import Mathlib

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι}
  {f : ι → Y → ℝ} {F : HolFlow n Y}

/-- Logarithmic vertical speed in each active frame. The transition
    condition is a derivative along the real flow, so it includes the
    change of frame at the moving endpoint. -/
structure LogLaw (H : LineAtlas n Y ι) (F : HolFlow n Y)
    (f : ι → Y → ℝ) (A : ι → Y → ℂ) : Prop where
  hol : ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
    ContDiffAt ℂ ∞ (A i ∘ c.param) x
  value : ∀ i t y, (F.φ t).e y ∈ H.U i →
    HasDerivAt (fun u => f i ((F.φ u).e y))
      ((A i ((F.φ t).e y)).re / Real.pi) t
  change : ∀ i j t y, (F.φ t).e y ∈ H.U i → (F.φ t).e y ∈ H.U j →
    HasDerivAt (fun u => H.τ i j ((F.φ u).e y))
      ((A j ((F.φ t).e y) - A i ((F.φ t).e y)) * H.τ i j ((F.φ t).e y)) t

variable {A : ι → Y → ℂ} {δ : ℝ} {i j : ι} {t u : ℝ} {y : Y}

/-- The orbit remains in a line bundle frame throughout a symmetric time window. -/
def Stays (H : LineAtlas n Y ι) (F : HolFlow n Y) (δ : ℝ) (i : ι) (y : Y) : Prop :=
  ∀ s : ℝ, |s| < δ → (F.φ s).e y ∈ H.U i

def orbitIntegral (F : HolFlow n Y) (A : ι → Y → ℂ) (i : ι) (t : ℝ) (y : Y) :=
  ∫ s in (0:ℝ)..t, A i ((F.φ s).e y)

def multiplier (F : HolFlow n Y) (A : ι → Y → ℂ) (i : ι) (t : ℝ) (y : Y) :=
  Complex.exp (orbitIntegral F A i t y)

theorem multiplier_zero (F : HolFlow n Y) (A : ι → Y → ℂ) (i : ι) (y : Y) :
    multiplier F A i 0 y = 1 := by simp [multiplier,orbitIntegral]

theorem Stays.mem (hi : Stays H F δ i y) (hδ : 0 < δ) : y ∈ H.U i := by
  simpa only [F.zero] using hi 0 (by simpa using hδ)

theorem uniform_frames [CompactSpace Y] (H : LineAtlas n Y ι) (F : HolFlow n Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, ∃ i, ∀ᶠ z in 𝓝 y, Stays H F (δ+δ) i z := by
  have L : ∀ y, ∃ (i : ι) (B : Set Y), IsOpen B ∧ y ∈ B ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ z ∈ B, (F.φ s).e z ∈ H.U i := by
    intro y
    obtain ⟨i,hi⟩ := H.cover y
    have he : ∀ᶠ p : ℝ × Y in 𝓝 (0,y), (F.φ p.1).e p.2 ∈ H.U i :=
      F.continuous.continuousAt.eventually ((H.isOpen i).eventually_mem (by
        simpa only [F.zero] using hi))
    rw [nhds_prod_eq] at he
    obtain ⟨S,hS,U,hU,h⟩ := mem_prod_iff.mp he
    obtain ⟨B,hB,ho,hy⟩ := mem_nhds_iff.mp hU
    exact ⟨i,B,ho,hy, Filter.mem_of_superset hS (fun t ht z hz => @h (t,z) ⟨ht,hB hz⟩)⟩
  choose i B ho hy h using L
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover B ho
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hy y⟩)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ s, ∀ z ∈ B j, (F.φ t).e z ∈ H.U (i j) :=
    (eventually_all_finset s).mpr (fun j _ => h j)
  obtain ⟨r,hr,h'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r/2,by positivity,fun y => ?_⟩
  obtain ⟨j,hj,hB⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ y))
  refine ⟨i j,?_⟩
  filter_upwards [(ho j).eventually_mem hB] with z hz
  intro t ht
  exact h' (by rw [Real.dist_eq,sub_zero]; linarith : dist t 0 < r) j hj z hz

theorem Stays.shift (hi : Stays H F (δ+δ) i y) (hu : |u| < δ) :
    Stays H F δ i ((F.φ u).e y) := by
  intro t ht
  rw [← F.add]
  exact hi _ ((abs_add_le t u).trans_lt (add_lt_add ht hu))

theorem Stays.shrink (hi : Stays H F (δ+δ) i y) (hδ : 0 < δ) :
    Stays H F δ i y := fun t ht => hi _ (by linarith)

theorem abs_window {r s t : ℝ} (hs : |s| < r) (ht : |t| < r) :
    ∀ u ∈ Set.uIcc s t, |u| < r := fun _ hu => abs_lt.mpr
  (Set.OrdConnected.uIcc_subset (s := Set.Ioo (-r) r) inferInstance
    (abs_lt.mp hs) (abs_lt.mp ht) hu)

private theorem window_constant {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {G : ℝ → D} (h : ∀ s, |s| < δ → HasDerivAt G 0 s) (ht : |t| < δ) :
    G t = G 0 := by
  have h' : ∀ s ∈ Ioo (-δ) δ, HasDerivAt G 0 s := fun s hs => h s (abs_lt.mpr hs)
  apply (convex_Ioo (-δ) δ).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun s hs => (h' s hs).differentiableAt.differentiableWithinAt) _ (abs_lt.mp ht)
    (abs_lt.mp (by simpa using (abs_nonneg _).trans_lt ht))
  intro s hs
  rw [fderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs),
    (h' s hs).hasFDerivAt.fderiv]
  simp

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

theorem LogLaw.continuous (law : LogLaw H F f A) (hi : y ∈ H.U i) :
    ContinuousAt (A i) y := by
  obtain ⟨d,_,hd⟩ := smoothPatchCover (n := n) y
  obtain ⟨hx,he,hr⟩ := readSpec d hd
  have h' := (law.hol i d _ hx (by rwa [he])).continuousAt
  apply (h'.comp hr.continuousAt).congr_of_eventuallyEq
  filter_upwards [d.openImage.mem_nhds hd] with z hz
  exact congrArg (A i) (readSpec d hz).2.1.symm

theorem LogLaw.integrable (law : LogLaw H F f A) (hi : Stays H F δ i y)
    (ht : |t| < δ) (hu : |u| < δ) :
    IntervalIntegrable (fun s => A i ((F.φ s).e y)) MeasureTheory.volume t u := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  exact ((law.continuous (hi _ (abs_window ht hu s hs))).comp (f := fun t => (F.φ t).e y)
    (F.continuous_curve y).continuousAt).continuousWithinAt

theorem LogLaw.deriv (law : LogLaw H F f A) (hi : Stays H F δ i y) (ht : |t| < δ) :
    HasDerivAt (fun s => orbitIntegral F A i s y) (A i ((F.φ t).e y)) t := by
  have ha : ContinuousOn (fun s => A i ((F.φ s).e y)) (Ioo (-δ) δ) := fun s hs =>
    ((law.continuous (hi s (abs_lt.mpr hs))).comp (f := fun t => (F.φ t).e y)
      (F.continuous_curve y).continuousAt).continuousWithinAt
  have ho := isOpen_Ioo.mem_nhds (show t ∈ Ioo (-δ) δ from abs_lt.mp ht)
  exact intervalIntegral.integral_hasDerivAt_right
    (law.integrable hi (by simpa using (abs_nonneg _).trans_lt ht) ht)
    (ha.stronglyMeasurableAtFilter isOpen_Ioo t (abs_lt.mp ht)) (ha.continuousAt ho)

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι}
  {f : ι → Y → ℝ} {F : HolFlow n Y}

variable {A : ι → Y → ℂ} {δ : ℝ} {i j : ι} {t u : ℝ} {y : Y}

section Calculus
variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

theorem LogLaw.weight (law : LogLaw H F f A) (hi : Stays H F δ i y) (ht : |t| < δ) :
    f i ((F.φ t).e y) = f i y + height (multiplier F A i t y) := by
  let G := fun s => f i ((F.φ s).e y) - (orbitIntegral F A i s y).re / Real.pi
  have hG : ∀ s, |s| < δ → HasDerivAt G 0 s := by
    intro s hs
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (law.deriv hi hs)).div_const Real.pi
    have h' := (law.value i s y (hi s hs)).sub h
    simp only [Complex.reCLM_apply,sub_self] at h'
    exact h'
  have h := window_constant hG ht
  simp only [G,F.zero,orbitIntegral,intervalIntegral.integral_same,Complex.zero_re,zero_div,
    sub_zero] at h
  rw [multiplier,height,Complex.norm_exp,Real.log_exp]
  exact (sub_eq_iff_eq_add.mp h)

theorem LogLaw.gauge (law : LogLaw H F f A)
    (hi : Stays H F δ i y) (hj : Stays H F δ j y) (ht : |t| < δ) :
    H.τ i j ((F.φ t).e y) * multiplier F A i t y =
      multiplier F A j t y * H.τ i j y := by
  let G := fun s => (H.τ i j ((F.φ s).e y) * multiplier F A i s y) / multiplier F A j s y
  have hG : ∀ s, |s| < δ → HasDerivAt G 0 s := by
    intro s hs
    have h := ((law.change i j s y (hi s hs) (hj s hs)).mul
      (law.deriv hi hs).cexp).div (law.deriv hj hs).cexp (Complex.exp_ne_zero _)
    convert h using 1
    · rfl
    · simp only [Pi.mul_apply]
      ring
  have h := window_constant hG ht
  simp only [G,F.zero,multiplier_zero,mul_one,div_one] at h
  rw [mul_comm (multiplier F A j t y)]
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp h

theorem LogLaw.add (law : LogLaw H F f A) (hi : Stays H F δ i y)
    (hu : |u| < δ) (hs : |t+u| < δ) :
    multiplier F A i (t+u) y =
      multiplier F A i t ((F.φ u).e y) * multiplier F A i u y := by
  unfold multiplier orbitIntegral
  rw [mul_comm,← Complex.exp_add]
  apply congrArg
  have h := intervalIntegral.integral_add_adjacent_intervals
    (law.integrable (t := 0) hi (by simpa using (abs_nonneg _).trans_lt hu) hu)
    (law.integrable hi hu hs)
  rw [← h]
  congr 1
  have ht := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := t)
    (fun r => A i ((F.φ r).e y)) u
  simp only [F.add,zero_add] at ht
  exact ht.symm

end Calculus
namespace LineFlow

def base (H : LineAtlas n Y ι) (y : Y) : ι := (chosenFrame H y).val

theorem active (H : LineAtlas n Y ι) (y : Y) : y ∈ H.U (base H y) :=
  (chosenFrame H y).property

theorem diag (hi : y ∈ H.U i) : H.τ i i y = 1 := tau_self ⟨i,hi⟩

def coordinate (H : LineAtlas n Y ι) (F : HolFlow n Y) (t : ℝ)
    (B : Y → ℂ) (i j : ι) (y : Y) : ℂ :=
  H.τ (base H ((F.φ t).e y)) j ((F.φ t).e y) * B y * H.τ i (base H y) y

theorem coordinate_change (B : Y → ℂ) {i' j' : ι} (hi : y ∈ H.U i)
    (hj : (F.φ t).e y ∈ H.U j) (hi' : y ∈ H.U i') (hj' : (F.φ t).e y ∈ H.U j') :
    coordinate H F t B i' j' y * H.τ i i' y =
      H.τ j j' ((F.φ t).e y) * coordinate H F t B i j y := by
  unfold coordinate
  rw [mul_assoc, H.cocycle i i' _ y hi hi' (active H y),
    ← mul_assoc, ← mul_assoc, H.cocycle _ j j' _ (active H _) hj hj']

theorem coordinate_comp {B C D : Y → ℂ}
    (hd : D y = B ((F.φ u).e y) * C y) (j : ι) (hj : (F.φ u).e y ∈ H.U j)
    (i k : ι) :
    coordinate H F (t+u) D i k y =
      coordinate H F t B j k ((F.φ u).e y) * coordinate H F u C i j y := by
  unfold coordinate
  rw [F.add,hd]
  have h := H.cocycle _ j _ _ (active H _) hj (active H _)
  rw [diag (active H _)] at h
  linear_combination
    - H.τ (base H ((F.φ t).e ((F.φ u).e y))) k ((F.φ t).e ((F.φ u).e y)) *
      B ((F.φ u).e y) * C y * H.τ i (base H y) y * h

def raw (H : LineAtlas n Y ι) (F : HolFlow n Y) (A : ι → Y → ℂ)
    (a : Y → ι) (t : ℝ) (y : Y) :=
  H.τ (a y) (base H ((F.φ t).e y)) ((F.φ t).e y) *
    multiplier F A (a y) t y * H.τ (base H y) (a y) y

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]
variable {a : Y → ι}
  (law : LogLaw H F f A) (ha : ∀ y, Stays H F (δ+δ) (a y) y)

include law ha in
theorem raw_eq (hi : Stays H F δ i y) (ht : |t| < δ) :
    raw H F A a t y = H.τ i (base H ((F.φ t).e y)) ((F.φ t).e y) *
      multiplier F A i t y * H.τ (base H y) i y := by
  have hδ := (abs_nonneg _).trans_lt ht
  have hj := (ha y).shrink hδ
  unfold raw
  rw [← H.cocycle _ i _ _ (hj t ht) (hi t ht) (active H _),
    mul_assoc _ (H.τ _ i _),law.gauge hj hi ht,mul_assoc, mul_assoc,
    H.cocycle _ (a y) _ _ (active H _) (hj.mem hδ) (hi.mem hδ),← mul_assoc]

include law ha in
theorem raw_coordinate {k : ι} (hk : Stays H F δ k y) (ht : |t| < δ)
    (hi : y ∈ H.U i) (hj : (F.φ t).e y ∈ H.U j) :
    coordinate H F t (raw H F A a t) i j y =
      H.τ k j ((F.φ t).e y) * multiplier F A k t y * H.τ i k y := by
  unfold coordinate
  rw [raw_eq law ha hk ht,← mul_assoc,← mul_assoc,
    H.cocycle _ _ _ _ (hk t ht) (active H _) hj,mul_assoc,
    H.cocycle _ _ _ _ hi (active H _) (hk.mem ((abs_nonneg _).trans_lt ht))]

include law ha in
theorem raw_add (ht : |t| < δ) (hu : |u| < δ) (hs : |t+u| < δ) :
    raw H F A a (t+u) y = raw H F A a t ((F.φ u).e y) * raw H F A a u y := by
  have hδ := (abs_nonneg _).trans_lt ht
  have hj := (ha y).shrink hδ
  have h := H.cocycle _ _ _ _ (hj u hu) (active H _) (hj u hu)
  rw [diag (hj u hu)] at h
  rw [raw_eq law ha hj hs,raw_eq law ha ((ha y).shift hu) ht,
    raw_eq law ha hj hu,law.add hj hu hs,F.add]
  linear_combination
    - H.τ (a y) (base H ((F.φ t).e ((F.φ u).e y))) ((F.φ t).e ((F.φ u).e y)) *
      multiplier F A (a y) t ((F.φ u).e y) * multiplier F A (a y) u y *
      H.τ (base H y) (a y) y * h

include law ha in
theorem global_multiplier (hδ : 0 < δ) :
    ∃ B : ℝ → Y → ℂ, (∀ t, |t| < δ → B t = raw H F A a t) ∧
      ∀ t u y, B (t+u) y = B t ((F.φ u).e y) * B u y := by
  let P := fun t (p : Y × ℂ) => ((F.φ t).e p.1,raw H F A a t p.1 * p.2)
  have h0 : ∀ p, P 0 p = p := by
    rintro ⟨y,z⟩
    have h := (ha y).mem (by positivity)
    simp only [P,raw,F.zero,multiplier_zero,mul_one,
      H.cocycle _ _ _ _ (active H y) h (active H y),diag (active H y),one_mul]
  have hadd : ∀ t u, |t| < δ → |u| < δ → |t+u| < δ →
      ∀ p, P (t+u) p = P t (P u p) := by
    intro t u ht hu hs p
    simp only [P,raw_add law ha ht hu hs,F.add,mul_assoc]
  obtain ⟨Φ,hΦ,hΦa,hΦn⟩ := exists_global_action P hδ h0 hadd
  let B := fun t y => (Φ t (y,1)).2
  have hc : ∀ t y z, Φ t (y,z) = ((F.φ t).e y,B t y * z) := by
    intro t y z
    have h : ∀ u (m : ℕ) (z : ℂ), (P u)^[m] (y,z) =
        ((F.φ (m*u)).e y,((P u)^[m] (y,1)).2 * z) := by
      intro u m
      induction m with
      | zero => intro z; simp only [Nat.cast_zero,zero_mul,F.zero,Function.iterate_zero_apply,one_mul]
      | succ m ih =>
        intro z
        have hy' : ((P u)^[m] (y,1)).1 = (F.φ (m*u)).e y := congrArg Prod.fst (ih 1)
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
          Nat.cast_succ,add_mul,one_mul,add_comm,F.add]
        simp only [P,hy',mul_assoc]
    obtain ⟨m,hm,_,he⟩ := hΦn t
    unfold B
    rw [he]
    simpa only [mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)] using h (t/m) m z
  refine ⟨B,?_,?_⟩
  · intro t ht
    funext y
    simp only [B,hΦ _ ht,P,mul_one]
  · intro t u y
    have e := hΦa t u (y,1)
    rw [hc,hc,hc] at e
    simpa only [mul_one] using congrArg Prod.snd e

end LineFlow

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
