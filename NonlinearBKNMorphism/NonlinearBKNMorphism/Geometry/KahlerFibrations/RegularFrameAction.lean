import NonlinearBKNMorphism.Geometry.KahlerFibrations.FrameTransport
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FrameIntegralRegularity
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

variable {A : ι → Y → ℂ} {δ : ℝ} {i j : ι} {t u : ℝ} {y : Y}
  {a : Y → ι} [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

namespace LineFlow

def Regular (H : LineAtlas n Y ι) (F : HolFlow n Y) (f : ι → Y → ℝ)
    (t : ℝ) (L : ι → ι → Y → ℂ) : Prop :=
  HolLift H (F.φ t) L ∧ ∀ i j y, y ∈ H.U i → (F.φ t).e y ∈ H.U j →
    f j ((F.φ t).e y) = f i y + height (L i j y)

def Joint (H : LineAtlas n Y ι) (F : HolFlow n Y) (t : ℝ)
    (L : ℝ → ι → ι → Y → ℂ) : Prop :=
  ∀ i j (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → (F.φ t).e (c.param x) ∈ H.U j →
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => L p.1 i j (c.param p.2)) (t,x)

variable (law : LogLaw H F f A) (ha : ∀ y, Stays H F (δ+δ) (a y) y)
  (hc : ∀ y, ∃ k, ∀ᶠ z in 𝓝 y, Stays H F (δ+δ) k z)
  {B : ℝ → Y → ℂ} (hB : ∀ t, |t| < δ → B t = raw H F A a t)
  (hb : ∀ t u y, B (t+u) y = B t ((F.φ u).e y) * B u y)

include law ha hc hB in
private theorem local_formula (ht : |t| < δ) {c : Patch n Y} {x : Coord n}
    (hx : x ∈ c.dom) (hi : c.param x ∈ H.U i) (hj : (F.φ t).e (c.param x) ∈ H.U j) :
    ∃ k, Stays H F δ k (c.param x) ∧ ∀ᶠ p : ℝ × Coord n in 𝓝 (t,x),
      coordinate H F p.1 (B p.1) i j (c.param p.2) =
        H.τ k j ((F.φ p.1).e (c.param p.2)) * multiplier F A k p.1 (c.param p.2) *
          H.τ i k (c.param p.2) := by
  have hδ := (abs_nonneg _).trans_lt ht
  obtain ⟨k,hk⟩ := hc (c.param x)
  have hy : ContinuousAt (fun p : ℝ × Coord n => c.param p.2) (t,x) :=
    (c.hol x hx).continuousAt.comp continuous_snd.continuousAt
  have hz : ContinuousAt (fun p : ℝ × Coord n => (F.φ p.1).e (c.param p.2)) (t,x) :=
    F.continuous.continuousAt.comp (continuous_fst.continuousAt.prodMk_nhds hy)
  refine ⟨k,hk.self_of_nhds.shrink hδ,?_⟩
  filter_upwards [hy.eventually hk, hy.eventually ((H.isOpen i).eventually_mem hi),
    hz.eventually ((H.isOpen j).eventually_mem hj),
    (continuous_fst.abs.continuousAt (x := (t,x))).eventually
      (Iio_mem_nhds ht)] with p hp hi' hj' ht'
  rw [hB p.1 ht']
  exact raw_coordinate law ha (hp.shrink hδ) ht' hi' hj'

include law ha hc hB in
theorem joint_small (ht : |t| < δ) :
    Joint H F t (fun s => coordinate H F s (B s)) := by
  intro i j c x hx hi hj
  obtain ⟨k,hk,he⟩ := local_formula law ha hc hB ht hx hi hj
  have h₁ := frame_transition_joint (F := F) c hx (hk t ht) hj
  have h₂ := (law.regular hk ht hx).1.cexp
  have h₃ : ContDiffAt ℝ ∞ (H.τ i k ∘ c.param) x :=
    (H.hol i k c x hx hi (hk.mem ((abs_nonneg _).trans_lt ht))).restrict_scalars ℝ
  have h₄ : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => H.τ i k (c.param p.2)) (t,x) :=
    h₃.comp (f := Prod.snd) (t,x) contDiffAt_snd
  exact ((h₁.mul h₂).mul h₄).congr_of_eventuallyEq he

include law ha hc hB in
theorem regular_small (hf : Metric H f) (ht : |t| < δ) :
    Regular H F f t (coordinate H F t (B t)) := by
  have hδ := (abs_nonneg _).trans_lt ht
  refine ⟨⟨?_,?_,fun i j i' j' y hi hj hi' hj' =>
    coordinate_change _ hi hj hi' hj'⟩,?_⟩
  · intro i j y hi hj
    have hk := (ha y).shrink hδ
    rw [hB _ ht,raw_coordinate law ha hk ht hi hj]
    exact mul_ne_zero (mul_ne_zero (H.nonzero _ _ _ (hk _ ht) hj)
      (Complex.exp_ne_zero _)) (H.nonzero _ _ _ hi (hk.mem hδ))
  · intro i j c x hx hi hj
    obtain ⟨k,hk,he⟩ := local_formula law ha hc hB ht hx hi hj
    have h₁ := H.hol k j (move (F.φ t) c) x hx (hk _ ht) hj
    have h₂ := (law.regular hk ht hx).2.cexp
    have h₃ := H.hol i k c x hx hi (hk.mem hδ)
    exact ((h₁.mul h₂).mul h₃).congr_of_eventuallyEq
      ((continuousAt_const.prodMk_nhds continuousAt_id).eventually he)
  · intro i j y hi hj
    have hk := (ha y).shrink hδ
    have h₁ := H.nonzero _ _ _ (hk _ ht) hj
    have h₂ : multiplier F A (a y) t y ≠ 0 := Complex.exp_ne_zero _
    have h₃ := H.nonzero _ _ _ hi (hk.mem hδ)
    rw [hB _ ht,raw_coordinate law ha hk ht hi hj,height_mul (mul_ne_zero h₁ h₂) h₃,
      height_mul h₁ h₂,hf.2 _ _ _ (hk _ ht) hj,law.weight hk ht,
      hf.2 _ _ _ hi (hk.mem hδ)]
    ring

include hb in
omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem regular_add (ht : Regular H F f t (coordinate H F t (B t)))
    (hu : Regular H F f u (coordinate H F u (B u))) :
    Regular H F f (t+u) (coordinate H F (t+u) (B (t+u))) := by
  refine ⟨⟨?_,?_,fun i j i' j' y hi hj hi' hj' =>
    coordinate_change _ hi hj hi' hj'⟩,?_⟩
  · intro i j y hi hj
    obtain ⟨k,hk⟩ := H.cover ((F.φ u).e y)
    rw [F.add] at hj
    rw [coordinate_comp (hb t u y) k hk]
    exact mul_ne_zero (ht.1.1 _ _ _ hk hj) (hu.1.1 _ _ _ hi hk)
  · intro i j c x hx hi hj
    obtain ⟨k,hk⟩ := H.cover ((F.φ u).e (c.param x))
    rw [F.add] at hj
    have h₁ := ht.1.2.1 k j (move (F.φ u) c) x hx hk hj
    have h₂ := hu.1.2.1 i k c x hx hi hk
    apply (h₁.mul h₂).congr_of_eventuallyEq
    filter_upwards [((move (F.φ u) c).hol x hx).continuousAt.eventually
      ((H.isOpen k).eventually_mem hk)] with z hz
    exact coordinate_comp (hb t u (c.param z)) k hz i j
  · intro i j y hi hj
    obtain ⟨k,hk⟩ := H.cover ((F.φ u).e y)
    rw [F.add] at hj
    rw [coordinate_comp (hb t u y) k hk,F.add,
      height_mul (ht.1.1 k j _ hk hj) (hu.1.1 i k _ hi hk),
      ht.2 k j _ hk hj,hu.2 i k _ hi hk]
    ring

include law ha hc hB hb in
theorem regular_all (hf : Metric H f) (hδ : 0 < δ) (t : ℝ) :
    Regular H F f t (coordinate H F t (B t)) := by
  have hl := tendsto_natCast_atTop_atTop.const_div_atTop t
  obtain ⟨m,hm,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hl.abs.eventually (Iio_mem_nhds (show |(0:ℝ)| < δ by simpa using hδ)))).exists
  have h : ∀ l : ℕ, Regular H F f (l*(t/m)) (coordinate H F (l*(t/m)) (B (l*(t/m)))) := by
    intro l
    induction l with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact regular_small law ha hc hB hf (by simpa using hδ)
    | succ l ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact regular_add hb ih (regular_small law ha hc hB hf ht)
  simpa only [mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)] using h m

include law ha hc hB hb in
theorem joint_all (hf : Metric H f) (hδ : 0 < δ) (t : ℝ) :
    Joint H F t (fun s => coordinate H F s (B s)) := by
  intro i j c x hx hi hj
  let d := move (F.φ t) c
  let q := fun p : ℝ × Coord n => (p.1-t,p.2)
  have hq : ContDiffAt ℝ ∞ q (t,x) := by unfold q; fun_prop
  have hm : |t-t| < δ := by simpa using hδ
  have hj' : (F.φ (t-t)).e (d.param x) ∈ H.U j := by rw [sub_self,F.zero]; exact hj
  have h₁ := joint_small law ha hc hB hm j j d x hx hj hj'
  have h₂ : ContDiffAt ℝ ∞ (coordinate H F t (B t) i j ∘ c.param) x :=
    ((regular_all law ha hc hB hb hf hδ t).1.2.1 i j c x hx hi hj).restrict_scalars ℝ
  have h₃ : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n =>
      coordinate H F t (B t) i j (c.param p.2)) (t,x) := h₂.comp (f := Prod.snd) (t,x) contDiffAt_snd
  apply ((h₁.comp (t,x) hq).mul h₃).congr_of_eventuallyEq
  have hy : ContinuousAt (fun p : ℝ × Coord n => d.param p.2) (t,x) :=
    (d.hol x hx).continuousAt.comp continuous_snd.continuousAt
  filter_upwards [hy.eventually ((H.isOpen j).eventually_mem hj)] with p hp
  have e := coordinate_comp (t := p.1-t) (hb (p.1-t) t (c.param p.2)) j hp i j
  rw [sub_add_cancel] at e
  exact e

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem Regular.unitary (hf : Metric H f) {L : ι → ι → Y → ℂ} (h : Regular H F f t L) :
    UnitaryLift H f (F.φ t) L := by
  refine ⟨h.1,fun i j y hi hj z => lengthSq_change (h.1.1 i j y hi hj) (h.2 i j y hi hj) z,?_⟩
  intro i j c x hx hi hj
  apply unitary_change (h.1.2.1 i j c x hx hi hj) (h.1.1 i j _ hi hj)
    (hf.1 i c _ hx hi)
  filter_upwards [(c.hol x hx).continuousAt.eventually ((H.isOpen i).eventually_mem hi),
    ((move (F.φ t) c).hol x hx).continuousAt.eventually
      ((H.isOpen j).eventually_mem hj)] with z hz hz'
  exact h.2 i j _ hz hz'

end LineFlow

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
