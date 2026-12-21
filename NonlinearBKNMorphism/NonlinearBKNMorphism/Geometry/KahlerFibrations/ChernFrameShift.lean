import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolFlowCoordinates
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

def rot (a : ℝ) := angleVector 0 a

theorem rot_add (a b : ℝ) : rot (a + b) = rot a * rot b := by
  unfold rot
  rw [angleVector_mul,zero_add]

@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot,angleVector]

theorem rot_ne_zero (a : ℝ) : rot a ≠ 0 := Complex.exp_ne_zero _

theorem rot_neg (a : ℝ) : rot a * rot (-a) = 1 := by
  rw [← rot_add,add_neg_cancel,rot_zero]

/-- Relative phase velocities. Neither family of lifts has to vary
continuously in time. Only the relative phase is differentiated. -/
def Shift (x y : ℝ → ℂ) (a : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, u 0 = 0 ∧ HasDerivAt u a 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), y t = x t * rot (u t)

variable {x y z : ℝ → ℂ} {a b : ℝ}

theorem Shift.refl (x : ℝ → ℂ) : Shift x x 0 :=
  ⟨fun _ => 0,rfl,hasDerivAt_const _ _,Eventually.of_forall (fun _ => by simp)⟩

theorem Shift.trans (h : Shift x y a) (k : Shift y z b) : Shift x z (a+b) := by
  obtain ⟨u,hu,hd,he⟩ := h
  obtain ⟨v,hv,hg,hf⟩ := k
  refine ⟨fun t => u t + v t,by simp [hu,hv],hd.add hg,?_⟩
  filter_upwards [he,hf] with t ht ht'
  rw [ht',ht,mul_assoc,rot_add]

theorem Shift.symm (h : Shift x y a) : Shift y x (-a) := by
  obtain ⟨u,hu,hd,he⟩ := h
  refine ⟨fun t => -u t,by simp [hu],hd.neg,?_⟩
  filter_upwards [he] with t ht
  rw [ht,mul_assoc,rot_neg,mul_one]

theorem Shift.vanish (h : Shift x x a) (hx : ∀ᶠ t in 𝓝 (0 : ℝ), x t ≠ 0) : a = 0 := by
  obtain ⟨u,hu,hd,he⟩ := h
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), |u t| < 1 := by
    exact hd.continuousAt.abs.eventually (gt_mem_nhds (by simp [hu]))
  have h0 : u =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [he,hx,hn] with t ht ht' ht''
    have hh : rot (u t) = rot 0 := by
      rw [rot_zero]
      exact mul_left_cancel₀ ht' (ht.symm.trans (mul_one _).symm)
    obtain ⟨m,hm⟩ := (angleVector_eq_iff _ _ _).mp hh
    simp only [zero_add] at hm
    rw [hm] at ht'' ⊢
    have hi : |m| < (1:ℤ) := by exact_mod_cast ht''
    have hz : m = 0 := by rw [abs_lt] at hi;omega
    simp [hz]
  exact hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq h0)

theorem angle_rot (a b : ℝ) :
    angleVector a b = angleVector a 0 * rot b := by
  rw [rot,angleVector_mul,add_zero,zero_add]

theorem angular_ratio (p q t : ℝ) (z : ℂ)
    (he : z * angleVector p 0 = angleVector q (0 + t)) :
    z * angleVector p 0 / angleVector q 0 = rot t := by
  have hq : angleVector q 0 ≠ 0 := Complex.exp_ne_zero _
  rw [he,zero_add,angle_rot q t,mul_div_cancel_left₀ _ hq]

variable {L : ℝ → ι → ι → Y → ℂ} [BorelSpace Y]

def relative (F : HolFlow n Y) (L : ℝ → ι → ι → Y → ℂ) (f : ι → Y → ℝ)
    (i : ι) (y : Y) (t : ℝ) : ℂ :=
  L t i i y * angleVector (f i y) 0 / angleVector (f i ((F.φ t).e y)) 0

theorem relative_ne (hL : ∀ t, UnitaryLift H f (F.φ t) (L t)) (i : ι)
    {y : Y} (hi : y ∈ H.U i) :
    ∀ᶠ t in 𝓝 (0:ℝ), relative F L f i y t ≠ 0 := by
  filter_upwards [(F.continuous_curve y).continuousAt ((H.isOpen i).mem_nhds
    (show (F.φ 0).e y ∈ H.U i from by rw [F.zero];exact hi))] with t ht
  exact div_ne_zero (mul_ne_zero ((hL t).1.1 i i y hi ht)
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

private theorem frame_factor (α β a b c d : ℂ) (t s : ℝ)
    (hm : b ≠ 0) (hd : d ≠ 0)
    (r q : ℂ) (he : β * r = q * α)
    (h₁ : r * a = c * rot t) (h₂ : q * b = d * rot s) :
    β * c / d = α * a / b * rot (s-t) := by
  rw [sub_eq_add_neg,rot_add]
  apply mul_right_cancel₀ (rot_ne_zero t)
  have ht : rot (-t) * rot t = 1 := by rw [mul_comm,rot_neg]
  rw [mul_assoc (_ / _) (rot s * _) (rot t),mul_assoc (rot s),ht,mul_one]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff hd hm]
  calc
    _ = β * (r * a) * b := by rw [h₁]; ring
    _ = (β * r) * a * b := by ring
    _ = q * b * α * a := by rw [he];ring
    _ = _ := by rw [h₂]; ring

def speed (F : HolFlow n Y) (f : ι → Y → ℝ)
    (i : ι) (c : Patch n Y) (x : Coord n) :=
  connection (f i ∘ c.param) x (F.W c x) 0

theorem frame_shift (hf : Metric H f) (hL : ∀ t, UnitaryLift H f (F.φ t) (L t))
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) (i j : ι)
    (hi : c.param x ∈ H.U i) (hj : c.param x ∈ H.U j) :
    Shift (relative F L f i (c.param x)) (relative F L f j (c.param x))
      (speed F f i c x - speed F f j c x) := by
  obtain ⟨b,hb,hv,hd⟩ := metric_preserves hf i j c x hx hi hj
  have hm := motion_derivative F c hx
  have hbp : HasFDerivAt b (fderiv ℝ b x) (motion F c 0 x) := by
    rw [motion_zero F c hx]
    exact (hb.differentiableAt (by simp)).hasFDerivAt
  have he : speed F f i c x - speed F f j c x = fderiv ℝ b x (F.W c x) := by
    have h := hd (F.W c x) 0
    unfold speed connection
    unfold connection at h
    linarith
  rw [he]
  refine ⟨fun t => b (motion F c t x) - b x,by simp only [motion_zero F c hx,sub_self],
    (hbp.comp_hasDerivAt 0 hm).sub_const _,?_⟩
  have ht : Tendsto (fun t => motion F c t x) (𝓝 (0:ℝ)) (𝓝 x) := by
    simpa only [motion_zero F c hx] using hm.continuousAt.tendsto
  have hc : Tendsto (fun t => (F.φ t).e (c.param x)) (𝓝 (0:ℝ)) (𝓝 (c.param x)) := by
    simpa only [F.zero] using ((F.continuous_curve (c.param x)).continuousAt
      (x := (0:ℝ))).tendsto
  filter_upwards [ht.eventually hv,motion_near F c hx,hc ((H.isOpen i).mem_nhds hi),
    hc ((H.isOpen j).mem_nhds hj)] with t htv htm hti htj
  have h0 := hv.self_of_nhds 0
  have h1 := htv 0
  have hparam : c.param (motion F c t x) = (F.φ t).e (c.param x) := (readSpec c htm).2.1
  simp only [Function.comp_apply,zero_add,hparam] at h0 h1
  rw [angle_rot _ (b x)] at h0
  rw [angle_rot _ (b (motion F c t x))] at h1
  exact frame_factor _ _ _ _ _ _ _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) _ _
    ((hL t).1.2.2 i i j j _ hi hti hj htj) h0 h1

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

def anchor (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    (y : Y) : Patch n Y := Classical.choose (smoothPatchCover (n := n) y)

def rate (F : HolFlow n Y) (f : ι → Y → ℝ) (i : ι) (y : Y) :=
  speed F f i (anchor n y) (reader (anchor n y) y)

theorem rate_chart (F : HolFlow n Y) (hf : Metric H f) (c : Patch n Y) {x}
    (hx : x ∈ c.dom) (i : ι) (hi : c.param x ∈ H.U i) :
    rate F f i (c.param x) = speed F f i c x := by
  let d := anchor n (c.param x)
  have hd : c.param x ∈ chartSet d :=
    (Classical.choose_spec (smoothPatchCover (n := n) (c.param x))).2
  obtain ⟨hy,hg,he⟩ := transition_data c d hx hd
  have hw := field_law F c d x (changeParam c d) hx hy hg he
  change connection (f i ∘ d.param) (changeParam c d x) (F.W d (changeParam c d x)) 0 = _
  rw [← hw]
  exact connection_base_change hf i c d x hx hi hd _ _

def corrected (H : LineAtlas n Y ι) (F : HolFlow n Y) (f : ι → Y → ℝ)
    (L : ℝ → ι → ι → Y → ℂ) (y : Y) (t : ℝ) :=
  relative F L f (chosenFrame H y) y t * rot (t * rate F f (chosenFrame H y) y)

theorem corrected_ne (hL : ∀ t, UnitaryLift H f (F.φ t) (L t)) (y : Y) :
    ∀ᶠ t in 𝓝 (0:ℝ), corrected H F f L y t ≠ 0 :=
  (relative_ne hL _ (chosenFrame H y).2).mono fun _ h => mul_ne_zero h (rot_ne_zero _)

theorem corrected_shift (hf : Metric H f) (hL : ∀ t, UnitaryLift H f (F.φ t) (L t))
    (c : Patch n Y) {x} (hx : x ∈ c.dom) (i : ι) (hi : c.param x ∈ H.U i) :
    Shift (relative F L f i (c.param x)) (corrected H F f L (c.param x)) (speed F f i c x) := by
  let j := chosenFrame H (c.param x)
  have h : Shift (relative F L f j (c.param x)) (corrected H F f L (c.param x))
      (rate F f j (c.param x)) := by
    refine ⟨fun t => t * rate F f j (c.param x),zero_mul _,?_,Eventually.of_forall fun _ => rfl⟩
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (rate F f j (c.param x))
  rw [rate_chart F hf c hx j j.2] at h
  simpa only [sub_add_cancel] using (frame_shift hf hL c x hx i j hi j.2).trans h
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
