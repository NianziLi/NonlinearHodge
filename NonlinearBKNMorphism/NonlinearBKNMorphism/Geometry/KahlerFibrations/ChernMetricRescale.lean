import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernCircleAtlas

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

variable {n : ℕ}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
  {ι : Type*}


variable {H : LineAtlas n Y ι} {om : Forms n Y} {f : ι → Y → ℝ}
  {k : Bihol n Y} {L : ι → ι → Y → ℂ}

def defect (f : ι → Y → ℝ) (k : Bihol n Y) (L : ι → ι → Y → ℂ) (i j : ι) (y : Y) : ℝ :=
  f j (k.e y) - f i y - height (L i j y)

theorem defect_congr (hf : Metric H f) (hL : HolLift H k L) (i j p q : ι) (y : Y)
    (hi : y ∈ H.U i) (hj : k.e y ∈ H.U j) (hp : y ∈ H.U p) (hq : k.e y ∈ H.U q) :
    defect f k L i j y = defect f k L p q y := by
  have h := congrArg height (hL.2.2 i j p q y hi hj hp hq)
  rw [height_mul (hL.1 p q y hp hq) (H.nonzero i p y hi hp),
    height_mul (H.nonzero j q _ hj hq) (hL.1 i j y hi hj)] at h
  unfold defect
  linarith only [h,hf.2 i p y hi hp,hf.2 j q _ hj hq]

/-- Minus the logarithm of the pulled-back metric ratio, divided by 2π. -/
def RepresentsDefect (H : LineAtlas n Y ι) (f : ι → Y → ℝ) (k : Bihol n Y)
    (L : ι → ι → Y → ℂ) (r : Y → ℝ) : Prop :=
  ∀ i j y, y ∈ H.U i → k.e y ∈ H.U j → r y = defect f k L i j y

theorem global_defect (hf : Metric H f) (hL : HolLift H k L) :
    ∃ r, RepresentsDefect H f k L r := by
  choose s hs using H.cover
  exact ⟨fun y => defect f k L (s y) (s (k.e y)) y, fun i j y hi hj =>
    defect_congr hf hL _ _ _ _ _ (hs _) (hs _) hi hj⟩

variable {r : Y → ℝ}

theorem defect_chart (hr : RepresentsDefect H f k L r)
    (c : Patch n Y) {x} (hx : x ∈ c.dom) (i j : ι)
    (hi : c.param x ∈ H.U i) (hj : k.e (c.param x) ∈ H.U j) :
    r ∘ c.param =ᶠ[𝓝 x] (f j ∘ k.e ∘ c.param - f i ∘ c.param) - height ∘ (L i j ∘ c.param) := by
  have hc := (c.hol _ hx).continuousAt
  filter_upwards [hc ((H.isOpen i).mem_nhds hi),
    (k.e.continuous.continuousAt.comp hc) ((H.isOpen j).mem_nhds hj)] with z hz hz'
  exact hr i j _ hz hz'

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

theorem defect_smooth (hf : Metric H f) (hL : HolLift H k L)
    (hr : RepresentsDefect H f k L r) : SmoothPotential (n := n) r := by
  have h (c : Patch n Y) (x) (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ (r ∘ c.param) x := by
    obtain ⟨i,hi⟩ := H.cover (c.param x)
    obtain ⟨j,hj⟩ := H.cover (k.e (c.param x))
    have hf₁ := hf.1 i c x hx hi
    have hf₂ := hf.1 j (move k c) x hx hj
    have hh := (height_phase_germ (hL.2.1 i j c x hx hi hj) (hL.1 i j _ hi hj)).1
    exact ((hf₂.sub hf₁).sub hh).congr_of_eventuallyEq (defect_chart hr c hx i j hi hj)
  refine ⟨continuous_iff_continuousAt.mpr ?_,fun c x hx => (h c x hx).contDiffWithinAt⟩
  intro y
  obtain ⟨c,_,hy⟩ := smoothPatchCover (n := n) y
  apply ((h c _ (readSpec c hy).1).continuousAt.comp (readSpec c hy).2.2.continuousAt).congr
  filter_upwards [c.openImage.mem_nhds hy] with z hz
  exact congrArg r (readSpec c hz).2.1

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem defect_flat (hf : Metric H f) (he : ChernEquals H om f)
    (hk : pull k om = om) (hL : HolLift H k L)
    (hr : RepresentsDefect H f k L r) (c : Patch n Y) (x) (hx : x ∈ c.dom) (v w : Coord n) :
    2 * ddc r c x v w = 0 := by
  obtain ⟨i,hi⟩ := H.cover (c.param x)
  obtain ⟨j,hj⟩ := H.cover (k.e (c.param x))
  have hf₁ := hf.1 i c x hx hi
  have hf₂ := hf.1 j (move k c) x hx hj
  have hu := hL.2.1 i j c x hx hi hj
  have hn : (L i j ∘ c.param) x ≠ 0 := hL.1 i j _ hi hj
  have hh := (height_phase_germ hu hn).1
  have hp : ddc r c x v w = ddc (f j) (move k c) x v w - ddc (f i) c x v w := by
    change curvature (r ∘ c.param) x v w = _
    refine (curvature_germ (defect_chart hr c hx i j hi hj) v w).trans ?_
    have hf' : ContDiffAt ℝ ∞ (f j ∘ k.e ∘ c.param) x := hf₂
    have hs : ContDiffAt ℝ ∞ (f j ∘ k.e ∘ c.param - f i ∘ c.param) x := hf'.sub hf₁
    rw [curvature_sub hs hh,curvature_sub hf' hf₁,height_flat hu hn,sub_zero]
    rfl
  have hk' : om (move k c) x v w = om c x v w := by
    change pull k om c x v w = _
    rw [hk]
  rw [hp,he j (move k c) x hx hj,he i _ _ hx hi,hk',sub_self,mul_zero]

/-- Rescale on the source component, without assuming k fixes each
component. This is the inverse square root of the metric ratio. -/
def rescale (L : ι → ι → Y → ℂ) (r : Y → ℝ) (i j : ι) (y : Y) : ℂ :=
  (Real.exp (Real.pi * r y) : ℂ) * L i j y

variable [CompactSpace Y] [T2Space Y]

theorem defect_locally_constant (ho : Kahler om) (hf : Metric H f) (he : ChernEquals H om f)
    (hk : pull k om = om) (hL : HolLift H k L) (hr : RepresentsDefect H f k L r)
    (y : Y) : ∀ᶠ z in 𝓝 y, r z = r y := by
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  have h := (ComplexFiberBundle.Geometry.Mabuchi.ClassGeometry.kernelFromKahler
    om ho r (defect_smooth hf hL hr)).1.mp (defect_flat hf he hk hL hr)
  filter_upwards [isOpen_connectedComponent.mem_nhds
    (mem_connectedComponent (x := y))] with z hz
  exact h y z hz

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem rescaled_hol (hL : HolLift H k L)
    (hr : ∀ y, ∀ᶠ z in 𝓝 y, r z = r y) : HolLift H k (rescale L r) := by
  refine ⟨fun i j y hi hj => ?_,fun i j c x hx hi hj => ?_,
    fun i j i' j' y hi hj hi' hj' => ?_⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hL.1 i j y hi hj)
  · have hh : ContDiffAt ℂ ∞
        (fun z => (Real.exp (Real.pi * r (c.param x)) : ℂ) * L i j (c.param z)) x :=
      contDiffAt_const.mul (hL.2.1 i j c x hx hi hj)
    apply hh.congr_of_eventuallyEq
    filter_upwards [(c.hol _ hx).continuousAt.tendsto.eventually (hr (c.param x))] with z hz
    simp only [Function.comp_apply,rescale,hz]
  · unfold rescale
    rw [mul_assoc,hL.2.2 _ _ _ _ _ hi hj hi' hj',mul_left_comm]

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem rescaled_height (hL : HolLift H k L) (hr : RepresentsDefect H f k L r)
    (i j : ι) (y : Y) (hi : y ∈ H.U i) (hj : k.e y ∈ H.U j) :
    f j (k.e y) = f i y + height (rescale L r i j y) := by
  rw [rescale,height_mul (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (hL.1 i j y hi hj),height_exp,hr i j y hi hj,defect]
  ring

theorem isometric_lift (ho : Kahler om) (hf : Metric H f) (he : ChernEquals H om f)
    (hk : Stabilizes H om k) : ∃ L, UnitaryLift H f k L := by
  obtain ⟨hp,L,hL⟩ := hk
  obtain ⟨r,hr⟩ := global_defect hf hL
  have hs := rescaled_hol hL (defect_locally_constant ho hf he hp hL hr)
  have ht := rescaled_height hL hr
  refine ⟨rescale L r,hs,fun i j y hi hj =>
    lengthSq_change (hs.1 _ _ y hi hj) (ht _ _ y hi hj),fun i j c x hx hi hj => ?_⟩
  apply unitary_change (hs.2.1 i j c x hx hi hj) (hs.1 i j _ hi hj) (hf.1 i c x hx hi)
  have hc := (c.hol _ hx).continuousAt
  filter_upwards [hc ((H.isOpen i).mem_nhds hi),
    (k.e.continuous.continuousAt.comp hc) ((H.isOpen j).mem_nhds hj)] with z hz hz'
  exact ht i j _ hz hz'
end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
