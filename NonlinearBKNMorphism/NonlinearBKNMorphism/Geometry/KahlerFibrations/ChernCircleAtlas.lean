import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernAngularCalculus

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

/-- A holomorphic line bundle in Čech coordinates. A fiber coordinate
in frame i becomes τ i j y times that coordinate in frame j. -/
structure LineAtlas (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] (ι : Type*) where
  U : ι → Set Y
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ y, ∃ i, y ∈ U i
  τ : ι → ι → Y → ℂ
  nonzero : ∀ i j y, y ∈ U i → y ∈ U j → τ i j y ≠ 0
  cocycle : ∀ i j k y, y ∈ U i → y ∈ U j → y ∈ U k → τ j k y * τ i j y = τ i k y
  hol : ∀ i j (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ U i → c.param x ∈ U j →
    ContDiffAt ℂ ∞ (τ i j ∘ c.param) x

variable (H : LineAtlas n Y ι)

/-- The squared Hermitian length of a local fiber coordinate. -/
def lengthSq (a : ℝ) (z : ℂ) : ℝ := Real.exp (-2 * Real.pi * a) * ‖z‖ ^ 2

/-- Smooth real weights fᵢ for a Hermitian metric with local squared
length exp(−2π fᵢ) |z|². The logarithmic transition law is additive. -/
def Metric (f : ι → Y → ℝ) : Prop :=
  (∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
    ContDiffAt ℝ ∞ (f i ∘ c.param) x) ∧
  ∀ i j y, y ∈ H.U i → y ∈ H.U j → f j y = f i y + height (H.τ i j y)

/-- Membership in the real first Chern class in the de Rham model. A
reference metric represents the class via i∂∂̄ of its local weights.
The difference is the exterior derivative of a global smooth one-form. -/
def InChernClass (om : Forms n Y) : Prop :=
  ∃ (f : ι → Y → ℝ) (a : OneForm n Y), Metric H f ∧ SmoothCovectorField a ∧
    ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → ∀ v w,
      om c x v w - ddc (f i) c x v w = localExterior (a c) x v w

/-- Local nonzero holomorphic functions for a lift of k, expressed from
source frame i to target frame j. The last equation is commutation with
both frame changes, hence descent to a complex-linear bundle isomorphism. -/
def HolLift (k : Bihol n Y) (L : ι → ι → Y → ℂ) : Prop :=
  (∀ i j y, y ∈ H.U i → k.e y ∈ H.U j → L i j y ≠ 0) ∧
  (∀ i j (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → k.e (c.param x) ∈ H.U j →
    ContDiffAt ℂ ∞ (L i j ∘ c.param) x) ∧
  ∀ i j i' j' y, y ∈ H.U i → k.e y ∈ H.U j → y ∈ H.U i' → k.e y ∈ H.U j' →
    L i' j' y * H.τ i i' y = H.τ j j' (k.e y) * L i j y

variable [BorelSpace Y]

def Stabilizes (om : Forms n Y) (k : Bihol n Y) : Prop :=
  pull k om = om ∧ ∃ L, HolLift H k L

def ChernEquals (om : Forms n Y) (f : ι → Y → ℝ) : Prop :=
  ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → ∀ v w,
    ddc (f i) c x v w = om c x v w

def UnitaryLift (f : ι → Y → ℝ) (k : Bihol n Y) (L : ι → ι → Y → ℂ) : Prop :=
  HolLift H k L ∧
  (∀ i j y, y ∈ H.U i → k.e y ∈ H.U j → ∀ z,
    lengthSq (f j (k.e y)) (L i j y * z) = lengthSq (f i y) z) ∧
  ∀ i j (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → k.e (c.param x) ∈ H.U j →
    PreservesAt (f i ∘ c.param) (f j ∘ (move k c).param) (L i j ∘ c.param) x

variable {H} {f : ι → Y → ℝ} {om : Forms n Y}

theorem lengthSq_change {a b : ℝ} {u : ℂ} (hu : u ≠ 0) (h : b = a + height u)
    (z : ℂ) : lengthSq b (u*z) = lengthSq a z := by
  have he : -2 * Real.pi * b =
      -2 * Real.pi * a - (Real.log ‖u‖ + Real.log ‖u‖) := by
    rw [h,height]
    field_simp
    ring
  unfold lengthSq
  rw [he,Real.exp_sub,Real.exp_add,Real.exp_log (norm_pos_iff.mpr hu),norm_mul]
  field_simp

theorem lengthSq_angle (a t : ℝ) : lengthSq a (angleVector a t) = 1 := by
  unfold lengthSq angleVector
  rw [Complex.norm_exp]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero]
  rw [sq,← Real.exp_add,← Real.exp_add]
  ring_nf
  exact Real.exp_zero

theorem unit_coordinates {a : ℝ} {z : ℂ} (hz : lengthSq a z = 1) :
    ∃ t, z = angleVector a t := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp [lengthSq] at hz
  have he := congrArg Real.log hz
  rw [lengthSq,Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),
    Real.log_exp,Real.log_pow,Real.log_one] at he
  have ha : height z = a := by
    rw [height,div_eq_iff Real.pi_ne_zero]
    norm_num at he
    linarith
  let l := fun _ : Coord 0 => Complex.log z
  refine ⟨phase l 0,?_⟩
  have hh := exp_height_phase l 0
  change angleVector (height (Complex.exp (Complex.log z))) _ =
    Complex.exp (Complex.log z) at hh
  rw [Complex.exp_log hn,ha] at hh
  exact hh.symm

omit [BorelSpace Y] in
theorem metric_change (hf : Metric H f) (i j : ι) (y : Y)
    (hi : y ∈ H.U i) (hj : y ∈ H.U j) (z : ℂ) :
    lengthSq (f j y) (H.τ i j y * z) = lengthSq (f i y) z :=
  lengthSq_change (H.nonzero i j y hi hj) (hf.2 i j y hi hj) z

omit [BorelSpace Y] in
theorem metric_preserves (hf : Metric H f) (i j : ι) (c : Patch n Y)
    (x) (hx : x ∈ c.dom) (hi : c.param x ∈ H.U i) (hj : c.param x ∈ H.U j) :
    PreservesAt (f i ∘ c.param) (f j ∘ c.param) (H.τ i j ∘ c.param) x := by
  apply unitary_change (H.hol i j c x hx hi hj) (H.nonzero i j _ hi hj) (hf.1 i c x hx hi)
  have hc := (c.hol _ hx).continuousAt
  filter_upwards [hc ((H.isOpen i).mem_nhds hi),hc ((H.isOpen j).mem_nhds hj)] with y hy hy'
  exact hf.2 i j _ hy hy'

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

omit [BorelSpace Y] in
theorem connection_base_change (hf : Metric H f) (i : ι) (c d : Patch n Y) (x)
    (hx : x ∈ c.dom) (hi : c.param x ∈ H.U i) (hd : c.param x ∈ chartSet d)
    (v : Coord n) (s : ℝ) :
    connection (f i ∘ d.param) (changeParam c d x)
      (fderiv ℝ (changeParam c d) x v) s = connection (f i ∘ c.param) x v s := by
  obtain ⟨hy,hg,ht⟩ := transition_data c d hx hd
  have hi' : d.param (changeParam c d x) ∈ H.U i := by rw [← ht.self_of_nhds]; exact hi
  have he : f i ∘ c.param =ᶠ[𝓝 x] (f i ∘ d.param) ∘ changeParam c d :=
    ht.mono fun _ h => congrArg (f i) h
  have hj := hg.hasFDerivAt.restrictScalars ℝ
  have h := (hf.1 i d _ hy hi').differentiableAt (by simp)
  unfold connection
  rw [he.fderiv_eq,(h.hasFDerivAt.comp x hj).fderiv,hj.fderiv]
  simp [map_smul]

/-- Coordinate conditions defining the normalized connection on the unit
circle. Points are represented by (x,t) in an angular chart, modulo
translation by integers and the indicated changes of frame. The formula
is independent of t and affine in the base derivatives of the weights. -/
def NormalizedConnection (H : LineAtlas n Y ι) (om : Forms n Y) (f : ι → Y → ℝ) : Prop :=
  (∀ i j y, y ∈ H.U i → y ∈ H.U j → ∀ z,
    lengthSq (f j y) (H.τ i j y * z) = lengthSq (f i y) z) ∧
  (∀ a t, lengthSq a (angleVector a t) = 1) ∧
  (∀ a z, lengthSq a z = 1 → ∃ t, z = angleVector a t) ∧
  (∀ a t s, angleVector a t = angleVector a s ↔ ∃ m : ℤ, t = s + m) ∧
  (∀ i j (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → c.param x ∈ H.U j →
    PreservesAt (f i ∘ c.param) (f j ∘ c.param) (H.τ i j ∘ c.param) x) ∧
  (∀ i (c d : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → c.param x ∈ chartSet d →
    ∀ v s, connection (f i ∘ d.param) (changeParam c d x) (fderiv ℝ (changeParam c d) x v) s =
      connection (f i ∘ c.param) x v s) ∧
  ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
    connection (f i ∘ c.param) x 0 1 = 1 ∧
    (∀ v s, ContDiffAt ℝ ∞ (fun z => connection (f i ∘ c.param) z v s) x) ∧
    ∀ v w s t, fderiv ℝ (fun z => connection (f i ∘ c.param) z w t) x v -
      fderiv ℝ (fun z => connection (f i ∘ c.param) z v s) x w = om c x v w

omit [BorelSpace Y] in
theorem circle_connection (hf : Metric H f) (he : ChernEquals H om f) :
    NormalizedConnection H om f := by
  refine ⟨metric_change hf,lengthSq_angle,fun _ _ => unit_coordinates,angleVector_eq_iff,
    metric_preserves hf,connection_base_change hf,fun i c x hx hi => ?_⟩
  have h := hf.1 i c x hx hi
  refine ⟨by simp [connection],fun v s => ?_,fun v w s t => ?_⟩
  · have hd : ContDiffAt ℝ ∞ (fderiv ℝ (f i ∘ c.param)) x := h.fderiv_right (by simp)
    exact contDiffAt_const.sub ((hd.clm_apply contDiffAt_const).div_const _)
  · exact (connection_curvature h v w s t).trans (he i c x hx hi v w)

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem curvature_defect_type {a : OneForm n Y} (ho : Kahler om) (hf : Metric H f)
    (he : ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → ∀ v w,
      om c x v w - ddc (f i) c x v w = localExterior (a c) x v w)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) (v w : Coord n) :
    localExterior (a c) x (Complex.I • v) (Complex.I • w) = localExterior (a c) x v w := by
  obtain ⟨i,hi⟩ := H.cover (c.param x)
  have ht : ddc (f i) c x (Complex.I • v) (Complex.I • w) = ddc (f i) c x v w :=
    curvature_type (hf.1 i c x hx hi) v w
  rw [← he i c _ hx hi,← he i c _ hx hi,ht,((ho.1 c).2.2 x hx).2.1]

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem metric_from_potential {a : OneForm n Y} (hf : Metric H f)
    (he : ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i → ∀ v w,
      om c x v w - ddc (f i) c x v w = localExterior (a c) x v w)
    {u : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (hd : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      ddc u c x v w = localExterior (a c) x v w) :
    Metric H (fun i => f i + u) ∧ ChernEquals H om (fun i => f i + u) := by
  have hs (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (hu.2 c).contDiffAt (c.openDom.mem_nhds hx)
  refine ⟨⟨fun i c x hx hi => (hf.1 i c x hx hi).add (hs c x hx),fun i j y hi hj => ?_⟩,
    fun i c x hx hi v w => ?_⟩
  · simp only [Pi.add_apply,hf.2 i j y hi hj]
    ring
  · have ht : ddc (f i + u) c x v w = ddc (f i) c x v w + ddc u c x v w :=
      curvature_add (hf.1 i c x hx hi) (hs c x hx) v w
    rw [ht,hd c x hx,← he i c x hx hi]
    ring

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
