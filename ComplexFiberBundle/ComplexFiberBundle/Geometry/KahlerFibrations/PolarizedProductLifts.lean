import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameGroups
import ComplexFiberBundle.Geometry.KahlerFibrations.RegularFrameCocycles

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι κ : Type*} {S X : ComplexManifold.{0}}

/-- Holomorphic line bundle on the total space, written in local frames.
A coordinate in frame i is multiplied by τ i j to give its coordinate in frame j. -/
structure TotalLineAtlas (X : ComplexManifold.{0}) (κ : Type*) where
  U : κ → Set X.carrier
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  τ : κ → κ → X.carrier → ℂ
  nonzero : ∀ i j x, x ∈ U i → x ∈ U j → τ i j x ≠ 0
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → τ j k x * τ i j x = τ i k x
  hol : ∀ i j x, x ∈ U i → x ∈ U j →
    ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) ∞ (τ i j) x

/-- Local expression of an isomorphism from L to the pullback of H along a. -/
structure LiftMultipliers (H : TotalLineAtlas X κ) (L : LineAtlas n Y ι)
    (a : Y → X.carrier) (F : ι → κ → Y → ℂ) : Prop where
  nz : ∀ i k y, y ∈ L.U i → a y ∈ H.U k → F i k y ≠ 0
  hol : ∀ i k (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ L.U i → a (c.param x) ∈ H.U k →
    ContDiffAt ℂ ∞ (F i k ∘ c.param) x
  compat : ∀ i k i' k' y, y ∈ L.U i → a y ∈ H.U k → y ∈ L.U i' → a y ∈ H.U k' →
    F i' k' y * L.τ i i' y = H.τ k k' (a y) * F i k y

/-- The fiber map a is holomorphic and identifies the given polarization
on Y with the restriction of H. -/
def FiberLift (H : TotalLineAtlas X κ) (L : LineAtlas n Y ι) (a : Y → X.carrier) : Prop :=
  MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,X.model) a ∧ ∃ F, LiftMultipliers H L a F

variable {H : TotalLineAtlas X κ} {L : LineAtlas n Y ι} {a b : Y → X.carrier}

private theorem diagL {i : ι} {y : Y} (hi : y ∈ L.U i) : L.τ i i y = 1 :=
  mul_right_cancel₀ (L.nonzero i i y hi hi) (by rw [L.cocycle i i i y hi hi hi, one_mul])

private theorem diagH {k : κ} {x : X.carrier} (hk : x ∈ H.U k) : H.τ k k x = 1 :=
  mul_right_cancel₀ (H.nonzero k k x hk hk) (by rw [H.cocycle k k k x hk hk hk, one_mul])

variable [BorelSpace Y]

/-- In a common total frame the quotient of the two local multipliers
lifts g. The quotient is independent of that frame, even when the frame
chosen pointwise jumps. -/
theorem FiberLift.compare (ha : FiberLift H L a) (hb : FiberLift H L b)
    (g : Bihol n Y) (hg : a ∘ g.e = b) : ∃ F, HolLift L g F := by
  subst b
  obtain ⟨da,A,hA⟩ := ha
  obtain ⟨db,B,hB⟩ := hb
  choose m hm using fun y => H.cover (a (g.e y))
  let F := fun i j y => B i (m y) y / A j (m y) (g.e y)
  have change (i j i' j' : ι) (k k' : κ) (y : Y) (hi : y ∈ L.U i) (hj : g.e y ∈ L.U j)
      (hi' : y ∈ L.U i') (hj' : g.e y ∈ L.U j')
      (hk : a (g.e y) ∈ H.U k) (hk' : a (g.e y) ∈ H.U k') :
      B i' k' y / A j' k' (g.e y) * L.τ i i' y =
        L.τ j j' (g.e y) * (B i k y / A j k (g.e y)) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc,
      div_eq_div_iff (hA.nz j' k' _ hj' hk') (hA.nz j k _ hj hk),
      hB.compat i k i' k' y hi hk hi' hk']
    change H.τ k k' (a (g.e y)) * B i k y * A j k (g.e y) = _
    calc
      _ = (H.τ k k' (a (g.e y)) * A j k (g.e y)) * B i k y := by ring
      _ = _ := by rw [← hA.compat j k j' k' _ hj hk hj' hk']; ring
  refine ⟨F,fun i j y hi hj => div_ne_zero (hB.nz _ _ y hi (hm y))
    (hA.nz _ _ _ hj (hm y)),?_,fun i j i' j' y hi hj hi' hj' =>
      change i j i' j' _ _ y hi hj hi' hj' (hm y) (hm y)⟩
  intro i j c x hx hi hj
  let k := m (c.param x)
  have hk : (a ∘ g.e) (c.param x) ∈ H.U k := hm _
  have h := (hB.hol i k c x hx hi hk).div (hA.hol j k (move g c) x hx hj hk)
    (hA.nz j k _ hj hk)
  apply h.congr_of_eventuallyEq
  filter_upwards [(c.hol _ hx).continuousAt.eventually ((L.isOpen i).eventually_mem hi),
    ((move g c).hol _ hx).continuousAt.eventually ((L.isOpen j).eventually_mem hj),
    ((db _).continuousAt.comp (c.hol _ hx).continuousAt).eventually
      ((H.isOpen k).eventually_mem hk)] with z hi' hj' hk'
  simpa only [diagL hi',diagL (show g.e (c.param z) ∈ L.U j from hj'),mul_one,one_mul]
    using! change i j i j k (m (c.param z)) (c.param z) hi' hj' hi' hj' hk' (hm _)

/-- Composition of the two bundle maps in a frame of the middle line bundle. -/
theorem FiberLift.precomp (ha : FiberLift H L a) (g : polarizedGroup L) :
    FiberLift H L (a ∘ g.val.e) := by
  obtain ⟨da,A,hA⟩ := ha
  obtain ⟨B,hB⟩ := g.property
  choose m hm using fun y => L.cover (g.val.e y)
  let F := fun i k y => A (m y) k (g.val.e y) * B i (m y) y
  have change (i i' : ι) (k k' : κ) (r t : ι) (y : Y)
      (hi : y ∈ L.U i) (hk : a (g.val.e y) ∈ H.U k)
      (hi' : y ∈ L.U i') (hk' : a (g.val.e y) ∈ H.U k')
      (hr : g.val.e y ∈ L.U r) (ht : g.val.e y ∈ L.U t) :
      A t k' (g.val.e y) * B i' t y * L.τ i i' y =
        H.τ k k' (a (g.val.e y)) * (A r k (g.val.e y) * B i r y) := by
    rw [mul_assoc,hB.2.2 i r i' t y hi hr hi' ht,← mul_assoc,
      hA.compat r k t k' _ hr hk ht hk',mul_assoc]
  have d := da.comp g.val.hol
  refine ⟨d,F,fun i k y hi hk => mul_ne_zero (hA.nz _ _ _ (hm y) hk)
    (hB.1 _ _ _ hi (hm y)),?_,fun i k i' k' y hi hk hi' hk' =>
      change i i' k k' _ _ y hi hk hi' hk' (hm y) (hm y)⟩
  intro i k c x hx hi hk
  let r := m (c.param x)
  have hr : g.val.e (c.param x) ∈ L.U r := hm _
  have h := (hA.hol r k (move g.val c) x hx hr hk).mul (hB.2.1 i r c x hx hi hr)
  apply h.congr_of_eventuallyEq
  filter_upwards [(c.hol _ hx).continuousAt.eventually ((L.isOpen i).eventually_mem hi),
    ((d _).continuousAt.comp (c.hol _ hx).continuousAt).eventually
      ((H.isOpen k).eventually_mem hk),
    ((move g.val c).hol _ hx).continuousAt.eventually ((L.isOpen r).eventually_mem hr)]
      with z hi' hk' hr'
  simpa only [diagL hi',diagH (show a (g.val.e (c.param z)) ∈ H.U k from hk'),mul_one,one_mul]
    using! change i i k k r (m (c.param z)) (c.param z) hi' hk' hi' hk' hr' (hm _)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
