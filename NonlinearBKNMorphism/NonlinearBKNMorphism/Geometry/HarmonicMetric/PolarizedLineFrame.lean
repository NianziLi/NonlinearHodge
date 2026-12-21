import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedWeights

/-!
# Local weights from a linearized polarization

In a smooth reduction frame the total polarizing line is identified
fiberwise holomorphically with the model line. The coefficient of
the identification changes a local potential by the logarithm of
the modulus of a nonzero holomorphic function along the fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized

open Filter Coupling.Global Subfibrations
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {κ : Type*} {L : LineAtlas n Y κ} {f : κ → Y → ℝ}
    {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [TopologicalSpace X] [ChartedSpace A X]
    {Q : Bochner.Line.Atlas A X} {U : Set X}

local notation "E" => Coord n

private theorem metric_smooth [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    (h : Metric L f) {j : κ} {y : Y} (hy : y ∈ L.U j) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f j) y := by
  obtain ⟨c,hc,hz⟩ := smoothPatchCover (n := n) y
  obtain ⟨hd,he,-⟩ := readSpec c hz
  have hr := smoothAt_of_complex (hc.2.contMDiffAt (c.openImage.mem_nhds hz))
  have hs := h.1 j c _ hd (by rw [he]; exact hy)
  apply ((contMDiffAt_iff_contDiffAt.mpr hs).comp y hr).congr_of_eventuallyEq
  filter_upwards [c.openImage.eventually_mem hz] with z hz
  exact congrArg (f j) (readSpec c hz).2.1.symm

/-- Identification of the total line with the model line in a
local reduction frame. The scalar transports a total frame to the
coordinate in the model frame. -/
structure LineFrame (Q : Bochner.Line.Atlas A X) (L : LineAtlas n Y κ) (U : Set X) where
  r : X → Y
  smooth : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ r x
  scalar : X → κ → X → ℂ
  nonzero : ∀ i j x, x ∈ U → x ∈ Q.U i → r x ∈ L.U j → scalar i j x ≠ 0
  regular : ∀ i j x, x ∈ U → x ∈ Q.U i → r x ∈ L.U j →
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℂ) ∞ (scalar i j) x
  change : ∀ i k j l x, x ∈ U → x ∈ Q.U i → x ∈ Q.U k → r x ∈ L.U j → r x ∈ L.U l →
    scalar k l x = L.τ j l (r x) * scalar i j x * Q.g i k x

namespace LineFrame

variable (R : LineFrame Q L U)

def localWeight (f : κ → Y → ℝ) (i x : X) : ℝ :=
  let j := (L.cover (R.r x)).choose
  f j (R.r x) - height (R.scalar i j x)

theorem read_weight (h : Metric L f) {x i : X} (hx : x ∈ U) (hi : x ∈ Q.U i)
    {j : κ} (hj : R.r x ∈ L.U j) :
    R.localWeight f i x = f j (R.r x) - height (R.scalar i j x) := by
  let l := (L.cover (R.r x)).choose
  have hl : R.r x ∈ L.U l := (L.cover (R.r x)).choose_spec
  change f l (R.r x) - height (R.scalar i l x) = _
  rw [R.change i i j l x hx hi hi hj hl,Q.diag i x hi,mul_one,
    height_mul (L.nonzero _ _ _ hj hl) (R.nonzero _ _ _ hx hi hj),h.2 _ _ _ hj hl]
  ring

theorem change_weight (h : Metric L f) {x i k : X} (hx : x ∈ U)
    (hi : x ∈ Q.U i) (hk : x ∈ Q.U k) :
    R.localWeight f i x = R.localWeight f k x + height (Q.g i k x) := by
  obtain ⟨j,hj⟩ := L.cover (R.r x)
  have hjj : L.τ j j (R.r x) = 1 :=
    mul_left_cancel₀ (L.nonzero _ _ _ hj hj) ((L.cocycle _ _ _ _ hj hj hj).trans
      (mul_one _).symm)
  rw [R.read_weight h hx hi hj,R.read_weight h hx hk hj,R.change i k j j x hx hi hk hj hj,
    hjj,one_mul,height_mul (R.nonzero _ _ _ hx hi hj) (Q.g_ne hi hk)]
  ring

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

def weight (ho : IsOpen U) (h : Metric L f) : Weight Q U where
  w := R.localWeight f
  change i k x hx hi hk := R.change_weight h hx hi hk
  smooth i x hx hi := by
    obtain ⟨j,hj⟩ := L.cover (R.r x)
    have hs := (metric_smooth h hj).comp x (R.smooth x hx)
    have hn := R.nonzero i j x hx hi hj
    have hh : ContDiffAt ℝ ∞ height (R.scalar i j x) :=
      ((contDiffAt_id.norm ℂ hn).log (norm_ne_zero_iff.mpr hn)).div_const _
    apply (hs.sub ((contMDiffAt_iff_contDiffAt.mpr hh).comp x
      (R.regular i j x hx hi hj))).congr_of_eventuallyEq
    filter_upwards [ho.eventually_mem hx,(Q.opened i).eventually_mem hi,
      (R.smooth x hx).continuousAt.eventually ((L.isOpen j).eventually_mem hj)]
      with y hy hiy hjy
    exact R.read_weight h hy hiy hjy

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
/-- The metric in the local reduction frame has exactly the required
curvature on every fiber, including any overlap isometry. -/
theorem vertical {om : Forms n Y} (h : Metric L f) (he : ChernEquals L om f)
    (ho : IsOpen U) {p : Coord n → X} {c : Patch n Y} {z : Coord n}
    (hc : z ∈ c.dom) (hp : ContinuousAt p z) (hx : p z ∈ U)
    (k : Bihol n Y) (hk : pull k om = om)
    (hr : ∀ᶠ y in 𝓝 z, R.r (p y) = k.e (c.param y))
    (hh : ∀ i j, p z ∈ Q.U i → R.r (p z) ∈ L.U j →
      ContDiffAt ℂ ∞ (R.scalar i j ∘ p) z) (v w : Coord n) :
    curvature (R.localWeight f (p z) ∘ p) z v w = om c z v w := by
  let i := p z
  have hi : p z ∈ Q.U i := Q.center _
  obtain ⟨j,hj⟩ := L.cover (R.r (p z))
  have hj' : (move k c).param z ∈ L.U j := by
    change k.e (c.param z) ∈ L.U j
    rw [← hr.self_of_nhds]
    exact hj
  have hs := h.1 j (move k c) z hc hj'
  have hn := R.nonzero _ _ _ hx hi hj
  have hz := hh _ _ hi hj
  have h' : R.localWeight f (p z) ∘ p =ᶠ[𝓝 z]
      (f j ∘ (move k c).param) - (height ∘ (R.scalar i j ∘ p)) := by
    filter_upwards [hr,hp.eventually (ho.eventually_mem hx),
      hp.eventually ((Q.opened i).eventually_mem hi),
      ((R.smooth _ hx).continuousAt.comp hp).eventually ((L.isOpen j).eventually_mem hj)]
      with y hy hyU hyi hyj
    change R.localWeight f i (p y) = f j (k.e (c.param y)) - _
    rw [R.read_weight h hyU hyi hyj,hy]
    rfl
  rw [curvature_germ h',curvature_sub hs (height_phase_germ hz hn).1,
    height_flat hz hn,sub_zero]
  exact (he j (move k c) z hc hj' v w).trans
    (congrArg (fun F : Forms n Y => F c z v w) hk)

end LineFrame

end NonlinearBKNMorphism.Polarized
