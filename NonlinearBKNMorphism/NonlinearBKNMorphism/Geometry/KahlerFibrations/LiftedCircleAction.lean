import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolomorphicLineFlow

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι} {f : ι → Y → ℝ}

/-- The total space of the glued line bundle, including the zero section. -/
abbrev LineTotal (H : LineAtlas n Y ι) := Σ y : Y, ↥(fiber H y)

/-- The global map associated to a holomorphic lift, linear on every fiber. -/
def liftLine {k : Bihol n Y} {M : ι → ι → Y → ℂ} (hM : HolLift H k M) :
    LineTotal H ≃ LineTotal H :=
  Equiv.sigmaCongr k.e.toEquiv (fun y => (liftAt hM y).toEquiv)

def circleIncl (H : LineAtlas n Y ι) (f : ι → Y → ℝ) :
    CircleBundle H f → LineTotal H := fun p => ⟨p.1, p.2.val⟩

theorem circleIncl_injective (H : LineAtlas n Y ι) (f : ι → Y → ℝ) :
    Function.Injective (circleIncl H f) := by
  rintro ⟨y, z⟩ ⟨y', z'⟩ he
  have h : y = y' := congrArg Sigma.fst he
  subst y'
  apply congrArg (Sigma.mk (β := unitCircle H f) y)
  apply Subtype.ext
  exact eq_of_heq (Sigma.mk.inj he).2

/-- To compare total-space points over propositionally equal base points
it suffices to compare their scalar coordinates in a common frame. -/
private theorem total_eq {y y' : Y} {z : fiber H y} {z' : fiber H y'} (h : y = y')
    (he : ∀ i : ι, ∀ hi : y ∈ H.U i, ∀ hi' : y' ∈ H.U i,
      fiberChart (H := H) ⟨i, hi⟩ z = fiberChart (H := H) ⟨i, hi'⟩ z') :
    (⟨y,z⟩ : LineTotal H) = ⟨y',z'⟩ := by
  subst y'
  obtain ⟨i, hi⟩ := H.cover y
  apply congrArg (Sigma.mk (β := fun u => ↥(fiber H u)) y)
  exact (fiberChart (H := H) ⟨i, hi⟩).injective (he i hi hi)

variable [BorelSpace Y]

theorem circleIncl_lift {k : Bihol n Y} {M : ι → ι → Y → ℂ} (hf : Metric H f)
    (hM : UnitaryLift H f k M) (p : CircleBundle H f) :
    circleIncl H f (liftCircle hf hM p) = liftLine hM.1 (circleIncl H f p) := rfl

/-- The pointwise multiplier identities give the group law on the
glued line, without choosing compatible frames along the whole orbit. -/
private theorem total_laws (F : HolFlow n Y) (L : ℝ → ι → ι → Y → ℂ)
    (hL : ∀ t, UnitaryLift H f (F.φ t) (L t))
    (h0 : ∀ i y, y ∈ H.U i → L 0 i i y = 1)
    (ha : ∀ t u i j k y, y ∈ H.U i → (F.φ u).e y ∈ H.U j → (F.φ (t+u)).e y ∈ H.U k →
      L (t+u) i k y = L t j k ((F.φ u).e y) * L u i j y) :
    (∀ p, liftLine (hL 0).1 p = p) ∧
    ∀ t u p, liftLine (hL (t+u)).1 p = liftLine (hL t).1 (liftLine (hL u).1 p) := by
  constructor
  · rintro ⟨y,z⟩
    change (⟨(F.φ 0).e y, liftAt (hL 0).1 y z⟩ : LineTotal H) = ⟨y,z⟩
    apply total_eq (F.zero y)
    intro i hi hi'
    rw [liftAt_coord (hL 0).1 ⟨i,hi'⟩ ⟨i,hi⟩]
    exact (congrArg (· * fiberChart (H := H) ⟨i,hi'⟩ z) (h0 i y hi')).trans (one_mul _)
  · rintro t u ⟨y,z⟩
    change (⟨(F.φ (t+u)).e y, liftAt (hL (t+u)).1 y z⟩ : LineTotal H) =
      ⟨(F.φ t).e ((F.φ u).e y), liftAt (hL t).1 _ (liftAt (hL u).1 y z)⟩
    apply total_eq (F.add t u y)
    intro k hk hk'
    let i := chosenFrame H y
    let j := chosenFrame H ((F.φ u).e y)
    rw [liftAt_coord (hL (t+u)).1 i ⟨k,hk⟩, liftAt_coord (hL t).1 j ⟨k,hk'⟩,
      liftAt_coord (hL u).1 i j]
    exact (congrArg (· * fiberChart i z) (ha t u i j k y i.2 j.2 hk)).trans (mul_assoc _ _ _)

/-- A one-parameter action on the entire line bundle and its restriction
to the unit circle. The coordinate formulas refer to these same maps. -/
structure LineAction (H : LineAtlas n Y ι) (F : HolFlow n Y) (f : ι → Y → ℝ)
    (hf : Metric H f) (L : ℝ → ι → ι → Y → ℂ)
    (hL : ∀ t, UnitaryLift H f (F.φ t) (L t)) : Prop where
  base : ∀ t p, (liftLine (hL t).1 p).1 = (F.φ t).e p.1
  zero : ∀ p, liftLine (hL 0).1 p = p
  add : ∀ t u p, liftLine (hL (t+u)).1 p = liftLine (hL t).1 (liftLine (hL u).1 p)
  zero_section : ∀ t y, liftLine (hL t).1 ⟨y, 0⟩ = ⟨(F.φ t).e y, 0⟩
  coord : ∀ t y (i : FrameAt H y) (j : FrameAt H ((F.φ t).e y)) (z : fiber H y),
    fiberChart j (liftLine (hL t).1 ⟨y,z⟩).2 = L t i j y * fiberChart i z
  isometry : ∀ t y (z : fiber H y),
    normSq H f ((F.φ t).e y) (liftLine (hL t).1 ⟨y,z⟩).2 = normSq H f y z
  restrict : ∀ t p, circleIncl H f (liftCircle hf (hL t) p) =
    liftLine (hL t).1 (circleIncl H f p)
  circle_zero : ∀ p, liftCircle hf (hL 0) p = p
  circle_add : ∀ t u p, liftCircle hf (hL (t+u)) p =
    liftCircle hf (hL t) (liftCircle hf (hL u) p)
  angles : ∀ t (c : Patch n Y) (x : Coord n), x ∈ c.dom →
    ∀ (i : FrameAt H (c.param x)) (j : FrameAt H ((F.φ t).e (c.param x))),
    ∃ b : Coord n → ℝ, ContDiffAt ℝ ∞ b x ∧
      (∀ s, liftCircle hf (hL t) ⟨c.param x, inCircle hf i s⟩ =
        ⟨(F.φ t).e (c.param x), inCircle hf j (s + b x)⟩) ∧
      ∀ v r, connection (f j ∘ (move (F.φ t) c).param) x v (r + fderiv ℝ b x v) =
        connection (f i ∘ c.param) x v r

/-- The multiplier laws imply both global actions and the compatibility
of their angular representatives with the normalized connection. -/
theorem line_action (F : HolFlow n Y) (hf : Metric H f) (L : ℝ → ι → ι → Y → ℂ)
    (hL : ∀ t, UnitaryLift H f (F.φ t) (L t))
    (h0 : ∀ i y, y ∈ H.U i → L 0 i i y = 1)
    (ha : ∀ t u i j k y, y ∈ H.U i → (F.φ u).e y ∈ H.U j → (F.φ (t+u)).e y ∈ H.U k →
      L (t+u) i k y = L t j k ((F.φ u).e y) * L u i j y) :
    LineAction H F f hf L hL := by
  obtain ⟨hz, hadd⟩ := total_laws F L hL h0 ha
  refine ⟨fun _ _ => rfl, hz, hadd, ?_, fun t _ i j z => liftAt_coord (hL t).1 i j z,
    fun t _ z => liftAt_isometry hf (hL t) z, fun t => circleIncl_lift hf (hL t),
    ?_, ?_, fun t => circle_in_angles hf (hL t)⟩
  · intro t y
    exact congrArg (Sigma.mk (β := fun u => ↥(fiber H u)) ((F.φ t).e y))
      (map_zero (liftAt (hL t).1 y))
  · intro p
    apply circleIncl_injective H f
    rw [circleIncl_lift, hz]
  · intro t u p
    apply circleIncl_injective H f
    rw [circleIncl_lift, circleIncl_lift, circleIncl_lift, hadd]

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
