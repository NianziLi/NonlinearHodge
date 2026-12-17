import ComplexFiberBundle.Geometry.Mabuchi.OrbitCriticalPoint
import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi

noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
open Orbit InducedOrbit OrbitMinimum Aubin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y}

/-- A global potential determines the entire chart representative.
Outside the chart, the local Kähler condition prescribes zero. -/
theorem form_unique {ρ σ : Forms n Y} {u : Y → ℝ}
    (hρ : RepresentsForm Ω ρ u) (hσ : RepresentsForm Ω σ u) : ρ = σ := by
  funext c x
  by_cases hx : x ∈ c.dom
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact (hρ.2.2 c x hx a b).trans (hσ.2.2 c x hx a b).symm
  · exact ((hρ.2.1.1 c).2.1 x hx).trans ((hσ.2.1.1 c).2.1 x hx).symm

theorem represents_add_const {ρ : Forms n Y} {u : Y → ℝ}
    (hu : RepresentsForm Ω ρ u) (r : ℝ) :
    RepresentsForm Ω ρ (fun y => u y + r) := by
  refine ⟨⟨hu.1.1.add continuous_const,fun c => (hu.1.2 c).add contDiffOn_const⟩,hu.2.1,?_⟩
  intro c x hx a b
  rw [Aubin.ddc_plus]
  exact hu.2.2 c x hx a b

variable [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Constants are detected by the actual total Kähler volume. -/
theorem eq_of_AM_eq (hΩ : Kahler Ω) {ρ : Forms n Y} {u v : Y → ℝ}
    (hu : RepresentsForm Ω ρ u) (hv : RepresentsForm Ω ρ v)
    (he : AM Ω u = AM Ω v) : u = v := by
  obtain ⟨a,rfl⟩ := constant_difference hu hv
  rw [AM_add_const hΩ hv.1 hv.2.1 hv.2.2 a] at he
  have ha : a * (volumeOf Ω).real univ = 0 := add_left_cancel (he.trans (add_zero _).symm)
  have hz : a = 0 := (mul_eq_zero.mp ha).resolve_right (volume_positive_real hΩ).ne'
  simp [hz]

/-- Every Kähler form in the potential class has exactly one representative
of zero Aubin–Mabuchi energy. -/
theorem normalized_unique (η : PotentialSpace Ω) :
    ∃! u : Y → ℝ, RepresentsForm Ω η.val u ∧ AM Ω u = 0 := by
  have hΩ := η.property.1
  obtain ⟨v,hv,he⟩ := η.property.2.2
  have hrep : RepresentsForm Ω η.val v := ⟨hv,η.property.2.1,he⟩
  let r := -(AM Ω v) / (volumeOf Ω).real univ
  have hn : AM Ω (fun y => v y + r) = 0 := by
    rw [AM_add_const hΩ hv η.property.2.1 he r]
    unfold r
    rw [div_mul_cancel₀ _ (volume_positive_real hΩ).ne',add_neg_cancel]
  refine ⟨_,⟨represents_add_const hrep r,hn⟩,?_⟩
  intro u hu
  exact eq_of_AM_eq hΩ hu.1 (represents_add_const hrep r) (hu.2.trans hn.symm)

def normalized (η : PotentialSpace Ω) : Y → ℝ :=
  (normalized_unique η).choose

theorem normalized_spec (η : PotentialSpace Ω) :
    RepresentsForm Ω η.val (normalized η) ∧ AM Ω (normalized η) = 0 :=
  (normalized_unique η).choose_spec.1

theorem normalized_eq_iff (η : PotentialSpace Ω) (u : Y → ℝ) :
    normalized η = u ↔ RepresentsForm Ω η.val u ∧ AM Ω u = 0 := by
  constructor
  · rintro rfl
    exact normalized_spec η
  · intro hu
    exact (normalized_unique η).unique (normalized_spec η) hu

theorem normalized_injective (Ω : Forms n Y) :
    Function.Injective (normalized (Ω := Ω)) := by
  intro η ρ h
  apply Subtype.ext
  exact form_unique ((normalized_eq_iff η (normalized ρ)).mp h).1 (normalized_spec ρ).1

open MongeAmpere

/-- The domain of positive normalized potentials. The real coordinate
operator used in deformed is twice i∂∂̄, hence the factor 1/2. -/
abbrev NormalizedPotentials (Ω : Forms n Y) :=
  {u : Y → ℝ // SmoothPotential (n := n) u ∧ Kahler (deformed Ω (1/2) u) ∧ AM Ω u = 0}

theorem deformed_normalized (η : PotentialSpace Ω) :
    deformed Ω (1/2) (normalized η) = η.val := by
  have hu := (normalized_spec η).1
  exact (blend_eq η.property.1 hu.2.1 hu.2.2 1).symm.trans (blend_one Ω η.val)

omit [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem normalized_represents (u : NormalizedPotentials Ω) :
    RepresentsForm Ω (deformed Ω (1/2) u.val) u.val := by
  refine ⟨u.property.1,u.property.2.1,?_⟩
  intro c z hz a b
  rw [deformed,indicator_of_mem hz]
  change Ω c z a b + 1 / 2 * delta (u.val ∘ c.param) z a b = _
  rw [delta_apply,ddc]
  ring

/-- Inverse maps between the Kähler forms in the potential class and the
zero level of the Aubin–Mabuchi functional on the positive potentials. -/
def normalizedEquiv (hΩ : Kahler Ω) : PotentialSpace Ω ≃ NormalizedPotentials Ω where
  toFun η := ⟨normalized η,(normalized_spec η).1.1,by
    rw [deformed_normalized]
    exact η.property.2.1,(normalized_spec η).2⟩
  invFun u := ⟨deformed Ω (1/2) u.val,hΩ,u.property.2.1,u.val,u.property.1,
    (normalized_represents u).2.2⟩
  left_inv η := Subtype.ext (deformed_normalized η)
  right_inv u := by
    apply Subtype.ext
    apply (normalized_eq_iff _ _).2
    exact ⟨normalized_represents u,u.property.2.2⟩

theorem normalizedEquiv_apply (hΩ : Kahler Ω) (η : PotentialSpace Ω) :
    (normalizedEquiv hΩ η).val = normalized η := rfl

theorem normalizedEquiv_symm_apply (hΩ : Kahler Ω) (u : NormalizedPotentials Ω) :
    ((normalizedEquiv hΩ).symm u).val = deformed Ω (1/2) u.val := rfl

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
