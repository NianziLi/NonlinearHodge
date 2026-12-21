import NonlinearBKNMorphism.Geometry.Subfibrations.Positive
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Patching positive corrections above a locally finite cover

The loss of each local correction is measured against a fixed pullback
form. A partition on the base bounds the sum of the losses even when
the number of sheets is infinite.
-/

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations
namespace Ramification

variable {D B S T ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace T] [ChartedSpace D T]
    {I : AlmostComplex D T} {H F : TwoForm D T}

structure Regular (I : AlmostComplex D T) (F : TwoForm D T) : Prop where
  smooth : SmoothTwo F
  closed : ClosedTwo F
  type : TypeEleven I F

theorem Regular.addScaled {G : TwoForm D T} (h : Regular I F) (k : Regular I G) (t : ℝ) :
    Regular I (F + t • G) :=
  ⟨SmoothTwo.addScaled h.smooth k.smooth t, ClosedTwo.addScaled h.closed k.closed h.smooth k.smooth t,
    h.type.addScaled k.type t⟩

theorem regular_zero : Regular I 0 := by
  constructor
  · intro n p U ho hp
    exact contDiffOn_const (c := (0 : (Fin n → ℝ) [⋀^Fin 2]→L[ℝ] ℝ))
  · intro n p U ho hp x hx
    change extDeriv (fun _ : Fin n → ℝ => (0 : (Fin n → ℝ) [⋀^Fin 2]→L[ℝ] ℝ)) x = 0
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · intro x v w
    rfl

theorem regular_sum {A : ι → TwoForm D T} (t : Finset ι) (h : ∀ i, Regular I (A i)) :
    Regular I (∑ i ∈ t, A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (regular_zero (I := I))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using (h i).addScaled ih 1

theorem regular_local (h : ∀ x, ∃ G : TwoForm D T, Regular I G ∧
    ∀ᶠ y in 𝓝 x, F y = G y) : Regular I F := by
  have he {n : ℕ} {p : (Fin n → ℝ) → T} {U : Set (Fin n → ℝ)}
      (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ,D) ∞ p U)
      (x : Fin n → ℝ) (hx : x ∈ U) :
      ∃ G : TwoForm D T, Regular I G ∧ onPlot F p =ᶠ[𝓝 x] onPlot G p := by
    obtain ⟨G, hg, e⟩ := h (p x)
    refine ⟨G, hg, ?_⟩
    filter_upwards [(hp.continuousOn.continuousAt (ho.mem_nhds hx)).eventually e] with y hy
    unfold onPlot pullTwo
    rw [hy]
  constructor
  · intro n p U ho hp x hx
    obtain ⟨G,hg,e⟩ := he ho hp x hx
    exact (((hg.smooth p U ho hp).contDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq e).contDiffWithinAt
  · intro n p U ho hp x hx
    obtain ⟨G,hg,e⟩ := he ho hp x hx
    rw [extDeriv, e.fderiv_eq]
    exact hg.closed p U ho hp x hx
  · intro x v w
    obtain ⟨G,hg,e⟩ := h x
    rw [e.self_of_nhds]
    exact hg.type x v w

def LossBound (I : AlmostComplex D T) (H F : TwoForm D T) (a : T → ℝ)
    (C : Set T) : Prop :=
  ∀ z : TangentBundle 𝓘(ℝ,D) T,
    0 ≤ diagonal I F z + a z.1 * diagonal I H z ∧
    (z.1 ∈ C → 0 < a z.1 → z.2 ≠ 0 → 0 < diagonal I F z + a z.1 * diagonal I H z)

theorem diagonal_sum (A : ι → TwoForm D T) (t : Finset ι) (z : TangentBundle 𝓘(ℝ,D) T) :
    diagonal I (∑ i ∈ t, A i) z = ∑ i ∈ t, diagonal I (A i) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [diagonal]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

variable {p : T → S} {K : Set S} {C : Set T} {w : S → ℝ}

/-- Every member is supported above its own partition function. -/
structure Correction (I : AlmostComplex D T) (H : TwoForm D T) (p : T → S)
    (w : S → ℝ) (C : Set T) (F : TwoForm D T) : Prop extends Regular I F where
  vanish : ∀ x, p x ∉ tsupport w → F x = 0
  bound : LossBound I H F (w ∘ p) C

theorem patch (hp : Continuous p) (hw : tsupport w ⊆ K)
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,B) S K) (A : ι → TwoForm D T)
    (h : ∀ i, Correction I H p (fun s => w s * ρ i s) C (A i)) :
    ∃ F, Correction I H p w C F := by
  classical
  let F : TwoForm D T := fun x => ∑ᶠ i, A i x
  have loc (x : T) : ∀ᶠ y in 𝓝 x, F y = (∑ i ∈ ρ.fintsupport (p x), A i) y := by
    filter_upwards [hp.continuousAt.eventually (ρ.eventually_fintsupport_subset (p x))] with y hy
    dsimp only [F]
    rw [Finset.sum_apply]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply hy
    rw [ρ.mem_fintsupport_iff]
    by_contra hn
    apply hi
    apply (h i).vanish
    exact fun hm => hn (tsupport_mul_subset_right hm)
  refine ⟨F, ⟨regular_local fun x => ⟨_, regular_sum (ρ.fintsupport (p x))
    (fun i => (h i).toRegular), loc x⟩, ?_, ?_⟩⟩
  · intro x hx
    rw [(loc x).self_of_nhds, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h i).vanish x
      (fun hm => hx (tsupport_mul_subset_left hm))
  · intro z
    let t := ρ.fintsupport (p z.1)
    have es : ∑ i ∈ t, w (p z.1) * ρ i (p z.1) = w (p z.1) := by
      rw [← Finset.mul_sum]
      by_cases hz : w (p z.1) = 0
      · simp [hz]
      rw [ρ.sum_finsupport' (p z.1) (hw (subset_tsupport w hz))
        (ρ.finsupport_subset_fintsupport (p z.1)), mul_one]
    have eq : diagonal I F z + (w ∘ p) z.1 * diagonal I H z =
        ∑ i ∈ t, (diagonal I (A i) z +
          w (p z.1) * ρ i (p z.1) * diagonal I H z) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, es, ← diagonal_sum]
      unfold diagonal
      rw [(loc z.1).self_of_nhds]
      rfl
    rw [eq]
    refine ⟨Finset.sum_nonneg fun i _ => ((h i).bound z).1, ?_⟩
    intro hz ha hv
    obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (hw (subset_tsupport w ha.ne'))
    exact Finset.sum_pos' (fun j _ => ((h j).bound z).1)
      ⟨i, (ρ.mem_fintsupport_iff (p z.1) i).2 (subset_tsupport (ρ i) hi.ne'),
        ((h i).bound z).2 hz (mul_pos ha hi) hv⟩

/-- Normalize a local Levi form by its uniform lower bound on a compact support. -/
theorem scale_correction (reg : Regular I F) (vw : ∀ x, p x ∉ tsupport w → F x = 0)
    (hw : ∀ s, w s ≤ 1) (hn : ∀ s, 0 ≤ w s)
    (hH : ∀ z, 0 ≤ diagonal I H z)
    {b : ℝ} (hb : 0 < b)
    (est : ∀ z : TangentBundle 𝓘(ℝ,D) T, p z.1 ∈ tsupport w →
      0 ≤ diagonal I F z + b * w (p z.1) ^ 2 * diagonal I H z ∧
      (z.1 ∈ C → 0 < w (p z.1) → z.2 ≠ 0 →
        0 < diagonal I F z + b * w (p z.1) ^ 2 * diagonal I H z)) :
    Correction I H p w C (b⁻¹ • F) := by
  refine ⟨by simpa using (regular_zero (I := I)).addScaled reg b⁻¹, ?_, ?_⟩
  · intro x hx
    rw [Pi.smul_apply, vw x hx, smul_zero]
  intro z
  by_cases h : p z.1 ∈ tsupport w
  · have hle : b⁻¹ * (diagonal I F z + b * w (p z.1) ^ 2 * diagonal I H z) ≤
        diagonal I (b⁻¹ • F) z + (w ∘ p) z.1 * diagonal I H z := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (show w (p z.1) ^ 2 ≤ w (p z.1) by
          rw [sq]
          exact mul_le_of_le_one_right (hn _) (hw _)) (hH z))
    exact ⟨le_trans (mul_nonneg (inv_pos.mpr hb).le (est z h).1) hle,
      fun hc ha hv => lt_of_lt_of_le (mul_pos (inv_pos.mpr hb) ((est z h).2 hc ha hv)) hle⟩
  · have hz : w (p z.1) = 0 := by
      by_contra hz
      exact h (subset_tsupport w hz)
    simp [diagonal, vw _ h, hz]

/-- Add twice the pullback, keeping one full copy for distance comparison. -/
theorem finish (h : Correction I H p (fun _ => 1) univ F)
    (reg : Regular I H) (hH : ∀ z, 0 ≤ diagonal I H z) :
    ∃ Z, Hermitian I Z ∧ ClosedTwo Z ∧ ∀ z, diagonal I H z ≤ diagonal I Z z := by
  have r := h.toRegular.addScaled reg 2
  have eq (z) : diagonal I (F + (2 : ℝ) • H) z =
      diagonal I F z + 2 * diagonal I H z := rfl
  refine ⟨_, ⟨r.smooth, r.type, fun z hv => ?_⟩, r.closed, fun z => ?_⟩
  · have l := (h.bound z).2 (mem_univ _) one_pos hv
    change 0 < diagonal I F z + 1 * diagonal I H z at l
    rw [eq]
    linarith [hH z]
  · have l := (h.bound z).1
    change 0 ≤ diagonal I F z + 1 * diagonal I H z at l
    rw [eq]
    linarith

end Ramification
end NonlinearBKNMorphism.Subfibrations
