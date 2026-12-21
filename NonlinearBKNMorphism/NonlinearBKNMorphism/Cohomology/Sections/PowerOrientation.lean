import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots
import Batteries.Tactic.OpenPrivate

/-!
# Orientation of the genuine Hermitian top power

The top power has the prescribed metric density in every real chart.
Any two positive Hermitian forms induce the same orientation. This is
proved by joining the two forms through their sum and observing that
the top power cannot vanish along this path.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Set Filter Coupling Coupling.Global ExteriorAlgebra
open scoped Manifold ContDiff Topology

section Algebra

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B]

/-- The evaluation of an exterior power is continuous in the two-form. -/
theorem continuous_exteriorPower_eval (k : ℕ) (v : Fin (2*k) → B) :
    Continuous (fun α : Coupling.TwoForm B => exteriorPower k α v) := by
  induction k with
  | zero =>
    have h : (fun α : Coupling.TwoForm B => exteriorPower 0 α v) = fun _ => (1 : ℝ) := by
      funext α
      rw [exteriorPower_apply, pow_zero]
      exact wedgeEval_empty v
    rw [h]
    exact continuous_const
  | succ k ih =>
    have ev (a b : B) : Continuous (fun α : Coupling.TwoForm B => α ![a,b]) :=
      (ContinuousAlternatingMap.apply ℝ B ℝ ![a,b]).continuous
    have he : (fun α : Coupling.TwoForm B => exteriorPower (k+1) α v) =
        (fun α : Coupling.TwoForm B => ∑ i : Fin (2*k+2), ∑ j : Fin (2*k+1),
          ((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) / 2) * α ![v i, v (i.succAbove j)] *
            exteriorPower k α ((v ∘ i.succAbove) ∘ j.succAbove)) := by
      funext α
      rw [exteriorPower_apply, pow_succ', wedgeEval_two_mul (d := 2*k) v _ _ (degreeTwo_pairs α)]
      simp only [degreeTwo_apply, exteriorPower_apply]
    rw [he]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (ev _ _)).mul (ih _)

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

/-- The canonical exterior representative pairs with a unitary
penultimate power by the normalized contraction. -/
theorem degreeTwo_mul_power {n : ℕ} (e : Module.Basis (Fin n) ℂ B)
    (hn : 0 < n) (α : Coupling.TwoForm B) :
    degreeTwo α * baseOmega e ^ (n - 1) =
      (contraction e (fun a b => α ![a,b]) / n) • baseOmega e ^ n := by
  obtain ⟨k,l,r,he⟩ := degreeTwo_pairs α
  have h (a b : B) : α ![a,b] = ∑ i, (l i a * r i b - l i b * r i a) := by
    rw [← degreeTwo_apply, he, map_sum]
    simp only [wedgeEval_pair]
  rw [he, Finset.sum_mul]
  simp only [← exterior_covectors e, wedge_contraction e hn, ← Finset.sum_smul,
    ← Finset.sum_div, contraction, h]
  congr 2
  exact Finset.sum_comm

end Algebra

section Hermitian

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω Ψ : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance orientationRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance orientationRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

omit [IsManifold 𝓘(ℂ,B) 1 S] in
include hu in
theorem exteriorPower_unitary (s : S) (k : ℕ) (v : Fin (2*k) → B) :
    exteriorPower k (val Ω s) v = wedgeEval v (baseOmega (fr s) ^ k) := by
  let I := ContinuousLinearMap.id ℝ B
  have he : ∀ a b, wedgeEval ![I a,I b] (baseOmega (fr s)) = val Ω s ![a,b] := by
    rw [← exterior_fundamental hu s]
    exact wedgeEval_exterior _ _
  have h := exteriorPower_eq (val Ω s) I _ he ⟨n,dx (fr s),dy (fr s),rfl⟩ k
  rw [h, ContinuousAlternatingMap.compContinuousLinearMap_apply, exteriorForm_apply]
  rfl

open private back_eq from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

theorem chartVectors_eq (p s : S) (hs : s ∈ (chartAt B p).source) :
    chartVectors b p s = D B B (chartAt B p).symm (chartAt B p s) ∘ b :=
  funext fun i => DFunLike.congr_fun (back_eq p s hs) (b i)

include hΩ hu in
theorem topPower_density (p s : S) (hs : s ∈ (chartAt B p).source) :
    |exteriorPower n (val Ω s) (D B B (chartAt B p).symm (chartAt B p s) ∘ b)| =
      (baseMetric Ω hΩ).density b n p s := by
  rw [← chartVectors_eq b p s hs, exteriorPower_unitary hu,
    ← exterior_fundamental hu, ← wedge_density hΩ hu]
  rfl

private theorem sign_path (f : ℝ → ℝ) (h : Continuous f) (hn : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0) :
    f 0 / |f 0| = f 1 / |f 1| := by
  have h₀ := hn 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hn 1 (right_mem_Icc.mpr zero_le_one)
  rcases lt_or_gt_of_ne h₀ with ha | ha <;> rcases lt_or_gt_of_ne h₁ with hb | hb
  · rw [abs_of_neg ha, abs_of_neg hb, div_neg, div_neg, div_self h₀, div_self h₁]
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one h.continuousOn ⟨ha.le,hb.le⟩
    exact (hn t ht he).elim
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one h.continuousOn ⟨hb.le,ha.le⟩
    exact (hn t ht he).elim
  · rw [abs_of_pos ha, abs_of_pos hb, div_self h₀, div_self h₁]

variable (c : Module.Basis (Fin (2 * Module.finrank ℂ B)) ℝ B)

include hΩ hΨ in
private theorem sign_sum (p s : S) (hs : s ∈ (chartAt B p).source) :
    let k := Module.finrank ℂ B
    let v := D B B (chartAt B p).symm (chartAt B p s) ∘ c
    exteriorPower k (val Ω s) v / |exteriorPower k (val Ω s) v| =
      exteriorPower k (val (Ω + Ψ) s) v / |exteriorPower k (val (Ω + Ψ) s) v| := by
  let k := Module.finrank ℂ B
  let v := D B B (chartAt B p).symm (chartAt B p s) ∘ c
  let f := fun t : ℝ => exteriorPower k (val (Ω + t • Ψ) s) v
  have hf : Continuous f := (continuous_exteriorPower_eval k v).comp
    (show Continuous (fun t : ℝ => val Ω s + t • val Ψ s) from
      continuous_const.add (continuous_id.smul continuous_const))
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t ≠ 0 := by
    have hh : Subfibrations.Hermitian (baseComplex B S) (Ω + t • Ψ) :=
      ⟨Subfibrations.SmoothTwo.addScaled hΩ.1 hΨ.1 t, hΩ.2.1.addScaled hΨ.2.1 t,
        fun z hz => add_pos_of_pos_of_nonneg (hΩ.2.2 z hz) (mul_nonneg ht.1 (hΨ.2.2 z hz).le)⟩
    have h := topPower_density hh (unitaryFrame_spec _ hh) c p s hs
    exact abs_pos.mp (h.symm ▸ (baseMetric _ hh).density_pos c k p s hs)
  simpa only [f, zero_smul, add_zero, one_smul] using sign_path f hf hn

include hΩ hΨ in
theorem topPower_ratio (p s : S) (hs : s ∈ (chartAt B p).source) :
    let k := Module.finrank ℂ B
    let v := D B B (chartAt B p).symm (chartAt B p s) ∘ c
    exteriorPower k (val Ψ s) v =
      ((baseMetric Ψ hΨ).density c k p s / (baseMetric Ω hΩ).density c k p s) *
        exteriorPower k (val Ω s) v := by
  have h := sign_sum hΨ hΩ c p s hs
  have h' := sign_sum hΩ hΨ c p s hs
  dsimp only at h h' ⊢
  rw [add_comm Ψ Ω] at h
  have eq := h.trans h'.symm
  rw [topPower_density hΩ (unitaryFrame_spec _ hΩ) c p s hs,
    topPower_density hΨ (unitaryFrame_spec _ hΨ) c p s hs] at eq
  exact (div_eq_iff ((baseMetric Ψ hΨ).density_pos c _ p s hs).ne').mp eq |>.trans
    (by ring)

end Hermitian
end NonlinearBKNMorphism.Bochner

