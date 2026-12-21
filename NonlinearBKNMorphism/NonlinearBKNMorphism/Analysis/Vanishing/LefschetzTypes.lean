import NonlinearBKNMorphism.Analysis.Vanishing.LefschetzLee
import NonlinearBKNMorphism.Analysis.ChernLu.TorsionOperator

/-!
# Both type components of the penultimate-power identity

The degree 2n−1 components are obtained by the two eigenprojections of
pullback by the complex structure. The lower power is invariant, so
only the one-form is projected. Its coefficients are contractions of
the corresponding mixed three-form in the torsion commutator.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Lefschetz

open Complex Bochner ChernLu Coupling Coupling.Global
open scoped Manifold
open private center from NonlinearBKNMorphism.Analysis.Vanishing.LefschetzLee
open private contraction_apply from NonlinearBKNMorphism.Analysis.ChernLu.MetricGreen

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

local instance typedDim : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

local notation "N" => Module.finrank ℂ E
local notation "fr" => unitaryFrame Ω hΩ
local notation "ctr" => (fun p : S => chartAt E p p)
local notation "chartPow" => (fun (m : ℕ) (p : S) => powerPlot Ω m (OpenPartialHomeomorph.symm (chartAt E p)))

include hΩ in
theorem power_invariant (p : S) (m : ℕ) (v : Fin (2*m) → E) :
    chartPow m p (ctr p) (fun j => I • v j) = chartPow m p (ctr p) v := by
  let J : E →L[ℝ] E := I • ContinuousLinearMap.id ℝ E
  let A := plot Ω (chartAt E p).symm (ctr p)
  have ha : A.compContinuousLinearMap J = A := by
    apply two_ext
    intro a b
    rw [eval_comp]
    unfold A
    rw [center,center]
    exact hΩ.2.1 p _ _
  have he := exteriorPower_comp m A J
  rw [ha] at he
  exact DFunLike.congr_fun he.symm v

/-- Contraction of (2,1) or (1,2) in an arbitrary real direction. -/
def mixedLee (k : ℝ) (p : S) (v : E) : ℂ :=
  ∑ j, Torsion.mixed (extDeriv (plot Ω (chartAt E p).symm) (ctr p)) k
    v (fr p j) (I • fr p j)

theorem mixedLee_frame (k : ℝ) (p : S) (j : Fin (N)) :
    mixedLee Ω hΩ k p (fr p j) = Frame.lambdaType Ω hΩ k p j := rfl

theorem mixedLee_eq (k : ℝ) (hk : k ^ 2 = 1) (p : S) (v : E) :
    mixedLee Ω hΩ k p v = ((Frame.leeForm Ω hΩ p v : ℂ) +
      (k : ℂ) * I * (Frame.leeForm Ω hΩ p (I • v) : ℂ)) / 2 := by
  simp only [mixedLee,Torsion.mixed_plane _ k hk,Frame.leeForm,contraction_apply,
    ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib, Finset.sum_div]

/-- For k = −1 this is ∂Ω^(n−1) = η ∧ Ω^(n−1).
For k = 1 it is the conjugate identity. -/
theorem mixed_power (hn : 0 < N) (k : ℝ) (hk : k ^ 2 = 1) (p : S)
    (v : Fin (2*(N-1)+1) → E) :
    ((extDeriv (chartPow (N-1) p) (ctr p) v : ℂ) +
      (k : ℂ) * I * (extDeriv (chartPow (N-1) p) (ctr p) (fun j => I • v j) : ℂ)) / 2 =
      ∑ i, (-1 : ℂ) ^ i.val * mixedLee Ω hΩ k p (v i) *
        (chartPow (N-1) p (ctr p) (v ∘ i.succAbove) : ℂ) := by
  rw [lee_power Ω hΩ hn,lee_power Ω hΩ hn]
  simp only [ofReal_sum,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := power_invariant Ω hΩ p (N-1) (v ∘ i.succAbove)
  change powerPlot Ω _ _ _ ((fun j => I • v j) ∘ i.succAbove) = _ at hi
  rw [hi,mixedLee_eq Ω hΩ k hk]
  ring

end NonlinearBKNMorphism.Vanishing.Lefschetz
