import NonlinearBKNMorphism.Analysis.Vanishing.VectorLeeExterior
import NonlinearBKNMorphism.Analysis.Vanishing.LefschetzTypes

/-!
# Mixed exterior products in the torsion pairing

Only the two mixed terms survive in α ∧ ΛdΩ ∧ Ω^(n−1). This is checked
on unitary tangent planes before passing to the integral, so neither
individual integrability assumptions nor cancellations of the dimension
are needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Complex Bochner ChernLu Lefschetz MeasureTheory
open scoped Manifold

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] {n : ℕ} [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)
    (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)

local notation "N" => Module.finrank ℂ E
local notation "ctr" => (fun p : S => chartAt E p p)
local notation "z" => (fun p : S => ChernFrame.unitary (R p) u)
local notation "λ₀" => Frame.leeForm Ω hΩ
local notation "vol" => wedgeVolume Ω hΩ

def alphaPrime (p : S) (v : E) : ℂ :=
  inner ℂ (z p (ctr p)) (prime (R p).A (z p) (ctr p) v)

def alphaBar (p : S) (v : E) : ℂ :=
  inner ℂ (z p (ctr p)) (bar (R p).A (z p) (ctr p) v)

/-- h(D'u,u) ∧ η̄ + h(D''u,u) ∧ η. -/
def mixedWedge (p : S) (v w : E) : ℂ :=
  alphaPrime R u p v * mixedLee Ω hΩ 1 p w - alphaPrime R u p w * mixedLee Ω hΩ 1 p v +
  (alphaBar R u p v * mixedLee Ω hΩ (-1) p w - alphaBar R u p w * mixedLee Ω hΩ (-1) p v)

variable (hu : SmoothSection R u)

include hu in
theorem mixed_plane (p : S) (v : E) :
    mixedWedge Ω hΩ R u p v (I • v) =
      alpha R u p v * (λ₀ p (I • v) : ℂ) - alpha R u p (I • v) * (λ₀ p v : ℂ) := by
  simp only [mixedWedge,alphaPrime,alphaBar,prime,bar,alpha_eq R u hu,
    mixedLee_eq Ω hΩ 1 (by norm_num),mixedLee_eq Ω hΩ (-1) (by norm_num),
    smul_smul I I,I_mul_I,neg_one_smul,map_neg,smul_neg,inner_add_right,inner_sub_right,
    ← IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹),coe_algebraMap,inner_smul_right,
    inner_neg_right,ofReal_neg,ofReal_one]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

/-- Complex wedge integral with the two mixed terms as the first factor. -/
def mixedIntegral : ℂ :=
  (wedgeDegree Ω hΩ (fun p a b => (mixedWedge Ω hΩ R u p a b).re) : ℂ) +
  (wedgeDegree Ω hΩ (fun p a b => (mixedWedge Ω hΩ R u p a b).im) : ℂ) * I

include hu in
theorem mixed_eq (hn : 0 < N) :
    mixedIntegral Ω hΩ R u = alphaIntegral Ω hΩ R u := by
  simp only [alphaIntegral,leeIntegral,mixedIntegral,wedgeDegree_eq_degree hΩ hn,degree,
    contraction,mixed_plane Ω hΩ R u hu]
  simp

variable [FiniteDimensional ℂ W] [CompactSpace S] [T2Space S] (hR : HolomorphicFrames R)

include hR hu in
/-- The mixed exterior product gives the full torsion pairing. -/
theorem torsion_mixed :
    (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (ctr p)) ∂vol) =
      ((N : ℂ) * I / 2) * mixedIntegral Ω hΩ R u := by
  rw [torsion_exterior Ω hΩ R u hR hu]
  by_cases hn : 0 < N
  · rw [mixed_eq Ω hΩ R u hu hn]
  have hz : (N : ℂ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hn
  simp [hz]

end NonlinearBKNMorphism.Vanishing.Vector
