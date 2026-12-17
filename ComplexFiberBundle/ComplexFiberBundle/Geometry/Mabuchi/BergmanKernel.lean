import ComplexFiberBundle.Geometry.Mabuchi.BergmanWirtinger
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000

variable {n : ℕ}

def wVol (φ : Coord n → ℝ) : Measure (Coord n) :=
  volume.withDensity (fun z => ENNReal.ofReal (weight φ z))

def mass (φ : Coord n → ℝ) (g : Coord n → ℂ) : ℝ :=
  ∫ z, ‖g z‖ ^ 2 ∂wVol φ

def HolUnit (φ : Coord n → ℝ) (g : Coord n → ℂ) : Prop :=
  Differentiable ℂ g ∧ MemLp g 2 (wVol φ) ∧ g 0 = 1

def leastMass (φ : Coord n → ℝ) : ℝ :=
  sInf (mass φ '' {g | HolUnit φ g})

def logKernel (φ : Coord n → ℝ) := -Real.log (leastMass φ)

def tests (φ : Coord n → ℝ) : Set (Lp ℂ 2 (wVol φ)) :=
  {f | ∃ g : Coord n → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    f =ᵐ[wVol φ] laplacian φ g}

abbrev testSpace (φ : Coord n → ℝ) : Submodule ℂ (Lp ℂ 2 (wVol φ)) :=
  (Submodule.span ℂ (tests φ)).topologicalClosure

abbrev bergman (φ : Coord n → ℝ) : Submodule ℂ (Lp ℂ 2 (wVol φ)) :=
  (testSpace φ)ᗮ

variable {φ : Coord n → ℝ}

theorem wVol_integral (hφ : Continuous φ) (u : Coord n → ℝ) :
    (∫ z, u z ∂wVol φ) = ∫ z, u z * weight φ z := by
  have hm : Measurable (weight φ) := hφ.measurable.neg.exp
  unfold wVol
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_pos φ _).le,smul_eq_mul,mul_comm]

theorem mass_density (hφ : Continuous φ) (g : Coord n → ℂ) :
    mass φ g = ∫ z, ‖g z‖ ^ 2 * weight φ z := wVol_integral hφ _

theorem mass_nonneg (φ : Coord n → ℝ) (g : Coord n → ℂ) : 0 ≤ mass φ g :=
  integral_nonneg fun _ => sq_nonneg _

theorem leastMass_le {f : Coord n → ℂ} (hf : HolUnit φ f) : leastMass φ ≤ mass φ f :=
  csInf_le ⟨0,by rintro _ ⟨g,_,rfl⟩; exact mass_nonneg _ _⟩ ⟨f,hf,rfl⟩

theorem mass_ae {f g : Coord n → ℂ} (he : f =ᵐ[wVol φ] g) :
    mass φ f = mass φ g := by
  exact integral_congr_ae (he.mono fun _ h => by simp only [h])

theorem mass_norm (f : Lp ℂ 2 (wVol φ)) : mass φ f = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [mass,real_inner_self_eq_norm_sq]

theorem hol_criterion (u : Lp ℂ 2 (wVol φ)) :
    u ∈ bergman φ ↔ ∀ f ∈ tests φ, ⟪f,u⟫_ℂ = 0 := by
  constructor
  · intro h f hf
    exact h f ((show f ∈ closure (↑(Submodule.span ℂ (tests φ)) : Set _) from subset_closure (Submodule.subset_span hf)))
  · intro h
    change ∀ f ∈ testSpace φ, ⟪f,u⟫_ℂ = 0
    intro f hf
    refine (closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) hf : ⟪f,u⟫_ℂ = 0)
    intro g hg
    change ⟪g,u⟫_ℂ = 0
    induction hg using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul r x _ hx => rw [inner_smul_left,hx,mul_zero]

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
