import NonlinearBKNMorphism.Geometry.HarmonicMetric.DefectCocycle
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ActionMoment

/-!
# Equivariance of the moment map

Differentiate the defect cocycle under conjugation. Complex linearity
of the adjoint action identifies the imaginary derivative on the group
with the coadjoint action on the compact Lie algebra dual.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations Coupling.Global Bochner HarmonicMetric.DetMetric RicciGenerator
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] (Ω : TwoForm E Y)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

local notation "C" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)


namespace Moment


open NonlinearHodge.PaperGeometry
open private firstAxis secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

variable {H : ComplexManifold.{0}} [Group H.carrier] [MulAction H.carrier Y]
  (ha : MDifferentiable ((𝓘(ℂ,H.model)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
    (fun p : H.carrier × Y => p.1 • p.2))

local notation "T" => H.model
local notation "o" => (1 : H.carrier)
local notation "u" => (chartAt T o o)


variable {J K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  (κ : J →* H.carrier) (hk : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,H.model) ∞ (fun k => κ k))
  (n : ℕ) (w : Y → ℝ)
  (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w)
  (hi : ∀ k : J, ∀ y : Y, w (κ k • y) = w y)
  (hm : ModelClass Ω w n)
  (hinv : ∀ (k : J) y v t, val Ω (κ k • y)
    ![D E E (fun z => κ k • z) y v,D E E (fun z => κ k • z) y t] = val Ω y ![v,t])


open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

include hΩ ha hw in
theorem dual_apply (y : Y) (ξ : K) :
    dual (K := K) Ω κ n w y ξ =
      ((n:ℝ) * (-(4 * Real.pi)⁻¹)) *
        D T ℝ (fun g => displacement (H := H) Ω w g y) o
          (Complex.I • D K T (fun k => κ k) 1 ξ) := by
  have hd := (displacement_smooth Ω hΩ ha w hw y).mdifferentiableAt (by simp)
  have e := deriv_inChart hd
  exact congrArg (((n:ℝ) * (-(4 * Real.pi)⁻¹)) * ·)
    (DFunLike.congr_fun e (Complex.I • D K T (fun k => κ k) 1 ξ))

variable [LieGroup 𝓘(ℝ,K) ∞ J] [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]

include hΩ ha hk hw hi hinv in
theorem equivariant (k : J) (y : Y) (ξ : K) :
    dual (K := K) Ω κ n w (κ k • y) ξ =
      dual (K := K) Ω κ n w y (D K K (fun j => k⁻¹ * j * k) 1 ξ) := by
  let a := fun g : H.carrier => (κ k)⁻¹ * g * κ k
  let b := fun j : J => k⁻¹ * j * k
  let d := fun z : Y => fun g : H.carrier => displacement (H := H) Ω w g z
  have hA : ContMDiff 𝓘(ℂ,T) 𝓘(ℂ,T) ∞ a :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hB : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ b :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hC := (hA o).mdifferentiableAt (by simp)
  have hD := (smoothAt_of_complex (hA o)).mdifferentiableAt (by simp)
  have hA₁ : a o = o := by simp [a]
  have hB₁ : b 1 = 1 := by simp [b]
  have h₀ : d (κ k • y) = d y ∘ a := funext fun g => conjugate Ω hΩ ha κ w hi hinv k g y
  have e₁ (v : T) : D T ℝ (d (κ k • y)) o v = D T ℝ (d y) o (D T T a o v) := by
    have hd : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,ℝ) (d y) (a o) := by
      rw [hA₁]
      exact (displacement_smooth Ω hΩ ha w hw y).mdifferentiableAt (by simp)
    have eq : D T ℝ (d y ∘ a) o v = D T ℝ (d y) (a o) (D T T a o v) :=
      DFunLike.congr_fun (mfderiv_comp o hd hD) v
    rwa [← h₀,hA₁] at eq
  let l := fun j => κ j
  have e₂ : D T T a o (D K T l 1 ξ) = D K T l 1 (D K K b 1 ξ) := by
    have eq : a ∘ l = l ∘ b := by
      funext j
      simp only [a,l,b,Function.comp_apply,map_mul,map_inv]
    have hl : l 1 = o := map_one κ
    have h₁ : D K T (a ∘ l) 1 ξ = D T T a (l 1) (D K T l 1 ξ) :=
      DFunLike.congr_fun (mfderiv_comp 1 ((smoothAt_of_complex (hA (l 1))).mdifferentiableAt
        (by simp)) ((hk 1).mdifferentiableAt (by simp))) ξ
    have h₂ : D K T (l ∘ b) 1 ξ = D K T l (b 1) (D K K b 1 ξ) :=
      DFunLike.congr_fun (mfderiv_comp 1 ((hk _).mdifferentiableAt (by simp))
        ((hB 1).mdifferentiableAt (by simp))) ξ
    rw [eq,hl,h₂,hB₁] at h₁
    exact h₁.symm
  have e₃ (v : T) : D T T a o (Complex.I • v) = Complex.I • D T T a o v :=
    (underlyingDerivative hC _).trans ((map_smul _ _ _).trans
      (congrArg (Complex.I • ·) (underlyingDerivative hC v).symm))
  rw [dual_apply Ω hΩ ha κ n w hw,dual_apply Ω hΩ ha κ n w hw]
  change _ * D T ℝ (d (κ k • y)) o (Complex.I • D K T l 1 ξ) = _
  rw [e₁,e₃,e₂]

end Moment
end NonlinearBKNMorphism.Polarized.Principal
