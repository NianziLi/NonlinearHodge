import NonlinearBKNMorphism.Examples.EllipticSections.TranslationBundle
import NonlinearBKNMorphism.Cohomology.Transgression.ChartDescent
import NonlinearBKNMorphism.Analysis.Bochner.InducingForm

/-!
# The relative Kähler form in Remark 3.6

On the square elliptic product take the area in the sum of the two
coordinates, plus the area in the second coordinate with a variable
positive density. The two summands are closed separately.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square.HorizontalExample

open Complex Filter Topology Set Sections Bochner Graphs Graphs.Hamiltonian
open Coupling Coupling.Global Subfibrations
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Manifold ContDiff

local notation "R" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "X" => (Torus × Torus)
local notation "E" => (ℂ × ℂ)
local notation "RX" => 𝓘(ℝ,E)
local notation "CX" => 𝓘(ℂ,E)
local notation "P" => Shear.ellipticBundle

set_option maxHeartbeats 1000000


def weighted (ρ : Torus → ℝ) : Subfibrations.TwoForm ℂ Torus :=
  fun s => ρ s • areaForm

private theorem sheet (s : Torus) : ⇑(chartAt ℂ s).symm = Square.π :=
  chart_symm (covering.surjective s).choose

private theorem weighted_plot (ρ : Torus → ℝ) (s : Torus) :
    plot (weighted ρ) (chartAt ℂ s).symm = fun z => ρ ((chartAt ℂ s).symm z) • areaForm := by
  funext z
  apply two_ext
  intro a b
  have h (v : ℂ) : D ℂ ℂ Square.π z v = v :=
    DFunLike.congr_fun (covering_derivative z).mfderiv v
  rw [plot_eval, sheet, h, h]
  rfl

theorem weighted_regular {ρ : Torus → ℝ} (hρ : ContMDiff R 𝓘(ℝ,ℝ) ∞ ρ) :
    SmoothTwo (weighted ρ) ∧ ClosedTwo (weighted ρ) := by
  have h (s : Torus) : ContDiffOn ℝ ∞ (plot (weighted ρ) (chartAt ℂ s).symm)
      (chartAt ℂ s).target := by
    rw [weighted_plot]
    have hc : ContMDiffOn R 𝓘(ℝ,ℝ) ∞ (ρ ∘ (chartAt ℂ s).symm) (chartAt ℂ s).target :=
      hρ.comp_contMDiffOn contMDiffOn_chart_symm
    exact hc.contDiffOn.smul contDiffOn_const
  refine ⟨smoothTwo_of_charts (chartAt ℂ) (fun _ => mem_chart_source _ _)
    (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm) h,
    closedTwo_of_charts (chartAt ℂ) (fun _ => mem_chart_source _ _)
      (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm) h ?_⟩
  intro s z _
  apply ContinuousAlternatingMap.ext
  intro a
  apply AlternatingMap.map_linearDependent (extDeriv
    (plot (weighted ρ) (chartAt ℂ s).symm) z).toAlternatingMap
  intro ha
  have hdim := ha.fintype_card_le_finrank
  simp [Complex.finrank_real_complex] at hdim

def sumArea : Coupling.TwoForm E :=
  areaForm.compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ + ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem sumArea_eval (v w : E) :
    sumArea ![v,w] = area (v.1 + v.2) (w.1 + w.2) := by
  rw [← areaForm_apply]
  change areaForm (fun i => (![v,w] i).1 + (![v,w] i).2) = _
  congr 1
  funext i
  fin_cases i <;> rfl

def sumForm : Subfibrations.TwoForm E X := fun _ => sumArea

private theorem sumForm_plot (x : X) :
    plot sumForm (chartAt E x).symm = fun _ => sumArea := by
  funext z
  apply two_ext
  intro a b
  have h (v : E) : D E E (chartAt E x).symm z v = v := by
    change mfderiv RX RX (Prod.map (chartAt ℂ x.1).symm (chartAt ℂ x.2).symm) z v = _
    rw [sheet, sheet]
    have aux (t : ℂ) : ∃ c : ℂ, ((chartAt ℂ (Square.π t)) ∘ Square.π) =ᶠ[𝓝 t]
        fun a => a + c := chart_translation (covering.surjective (Square.π t)).choose t
          (mem_chart_source ℂ (Square.π t))
    obtain ⟨c,hc⟩ := aux z.1
    obtain ⟨d,hd⟩ := aux z.2
    have eq : ((chartAt E (Prod.map Square.π Square.π z)) ∘ Prod.map Square.π Square.π)
        =ᶠ[𝓝 z] fun a => a + (c,d) := by
      filter_upwards [continuous_fst.continuousAt.eventually hc,
        continuous_snd.continuousAt.eventually hd] with a ha hb
      exact Prod.ext ha hb
    have ht : HasMFDerivAt RX RX (Prod.map Square.π Square.π) z (ContinuousLinearMap.id ℝ E) :=
      ⟨(covering.continuous.prodMap covering.continuous).continuousAt,
        (((hasFDerivAt_id z).add_const (c,d)).congr_of_eventuallyEq eq).hasFDerivWithinAt⟩
    exact DFunLike.congr_fun ht.mfderiv v
  rw [plot_eval, h, h]
  rfl

theorem sumForm_regular : SmoothTwo sumForm ∧ ClosedTwo sumForm := by
  have h (x : X) : ContDiffOn ℝ ∞ (plot sumForm (chartAt E x).symm) (chartAt E x).target := by
    rw [sumForm_plot]
    exact contDiffOn_const
  refine ⟨smoothTwo_of_charts (chartAt E) (fun _ => mem_chart_source _ _)
    (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm) h,
    closedTwo_of_charts (chartAt E) (fun _ => mem_chart_source _ _)
      (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm) h ?_⟩
  intro x z _
  rw [sumForm_plot, extDeriv, fderiv_fun_const]
  apply ContinuousAlternatingMap.ext
  intro a
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

def omega (ρ : Torus → ℝ) : Subfibrations.TwoForm E X :=
  sumForm + pullTwo E (@Prod.snd Torus Torus) (weighted ρ)

theorem omega_regular {ρ : Torus → ℝ} (hρ : ContMDiff R 𝓘(ℝ,ℝ) ∞ ρ) :
    SmoothTwo (omega ρ) ∧ ClosedTwo (omega ρ) := by
  have h : ContMDiff RX R ∞ (@Prod.snd Torus Torus) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have a : SmoothTwo (pullTwo E (@Prod.snd Torus Torus) (weighted ρ)) := SmoothTwo.pull h (weighted_regular hρ).1
  have b : ClosedTwo (pullTwo E (@Prod.snd Torus Torus) (weighted ρ)) := ClosedTwo.pull h (weighted_regular hρ).2
  have hsum : SmoothTwo (sumForm + (1:ℝ) • pullTwo E (@Prod.snd Torus Torus) (weighted ρ)) ∧
      ClosedTwo (sumForm + (1:ℝ) • pullTwo E (@Prod.snd Torus Torus) (weighted ρ)) :=
    ⟨SmoothTwo.addScaled sumForm_regular.1 a 1,
      ClosedTwo.addScaled sumForm_regular.2 b sumForm_regular.1 a 1⟩
  simpa only [omega, one_smul] using hsum

theorem omega_eval (ρ : Torus → ℝ) (x : X) (v w : E) :
    val (omega ρ) x ![v,w] = area (v.1 + v.2) (w.1 + w.2) + ρ x.2 * area v.2 w.2 := by
  change sumArea ![v,w] + ρ x.2 * areaForm (fun i =>
    mfderiv RX R (@Prod.snd Torus Torus) x (![v,w] i)) = _
  rw [sumArea_eval, ← areaForm_apply v.2 w.2, modelWithCornersSelf_prod, mfderiv_snd]
  congr 3
  funext i
  fin_cases i <;> rfl


def base : Subfibrations.TwoForm ℂ Torus := fun _ => areaForm

theorem base_regular : SmoothTwo base ∧ ClosedTwo base := by
  have e : weighted (fun _ => 1) = base := by
    funext s
    exact one_smul ℝ areaForm
  rw [← e]
  exact weighted_regular contMDiff_const

private theorem rotate_area (a b : ℂ) : area (I*a) (I*b) = area a b := by
  simp [area]
  ring

theorem base_positive : Subfibrations.Hermitian (baseComplex ℂ Torus) base := by
  refine ⟨base_regular.1, ?_, ?_⟩
  · intro s v w
    let a : ℂ := v
    let b : ℂ := w
    change areaForm ![I*a,I*b] = areaForm ![a,b]
    rw [areaForm_apply,areaForm_apply,rotate_area]
  · intro z hz
    exact positive_area z.2 hz

theorem omega_type (ρ : Torus → ℝ) : TypeEleven (baseComplex E X) (omega ρ) := by
  intro x v w
  let a : E := v
  let b : E := w
  change val (omega ρ) x ![I • a,I • b] = val (omega ρ) x ![a,b]
  rw [omega_eval, omega_eval]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, rotate_area]

private theorem area_pos (v : ℂ) (h : v ≠ 0) : 0 < area v (I*v) :=
  (areaForm_apply _ _ ▸ positive_area v h)

theorem omega_positive {ρ : Torus → ℝ} (hρ : ContMDiff R 𝓘(ℝ,ℝ) ∞ ρ) (hpos : ∀ z, 0 < ρ z) :
    Subfibrations.Hermitian (baseComplex E X) (omega ρ) := by
  refine ⟨(omega_regular hρ).1, omega_type ρ, ?_⟩
  intro z hz
  let v : E := z.2
  change 0 < val (omega ρ) z.1 ![v, I • v]
  rw [omega_eval]
  simp only [Prod.smul_fst,Prod.smul_snd, smul_eq_mul, ← mul_add]
  by_cases he : v.2 = 0
  · have ha : v.1 ≠ 0 := fun h => hz (Prod.ext h he)
    simpa [he, area] using area_pos _ ha
  · have hn : 0 ≤ area (v.1+v.2) (I*(v.1+v.2)) := by
      by_cases hv : v.1 + v.2 = 0
      · simp [hv, area]
      exact (area_pos _ hv).le
    exact add_pos_of_nonneg_of_pos hn (mul_pos (hpos _) (area_pos _ he))

end NonlinearBKNMorphism.Examples.Square.HorizontalExample
