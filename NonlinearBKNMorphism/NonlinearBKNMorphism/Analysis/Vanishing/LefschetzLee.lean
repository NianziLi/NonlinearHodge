import NonlinearBKNMorphism.Geometry.Correspondence.ChartVelocity
import NonlinearBKNMorphism.Analysis.Vanishing.LefschetzPower
import NonlinearBKNMorphism.Analysis.ChernLu.MetricGreen
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerRegular

/-!
# The exterior derivative of the penultimate Hermitian power

In the centered chart, the Lee covector ΛdΩ multiplies the actual
exterior power Ω^(n−1). This is the real identity behind the two type
components used for the section torsion term.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Lefschetz

open Complex Bochner ChernLu Coupling Coupling.Global
open scoped Manifold ContDiff
open private contraction_apply from NonlinearBKNMorphism.Analysis.ChernLu.MetricGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Calculation

variable [FiniteDimensional ℝ E] {n : ℕ} (e : Module.Basis (Fin n) ℂ E)

theorem penultimate (hn : 0 < n) {α : E → TwoForm E} {x : E}
    (ha : DifferentiableAt ℝ α x)
    (he : ∀ v w : E, wedgeEval ![v,w] (baseOmega e) = α x ![v,w])
    (v : Fin (2*(n-1)+1) → E) :
    extDeriv (fun y => exteriorPower (n-1) (α y)) x v =
      ∑ i, (-1 : ℝ) ^ i.val *
        (∑ j, extDeriv α x ![v i,e j,I • e j]) *
          exteriorPower (n-1) (α x) (v ∘ i.succAbove) := by
  have hU : ∃ k : ℕ, ∃ a b : Fin k → Module.Dual ℝ E,
      baseOmega e = ∑ j, ExteriorAlgebra.ι ℝ (a j) * ExteriorAlgebra.ι ℝ (b j) :=
    ⟨n,dx e,dy e,rfl⟩
  have hl (r : Fin (2*(n-1)) → E) :
      wedgeEval r (baseOmega e ^ (n-1)) = exteriorPower (n-1) (α x) r := by
    rw [exteriorPower_eq (α x) (ContinuousLinearMap.id ℝ E) (baseOmega e) he hU]
    exact (exteriorForm_apply _ _ _).symm
  have hd : extDeriv (fun y => exteriorPower (n-1) (α y)) x v =
      wedgeEval v (((n-1 : ℕ) : ℝ) • (derivative α x * baseOmega e ^ (n-2))) := by
    rw [map_smul,smul_eq_mul]
    generalize h : n - 1 = m at v ⊢
    cases m with
    | zero =>
      simp only [exteriorPower,pow_zero,extDeriv,fderiv_fun_const,Nat.cast_zero,zero_mul]
      exact DFunLike.congr_fun (map_zero
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := 0))) v
    | succ m =>
      rw [show n - 2 = m by omega]
      exact power_apply ha m _ hU he v
  rw [hd,derivative_top e α x hn,wedgeEval_ι_mul]
  simp only [lambda_apply,derivative_apply,hl]

end Calculation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E S]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

local instance leeBase : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S
local instance leeDim : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

local notation "N" => Module.finrank ℂ E
local notation "fr" => unitaryFrame Ω hΩ
local notation "ctr" => (fun p : S => chartAt E p p)

private theorem center (p : S) (v w : E) :
    plot Ω (chartAt E p).symm (ctr p) ![v,w] = val Ω p ![v,w] := by
  let c := chartAt E p
  have hp := mem_chart_source E p
  have he (a : E) : D E E c.symm (c p) a = a := by
    have hh := Graphs.Hamiltonian.anchor_at c p hp contMDiffOn_chart contMDiffOn_chart_symm
    have hd : D E E c p a = a :=
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := p)) a
    have h : D E E c.symm (c p) (D E E c p a) = a := DFunLike.congr_fun hh a
    rwa [hd] at h
  change plot Ω c.symm (c p) ![v,w] = _
  rw [plot_eval,he,he,c.left_inv hp]

/-- The equality d(Ω^(n−1)) = (ΛdΩ) ∧ Ω^(n−1) on all tangent tuples. -/
theorem lee_power (hn : 0 < N) (p : S) (v : Fin (2*(N-1)+1) → E) :
    extDeriv (powerPlot Ω (N-1) (chartAt E p).symm) (ctr p) v =
      ∑ i, (-1 : ℝ) ^ i.val * Frame.leeForm Ω hΩ p (v i) *
        powerPlot Ω (N-1) (chartAt E p).symm (ctr p) (v ∘ i.succAbove) := by
  let c := chartAt E p
  have h := (regularity_plot hΩ.1 c.open_target (p := c.symm)
    contMDiffOn_chart_symm).1.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source E p)))
  have he (v w : E) : wedgeEval ![v,w] (baseOmega (fr p)) =
      plot Ω (chartAt E p).symm (ctr p) ![v,w] := by
    rw [center,← exterior_fundamental (unitaryFrame_spec Ω hΩ) p,wedgeEval_exterior]
  simp only [powerPlot,Frame.leeForm,contraction_apply]
  exact penultimate (fr p) hn (h.differentiableAt (by simp)) he v

end NonlinearBKNMorphism.Vanishing.Lefschetz
