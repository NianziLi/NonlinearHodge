import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalHorizontalEquation
import ComplexFiberBundle.Analysis.ODE.ComplexPicard
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian

/-! # Solving the local principal connection equation in complex coordinates -/

noncomputable section
set_option quotPrecheck false

open Set Metric
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

variable {X B G : ComplexManifold.{u}} [Group G.carrier] (P : PrincipalGeometry X B G)

/-- Holomorphic coordinates and the local holomorphic right-hand side of
the principal connection equation. The equation itself has no solution
field. -/
structure ComplexEquationCharts (A : P.ConnectionCoefficients) (b : B.carrier) where
  baseChart : OpenPartialHomeomorph B.carrier ℂ
  groupChart : OpenPartialHomeomorph G.carrier G.model
  baseHolomorphic : baseChart.MDifferentiable J(B) 𝓘(ℂ,ℂ)
  groupHolomorphic : groupChart.MDifferentiable J(G) 𝓘(ℂ,G.model)
  base_center : b ∈ baseChart.source
  group_center : (1 : G.carrier) ∈ groupChart.source
  domain : Set (ℂ × G.model)
  open_domain : IsOpen domain
  center : (baseChart b, groupChart 1) ∈ domain
  holomorphic : DifferentiableOn ℂ
    (fun q : ℂ × G.model => P.complexEquation A b baseChart groupChart q.1 q.2) domain

/-- Complex Picard iteration supplies the local horizontal solution from
the holomorphic right-hand side in the original principal coordinates. -/
def ComplexEquationCharts.solve {A : P.ConnectionCoefficients} {b : B.carrier}
    (charts : ComplexEquationCharts P A b) : ComplexCoordinateSolution P A b := by
  let e := charts.baseChart
  let d := charts.groupChart
  let F : ℂ × G.model → G.model := fun q => P.complexEquation A b e d q.1 q.2
  let z₀ := e b
  let y₀ := d 1
  let V := charts.domain ∩ (Prod.snd : ℂ × G.model → G.model) ⁻¹' d.target
  have oV : IsOpen V := charts.open_domain.inter (d.open_target.preimage continuous_snd)
  have hV : (z₀, y₀) ∈ V := ⟨charts.center, d.map_source charts.group_center⟩
  refine Classical.choice (show Nonempty (ComplexCoordinateSolution P A b) from ?_)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (oV.mem_nhds hV)
  have hF : ContDiffOn ℂ 1 F (ball (z₀, y₀) ε) :=
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex isOpen_ball
      (charts.holomorphic.mono (fun q hq => (hball hq).1))).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨r, hr, _, y, _, hy⟩ := ComplexODE.exists_solution_near F z₀ y₀ hε hF
  refine ⟨⟨e, d, charts.baseHolomorphic, charts.groupHolomorphic, charts.base_center,
    ball z₀ r, isOpen_ball, mem_ball_self hr, y, ?_, fun z hz => (hy z hz).2⟩⟩
  intro z hz
  have pt : (z₀, y z) ∈ ball (z₀, y₀) ε := by
    rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hε, (mem_closedBall.mp (hy z hz).1).trans_lt (by linarith)⟩
  exact (hball pt).2

/-- Local holomorphy of the displayed group equations suffices for the
complete principal bundle used in the monodromy construction. -/
def completePrincipalOfComplexEquations (A : P.ConnectionCoefficients)
    (charts : ∀ b, ComplexEquationCharts P A b) :
    Σ Y : CompleteBundle B, Y.PrincipalRightAction (G := G.carrier) :=
  P.completePrincipalOfComplexSolutions A (fun b => ComplexEquationCharts.solve P (charts b))

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
