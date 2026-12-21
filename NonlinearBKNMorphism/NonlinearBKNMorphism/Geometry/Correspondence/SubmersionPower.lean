import NonlinearBKNMorphism.Analysis.Bochner.BivectorCofactor
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorConverse
import NonlinearBKNMorphism.Geometry.Correspondence.BaseHermitianForm
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionRoot

/-!
# The closed penultimate power on the base

In the real charts used for the pushforward the root metric has
volume-weighted inverse equal to the integrated tensor. The oriented
cofactors therefore have zero divergence. We identify the resulting
exterior equation with closedness on all smooth parameter domains.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionTensor
open Coupling Coupling.Global MeasureTheory Filter Matrix
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℝ B] [MeasurableSpace B]
    [TopologicalSpace S] [ChartedSpace B S] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} {A : VolumeAtlas σ τ}
    (P : SubmersionTensor A) (hm : 2 < A.dim) (reg : A.Regular)

local notation "Z" => BaseHermitian.asTwoForm P.baseMetric
local notation "M" => BaseHermitian.fundamental P.baseMetric A

include hm in
theorem positive_det (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target) :
    0 < (M i y).det := by
  let c := (A.patch i).chart
  let R := P.raw i (c.symm y) (c.map_target hy)
  rw [← c.right_inv hy, P.fundamental_eq hm i _ (c.map_target hy), R.root_volume hm]
  exact pow_pos R.density_positive _

theorem skew_eq (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    BivectorCofactor.skew Z A.basis s (A.tangentCoords i s hs) =
      (M i ((A.patch i).chart s)).transpose := by
  ext a b
  rw [Matrix.transpose_apply, BaseHermitian.fundamental_eq_plot, plot_eval,
    (A.patch i).chart.left_inv hs]
  rfl

include hm in
theorem weighted (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target)
    (t : ℝ) (a b : Fin A.dim) :
    KahlerMatrix.weighted (fun z => (M i z).transpose) t a b y = t * P.D i a b y := by
  rw [← P.weighted_eq hm i a b y hy, BaseHermitian.weighted,
    KahlerMatrix.weighted, KahlerMatrix.root, Matrix.det_transpose,
    abs_of_pos (P.positive_det hm i y hy)]

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
local instance tensorPowerReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

include hm reg in
theorem hermitian : Subfibrations.Hermitian (baseComplex B S) Z :=
  BaseHermitian.BalancedIn.hermitian ⟨reg,P.coord_smooth hm reg,P.balanced hm⟩

include hm reg in
theorem closed_power :
    ClosedPowerOn Z (Module.finrank ℂ B - 1) := by
  let n := Module.finrank ℂ B
  have dim : A.dim = 2*n := by
    have h := Module.finrank_eq_card_basis A.basis
    rw [Fintype.card_fin, ← Module.finrank_mul_finrank ℝ ℂ B, Complex.finrank_real_complex] at h
    exact h.symm
  have hn : 0 < n := by omega
  let Ω := Z
  have hΩ := P.hermitian hm reg
  let fr := unitaryFrame Ω hΩ
  have hu : Unitary Ω fr := unitaryFrame_spec Ω hΩ
  apply reg.closedPowerOn hΩ.1
  intro i y hy
  let c := (A.patch i).chart
  let R := Coupling.Global.D B B c.symm
  let U := fun z => exterior (fr (c.symm z)) (fun v w => val Ω (c.symm z) ![v,w]) ^ (n-1)
  let vol := fun z => wedgeEval (R z ∘ A.basis) (omegaTop Ω fr (c.symm z))
  let t := (n.factorial : ℝ) / n
  let p := fun j l => t • P.D i j l
  have eq : powerPlot Ω (n-1) c.symm = chartForm (2*(n-1)) R U := by
    funext z
    exact exteriorPower_eq (plot Ω c.symm z) (R z)
      (exterior (fr (c.symm z)) (fun v w => val Ω (c.symm z) ![v,w]))
      (fun v w => by rw [wedgeEval_exterior, plot_eval])
      ⟨n,dx (fr (c.symm z)),dy (fr (c.symm z)),exterior_fundamental hu (c.symm z)⟩ (n-1)
  have ha := differentiableAt_powerPlot hΩ.1 (n-1) c.open_target (reg.inverse i) y hy
  have det (z) (hz : z ∈ c.target) :
      0 < (BivectorCofactor.skew Ω A.basis (c.symm z)
        (A.tangentCoords i (c.symm z) (c.map_target hz))).det := by
    rw [P.skew_eq i _ (c.map_target hz), det_transpose, c.right_inv hz]
    exact P.positive_det hm i z hz
  have ev (z : B) (hz : z ∈ c.target) :
      ⇑(A.tangentCoords i (c.symm z) (c.map_target hz)).symm = R z := by
    change ⇑(R (c (c.symm z))) = _
    rw [c.right_inv hz]
  rw [eq] at ha
  change extDeriv (powerPlot Ω (n-1) c.symm) y = 0
  rw [eq]
  refine chartForm_closed_of_divergence (k := 2*(n-1)) (by omega) A.basis R U
    (chartDual A.basis c) vol p ?_ ?_ ?_ ?_ ?_ ha ?_
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact chartDual_apply A.basis c (reg.forward i) (reg.inverse i) z hz
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    have h := BivectorCofactor.top hΩ hu A.basis (c.symm z)
      (A.tangentCoords i _ (c.map_target hz)) dim
    erw [ev z hz] at h
    rw [← abs_pos, show |vol z| = _ from h]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (abs_pos.mpr (det z hz).ne'))
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    intro a b
    have h := BivectorCofactor.complementary hΩ hu A.basis (c.symm z)
      (A.tangentCoords i _ (c.map_target hz)) dim hn (det z hz).ne' a b
    dsimp only at h
    erw [ev z hz, P.skew_eq i _ (c.map_target hz), c.right_inv hz] at h
    change t * P.D i a b z = _
    rw [← P.weighted hm i z hz t a b]
    exact h
  · intro a b
    exact continuousAt_const.smul (P.smooth i a b _ hy).continuousAt
  · refine power_nonzero (A := fun z => (M i z).transpose) (c := t)
      (a := 1) p (by omega) (by unfold t; positivity) ?_ ?_
    · rw [Matrix.det_transpose]
      exact (P.positive_det hm i _ hy).ne'
    · intro a b
      rw [one_mul]
      exact P.weighted hm i _ hy _ a b
  · intro j
    have h (a) := (P.smooth i a j y hy).differentiableAt (by simp)
    simp only [p, fderiv_const_smul (h _), smul_apply, smul_eq_mul,
      ← Finset.mul_sum, P.closed i j y hy, mul_zero]

end NonlinearBKNMorphism.Bochner.SubmersionTensor
