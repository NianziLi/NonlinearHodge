import ComplexFiberBundle.Geometry.KahlerFibrations.VerticalDefect
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold
import ComplexFiberBundle.Geometry.HolomorphicConnections.JointHolomorphicCriterion

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace FiberCalculus
open ComplexFiberBundle.Geometry.HolomorphicConnections

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] {X : ComplexManifold.{0}} {n : ℕ} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (Coord n) Y] {U : Set B}

local notation "Z" => Coord n
local notation "M" => X.model

theorem modelDerivative {𝕜 E F : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (x : E) :
    tangentD 𝕜 E F f x = fderiv 𝕜 f x := by
  unfold tangentD
  rw [mfderiv_eq_fderiv]
  rfl

/-- A holomorphic test map on a neighborhood of a point in the total space,
chosen so that it left-inverts the fiber differential at that point. -/
theorem projectedChart (x : X.carrier) (L : Z →L[ℂ] M) (hinj : Function.Injective L) :
    ∃ k : X.carrier → Z,
      (∀ᶠ p in 𝓝 x, ContMDiffAt 𝓘(ℝ,M) 𝓘(ℝ,Z) ∞ k p ∧
        MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,Z) k p) ∧
      ∀ v : Z, tangentD ℂ M Z k x (L v) = v := by
  let : IsManifold 𝓘(ℝ,M) ∞ X.carrier := Submersion.underlyingRealManifold
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  let P := R.toContinuousLinearMap
  let e := chartAt M x
  have dr : ContMDiff 𝓘(ℝ,M) 𝓘(ℝ,Z) ∞ P :=
    contMDiff_iff_contDiff.mpr (P.restrictScalars ℝ).contDiff
  have dc : MDifferentiable 𝓘(ℂ,M) 𝓘(ℂ,Z) P :=
    mdifferentiable_iff_differentiable.mpr P.differentiable
  have dm : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,M) 𝓘(ℂ,M) e := mdifferentiable_chart x
  refine ⟨P ∘ e,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds (mem_chart_source M x)] with p hp
    have h : ContMDiffAt 𝓘(ℝ,M) 𝓘(ℝ,M) ∞ e p :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hp)
    exact ⟨(dr _).comp p h,(dc _).comp p (dm.mdifferentiableAt hp)⟩
  · intro v
    have de := dm.mdifferentiableAt (show x ∈ e.source from mem_chart_source M x)
    have he : tangentD ℂ M M e x = ContinuousLinearMap.id ℂ M := by
      rw [targetModel de]
      exact frame_self M x
    rw [← Axes.chain (f := e) (g := P) (dc _) de,he,modelDerivative,P.hasFDerivAt.fderiv]
    exact DFunLike.congr_fun hR v

omit [IsScalarTower ℝ ℂ B] in
theorem horizontalFormula (a : B → X.carrier) (s u : B) (k : X.carrier → Z)
    (da : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,M) a s)
    (dk : MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,Z) k (a s)) :
    FiniteTangent.defect (k ∘ a) s u = tangentD ℂ M Z k (a s)
      (tangentD ℝ B M a s (Complex.I • u) - Complex.I • tangentD ℝ B M a s u) := by
  obtain ⟨dr,er⟩ := realTangent dk
  have h (v : B) : fderiv ℝ (k ∘ a) s v =
      tangentD ℂ M Z k (a s) (tangentD ℝ B M a s v) := by
    rw [← modelDerivative,← Axes.chain dr da,er]
    rfl
  unfold FiniteTangent.defect
  rw [h,h,map_sub,map_smul (tangentD ℂ M Z k (a s))]

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

theorem verticalFormula (a y : Y) (b : Y → X.carrier) (k : X.carrier → Z)
    (db : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,M) b y)
    (dk : MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,Z) k (b y))
    (hy : y ∈ (chartAt Z a).source) (v : Z) :
    fderiv ℂ (k ∘ b ∘ (chartAt Z a).symm) (chartAt Z a y) (frame Z a y v) =
      tangentD ℂ M Z k (b y) (tangentD ℂ Z M b y v) := by
  let e := chartAt Z a
  have de : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) e y :=
    (mdifferentiable_chart a).mdifferentiableAt hy
  have di : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) e.symm (e y) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,Z)) a).symm.mdifferentiableAt (e.map_source hy)
  have dk' : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) (k ∘ b) (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact dk.comp y db
  have dh : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) (k ∘ b ∘ e.symm) (e y) :=
    dk'.comp _ di
  have eq : (k ∘ b ∘ e.symm) ∘ e =ᶠ[𝓝 y] k ∘ b := by
    filter_upwards [e.open_source.mem_nhds hy] with x hx
    simp only [Function.comp_apply,e.left_inv hx]
  have h := Axes.chain (f := e) (g := k ∘ b ∘ e.symm) dh de v
  rw [Axes.germ eq,targetModel de,modelDerivative,← Axes.chain dk db] at h
  exact h

end FiberCalculus

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
