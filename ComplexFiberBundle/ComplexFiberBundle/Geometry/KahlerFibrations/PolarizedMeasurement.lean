import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedEvaluation
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] {ι : Type*} {L : LineAtlas n Y ι}

local notation "Z" => Coord n

namespace LieCoordinates

variable {d : ℕ}

def obs (x : Fin d → Y) (g : polarizedGroup L) (i : Fin d) : Z :=
  chartAt Z (x i) (g.val.e (x i))

def readSamples (x : Fin d → Y) (l : Fin d → Coord n →L[ℂ] ℂ)
    (F : (Fin d → ℂ) → polarizedGroup L)
    (p : (Fin d → Z) × (Fin d → ℂ)) (i : Fin d) :=
  l i (chartAt Z (x i) ((F p.2).val.e ((chartAt Z (x i)).symm (p.1 i))) - origin Z (x i))

def RegularMotion (F : (Fin d → ℂ) → polarizedGroup L) : Prop :=
  ∀ᶠ p in 𝓝 (0:Fin d → ℂ), ∀ y,
    MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
      (fun q => (F q.1).val.e q.2) (p,y)

variable (x : Fin d → Y) (l : Fin d → Coord n →L[ℂ] ℂ)
    {F : (Fin d → ℂ) → polarizedGroup L}
omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem observe_one (i : Fin d) : obs x (1:polarizedGroup L) i = origin Z (x i) := rfl

theorem readSamplesSmooth (h₀ : F 0 = 1) (hF : RegularMotion F) :
    ContDiffAt ℂ ∞ (readSamples x l F) (obs x (1:polarizedGroup L),0) := by
  let o : Fin d → Z := obs x (1:polarizedGroup L)
  let b : (Fin d → Z) × (Fin d → ℂ) := (o,0)
  apply contDiffAt_pi.mpr
  intro i
  let e := chartAt Z (x i)
  have hx : x i ∈ e.source := mem_chart_source _ _
  have he : o i ∈ e.target := e.map_source hx
  let R := fun p : (Fin d → Z) × (Fin d → ℂ) => (p.2,e.symm (p.1 i))
  let a := fun q : (Fin d → ℂ) × Y => (F q.1).val.e q.2
  have hR : R b = (0,x i) := Prod.ext rfl (e.left_inv hx)
  have co : ContinuousAt (fun p : (Fin d → Z) × (Fin d → ℂ) => p.1 i) b :=
    (continuous_apply _).continuousAt.comp continuousAt_fst
  have cr : ContinuousAt R b := continuousAt_snd.prodMk
    ((e.symm.continuousAt he).comp (f := fun p : (Fin d → Z) × (Fin d → ℂ) => p.1 i) co)
  have hd : MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z) a (R b) := by
    rw [hR]; exact hF.self_of_nhds _
  have hv : a (R b) ∈ e.source := by
    rw [hR]
    change (F 0).val.e (x i) ∈ e.source
    rw [h₀]
    exact hx
  apply contMDiffAt_iff_contDiffAt.mp
  apply ContMDiffAt.of_le (n := ⊤) _ (by simp)
  apply analytic_of_hol_near
  filter_upwards [co.eventually (e.open_target.eventually_mem he),
    (hd.continuousAt.comp cr).eventually (e.open_source.eventually_mem hv),
    continuousAt_snd.tendsto.eventually hF] with z hz hv' hz'
  have c : MDifferentiableAt 𝓘(ℂ,(Fin d → Z) × (Fin d → ℂ)) 𝓘(ℂ,Z)
      (fun p => p.1 i) z :=
    ((ContinuousLinearMap.proj i : (Fin d → Z) →L[ℂ] Z).differentiableAt.comp z
      differentiableAt_fst).mdifferentiableAt
  have r : MDifferentiableAt 𝓘(ℂ,(Fin d → Z) × (Fin d → ℂ))
      ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) R z :=
    differentiableAt_snd.mdifferentiableAt.prodMk
      (((mdifferentiable_chart (I := 𝓘(ℂ,Z)) (x i)).mdifferentiableAt_symm hz).comp z c)
  have t := ((mdifferentiable_chart (I := 𝓘(ℂ,Z)) (x i)).mdifferentiableAt hv').comp
    (f := a ∘ R) z ((hz' _).comp z r)
  exact (l i).differentiableAt.mdifferentiableAt.comp z (t.sub mdifferentiableAt_const)

theorem parameters (h₀ : F 0 = 1) (hF : RegularMotion F)
    (hD : ∀ (v : Fin d → ℂ) (i),
      l i (fderiv ℂ (fun p => chartAt Z (x i) ((F p).val.e (x i))) 0 v) = v i) :
    ∃ r : (Fin d → Z) → (Fin d → ℂ), r (obs x (1:polarizedGroup L)) = 0 ∧
      (∀ᶠ z in 𝓝 (obs x (1:polarizedGroup L)), DifferentiableAt ℂ r z ∧ readSamples x l F (z,r z) = 0) ∧
      ∀ᶠ p in 𝓝 (obs x (1:polarizedGroup L),(0:Fin d → ℂ)), readSamples x l F p = 0 → r p.1 = p.2 := by
  let o := obs x (1:polarizedGroup L)
  let M := readSamples x l F
  have sm : ContDiffAt ℂ ∞ M (o,0) := readSamplesSmooth x l h₀ hF
  have e (p : Fin d → ℂ) (i) : M (o,p) i =
      l i (chartAt Z (x i) ((F p).val.e (x i)) - origin Z (x i)) := by
    change l i (chartAt Z (x i) ((F p).val.e ((chartAt Z (x i)).symm (origin Z (x i)))) - _) = _
    rw [back_origin]
  have m0 : M (o,0) = 0 := by
    funext i
    rw [e,h₀]
    exact (congrArg (l i) (sub_self (origin Z (x i)))).trans (map_zero _)
  have iv : ((fderiv ℂ M (o,0)).comp
      (ContinuousLinearMap.inr ℂ (Fin d → Z) (Fin d → ℂ))).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ (Fin d → ℂ),ContinuousLinearMap.ext fun v => ?_⟩
    funext i
    let u := fun p : Fin d → ℂ => chartAt Z (x i) ((F p).val.e (x i))
    have du : DifferentiableAt ℂ u 0 := by
      have h : (F 0).val.e (x i) ∈ (chartAt Z (x i)).source := by
        rw [h₀]; exact mem_chart_source _ _
      exact mdifferentiableAt_iff_differentiableAt.mp
        (((mdifferentiable_chart (I := 𝓘(ℂ,Z)) (x i)).mdifferentiableAt h).comp
          (f := fun p => (F p).val.e (x i)) 0
          ((hF.self_of_nhds (x i)).comp 0 (mdifferentiableAt_id.prodMk mdifferentiableAt_const)))
    let q := (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)
    have h := q.hasFDerivAt.comp 0 ((sm.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun p => (o,p)) 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) o (0:Fin d → ℂ)))
    have h' := (l i).hasFDerivAt.comp 0 (du.hasFDerivAt.sub_const (origin Z (x i)))
    have eq := h.unique (h'.congr_of_eventuallyEq (Eventually.of_forall fun p => e p i))
    exact (hD v i).symm.trans (DFunLike.congr_fun eq v).symm
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let r := sm.implicitFunction hn iv
  have rc : ContDiffAt ℂ 1 r o := (sm.contDiffAt_implicitFunction hn iv).of_le (by simp)
  refine ⟨r,sm.implicitFunction_apply_self hn iv,?_,?_⟩
  · filter_upwards [rc.eventually (by simp),sm.eventually_apply_implicitFunction hn iv] with z hz hs
    exact ⟨hz.differentiableAt one_ne_zero,hs.trans m0⟩
  · filter_upwards [sm.eventually_apply_eq_iff_implicitFunction hn iv] with p hp he
    exact hp.mp (he.trans m0.symm)

end LieCoordinates
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
