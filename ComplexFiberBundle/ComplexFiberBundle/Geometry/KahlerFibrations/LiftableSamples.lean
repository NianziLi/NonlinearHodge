import ComplexFiberBundle.Geometry.KahlerFibrations.LiftableFields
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
  [MeasurableSpace Y] {ι : Type*} {L : LineAtlas n Y ι}

local notation "Z" => Coord n

open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open private chooseTests from ComplexFiberBundle.Geometry.AssociatedBundles.FiniteEvaluationsForVerticalFields

variable [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [CompactSpace Y]

/-- Finite scalar observations chosen on precisely the liftable subspace.
The second conclusion gives the dual basis used to move the observations. -/
theorem liftableSamples (L : LineAtlas n Y ι) :
    ∃ (d : ℕ) (x : Fin d → Y) (l : Fin d → Z →L[ℂ] ℂ)
        (W : Fin d → holFields Z Y),
      (∀ V : holFields Z Y, (∃ b, LinearLift L V b) → (∀ i, l i (V.val (x i)) = 0) → V = 0) ∧
      (∀ i, ∃ b, LinearLift L (W i) b) ∧
      ∀ (v : Fin d → ℂ) (i), l i (∑ k, v k • (W k).val (x i)) = v i := by
  have h : ComplexAtlas Z Y := by
    intro a b x ha hb
    have h₁ : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) ∞ (chartAt Z a).symm (chartAt Z a x) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt Z a).open_target.mem_nhds ((chartAt Z a).map_source ha))
    have h₂ : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) ∞ (chartAt Z b)
        ((chartAt Z a).symm (chartAt Z a x)) := by
      rw [(chartAt Z a).left_inv ha]
      exact contMDiffOn_chart.contMDiffAt ((chartAt Z b).open_source.mem_nhds hb)
    exact contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)
  let : FiniteDimensional ℂ (holFields Z Y) := (finiteHolomorphicTangent h).1
  let V := liftableFields L
  let D : (Y × (Z →L[ℂ] ℂ)) → Module.Dual ℂ V := fun q =>
    q.2.toLinearMap.comp ((LinearMap.proj q.1).comp (((holFields Z Y).subtype).comp V.subtype))
  have sep (v : V) (hv : ∀ q, D q v = 0) : v = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change v.val.val y = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    exact hv (y,LinearMap.toContinuousLinearMap l)
  obtain ⟨m,t,ht⟩ := chooseTests (Module.finrank ℂ V) V le_rfl D sep
  let f : V →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi (fun i => D (t i))
  let e := LinearEquiv.ofBijective f ht
  let w := fun i => e.symm (Pi.basisFun ℂ (Fin m) i)
  refine ⟨m,fun i => (t i).1,fun i => (t i).2,fun i => (w i).val,?_,
    fun i => (w i).property,?_⟩
  · intro A hA eq
    have hA' : A ∈ V := hA
    have hn : (⟨A,hA'⟩ : V) = 0 := by
      apply e.injective
      rw [map_zero]
      exact funext eq
    exact congrArg Subtype.val hn
  · intro v i
    have he (a : Fin m) : (t i).2 ((w a).val.val (t i).1) =
        (Pi.basisFun ℂ (Fin m) a) i := congrFun (e.apply_symm_apply _) i
    rw [map_sum]
    simp only [map_smul,he]
    have hq := congrFun ((Pi.basisFun ℂ (Fin m)).sum_repr v) i
    simpa only [Pi.basisFun_repr,Finset.sum_apply,Pi.smul_apply] using hq

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
