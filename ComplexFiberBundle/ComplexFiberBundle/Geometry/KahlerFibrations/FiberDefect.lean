import ComplexFiberBundle.Geometry.KahlerFibrations.ProjectedFiberChart
import ComplexFiberBundle.Geometry.KahlerFibrations.HolomorphicDefectEquation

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

open ComplexFiberBundle.Geometry.HolomorphicConnections
open FiberCalculus

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] {X : ComplexManifold.{0}} {n : ℕ} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (Coord n) Y] {U : Set B} {V : Set X.carrier}

local notation "Z" => Coord n
local notation "M" => X.model

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

namespace FiberCalculus

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℂ B] in
theorem localRegularity (oU : IsOpen U) (j : B → Y → X.carrier)
    (hj : ∀ t ∈ U, ∀ y, ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,M) ∞
      (Function.uncurry j) (t,y))
    (hhol : ∀ t ∈ U, MDifferentiable 𝓘(ℂ,Z) 𝓘(ℂ,M) (j t))
    (s : B) (hs : s ∈ U) (a : Y) (k : X.carrier → Z)
    (hk : ∀ᶠ p in 𝓝 (j s a), ContMDiffAt 𝓘(ℝ,M) 𝓘(ℝ,Z) ∞ k p ∧
      MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,Z) k p) :
    let F := fun p : B × Z => k (j p.1 ((chartAt Z a).symm p.2))
    ∀ᶠ p in 𝓝 (s,origin Z a), ContDiffAt ℝ ∞ F p ∧
      DifferentiableAt ℂ (fun z => F (p.1,z)) p.2 := by
  let : IsManifold 𝓘(ℝ,Z) ∞ Y := Submersion.underlyingRealManifold
  let e := chartAt Z a
  have lim : Tendsto (fun p : B × Z => (p.1,e.symm p.2)) (𝓝 (s,origin Z a)) (𝓝 (s,a)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      ((back_limit Z (mem_chart_source Z a)).comp continuous_snd.continuousAt.tendsto)
  have h := ((hj s hs a).continuousAt.tendsto.comp lim).eventually hk
  have l : ∀ᶠ p : B × Z in 𝓝 (s,origin Z a), p.1 ∈ U :=
    continuous_fst.continuousAt.preimage_mem_nhds (oU.mem_nhds hs)
  have m : ∀ᶠ p : B × Z in 𝓝 (s,origin Z a), p.2 ∈ e.target :=
    continuous_snd.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (e.map_source (mem_chart_source Z a)))
  filter_upwards [h,l,m] with p hp hu he
  constructor
  · have db : ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,Z) ∞ e.symm p.2 :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds he)
    have d₁ : ContMDiffAt 𝓘(ℝ,B × Z) 𝓘(ℝ,B) ∞ Prod.fst p :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have d₂ : ContMDiffAt 𝓘(ℝ,B × Z) 𝓘(ℝ,Z) ∞ Prod.snd p :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    apply contMDiffAt_iff_contDiffAt.mp
    exact hp.1.comp p ((hj p.1 hu (e.symm p.2)).comp p (d₁.prodMk (db.comp p d₂)))
  · have db : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) e.symm p.2 :=
      (mdifferentiable_chart (I := 𝓘(ℂ,Z)) a).symm.mdifferentiableAt he
    exact mdifferentiableAt_iff_differentiableAt.mp
      (hp.2.comp p.2 ((hhol p.1 hu _).comp p.2 db))

end FiberCalculus

/-- For a smooth product with holomorphic fiber embeddings over a holomorphic
projection, the failure of the product to satisfy the base Cauchy–Riemann
equation is the pushforward of a global holomorphic vector field on the
fixed fiber. No holomorphicity of the inverse product map is required. -/
theorem fiberDefect (oU : IsOpen U) (oV : IsOpen V) (f : X.carrier → B) (j : B → Y → X.carrier) (r : X.carrier → Y)
    (hf : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,B) f x)
    (hj : ∀ t ∈ U, ∀ y, ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,M) ∞
      (Function.uncurry j) (t,y))
    (hhol : ∀ t ∈ U, MDifferentiable 𝓘(ℂ,Z) 𝓘(ℂ,M) (j t))
    (hr : ∀ x ∈ V, MDifferentiableAt 𝓘(ℝ,M) 𝓘(ℝ,Z) r x)
    (hfJ : ∀ t ∈ U, ∀ y, f (j t y) = t)
    (hrJ : ∀ t ∈ U, ∀ y, r (j t y) = y)
    (hjR : ∀ x ∈ V, j (f x) (r x) = x)
    (hJV : ∀ s ∈ U, ∀ y, j s y ∈ V)
    (s : B) (hs : s ∈ U) (u : B) :
    ∃ W : holFields Z Y, ∀ y : Y,
      tangentD ℝ B M (fun t => j t y) s (Complex.I • u) -
      Complex.I • tangentD ℝ B M (fun t => j t y) s u = tangentD ℝ Z M (j s) y (W.val y) := by
  have hv := vertical oU oV f j r hf hj hhol hr hfJ hrJ hjR hJV s hs u
  choose W hW using fun y => (hv y).2
  suffices H : W ∈ holFields Z Y from ⟨⟨W,H⟩,hW⟩
  intro a
  obtain ⟨k,hk,hi⟩ := projectedChart (j s a) (tangentD ℂ Z M (j s) a) (hv a).1
  let F := fun p : B × Z => k (j p.1 ((chartAt Z a).symm p.2))
  apply holomorphic_solution F s u (origin Z a) _ (localRegularity oU j hj hhol s hs a k hk)
  · intro v
    have eq := verticalFormula a a (j s) k (hhol s hs a) hk.self_of_nhds.2
      (mem_chart_source Z a) v
    rw [frame_self,ContinuousLinearMap.id_apply,hi] at eq
    exact eq
  · have lim : Tendsto (chartAt Z a).symm (𝓝 (origin Z a)) (𝓝 a) :=
      back_limit Z (mem_chart_source Z a)
    have kk := ((hhol s hs a).continuousAt.tendsto.comp lim).eventually hk
    filter_upwards [kk,(chartAt Z a).open_target.mem_nhds
      ((chartAt Z a).map_source (mem_chart_source Z a))] with z hz hzt
    let y := (chartAt Z a).symm z
    have dk : MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,Z) k (j s y) := hz.2
    have eq := verticalFormula a y (j s) k (hhol s hs y) dk
      ((chartAt Z a).map_target hzt) (W y)
    rw [show chartAt Z a y = z from (chartAt Z a).right_inv hzt] at eq
    have hD := horizontalFormula (fun t => j t y) s u k (slice j s y (hj s hs y)) dk
    rw [hW y,(realTangent (hhol s hs y)).2] at hD
    exact eq.trans hD.symm

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
