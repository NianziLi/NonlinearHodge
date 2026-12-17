import ComplexFiberBundle.Geometry.Mabuchi.ManifoldVariations
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
Li–Sheng, arXiv 2602.13838v3, §5, proof of Proposition 5.27 near
line 2212 and the equivariant Dirichlet energy functional.

The lifted Riemannian charts are supplied by SheetCover. The normalized
potential manifold uses the graph coordinates and Mabuchi pairing of
ImmersionSecondFormNormality. The orthogonal splitting is stated with
the ambient index lowered, hence it applies to the weak L² metric.
Stationarity uses compactly supported variations modulo the deck group.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi
open Equivariant

private lemma actionInCoordinates {𝕜 E M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ∞ M] {f : M → M}
    (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f) (p q : M) (z : E)
    (hz : z ∈ (chartAt E p).target)
    (hq : f ((chartAt E p).symm z) ∈ (chartAt E q).source) :
    ContDiffAt 𝕜 ∞ ((chartAt E q) ∘ f ∘ (chartAt E p).symm) z := by
  have h₁ : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (chartAt E p).symm z := by
    refine ContMDiffOn.contMDiffAt ?_ ((chartAt E p).open_target.mem_nhds hz)
    apply contMDiffOn_chart_symm
  have h₂ : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (chartAt E q)
      (f ((chartAt E p).symm z)) := by
    refine ContMDiffOn.contMDiffAt ?_ ((chartAt E q).open_source.mem_nhds hq)
    apply contMDiffOn_chart
  exact contMDiffAt_iff_contDiffAt.mp (h₂.comp z ((hf _).comp z h₁))

/-- The orthogonal tension splitting and the two equivariant
Euler–Lagrange equivalences for an isometric immersion into the
normalized Mabuchi potential manifold. -/
theorem equivariantTensionSplitting
    {d n m : ℕ}
    {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {σ : Measure S} [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]
    {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [T2Space U]
    [SimplyConnectedSpace U] [MulAction Γ U]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N] [T2Space N]
    [IsManifold 𝓘(ℝ, Rn n) ∞ N] [MulAction Γ N]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
    [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    [IsManifold 𝓘(ℂ, Cn m) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}
    [MulAction Γ (H0 K)]
    (A : MetricAtlas d σ) (C : SheetCover A Γ U)
    (g : SourceMetric n N) (j : N → H0 K) (h : U → N)
    (hN : SourceIsometries Γ g)
    (hP : TargetIsometries Γ K) (hj : IsometricImmersion g j)
    (ej : ∀ (a : Γ) p, j (a • p) = a • j p)
    (hh : SmoothLiftN C n h) (eh : ∀ (a : Γ) x, h (a • x) = a • h x) :
    (∀ (x : U) (e : Fin d → Rn d), IsFrame A (C.proj x) e →
      (∀ V : Velocity (j (h x)),
        C.tension (j ∘ h) x V.val =
          mabuchiMetric (j (h x)) (dj hj.smooth (h x) (tensionN C g h x)) V +
          ∑ a, secondFundamentalFormFlat g j (h x)
            (differential C n h x (e a)) (differential C n h x (e a)) V) ∧
      (∀ w : Rn n,
        (∑ a, secondFundamentalFormFlat g j (h x)
          (differential C n h x (e a)) (differential C n h x (e a))
          (dj hj.smooth (h x) w)) = 0)) ∧
    (Critical C h (fun q p => SmoothNAt n q p) (sourcePlotMetric g) ↔
      ∀ x, tensionN C g h x = 0) ∧
    (Critical C (j ∘ h) (fun q p => SmoothPlotAt q p) (fun q => gram q) ↔
      TensionZero C (j ∘ h)) := by
  have hY : Cutoff.ComplexCharts m Y := by
    intro p q z hz hq
    have ht := actionInCoordinates (𝕜 := ℂ) (E := Cn m) (f := id)
      contMDiff_id p q z hz hq
    exact ⟨ht.restrict_scalars ℝ, ht.differentiableAt (by simp)⟩
  have ha : SmoothNAction Γ n N := by
    intro a p z hz
    let y := (chartAt (Rn n) p).symm z
    exact ⟨((hN a).1 y).continuousAt.comp ((chartAt (Rn n) p).symm.continuousAt hz),
      actionInCoordinates (hN a).1 p (a • y) z hz (mem_chart_source (Rn n) (a • y))⟩
  have hnormal : ∀ (p : N) (u v w : Rn n),
      secondFundamentalFormFlat g j p u v (dj hj.smooth p w) = 0 := by
    intro p u v w
    exact mabuchiSecondFormNormal g j hN hP ej hj p u v w
  obtain ⟨lawN, lawP⟩ := equivariantDensityVariation A C g j h hN hP hj ej
    (smoothAtLift C hh) eh
  have hs : SmoothLiftPotential C (j ∘ h) := by
    intro i a z hz
    exact (immersion_plot hj (fun w => h (a • C.lift i w)) z
      (smoothAtLift C hh i a z hz)).1
  have eqv : ∀ (a : Γ) x, (j ∘ h) (a • x) = a • (j ∘ h) x := by
    intro a x
    simp only [Function.comp_apply, eh, ej]
  refine ⟨?_, ?_, ?_⟩
  · intro x e he
    refine ⟨frameSplitting C hj hh x e he, ?_⟩
    intro w
    exact Finset.sum_eq_zero fun a _ => hnormal (h x)
      (differential C n h x (e a)) (differential C n h x (e a)) w
  · refine (critical_iff C hP (stableN ha) ej
      (fun q p hq => (immersion_plot hj q p hq).1)
      (fun q p hq a b => ((immersion_plot hj q p hq).2.1 a b).symm) lawN).trans ?_
    exact stationaryN_iff C A.change ha hj hh eh lawN (tangentPair C hj hh hnormal)
  · refine (critical_iff C hP (stablePotential hP) (k := id)
      (fun _ _ => rfl) (fun _ _ hq => hq) (fun _ _ _ _ _ => rfl) lawP).trans ?_
    exact stationaryPotential_iff C A.change hY hP hs eqv lawP

end ComplexFiberBundle.Geometry.Mabuchi
end
