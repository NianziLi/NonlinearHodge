import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameGroups
import ComplexFiberBundle.Geometry.KahlerFibrations.FrameBundleTopology
import ComplexFiberBundle.Geometry.Mabuchi.OrbitHolomorphicLimits

noncomputable section
open Filter Set Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.Mabuchi.OrbitLimits

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} (L : LineAtlas n Y ι)
  [CompactSpace Y] [T2Space Y]

/-- In the compact-open topology on the liftable automorphisms, convergence
is equivalent to joint convergence with the point of evaluation. -/
theorem tendsto_iff_joint :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∀ {A : Type*} {l : Filter A} (g : A → polarizedGroup L) (h : polarizedGroup L),
      Tendsto g l (𝓝 h) ↔ ∀ y : Y, Tendsto
        (fun p : A × Y => (g p.1).val.e p.2) (l ×ˢ 𝓝 y) (𝓝 (h.val.e y)) := by
  let :=  actionTopology (evalGroup (polarizedGroup L))
  intro A l g h
  constructor
  · intro hg y
    have t : Tendsto (fun p : A × Y => (g p.1,p.2)) (l ×ˢ 𝓝 y) (𝓝 (h,y)) :=
      (hg.comp tendsto_fst).prodMk_nhds tendsto_snd
    exact ((action_continuous (evalGroup (polarizedGroup L))).tendsto (h,y)).comp t
  · intro hg
    apply (action_inducing (evalGroup (polarizedGroup L))).tendsto_nhds_iff.mpr
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK U hU hu
    exact tube hK (fun i y => (g i).val.e y ∈ U)
      (fun y hy => hg y (hU.mem_nhds (hu hy)))

/-- A sequence converging to the identity acts jointly as the identity in the limit. -/
theorem jointTendsto :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∀ g : ℕ → polarizedGroup L, Tendsto g atTop (𝓝 1) → ∀ y : Y,
      Tendsto (fun p : ℕ × Y => (g p.1).val.e p.2) (atTop ×ˢ 𝓝 y) (𝓝 y) := by
  let :=  actionTopology (evalGroup (polarizedGroup L))
  intro g hg y
  exact (tendsto_iff_joint L g 1).mp hg y

/-- The compact-open group of polarized automorphisms. To check continuity
at one parameter it suffices to check joint continuity over that parameter. -/
theorem actionTopology_spec [SecondCountableTopology Y] :
    letI := actionTopology (evalGroup (polarizedGroup L))
    IsTopologicalGroup (polarizedGroup L) ∧ T2Space (polarizedGroup L) ∧
    SecondCountableTopology (polarizedGroup L) ∧
    Continuous (fun q : polarizedGroup L × Y => q.1.val.e q.2) ∧
    ∀ (B : Type*) [TopologicalSpace B] (g : B → polarizedGroup L) (b : B),
      (∀ y, ContinuousAt (fun p : B × Y => (g p.1).val.e p.2) (b,y)) → ContinuousAt g b := by
  let :=  actionTopology (evalGroup (polarizedGroup L))
  have he : IsEmbedding (actionMap (evalGroup (polarizedGroup L))) := by
    refine ⟨action_inducing _,?_⟩
    intro g h eq
    exact Subtype.ext (bihol_ext fun y => congrArg (fun f : C(Y,Y) => f y) eq)
  refine ⟨action_topologicalGroup _,he.t2Space,he.secondCountableTopology,
    action_continuous (evalGroup (polarizedGroup L)),?_⟩
  intro B _ g b h
  apply (tendsto_iff_joint L g (g b)).mpr
  intro y
  rw [← nhds_prod_eq]
  exact h y

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
