import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameGroups
import ComplexFiberBundle.Geometry.KahlerFibrations.FrameBundleTopology
import ComplexFiberBundle.Geometry.Mabuchi.OrbitHolomorphicLimits

noncomputable section
open Filter Set Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.Mabuchi.OrbitLimits

open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  (H : Subgroup (Bihol n Y))
  [CompactSpace Y] [T2Space Y]

/-- In the compact-open topology on the automorphisms of a subgroup, convergence
is equivalent to joint convergence with the point of evaluation. -/
theorem subgroupTendsto :
    letI := actionTopology (evalGroup H)
    ∀ {A : Type*} {l : Filter A} (g : A → H) (h : H),
      Tendsto g l (𝓝 h) ↔ ∀ y : Y, Tendsto
        (fun p : A × Y => (g p.1).val.e p.2) (l ×ˢ 𝓝 y) (𝓝 (h.val.e y)) := by
  let :=  actionTopology (evalGroup H)
  intro A l g h
  constructor
  · intro hg y
    have t : Tendsto (fun p : A × Y => (g p.1,p.2)) (l ×ˢ 𝓝 y) (𝓝 (h,y)) :=
      (hg.comp tendsto_fst).prodMk_nhds tendsto_snd
    exact ((action_continuous (evalGroup H)).tendsto (h,y)).comp t
  · intro hg
    apply (action_inducing (evalGroup H)).tendsto_nhds_iff.mpr
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK U hU hu
    exact tube hK (fun i y => (g i).val.e y ∈ U)
      (fun y hy => hg y (hU.mem_nhds (hu hy)))

/-- A sequence converging to the identity acts jointly as the identity in the limit. -/
theorem subgroupJointTendsto :
    letI := actionTopology (evalGroup H)
    ∀ g : ℕ → H, Tendsto g atTop (𝓝 1) → ∀ y : Y,
      Tendsto (fun p : ℕ × Y => (g p.1).val.e p.2) (atTop ×ˢ 𝓝 y) (𝓝 y) := by
  let :=  actionTopology (evalGroup H)
  intro g hg y
  exact (subgroupTendsto H g 1).mp hg y

/-- The compact-open group of automorphisms. To check continuity
at one parameter it suffices to check joint continuity over that parameter. -/
theorem subgroupTopology [SecondCountableTopology Y] :
    letI := actionTopology (evalGroup H)
    IsTopologicalGroup H ∧ T2Space H ∧
    SecondCountableTopology H ∧
    Continuous (fun q : H × Y => q.1.val.e q.2) ∧
    ∀ (B : Type*) [TopologicalSpace B] (g : B → H) (b : B),
      (∀ y, ContinuousAt (fun p : B × Y => (g p.1).val.e p.2) (b,y)) → ContinuousAt g b := by
  let :=  actionTopology (evalGroup H)
  have he : IsEmbedding (actionMap (evalGroup H)) := by
    refine ⟨action_inducing _,?_⟩
    intro g h eq
    exact Subtype.ext (bihol_ext fun y => congrArg (fun f : C(Y,Y) => f y) eq)
  refine ⟨action_topologicalGroup _,he.t2Space,he.secondCountableTopology,
    action_continuous (evalGroup H),?_⟩
  intro B _ g b h
  apply (subgroupTendsto H g (g b)).mpr
  intro y
  rw [← nhds_prod_eq]
  exact h y

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end

