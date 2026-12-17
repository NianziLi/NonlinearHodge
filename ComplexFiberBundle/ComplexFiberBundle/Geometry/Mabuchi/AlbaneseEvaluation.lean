import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseSubgroup
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedEvaluation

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
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]

local notation "Z" => Coord n

namespace AlbaneseMap
variable (a : AlbaneseMap n Y V T)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [CompactSpace Y] [T2Space Y]
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

/-- A holomorphic evaluation action in compact-open coordinates gives
a presentation of the actual Albanese kernel, with the same point action. -/
def kernelOfEvaluation
    (e : G.carrier ≃* a.kernel)
    (he : letI := actionTopology (evalGroup a.kernel); IsHomeomorph e)
    (h : MDifferentiable ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
      (fun p : G.carrier × Y => (e p.1).val.e p.2)) :
    KernelGroup a G := by
  let := actionTopology (evalGroup a.kernel)
  let J := fun p : G.carrier × Y => (e p.1).val.e p.2
  refine ⟨fun g => (e g).val,fun y => ?_,fun g k y => ?_,h.continuous,?_,?_,?_⟩
  · rw [map_one]
    rfl
  · rw [map_mul]
    rfl
  · have hj : IsEmbedding (actionMap (evalGroup a.kernel)) := by
      refine ⟨action_inducing _,?_⟩
      intro g h eq
      exact Subtype.ext (bihol_ext fun y => congrArg (fun f : C(Y,Y) => f y) eq)
    exact hj.comp he.isEmbedding
  · intro c d x hx hy
    let P := fun p : G.model × Z => ((complexFrame G).pt p.1,c.param p.2)
    have hp : J (P (0,x)) = c.param x := by
      change (e ((complexFrame G).pt 0)).val.e (c.param x) = _
      rw [(complexFrame G).pt_zero,map_one]
      rfl
    have hc : ContinuousAt P (0,x) :=
      (correctingChart G).self_of_nhds.continuousAt.comp (f := Prod.fst) (x := (0,x)) continuousAt_fst |>.prodMk
        ((c.hol x hx).continuousAt.comp (f := Prod.snd) (x := (0,x)) continuousAt_snd)
    have hd := (h.continuous.continuousAt (x := P (0,x))).comp (f := P) hc
    have hv : J (P (0,x)) ∈ chartSet d := hp.symm ▸ hy
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.of_le (n := ⊤) _ (by simp)
    apply analytic_of_hol_near
    filter_upwards [continuousAt_fst.tendsto.eventually (correctingChart G),
      continuousAt_snd.tendsto.eventually (c.openDom.eventually_mem hx),
      hd.tendsto.eventually (d.openImage.eventually_mem hv)] with p ha hb hq
    have a : MDifferentiableAt 𝓘(ℂ,G.model × Z) 𝓘(ℂ,G.model) Prod.fst p :=
      differentiableAt_fst.mdifferentiableAt
    have b : MDifferentiableAt 𝓘(ℂ,G.model × Z) 𝓘(ℂ,Z) Prod.snd p :=
      differentiableAt_snd.mdifferentiableAt
    have t : MDifferentiableAt 𝓘(ℂ,G.model × Z) ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) P p :=
      ((ha.mdifferentiableAt (by simp)).comp p a).prodMk ((c.hol _ hb).comp p b)
    exact (readSpec d hq).2.2.comp (f := J ∘ P) p ((h _).comp p t)

  · intro f
    constructor
    · intro hf
      obtain ⟨u,hu⟩ := e.surjective ⟨f,hf⟩
      exact ⟨u,congrArg Subtype.val hu⟩
    · rintro ⟨g,rfl⟩
      exact (e g).property

end AlbaneseMap
end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
