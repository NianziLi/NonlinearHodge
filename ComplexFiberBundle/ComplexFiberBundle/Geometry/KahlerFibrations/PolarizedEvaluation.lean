import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameAction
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

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

/-- A group identification with the full group of liftable
biholomorphisms and the ordinary holomorphic evaluation map imply all
the coordinate hypotheses of a polarized action. -/
def polarizedActionOfEvaluation
    (e : G.carrier ≃* polarizedGroup L)
    (h : MDifferentiable ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
      (fun p : G.carrier × Y => (e p.1).val.e p.2)) :
    PolarizedAction L (complexFrame G) := by
  let J := fun p : G.carrier × Y => (e p.1).val.e p.2
  refine ⟨fun g => (e g).val,fun y => ?_,fun g k y => ?_,h.continuous,?_,?_,?_⟩
  · rw [map_one]
    rfl
  · rw [map_mul]
    rfl
  · intro g k eq
    exact e.injective (Subtype.ext (bihol_ext (fun y => congrFun eq y)))
  · intro f
    constructor
    · intro hf
      obtain ⟨a,ha⟩ := e.surjective ⟨f,hf⟩
      exact ⟨a,fun y => by rw [ha]⟩
    · rintro ⟨a,ha⟩
      rw [← bihol_ext ha]
      exact (e a).property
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

/-- Conversely the coordinate formulation recovers a multiplicative
equivalence with the full liftable group, with holomorphic evaluation. -/
theorem polarizedAction_iff :
    Nonempty (PolarizedAction L (complexFrame G)) ↔
      ∃ e : G.carrier ≃* polarizedGroup L,
        MDifferentiable ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
          (fun p : G.carrier × Y => (e p.1).val.e p.2) := by
  constructor
  · rintro ⟨A⟩
    let j : G.carrier →* polarizedGroup L :=
      { toFun := fun g => ⟨A.act g,A.lift g⟩
        map_one' := Subtype.ext (bihol_ext A.one)
        map_mul' := fun g h => Subtype.ext (bihol_ext (A.mul g h)) }
    have h : Function.Bijective j := by
      constructor
      · intro a b e
        exact A.faithful (congrArg (fun g : polarizedGroup L => fun y => g.val.e y) e)
      · intro g
        obtain ⟨k,hk⟩ := (A.image _).mp g.property
        exact ⟨k,Subtype.ext (bihol_ext hk)⟩
    exact ⟨MulEquiv.ofBijective j h,(fullActionRegular A).mdifferentiable (by simp)⟩
  · rintro ⟨e,h⟩
    exact ⟨polarizedActionOfEvaluation e h⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
