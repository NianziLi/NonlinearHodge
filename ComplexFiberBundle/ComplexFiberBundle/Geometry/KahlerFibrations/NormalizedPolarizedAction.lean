import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMotionDerivatives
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


namespace ProductCorrection

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "Z" => Coord n


open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
local notation "C" => complexFrame G

open private firstAxis secondAxis from ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

theorem realSmooth {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem holBoth {j : B × Y → X.carrier} {s : B} {y : Y}
    (hs : MDifferentiableAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) j (s,y))
    (hb : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,X.model) (fun t => j (t,y)) s)
    (hy : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,X.model) (fun w => j (s,w)) y) :
    MDifferentiableAt ((𝓘(ℂ,B)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,X.model) j (s,y) := by
  let : ChartedSpace (B × Z) (B × Y) := prodChartedSpace B B Z Y
  rw [← modelWithCornersSelf_prod]
  have d : MDifferentiableAt 𝓘(ℝ,B × Z) 𝓘(ℝ,X.model) j (s,y) := by
    rw [modelWithCornersSelf_prod]
    exact hs
  apply ofRealTangent d
  have e : tangentD ℝ (B × Z) X.model j (s,y) = productD ℝ B Z X.model j s y := by
    unfold tangentD productD
    rw [modelWithCornersSelf_prod]
  rintro ⟨v,w⟩
  have a (v : B) (w : Z) : (v,w) = (v,(0:Z)) + ((0:B),w) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [e,a v w,smul_add,map_add,map_add,smul_add]
  simp only [Prod.smul_mk,smul_zero,(firstAxis hs).2,(secondAxis hs).2,
    (realTangent hb).2,(realTangent hy).2]

theorem actionSmooth (A : PolarizedAction L C) :
    ContMDiff ((𝓘(ℝ,G.model)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,Z) ∞
      (fun t : G.carrier × Y => (A.act t.1).e t.2) := by
  intro t
  have h := fullActionRegular A t
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

theorem smoothFamily (A : PolarizedAction L C) (j : B → Y → X.carrier) {b : B}
    (hs : ∀ᶠ s in 𝓝 b, ∀ y, ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞
      (Function.uncurry j) (s,y))
    (hj : ∀ᶠ s in 𝓝 b, MDifferentiable 𝓘(ℂ,Z) 𝓘(ℂ,X.model) (j s)) :
    ∀ᶠ z in 𝓝 (b,(0:G.model)), ∀ y,
      ContMDiffAt 𝓘(ℝ,B × G.model) 𝓘(ℝ,X.model) ∞ (family A j y) z ∧
      MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,X.model) (fun p => family A j y (z.1,p)) z.2 := by
  filter_upwards [continuousAt_fst.tendsto.eventually hs,continuousAt_fst.tendsto.eventually hj,
    continuousAt_snd.tendsto.eventually (correctingChart G)] with z h h' hc y
  have d := moveHol A y hc
  have f : ContMDiffAt 𝓘(ℝ,B × G.model) 𝓘(ℝ,B) ∞ Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have g : ContMDiffAt 𝓘(ℝ,B × G.model) 𝓘(ℝ,G.model) ∞ Prod.snd z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact ⟨(h _).comp z (f.prodMk ((realSmooth d).comp z g)),
    (h' _).comp _ (d.mdifferentiableAt (by simp))⟩

variable [FiniteDimensional ℂ B]

/-- Correct by actual polarized automorphisms, preserving the center.
The correction is only smooth, while the family after correction is
jointly holomorphic in the base and fiber variables. -/
theorem normalizeAction (A : PolarizedAction L C) (j : B → Y → X.carrier) {b : B}
    (hs : ∀ᶠ s in 𝓝 b, ∀ y, ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞
      (Function.uncurry j) (s,y))
    (hj : ∀ᶠ s in 𝓝 b, MDifferentiable 𝓘(ℂ,Z) 𝓘(ℂ,X.model) (j s))
    (hi : ∀ y, Function.Injective (tangentD ℝ Z X.model (j b) y))
    (hd : ∀ᶠ s in 𝓝 b, PolarizedDefect A j s) :
    ∃ g : B → G.carrier, g b = 1 ∧ ∀ᶠ s in 𝓝 b,
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ g s ∧ ∀ y,
      ContMDiffAt ((𝓘(ℂ,B)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,X.model) ∞
        (fun z : B × Y => j z.1 ((A.act (g z.1)).e z.2)) (s,y) := by
  obtain ⟨u,ub,hu⟩ := normalizeMaps (smoothFamily A j hs hj)
    (separateFamily A j b hj.self_of_nhds hi) (moveDefect A j hj hd)
  let g := (complexFrame G).pt ∘ u
  have ht : Tendsto u (𝓝 b) (𝓝 0) := by
    rw [← ub]
    exact hu.self_of_nhds.1.continuousAt.tendsto
  have sg : ∀ᶠ s in 𝓝 b, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ g s := by
    filter_upwards [hu,ht.eventually (correctingChart G)] with s h hc
    exact (realSmooth hc).comp s (contMDiffAt_iff_contDiffAt.mpr h.1)
  let J := fun z : B × Y => j z.1 ((A.act (g z.1)).e z.2)
  have hJ : ∀ᶠ s in 𝓝 b, ∀ y, MDifferentiableAt
      ((𝓘(ℂ,B)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,X.model) J (s,y) := by
    filter_upwards [hu,sg,hs,hj] with s h h' p q y
    have d : ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,Z) ∞
        (fun z : B × Y => (A.act (g z.1)).e z.2) (s,y) :=
      (actionSmooth A (g s,y)).comp (s,y) ((h'.comp (s,y) contMDiffAt_fst).prodMk contMDiffAt_snd)
    have e : ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞ J (s,y) :=
      (p _).comp (s,y) (contMDiffAt_fst.prodMk d)
    exact holBoth (e.mdifferentiableAt (by simp)) (h.2 y)
      ((q _).comp _ ((A.act (g s)).hol _))
  refine ⟨g,by simp only [g,Function.comp_apply,ub,(complexFrame G).pt_zero],?_⟩
  have hm : IsManifold ((𝓘(ℂ,B)).prod 𝓘(ℂ,Z)) ⊤ (B × Y) := inferInstance
  let : ChartedSpace (B × Z) (B × Y) := prodChartedSpace B B Z Y
  let : IsManifold 𝓘(ℂ,B × Z) ⊤ (B × Y) := by
    rw [modelWithCornersSelf_prod]
    exact hm
  filter_upwards [sg,eventually_eventually_nhds.mpr hJ] with s h h'
  refine ⟨h,fun y => ?_⟩
  rw [← modelWithCornersSelf_prod]
  apply ContMDiffAt.of_le (n := ⊤) _ (by simp)
  apply analytic_of_hol_near
  rw [modelWithCornersSelf_prod]
  filter_upwards [continuousAt_fst.tendsto.eventually h'] with z hz
  exact hz z.2

end ProductCorrection
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
