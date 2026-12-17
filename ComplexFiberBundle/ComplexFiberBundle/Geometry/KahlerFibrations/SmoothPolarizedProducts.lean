import ComplexFiberBundle.Geometry.KahlerFibrations.NormalizedPolarizedAction
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductFrames
import ComplexFiberBundle.Geometry.KahlerFibrations.HolomorphicProductInverse

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open ProductCorrection

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G S X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "Z" => Coord n


open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling

variable {κ : Type*} {H : TotalLineAtlas X κ} {f : X.carrier → S.carrier}
local notation "C" => complexFrame G
local notation "c" i => chartAt S.model i

/-- Real smooth products with fiberwise holomorphic polarized maps.
No holomorphic dependence of the fiber maps on the base is required. -/
structure SmoothProducts (H : TotalLineAtlas X κ) (L : LineAtlas n Y ι)
    (f : X.carrier → S.carrier) where
  hf : ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) ∞ f
  U : S.carrier → Set S.carrier
  hU : ∀ i, IsOpen (U i)
  cover : ∀ i, i ∈ U i
  j : S.carrier → S.carrier → Y → X.carrier
  r : S.carrier → X.carrier → Y
  hj : ∀ i s, s ∈ U i → ∀ y,
    ContMDiffAt ((𝓘(ℝ,S.model)).prod 𝓘(ℝ,Coord n)) 𝓘(ℝ,X.model) ∞
      (Function.uncurry (j i)) (s,y)
  hr : ∀ i x, f x ∈ U i → ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,Coord n) ∞ (r i) x
  hov : ∀ i, ∀ s ∈ U i, ∀ y, f (j i s y) = s
  hl : ∀ i, ∀ s ∈ U i, ∀ y, r i (j i s y) = y
  hi : ∀ i x, f x ∈ U i → j i (f x) (r i x) = x
  lift : ∀ i s, s ∈ U i → FiberLift H L (j i s)

namespace SmoothProducts
variable (D : SmoothProducts H L f)

def W (i : S.carrier) : Set S.model := (c i).target ∩ (c i).symm ⁻¹' D.U i

def V (i : S.carrier) : Set X.carrier := f ⁻¹' ((c i).source ∩ D.U i)

def chartProduct (i : S.carrier) (t : S.model) : Y → X.carrier := D.j i ((c i).symm t)

theorem openW (i : S.carrier) : IsOpen (D.W i) :=
  (c i).symm.isOpen_inter_preimage (D.hU i)

theorem center (i : S.carrier) : (c i) i ∈ D.W i :=
  ⟨(c i).map_source (mem_chart_source _ _),by
    change (c i).symm ((c i) i) ∈ D.U i
    rw [(c i).left_inv (mem_chart_source _ _)]
    exact D.cover i⟩

theorem openV (i : S.carrier) : IsOpen (D.V i) :=
  ((c i).open_source.inter (D.hU i)).preimage D.hf.continuous

theorem coordSmooth (i : S.carrier) (t : S.model) (ht : t ∈ D.W i) :
    ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,S.model) ∞ (c i).symm t := by
  have h : ContMDiffOn 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) ∞ (c i).symm (c i).target :=
    contMDiffOn_chart_symm
  exact realSmooth (h.contMDiffAt ((c i).open_target.mem_nhds ht.1))

theorem chartSmooth (i : S.carrier) (t : S.model) (ht : t ∈ D.W i) (y : Y) :
    ContMDiffAt ((𝓘(ℝ,S.model)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞
      (Function.uncurry (D.chartProduct i)) (t,y) :=
  (D.hj i _ ht.2 y).comp (t,y)
    (((D.coordSmooth i t ht).comp (t,y) contMDiffAt_fst).prodMk contMDiffAt_snd)

theorem immersion (i : S.carrier) (t : S.model) (ht : t ∈ D.W i) (y : Y) :
    Function.Injective (tangentD ℝ Z X.model (D.chartProduct i t) y) := by
  have a := (realTangent ((D.lift i _ ht.2).1 y)).1
  have e : D.r i ∘ D.chartProduct i t = id := funext (D.hl i _ ht.2)
  have d := (D.hr i (D.chartProduct i t y) (by
    rw [chartProduct,D.hov i _ ht.2]
    exact ht.2)).mdifferentiableAt (by simp)
  have inv : Function.LeftInverse (tangentD ℝ X.model Z (D.r i) (D.chartProduct i t y))
      (tangentD ℝ Z X.model (D.chartProduct i t) y) := by
    intro v
    rw [Axes.chain (f := D.chartProduct i t) d a,e,Axes.dId]
  exact inv.injective

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]

theorem correction (A : PolarizedAction L C)
    (i : S.carrier) (hd : ∀ s ∈ D.W i, PolarizedDefect A (D.chartProduct i) s) :
    ∃ g : S.carrier → G.carrier, g i = 1 ∧ ∀ᶠ s in 𝓝 i,
      s ∈ D.U i ∧ ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ g s ∧ ∀ y,
      ContMDiffAt ((𝓘(ℂ,S.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,X.model) ∞
        (fun z : S.carrier × Y => D.j i z.1 ((A.act (g z.1)).e z.2)) (s,y) := by
  have hw := (D.openW i).eventually_mem (D.center i)
  obtain ⟨g,hg,h⟩ := normalizeAction A (D.chartProduct i)
    (hw.mono (D.chartSmooth i)) (hw.mono fun _ ht => (D.lift i _ ht.2).1)
    (D.immersion i _ (D.center i)) (hw.mono hd)
  let u := c i
  have hc : i ∈ u.source := mem_chart_source _ _
  have hc' : ContMDiffOn 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) ∞ u u.source := contMDiffOn_chart
  refine ⟨g ∘ u,hg,?_⟩
  filter_upwards [u.open_source.eventually_mem hc,(D.hU i).eventually_mem (D.cover i),
    (u.continuousAt hc).tendsto.eventually h] with s hs hu ht
  have us := hc'.contMDiffAt (u.open_source.mem_nhds hs)
  refine ⟨hu,ht.1.comp s (realSmooth us),fun y => ?_⟩
  apply ((ht.2 y).comp (s,y) ((us.comp (s,y) contMDiffAt_fst).prodMk
    contMDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.tendsto.eventually (u.open_source.eventually_mem hs)] with z hz
  change D.j i z.1 ((A.act (g (u z.1))).e z.2) =
    D.j i (u.symm (u z.1)) ((A.act (g (u z.1))).e z.2)
  rw [u.left_inv hz]

end SmoothProducts
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
