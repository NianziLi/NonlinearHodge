import ComplexFiberBundle.Geometry.KahlerFibrations.TransitionDifferenceLimit
import ComplexFiberBundle.Geometry.KahlerFibrations.DifferenceRatios
import ComplexFiberBundle.Geometry.KahlerFibrations.RatioCompactness
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedUniformFrames
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductCorrection
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedTangent
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMetricCorrection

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
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling

namespace Variation

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {ι κ : Type*} {X : ComplexManifold.{0}}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {U : Set B}
  {H : TotalLineAtlas X κ} {L : LineAtlas n Y ι}
  {j : B → Y → X.carrier} {s u : B}

local notation "Z" => Coord n

private theorem chooseEventually {E : Type} [Nonempty E] {P : ℕ → E → Prop}
    (h : ∀ᶠ m in atTop, ∃ d, P m d) : ∃ f : ℕ → E, ∀ᶠ m in atTop, P m (f m) :=
  ⟨fun m => Classical.epsilon (P m),h.mono fun _ e => Classical.epsilon_spec e⟩

variable [CompactSpace Y] [T2Space Y]

/-- Each separate fiber identification may have been chosen arbitrarily.
Finite compact cores and normalization on each component give a common
subsequence with a holomorphic first variation in all the local frames. -/
theorem variation_of_fiber_lifts (ho : IsOpen U)
    (hj : ∀ t ∈ U, ∀ y, ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞
      (Function.uncurry j) (t,y))
    (hm : ∀ t ∈ U, FiberLift H L (j t)) (hs : s ∈ U) (u : B) :
    HasLiftVariation H L j s u := by
  classical
  obtain ⟨d,V,K,a,k,M,hV,hK,sub,cov,ha,hk,hM,lim⟩ :=
    polarizedUniformFrames H L ho j hj s hs u
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  let z := fun y : Y => Classical.choose
    (show (connectedComponent y).Nonempty from ⟨y,mem_connectedComponent⟩)
  have hz (y) : z y ∈ connectedComponent y := Classical.choose_spec
    (show (connectedComponent y).Nonempty from ⟨y,mem_connectedComponent⟩)
  have same (y w) (hw : w ∈ connectedComponent y) : z w = z y := by
    unfold z
    congr 1
    exact congrArg (fun S : Set Y => fun t => t ∈ S) (connectedComponent_eq hw).symm
  choose p hp using fun y => cov y
  let r := fun y => p (z y)
  have hv (y) : z y ∈ V (r y) := sub _ (interior_subset (hp _))
  have hol (y) : ∀ᶠ w in 𝓝 y, z w = z y ∧ r w = r y := by
    filter_upwards [isOpen_connectedComponent.eventually_mem
      (mem_connectedComponent (x := y))] with w hw
    exact ⟨same y w hw,congrArg p (same y w hw)⟩
  have fix (y) : z (z y) = z y ∧ r (z y) = r y :=
    ⟨same y _ (hz y),congrArg p (same y _ (hz y))⟩
  let t := fun m : ℕ => (1:ℝ) / (m+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (m) : 0 < t m := by unfold t; positivity
  have ht' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall pos⟩
  have hd := (ht'.eventually lim).mono fun m h =>
    differenceRatiosComponents (hm s hs) ha hk r z hv hol fix (pos m) (hm _ h.1) h.2.1 h.2.2
  obtain ⟨q,hq⟩ := chooseEventually hd
  obtain ⟨φ,hφ,b,hb⟩ := ratio_compactness_components (n := n) (u := q) hV hK sub cov ht pos hM
    (fun y => ⟨z y,hz y,r y,hv y,hq.mono fun _ h => h.2.2.1 y⟩)
    (hq.mono fun _ h => ⟨h.1,h.2.1⟩)
  apply extend ho hj (fun t ht => (hm t ht).1) hs
    (V := fun i => interior (K i)) (fun _ => isOpen_interior) cov
    (k := k) (fun i y hy => hk i y (sub i (interior_subset hy))) b (fun i => (hb i).2)
  intro i l y hy
  have hi := sub i (interior_subset hy.1)
  have hl := sub l (interior_subset hy.2)
  have hn := H.nonzero (k l) (k i) _ (hk l y hl) (hk i y hi)
  exact cocycleLimit (tau_diff hj hs (hk l y hl) (hk i y hi)) hn
    (ht.comp hφ.tendsto_atTop) (fun m => pos (φ m))
    ((hb i).1.tendsto_at (interior_subset hy.1)) ((hb l).1.tendsto_at (interior_subset hy.2))
    ((hφ.tendsto_atTop.eventually hq).mono fun _ h => h.2.2.2 i l y ⟨hi,hl⟩)

end Variation

open ProductCorrection

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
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

namespace SmoothProducts
variable [CompactSpace Y] [T2Space Y]


theorem chartDefect (D : SmoothProducts H L f) (A : PolarizedAction L C)
    (i : S.carrier) (t : S.model) (ht : t ∈ D.W i) :
    PolarizedDefect A (D.chartProduct i) t := by
  have hm : ∀ t ∈ D.W i, FiberLift H L (D.chartProduct i t) :=
    fun t hu => D.lift i _ hu.2
  refine polarizedTangent A (D.openW i) (D.openV i) ((c i) ∘ f) (D.chartProduct i) (D.r i)
    ?_ (D.chartSmooth i) (fun _ hu => (D.lift i _ hu.2).1)
    (fun x hx => (D.hr i x hx.2).mdifferentiableAt (by simp)) ?_
    (fun _ hu => D.hl i _ hu.2) ?_ ?_ hm t ht
    (Variation.variation_of_fiber_lifts (D.openW i) (D.chartSmooth i) hm ht)
  · intro x hx
    exact ((mdifferentiable_chart (I := 𝓘(ℂ,S.model)) i).mdifferentiableAt hx.1).comp x
      ((D.hf x).mdifferentiableAt (by simp))
  · intro u hu y
    rw [Function.comp_apply,chartProduct,D.hov i _ hu.2,(c i).right_inv hu.1]
  · intro x hx
    rw [Function.comp_apply,chartProduct,(c i).left_inv hx.1,D.hi i _ hx.2]
  · intro u hu y
    change f (D.j i ((c i).symm u) y) ∈ (c i).source ∩ D.U i
    rw [D.hov i _ hu.2]
    exact ⟨(c i).map_target hu.1,hu.2⟩

/-- The holomorphic polarized atlas obtained by correcting a smooth
polarized atlas preserves every selected center fiber parametrization. -/
theorem holomorphicProducts (D : SmoothProducts H L f) (A : PolarizedAction L C) :
    ∃ (P : PolarizedProducts H L f) (g : S.carrier → S.carrier → G.carrier),
      ∀ i, P.U i ⊆ D.U i ∧ g i i = 1 ∧
        ∀ s ∈ P.U i, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ (g i) s ∧
          ∀ y, P.j i s y = D.j i s ((A.act (g i s)).e y) :=
  D.corrected A (D.chartDefect A)


variable [SecondCountableTopology Y]
/-- The local maps to the corrected products retain the underlying family
of metrics, expressed by pullback along the correcting automorphisms.
All associated quotient and reduction assertions concern X itself. -/
def Associated (A : PolarizedAction L C) {D : SmoothProducts H L f}
    (m : D.Metric) (s₀ : S.carrier) : Prop :=
  ∃ (P : PolarizedProducts H L f) (g : S.carrier → S.carrier → G.carrier)
      (m' : RelativeMetric S.model L P.atlas),
    (∀ i, P.U i ⊆ D.U i ∧ g i i = 1 ∧
      ∀ s ∈ P.U i, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ (g i) s ∧
        ∀ y, P.j i s y = D.j i s ((A.act (g i s)).e y)) ∧
    (∀ i s, m'.form i s = pull (A.act (g i s)) (m.form i s)) ∧
    IsAssociated (S := S) (X := X) A m' (m.form s₀ s₀)

theorem associatedOnComponents (A : PolarizedAction L C)
    {D : SmoothProducts H L f} (m : D.Metric) (s₀ : S.carrier)
    (href : ∀ i : S.carrier, ∃ s, i ∈ connectedComponent s ∧
      Matches L (m.form s₀ s₀) (m.form s s)) :
    Associated A m s₀ := by
  obtain ⟨P,g,hg⟩ := D.holomorphicProducts A
  obtain ⟨m',hm,hc⟩ := correctedMetric A m P g hg
  refine ⟨P,g,m',hg,hm,?_⟩
  rw [← hc s₀]
  apply polarizedPrincipalOnComponents (S := S) (X := X) A P.regular m' s₀
  intro i
  obtain ⟨s,h₁,h₂⟩ := href i
  refine ⟨s,h₁,?_⟩
  rw [hc,hc]
  exact h₂

/-- Example 4.28, converse. Only separate isomorphisms of the line
bundles are required on the fibers of the initial smooth products. -/
theorem smoothPolarizedConverse [PreconnectedSpace S.carrier]
    (A : PolarizedAction L C) {D : SmoothProducts H L f} (m : D.Metric) (s₀ : S.carrier) :
    Associated A m s₀ := by
  apply associatedOnComponents A m s₀
  intro i
  exact ⟨s₀,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,Matches.refl _ _⟩

end SmoothProducts
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
