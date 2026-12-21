import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameSource
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPotentialRegularity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenJetDecay
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSmoothSemilinearSolution

/-!
# Regularity of the finite-horizon potential on a lifted coordinate ball

The source only needs smooth spatial translations after clamping its
time variable. On the interval of the equation this operation preserves
the potential, its spatial derivatives and the Volterra correction.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] {π : D → S} {f : D → Y}
    [IsManifold 𝓘(ℝ,E) ∞ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]

namespace HeatCover.FrameSystem

variable {P : HeatCover E F π f} {g : D → Bil E}
    {e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    (A : P.FrameSystem g e)

/-- Smooth spatial jets, continuity through time zero and the local
equation on the region where the extended coefficients agree with the
given metric and drift. -/
theorem potential_regular {T : ℝ} (hT : 0 < T)
    {u : Fin P.count → (ℝ × E) →ᵇ F}
    (h : ∀ i, SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
      u i (max 0 (min T p.1),p.2+z))) (i : Fin P.count) :
    let w := fun z : E × ℝ => volterra (frozen (A.A i)) T (u i) (z.2,z.1)
    let r := fun z : E × ℝ => volterra (defect e (A.A i) (A.b i)) T (u i) (z.2,z.1)
    SpatialJets (Ioo 0 T) univ 0 (fun p : ℝ × E => w (p.2,p.1)) ∧
    Continuous w ∧ (∀ x, w (x,0) = 0) ∧
    ∀ t ∈ Ioo 0 T, ∀ x ∈ ball (P.patch i).center (2 * (P.patch i).r),
      HasDerivAt (fun s => w (x,s))
        (metricLaplacian (metricInChart g (P.patch i).p) (fun y => w (y,t)) x
          (A.frame i x) + u i (t,x) + r (x,t)) t := by
  intro w r
  let a := A.A i
  let b := A.b i
  let v := fun p : ℝ × E => u i (max 0 (min T p.1),p.2)
  have hv : SmoothBoundedFamily (fun z : E => fun p : ℝ × E => v (p.1,p.2+z)) := h i
  have eq : EqOn (u i) v (Icc 0 T ×ˢ univ) := by
    intro p hp
    simp only [v, min_eq_right hp.1.2, max_eq_right hp.1.1, Prod.mk.eta]
  have eV (R : ℝ → E → E → ℝ) :
      EqOn (volterra R T (u i)) (volterra R T v) (Icc 0 T ×ˢ univ) :=
    volterraB_eqOn (ContinuousLinearMap.lsmul ℝ ℝ) R (u i) v eq
  have hA := (A.coeff i).frame
  have hb : ∀ x, ‖b x‖ ≤ A.L := fun x => ((A.coeff i).bound x).val
  have hbc : Continuous b := (A.coeff i).smooth.continuous
  have hreg := potentialRegularity (F := F) e a b A.one hA.size hA.inverse hA.jacobian
    hA.lip hb hbc (u := v) hv hT
  refine ⟨?_,?_,?_,?_⟩
  · have hjet := (heatFrozenJetSmooth e a b A.one hA.size hA.smooth hA.smoothInv
      hA.smoothJac hA.eventual (A.coeff i).smooth (A.coeff i).eventual hT (u := v) hv).1
    have hj : SpatialJets (Ioo 0 T) univ 0 (volterra (frozen a) T v) :=
      translatedJets (w := volterra (frozen a) T v) hjet
    intro n
    refine (hj n).congr isOpen_univ ?_
    intro p hp
    exact eV (frozen a) ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2⟩
  · obtain ⟨_,_,hops⟩ := frozenVolterraOperators (F := F) e a b A.one hA.size
      (fun x => (hA.inverse x).val) hA.lip hb hbc
    obtain ⟨W,_,_,_,_,_,hw⟩ := hops T hT
    have ew : w = (W (u i)) ∘ Prod.swap :=
      funext fun z => (hw (u i) (z.2,z.1)).1.symm
    rw [ew]
    exact (W (u i)).continuous.comp continuous_swap
  · intro x
    exact (eV (frozen a) (show ((0 : ℝ),x) ∈ Icc 0 T ×ˢ univ from
      ⟨⟨le_rfl,hT.le⟩,mem_univ _⟩)).trans (hreg.1 x)
  · intro t ht x hx
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
    have hax : x ∈ closedBall (P.patch i).center (3 * (P.patch i).r) :=
      ball_subset_closedBall (ball_subset_ball
        (show 2 * (P.patch i).r ≤ 3 * (P.patch i).r by linarith only [(P.patch i).hr]) hx)
    have hs : (fun y => w (y,t)) = (fun y => volterra (frozen a) T v (t,y)) :=
      funext fun y => eV (frozen a) ⟨ht',mem_univ _⟩
    have hu : u i (t,x) = v (t,x) := eq ⟨ht',mem_univ _⟩
    have hr : r (x,t) = volterra (defect e a b) T v (t,x) :=
      eV (defect e a b) ⟨ht',mem_univ _⟩
    have hd := (hreg.2 ht.1 ht.2 x).2.2
    rw [show b x = (P.patch i).drift g e a x from (A.coeff i).trace hax] at hd
    rw [hs,hu,hr]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    exact eV (frozen a) ⟨⟨hs'.1.le,hs'.2.le⟩,mem_univ _⟩

end HeatCover.FrameSystem
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
