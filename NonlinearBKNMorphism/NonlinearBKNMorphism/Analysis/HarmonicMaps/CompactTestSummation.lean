import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD transition)
namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- Evaluation of the differential of a scalar test on a vector in the
preferred frame. The vector field need not be globally continuous in this frame. -/
def testPairing (J : X → E) (f : X → ℝ) (x : X) : ℝ :=
  fderiv ℝ (f ∘ (chartAt E x).symm) (chartAt E x x) (J x)

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma testPairing_zero (J : X → E) (f : X → ℝ) {x : X} (hx : x ∉ tsupport f) :
    testPairing J f x = 0 := by
  let c := chartAt E x
  have hc := c.map_source (mem_chart_source _ _)
  have he : (f ∘ c.symm) =ᶠ[𝓝 (c x)] (0 : E → ℝ) := by
    have hn := c.continuousAt_symm hc
    have hx' : f =ᶠ[𝓝 (c.symm (c x))] 0 := by
      rw [c.left_inv (mem_chart_source E x)]
      exact notMem_tsupport_iff_eventuallyEq.mp hx
    exact hx'.comp_tendsto hn
  unfold testPairing
  rw [he.fderiv_eq]
  simp

private lemma test_diff (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    DifferentiableAt ℝ (f ∘ (chartAt E x).symm) (chartAt E x x) := by
  have hz := (chartAt E x).map_source (mem_chart_source E x)
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm (chartAt E x x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hz)
  exact (contMDiffAt_iff_contDiffAt.mp ((hf _).comp _ hc)).differentiableAt (by simp)

lemma testPairing_inChart (J : X → E) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (x : X) {z : E} (hz : z ∈ (chartAt E x).target)
    (χ : E → ℝ) (hχ : ∀ w ∈ (chartAt E x).target, χ w = f ((chartAt E x).symm w))
    {v : E} (he : chartD x z v = J ((chartAt E x).symm z)) :
    fderiv ℝ χ z v = testPairing J f ((chartAt E x).symm z) := by
  let c := chartAt E x
  let y := c.symm z
  let b := chartAt E y
  have h₁ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm z :=
    (mdifferentiable_chart x).mdifferentiableAt_symm hz
  have h₂ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) b y :=
    (mdifferentiable_chart y).mdifferentiableAt (mem_chart_source E y)
  have ht : DifferentiableAt ℝ (transition x y) z :=
    mdifferentiableAt_iff_differentiableAt.mp (h₂.comp z h₁)
  have hc : χ =ᶠ[𝓝 z] (f ∘ b.symm) ∘ transition x y := by
    filter_upwards [c.open_target.mem_nhds hz,
      (c.continuousAt_symm hz).eventually (chart_source_mem_nhds E y)] with w hw hw'
    change χ w = f (b.symm (b (c.symm w)))
    rw [b.left_inv hw',hχ _ hw]
  rw [hc.fderiv_eq, fderiv_comp z (test_diff f hf y) ht]
  change fderiv ℝ (f ∘ b.symm) (b y) (chartD x z v) = _
  rw [he]
  rfl

variable [T2Space X] [CompactSpace X] [FiniteDimensional ℝ E] [MeasurableSpace X]

/-- Sum local first-variation formulas over a smooth finite partition.
The derivatives of the partition add to zero pointwise in each preferred chart. -/
theorem sumTestedVariation (ν : Measure X) (J : X → E) (a b : X → ℝ)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ f : X → ℝ,
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f → tsupport f ⊆ U →
      Integrable (fun s => f s * a s) ν ∧ Integrable (fun s => f s * b s) ν ∧
      Integrable (testPairing J f) ν ∧
      (∫ s, f s * a s ∂ν) = -2 * (∫ s, f s * b s ∂ν) - 2 * (∫ s, testPairing J f s ∂ν)) :
    Integrable a ν ∧ Integrable b ν ∧ (∫ s, a s ∂ν) = -2 * (∫ s, b s ∂ν) := by
  choose U hu hl using h
  obtain ⟨ι,B,hB⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ,E)
    (U := U) isClosed_univ (fun x _ => hu x)
  let : Fintype ι := B.fintype
  let ρ := B.toSmoothPartitionOfUnity
  have hρ (x : X) : ∑ i, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have htest (i : ι) := hl (B.c i) (ρ i) (ρ i).contMDiff (hB.toSmoothPartitionOfUnity i)
  have hj : (fun x : X => ∑ i, testPairing J (ρ i) x) = 0 := by
    funext x
    let c := chartAt E x
    let A := fun i => (ρ i) ∘ c.symm
    have he : (fun z => ∑ i, A i z) = (fun _ => (1:ℝ)) :=
      funext fun z => hρ (c.symm z)
    have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (A i) (c x) :=
      fun i _ => test_diff _ (ρ i).contMDiff x
    change ∑ i, fderiv ℝ (A i) (c x) (J x) = 0
    rw [← sum_apply, ← fderiv_fun_sum hd, he]
    simp
  have hsum (v : X → ℝ) : (fun x => ∑ i, ρ i x * v x) = v := by
    funext x
    rw [← Finset.sum_mul, hρ x, one_mul]
  have ha := integrable_finsetSum Finset.univ (fun i _ => (htest i).1)
  have hb := integrable_finsetSum Finset.univ (fun i _ => (htest i).2.1)
  rw [hsum] at ha hb
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (htest i).2.2.2)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => (htest i).1),
    ← integral_finsetSum _ (fun i _ => (htest i).2.1),
    ← integral_finsetSum _ (fun i _ => (htest i).2.2.1),
    hsum, hsum, hj] at eq
  exact ⟨ha,hb,by simpa using eq⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
