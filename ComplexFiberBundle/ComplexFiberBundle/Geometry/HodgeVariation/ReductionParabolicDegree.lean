import ComplexFiberBundle.Geometry.HodgeVariation.ReductionCharacterDivisor
import ComplexFiberBundle.Geometry.HodgeVariation.MeromorphicLineSection
import ComplexFiberBundle.Geometry.HodgeVariation.SectionDegree

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {P E X κ ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {j : CurveAtlas X κ} {D : Charts X (Fin 2 → ℝ) κ₀}
  {J : ι → E → E →L[ℝ] E} {L : Subgroup G} {R : Set P}


open ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

namespace ReductionFrames

variable [FiniteDimensional ℂ Z] [ChartedSpace ℂ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] (V : ReductionFrames A j J L R)

/-- The determinant character of the reduction has a degree in the
meromorphic-section convention. A log metric with nonnegative mixed
derivative forces nonpositive degree, with equality only for a metric
whose log has zero mixed derivative throughout the curve. -/
theorem parabolic_degree (pr : Principal A D H) (h : ComplexSemisimple H e)
    (ca : ∀ x, ∃ k, chartAt ℂ x = j.e k) (hV : V.Holomorphic H) :
    ∃ d : ℤ, HasParabolicDegree A j.e H e J L R d ∧
      ∀ b : X → X → ℝ,
        (∀ i x, x ∈ V.U i → ContDiffAt ℝ ∞ (b i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) →
        (∀ i k x, x ∈ V.U i → x ∈ V.U k →
          b k x = b i x + Real.log (‖(h.determinantCharacter L (V.change i k x) : ℂ)‖ ^ 2)) →
        (∀ i x, x ∈ V.U i → 0 ≤ (lap (b i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).re) →
        d ≤ 0 ∧ (d = 0 → ∀ i x, x ∈ V.U i →
          (lap (b i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).re = 0) := by
  have hX : ComplexAtlas X := by
    intro i k x hi hk
    obtain ⟨a,ha⟩ := ca i
    obtain ⟨b,hb⟩ := ca k
    rw [ha] at hi
    rw [hb] at hk
    rw [ha,hb]
    apply read_chart_order a b ((j.e a).map_source hi)
    rwa [(j.e a).left_inv hi]
  let B := V.line pr h ca hV
  obtain ⟨n,f,hn,hf⟩ := B.meromorphic hX
  let K := hn.toFinset
  let d := ∑ x ∈ K, n x
  have hm (x : X) (hx : n x ≠ 0) : x ∈ K := hn.mem_toFinset.mpr hx
  have ht : DivisorTotal n d := ⟨K,hm,rfl⟩
  refine ⟨d,⟨_,h.determinantCharacter_spec L,n,_,ht,
    V.character_divisor pr h ca hV hf⟩,?_⟩
  intro b hs hc hk
  obtain ⟨d',⟨K',hm',hd'⟩,hle,hzero⟩ := section_degree B hX b hs hc hf hk
  have he : d = d' := by
    rw [← hd']
    change (∑ x ∈ K, n x) = _
    classical
    calc
      _ = ∑ x ∈ K ∪ K', n x := Finset.sum_subset Finset.subset_union_left
        (fun x _ hx => not_ne_iff.mp (mt (hm x) hx))
      _ = _ := (Finset.sum_subset Finset.subset_union_right
        (fun x _ hx => not_ne_iff.mp (mt (hm' x) hx))).symm
  rw [he]
  exact ⟨hle,hzero⟩

end ReductionFrames

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
