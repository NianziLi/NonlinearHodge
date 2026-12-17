import ComplexFiberBundle.Geometry.HodgeVariation.CharacterSectionScalar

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

namespace ReductionFrames

variable [FiniteDimensional ℂ Z] [ChartedSpace ℂ X]
  (V : ReductionFrames A j J L R)

/-- The section order computed on a holomorphic line bundle is the
order of the corresponding inverse-character-equivariant scalar in
every chart of the reduction. -/
theorem character_divisor (pr : Principal A D H) (h : ComplexSemisimple H e)
    (ca : ∀ x, ∃ k, chartAt ℂ x = j.e k) (hV : V.Holomorphic H)
    {n : X → ℤ} {f : X → X → ℂ} (hf : (V.line pr h ca hV).Section n f) :
    CharacterDivisor A j.e J L R (h.determinantCharacter L) n
      (V.sectionScalar (h.determinantCharacter L) f) := by
  let χ := h.determinantCharacter L
  refine ⟨V.sectionScalar_equivariant pr χ f hf.1,?_⟩
  intro k z hz
  let x := (j.e k).symm z
  obtain ⟨i,hi⟩ := ca x
  have hx : x ∈ (j.e i).source := by rw [← hi]; exact mem_chart_source _ _
  have ha : AnalyticAt ℂ (chartAt ℂ x ∘ (j.e k).symm) z := by
    rw [hi]
    exact read_chart_order k i hz hx
  have hb : AnalyticAt ℂ (j.e k ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    rw [hi]
    apply read_chart_order i k ((j.e i).map_source hx)
    rw [(j.e i).left_inv hx]
    exact (j.e k).map_target hz
  obtain ⟨b,hd,hb₀,he⟩ := hf.otherChart x (j.e k) z hz (V.mem x) ha hb
  let W := (j.e k).target ∩ (j.e k).symm ⁻¹' V.U x
  have hw : W ∈ 𝓝 z := inter_mem ((j.e k).open_target.mem_nhds hz)
    ((j.e k).continuousAt_symm hz ((V.op x).mem_nhds (V.mem x)))
  have hn := hd.continuousAt.eventually_ne hb₀
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp
    ((show ∀ᶠ w in 𝓝 z, w ∈ W from hw).and
      (hd.eventually_analyticAt.and (hn.and he)))
  have prop (w : ℂ) (h : w ∈ U) : w ∈ W ∧ AnalyticAt ℂ b w ∧ b w ≠ 0 ∧
      (w ≠ z ∨ n x = 0 → f x ((j.e k).symm w) = (w-z) ^ n x * b w) := hU h
  refine ⟨U,V.σ x ∘ (j.e k).symm,b,ho,hu,
    (V.sec x k).mono (fun w hw => (prop w hw).1),fun w hw =>
      (prop w hw).2.1.differentiableAt.differentiableWithinAt,
    fun w hw => (prop w hw).2.2.1,?_⟩
  intro w hw hne
  have e₁ := V.sectionScalar_apply pr χ f hf.1 x ((j.e k).symm w) (prop w hw).1.2 1
  rw [Subgroup.coe_one,pr.unit,map_one,Units.val_one,inv_one,one_mul] at e₁
  exact e₁.trans ((prop w hw).2.2.2 hne)

end ReductionFrames

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
