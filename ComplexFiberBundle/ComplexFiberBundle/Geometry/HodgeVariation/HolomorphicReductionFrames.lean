import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicDeterminantCharacter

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


omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem ReductionSection.mono {d : OpenPartialHomeomorph X ℂ} {V W : Set ℂ} {s : ℂ → P}
    (h : ReductionSection A d J L R V s) (hw : W ⊆ V) :
    ReductionSection A d J L R W s :=
  ⟨hw.trans h.1,h.2.1.mono hw,fun z hz => h.2.2.1 z (hw hz),fun z hz => h.2.2.2 z (hw hz)⟩

omit [IsTopologicalGroup G] [TopologicalSpace G] in
/-- Read a holomorphic reduction section in any overlapping chart. -/
theorem ReductionSection.rechart {i : κ} {V : Set ℂ} {s : ℂ → P}
    (h : ReductionSection A (j.e i) J L R V s) (k : κ) :
    ReductionSection A (j.e k) J L R
      ((j.e k).target ∩ (j.e k).symm ⁻¹' ((j.e i).source ∩ (j.e i) ⁻¹' V))
      ((s ∘ j.e i) ∘ (j.e k).symm) := by
  let f := (j.e i) ∘ (j.e k).symm
  refine ⟨inter_subset_left,h.2.1.comp
    ((j.e i).continuousOn.comp ((j.e k).continuousOn_symm.mono inter_subset_left)
      (fun _ hw => hw.2.1)) (fun _ hw => hw.2.2),?_,?_⟩
  · intro z hz p
    have hp := h.2.2.1 (f z) hz.2.2 p
    rw [show (j.e i).symm (f z) = (j.e k).symm z from (j.e i).left_inv hz.2.1] at hp
    exact hp
  · intro z hz l hl
    have hf := j.compatible k i _ ((j.e k).map_target hz.1) hz.2.1
    rw [(j.e k).right_inv hz.1] at hf
    change DifferentiableAt ℂ f z at hf
    obtain ⟨hd,he⟩ := h.2.2.2 (f z) hz.2.2 l hl
    refine ⟨hd.comp z (hf.restrictScalars ℝ),?_⟩
    intro v
    have hI : fderiv ℝ f z (Complex.I * v) = Complex.I * fderiv ℝ f z v := by
      rw [hf.fderiv_restrictScalars ℝ]
      exact map_smul (fderiv ℂ f z) Complex.I v
    let t := A.c l ∘ s
    change fderiv ℝ (t ∘ f) z (Complex.I * v) = J l _ (fderiv ℝ (t ∘ f) z v)
    rw [fderiv_comp z hd (hf.restrictScalars ℝ),ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,hI]
    exact he _

/-- Local holomorphic sections of the reduced principal bundle. -/
structure ReductionFrames (A : Atlas P E X G ι) (j : CurveAtlas X κ)
    (J : ι → E → E →L[ℝ] E) (L : Subgroup G) (R : Set P) where
  U : X → Set X
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  σ : X → X → P
  sec : ∀ i k, ReductionSection A (j.e k) J L R
    ((j.e k).target ∩ (j.e k).symm ⁻¹' U i) (σ i ∘ (j.e k).symm)

omit [IsTopologicalGroup G] in
theorem InvariantReduction.frames {Φ : ι → E → E →L[ℝ] Z}
    (h : InvariantReduction A j.e H e J Φ L R) :
    Nonempty (ReductionFrames A j J L R) := by
  choose c hc using j.cover
  choose V s hv using fun x => h.1 (c x) (j.e (c x) x) ((j.e (c x)).map_source (hc x))
  exact ⟨⟨fun x => (j.e (c x)).source ∩ (j.e (c x)) ⁻¹' V x,
    fun x => (j.e (c x)).continuousOn.isOpen_inter_preimage (j.e (c x)).open_source (hv x).1,
    fun x => ⟨hc x,(hv x).2.1⟩,fun x => s x ∘ (j.e (c x)),
    fun x k => (hv x).2.2.rechart (j := j) (i := c x) k⟩⟩


end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
