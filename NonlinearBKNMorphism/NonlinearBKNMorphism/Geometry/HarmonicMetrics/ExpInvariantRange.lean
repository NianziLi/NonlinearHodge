import NonlinearBKNMorphism.Geometry.HarmonicMetrics.TranslatedComplexAtlas

noncomputable section
open Set Filter NormedSpace TopologicalSpace
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
    {G : Type*} [Group G] (i : G →* A)

/-- In the tangent projection chart, the exponential has derivative the
identity at zero. Its local inverse parametrizes a full identity neighborhood. -/
theorem eventually_is_exp [TopologicalSpace G] (hi : Topology.IsEmbedding i)
    (hc : HolomorphicallyClosed i) :
    ∀ᶠ g in 𝓝 (1 : G), ∃ x : matrixTangent i, i g = exp x.val := by
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  let _ : CompleteSpace (matrixTangent i) := FiniteDimensional.completeSpace ℂ _
  obtain ⟨c,P,h1,h0,hP,hcP,_⟩ := identityChart i hi hc
  let S := (matrixTangent i).subtypeL
  let F : matrixTangent i → matrixTangent i := fun x => P (exp (S x) - 1)
  have hF : F 0 = 0 := by simp [F]
  have ce : ContDiff ℂ ω (exp : A → A) := contDiff_iff_contDiffAt.mpr
    fun x => (exp_analytic (𝕂 := ℂ) x).contDiffAt
  have cf : ContDiffAt ℂ ω F 0 :=
    (P.contDiff.comp ((ce.comp S.contDiff).sub contDiff_const)).contDiffAt
  have d : HasFDerivAt F
      ((ContinuousLinearEquiv.refl ℂ (matrixTangent i)) :
        matrixTangent i →L[ℂ] matrixTangent i) 0 := by
    have dx : HasFDerivAt (exp : A → A) (1 : A →L[ℂ] A) (S 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    have dp : P.comp ((1 : A →L[ℂ] A).comp S) =
        ((ContinuousLinearEquiv.refl ℂ (matrixTangent i)) :
        matrixTangent i →L[ℂ] matrixTangent i) := ContinuousLinearMap.ext hP
    rw [← dp]
    exact P.hasFDerivAt.comp 0 ((dx.comp 0 S.hasFDerivAt).sub_const 1)
  let b := cf.toOpenPartialHomeomorph F d (by simp)
  have hb : 0 ∈ b.target := hF ▸ cf.image_mem_toOpenPartialHomeomorph_target d (by simp)
  have hb0 : b.symm 0 = 0 := by
    have h : b.symm (F 0) = 0 :=
      b.left_inv (cf.mem_toOpenPartialHomeomorph_source d (by simp))
    rwa [hF] at h
  choose E hE using fun x : matrixTangent i => exp_mem i hc x.property
  have hE0 : E 0 = 1 := hi.injective (by rw [hE, map_one]; exact exp_zero)
  have cE : Continuous E := by
    apply hi.isInducing.continuous_iff.mpr
    have eq : i ∘ E = fun x => exp (S x) := funext hE
    rw [eq]
    exact ce.continuous.comp S.continuous
  have tc : Tendsto c (𝓝 1) (𝓝 0) := h0 ▸ (c.continuousAt h1).tendsto
  have tb : Tendsto b.symm (𝓝 0) (𝓝 0) := by
    simpa only [hb0] using (b.symm.continuousAt hb).tendsto
  have te : Tendsto E (𝓝 0) (𝓝 1) := hE0 ▸ (cE.tendsto 0)
  have tn : ∀ᶠ g in 𝓝 1, E (b.symm (c g)) ∈ c.source :=
    (te.comp (tb.comp tc)).eventually (c.open_source.eventually_mem h1)
  filter_upwards [c.open_source.eventually_mem h1, tc.eventually (b.open_target.eventually_mem hb),
    tn] with g hg hbg he
  refine ⟨b.symm (c g), ?_⟩
  have eq : E (b.symm (c g)) = g := by
    apply c.injOn he hg
    rw [hcP (E _), hE]
    exact b.right_inv hbg
  exact (congrArg i eq.symm).trans (hE _)

/-- A function constant under right multiplication by exponentials has
countable range. This requires no topology or regularity on its codomain. -/
theorem countable_range_of_exp_invariant {Y : Type*}
    (hi : Function.Injective i) (hc : HolomorphicallyClosed i) (f : G → Y)
    (hf : ∀ (g k : G) (x : matrixTangent i), i k = exp x.val → f (g * k) = f g) :
    (Set.range f).Countable := by
  let : TopologicalSpace G := TopologicalSpace.induced i inferInstance
  have he : Topology.IsEmbedding i := ⟨⟨rfl⟩,hi⟩
  let e := (Module.finBasis ℂ A).equivFun.toContinuousLinearEquiv
  have : SecondCountableTopology A := e.toHomeomorph.isEmbedding.secondCountableTopology
  have : SecondCountableTopology G := he.secondCountableTopology
  have hd : (Set.range f).PairwiseDisjoint (fun y => f ⁻¹' {y}) := by
    intro y _ z _ hyz
    exact Set.disjoint_left.mpr (fun _ h k => hyz (Eq.trans (Eq.symm h) k))
  apply hd.countable_of_nonempty_interior
  rintro _ ⟨g,rfl⟩
  refine ⟨g, mem_interior_iff_mem_nhds.mpr ?_⟩
  have c : Continuous (fun h => g⁻¹ * h) := by
    apply he.isInducing.continuous_iff.mpr
    simp only [Function.comp_def, map_mul]
    exact continuous_const.mul he.continuous
  have t : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using c.tendsto g
  filter_upwards [t.eventually (eventually_is_exp i he hc)] with h hh
  obtain ⟨x,hx⟩ := hh
  change f h = f g
  simpa only [mul_inv_cancel_left] using hf g (g⁻¹ * h) x hx

end ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas
