import NonlinearBKNMorphism.Geometry.Correspondence.CompactGerm

/-!
# Generation by complexified one-parameter subgroups of a compact form

A complex basis of the Lie algebra splits into real-form directions and
their imaginary multiples. Products of the corresponding exponentials
give a map with identity differential in logarithmic coordinates.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism GroupAtlas Set Filter
open scoped Topology

variable (G : ReductiveGroup)

private theorem coord_at_one (z : G.Lie) :
    G.coord (G.param 1 z) = G.ambientLaw.exponential z := by
  rw [G.coord_param]
  exact G.ambientLaw.left _

private theorem param_at_zero : G.param 1 0 = 1 :=
  G.coord_injective ((G.coord_at_one 0).trans G.ambientLaw.exp_zero)

/-- The curve definition of real tangency agrees with passage through
the exponential chart at zero. -/
private theorem real_directions (H : Subgroup G.Points)
    (hk : G.CompactRealForm (H : Set G.Points)) (z : G.Lie) :
    ∃ v w : G.Lie, G.Tangent (H : Set G.Points) v.val ∧
      G.Tangent (H : Set G.Points) w.val ∧ z = v + Complex.I • w := by
  let A := G.coord '' (H : Set G.Points)
  have fs : G.ambientLaw.RealSpan A := fun _ hx _ hv => G.compact_tangent_span H hk hx hv
  obtain ⟨c⟩ := G.ambientLaw.exists_log
  have ht := G.ambientLaw.local_span c (image_subset_range _ _) fs
  have h₀ : G.ambientLaw.exponential 0 ∈ A := by
    rw [G.ambientLaw.exp_zero]
    exact ⟨1, H.one_mem, rfl⟩
  have lift (v : G.Lie) (hv : v ∈ TotallyReal.tangent (G.ambientLaw.exponential ⁻¹' A) 0) :
      G.Tangent (H : Set G.Points) v.val := by
    obtain ⟨γ, hγ, hm, hd⟩ := hv
    let δ : ℝ → G.Lie := γ
    have hδ : δ 0 = 0 := hγ
    refine ⟨fun t => G.param 1 (δ t), by simp only [hδ, G.param_at_zero], fun t => ?_, ?_⟩
    · obtain ⟨g, hg, he⟩ := hm t
      change G.param 1 (δ t) ∈ H
      exact G.coord_injective (he.trans (G.coord_at_one (δ t)).symm) ▸ hg
    · simp only [G.coord_at_one]
      have d : HasFDerivAt G.ambientLaw.exponential
          (G.Lie.subtypeL.restrictScalars ℝ) (γ 0) := by
        rw [hγ]
        exact G.ambientLaw.exp_deriv.hasFDerivAt.restrictScalars ℝ
      exact d.comp_hasDerivAt 0 hd
  obtain ⟨v, hv, w, hw, e⟩ := ht.self_of_nhds h₀ z
  exact ⟨v, w, lift v hv, lift w hw, e⟩

/-- A differential realized by a family of points satisfying the property. -/
private def Realized (P : G.Points → Prop) (D : G.Lie →L[ℂ] G.Lie) : Prop :=
  ∃ f : G.Lie → G.Points, f 0 = 1 ∧ (∀ x, P (f x)) ∧
    HasStrictFDerivAt (G.coord ∘ f) (G.Lie.subtypeL.comp D) 0

variable {P : G.Points → Prop}

private theorem realized_add (hm : ∀ g h, P g → P h → P (g * h))
    {D B : G.Lie →L[ℂ] G.Lie} (hd : G.Realized P D) (hb : G.Realized P B) :
    G.Realized P (D + B) := by
  obtain ⟨f, hf, pf, df⟩ := hd
  obtain ⟨g, hg, pg, dg⟩ := hb
  refine ⟨fun x => f x * g x, by simp [hf, hg], fun x => hm _ _ (pf x) (pg x), ?_⟩
  have d := (G.ambientMul.hasStrictFDerivAt.comp 0 df).clm_apply dg
  have e : (G.ambientMul ((G.coord ∘ f) 0)).comp (G.Lie.subtypeL.comp B) +
      (G.ambientMul.comp (G.Lie.subtypeL.comp D)).flip ((G.coord ∘ g) 0) =
      G.Lie.subtypeL.comp (D + B) := by
    apply ContinuousLinearMap.ext
    intro v
    change G.ambientMul (G.coord (f 0)) (B v).val +
      G.ambientMul (D v).val (G.coord (g 0)) = (D v).val + (B v).val
    rw [hf, hg, G.one_ambientMul, G.ambientMul_one, add_comm]
  rw [e] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun x => G.ambientMul_coord _ _)

private theorem realized_line (v : G.Lie) (h : ∀ t : ℂ, P (G.param 1 (t • v)))
    (ℓ : G.Lie →L[ℂ] ℂ) : G.Realized P (ℓ.smulRight v) := by
  refine ⟨fun x => G.param 1 (ℓ x • v), by simp [G.param_at_zero], fun x => h _, ?_⟩
  have hd : HasStrictFDerivAt G.ambientLaw.exponential G.Lie.subtypeL
      (ℓ.smulRight v 0) := by
    rw [map_zero]
    exact G.ambientLaw.exp_deriv
  exact (hd.comp 0 (ℓ.smulRight v).hasStrictFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (G.coord_at_one _).symm)

private theorem realized_id (H : Subgroup G.Points)
    (hk : G.CompactRealForm (H : Set G.Points))
    (hm : ∀ g h, P g → P h → P (g * h))
    (hp : ∀ z : G.Lie, G.Tangent (H : Set G.Points) z.val → ∀ t : ℂ, P (G.param 1 (t • z))) :
    G.Realized P (ContinuousLinearMap.id ℂ G.Lie) := by
  have line (ℓ : G.Lie →L[ℂ] ℂ) (z : G.Lie) : G.Realized P (ℓ.smulRight z) := by
    obtain ⟨v, w, hv, hw, rfl⟩ := G.real_directions H hk z
    have e : ℓ.smulRight (v + Complex.I • w) =
        ℓ.smulRight v + (Complex.I • ℓ).smulRight w := by
      apply ContinuousLinearMap.ext
      intro x
      simp [smul_add, mul_smul, smul_comm (ℓ x) Complex.I]
    rw [e]
    exact G.realized_add hm (G.realized_line v (hp v hv) _) (G.realized_line w (hp w hw) _)
  let b := Module.finBasis ℂ G.Lie
  let ℓ (i) := (b.coord i).toContinuousLinearMap
  let D (i) := (ℓ i).smulRight (b i)
  have hs (s : Finset (Fin (Module.finrank ℂ G.Lie))) : G.Realized P (∑ i ∈ s, D i) := by
    induction s using Finset.induction_on with
    | empty =>
      have h := line 0 0
      simpa using h
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact G.realized_add hm (line _ _) ih
  have e : (∑ i, D i) = ContinuousLinearMap.id ℂ G.Lie := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    exact b.sum_repr v
  rw [← e]
  exact hs _

/-- The logarithm of a family with identity first derivative maps
neighbourhoods of zero onto neighbourhoods of zero. -/
private theorem local_of_realized_id (h : G.Realized P (ContinuousLinearMap.id ℂ G.Lie)) :
    ∀ᶠ z in 𝓝 0, P (G.param 1 z) := by
  obtain ⟨f, hf, pf, df⟩ := h
  obtain ⟨c⟩ := G.ambientLaw.exists_log
  have hd := c.diff.hasStrictFDerivAt (c.diff.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have he : HasStrictFDerivAt c.log (fderiv ℂ c.log G.ambientLaw.e)
      (G.ambientLaw.exponential 0) := by
    rw [G.ambientLaw.exp_zero]
    exact hd
  have he' := (he.comp 0 G.ambientLaw.exp_deriv).congr_of_eventuallyEq
    (show c.log ∘ G.ambientLaw.exponential =ᶠ[𝓝 0] id from c.left)
  have de := he'.hasFDerivAt.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : G.Lie))
  change (fderiv ℂ c.log G.ambientLaw.e).comp G.Lie.subtypeL = ContinuousLinearMap.id ℂ G.Lie at de
  have e : (G.coord ∘ f) 0 = G.ambientLaw.e := by rw [Function.comp_apply, hf]; rfl
  have hlog : HasStrictFDerivAt c.log (fderiv ℂ c.log G.ambientLaw.e) ((G.coord ∘ f) 0) := by
    rw [e]
    exact hd
  have d : HasStrictFDerivAt (c.log ∘ G.coord ∘ f)
      (ContinuousLinearEquiv.refl ℂ G.Lie : G.Lie →L[ℂ] G.Lie) 0 := by
    have dd := hlog.comp 0 df
    rw [ContinuousLinearMap.comp_id] at dd
    rw [de] at dd
    exact dd
  have log₀ : (c.log ∘ G.coord ∘ f) 0 = 0 := by
    rw [Function.comp_apply, e]
    simpa only [G.ambientLaw.exp_zero] using c.left.self_of_nhds
  have eq := d.map_nhds_eq_of_equiv
  rw [log₀] at eq
  have ht : Tendsto (G.coord ∘ f) (𝓝 0) (𝓝 G.ambientLaw.e) := by
    rw [← e]
    exact df.continuousAt
  change Filter.map (c.log ∘ G.coord ∘ f) (𝓝 0) = 𝓝 (0 : G.Lie) at eq
  rw [← eq]
  change ∀ᶠ x in 𝓝 (0 : G.Lie), P (G.param 1 (c.log (G.coord (f x))))
  filter_upwards [ht.eventually c.right] with x hx
  have hg : G.param 1 (c.log (G.coord (f x))) = f x := by
    apply G.coord_injective
    exact (G.coord_at_one (c.log (G.coord (f x)))).trans (hx (mem_range_self (f x)))
  exact (congrArg P hg).mpr (pf x)

/-- Complexified one-parameter groups along real-form velocities
generate a connected complex matrix group. -/
theorem of_real_generators (hc : IsPreconnected (Set.range G.coord))
    (H : Subgroup G.Points) (hk : G.CompactRealForm (H : Set G.Points))
    (P : G.Points → Prop) (hm : ∀ g h, P g → P h → P (g * h))
    (hp : ∀ z : G.Lie, G.Tangent (H : Set G.Points) z.val → ∀ t : ℂ, P (G.param 1 (t • z))) :
    ∀ g, P g :=
  G.of_local_monoid hc P hm (G.local_of_realized_id (G.realized_id H hk hm hp))

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
