import ComplexFiberBundle.Geometry.HodgeVariation.MixedJetBound

noncomputable section
open LieAlgebra Filter Set MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open OrbitDefect.CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L}

omit [FiniteDimensional ℂ L] in
/-- Read a single scalar derivative in a compact chart set with its given
finite measure. The target value is the L² class of the continuous reading. -/
private theorem mixedRow {V : Set ℂ} [CompactSpace V] (i : ι)
    (hw : V ⊆ (j.e i).target) (l : L →ₗ[ℂ] ℂ)
    (d : List ℂ) (μ : Measure V) [IsFiniteMeasure μ] :
    ∃ R : MixedForm J →ₗ[ℂ] Lp ℂ 2 μ, ∀ η,
      ∀ᵐ z : V ∂μ, R η z = spatial d (fun w => l (η.val i w)) z.val := by
  let a := fun (η : MixedForm J) (w : ℂ) => l (η.val i w)
  have ha (η : MixedForm J) (w : ℂ) (h : w ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (a η) w := η.property.2.1 i w h l
  have hd (η : MixedForm J) (z : V) :
      ∀ᶠ w in 𝓝 z.val, ContDiffAt ℝ ∞ (a η) w :=
    ((j.e i).open_target.eventually_mem (hw z.property)).mono (ha η)
  let R (η : MixedForm J) : ContinuousMap V ℂ :=
    ⟨fun z => spatial d (a η) z.val, continuous_iff_continuousAt.mpr fun z =>
      (spatial_smooth (ha η _ (hw z.property)) d).continuousAt.comp
        continuous_subtype_val.continuousAt⟩
  have hdef (η ξ : MixedForm J) (c : ℂ) : R (c • η - ξ) = c • R η - R ξ := by
    ext z
    have he : a (c • η - ξ) =ᶠ[𝓝 z.val] fun w => c • a η w - a ξ w := by
      apply Eventually.of_forall
      intro w
      change l (c • η.val i w - ξ.val i w) = c • l (η.val i w) - l (ξ.val i w)
      rw [map_sub,map_smul]
    exact (spatial_congr he d).trans (spatial_defect (hd η z) (hd ξ z) d c)
  have h0 : R 0 = 0 := by simpa using hdef 0 0 1
  have hsub (η ξ : MixedForm J) : R (η - ξ) = R η - R ξ := by
    simpa using hdef η ξ 1
  let T : MixedForm J →ₗ[ℂ] ContinuousMap V ℂ :=
    { toFun := R
      map_add' := by
        intro η ξ
        exact sub_eq_iff_eq_add.mp (by rw [← hsub,add_sub_cancel_right])
      map_smul' := by
        intro c η
        simpa [h0] using hdef η 0 c }
  exact ⟨(ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp T,
    fun η => ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (R η)⟩

/-- A single complex linear map reads all adjoint coordinates and all ordered
spatial derivatives up to order k in a finite family of compact windows. -/
theorem mixedReading {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (k : ℕ) :
    ∃ t : MixedForm J →ₗ[ℂ] MixedArray L μ k, ∀ η, MixedRows i (t η) η := by
  choose R hR using fun (a : α × Fin (Module.finrank ℂ L)) (r : Index k) =>
    mixedRow (J := J) (i a.1) (hw a.1) ((Module.finBasis ℂ L).coord a.2) (dirs r) (μ a.1)
  refine ⟨{ toFun := fun η => WithLp.toLp 2 (fun a => WithLp.toLp 2 (fun r => R a r η))
            map_add' := ?_
            map_smul' := ?_ },fun η a r => hR a r η⟩
  · intro η ξ
    ext1 a
    ext1 r
    exact map_add (R a r) η ξ
  · intro c η
    ext1 a
    ext1 r
    exact map_smul (R a r) c η

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
