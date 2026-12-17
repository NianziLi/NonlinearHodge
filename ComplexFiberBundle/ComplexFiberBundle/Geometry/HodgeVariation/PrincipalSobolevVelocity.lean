import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalCoefficientVelocity

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
open TensorJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}
    {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}

variable {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]

/-- The full finite array of derivatives in fixed holomorphic principal
frames has a real Fréchet derivative in the local Sobolev norm of every
order. Every row of the resulting vector is identified almost everywhere. -/
theorem sobolev_velocity (C : Coordinates A H e D) (h : HolomorphicPair A F U K R θ)
    (i : α → ι) (w : ∀ a, W a ⊆ (j.e (i a)).target)
    (u : α → ℂ × Z) (l : α → ((ℂ × Z) × Z →L[ℝ] ℂ))
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ Y : (Fin m → ℂ) → PiLp 2 (fun a => PiLp 2 (fun _ : Index n => Lp ℂ 2 (μ a))),
      ∀ t ∈ U, DifferentiableAt ℝ Y t ∧
        (∀ a r, ∀ᵐ z : W a ∂(μ a), Y t a r z = spatial (dirs r)
          (fun x => l a (R (C.idx (i a)) (t,axis H e x) (u a),
            θ (C.idx (i a)) (t,axis H e x) (u a))) z.val) ∧
        ∀ v a r, ∀ᵐ z : W a ∂(μ a), fderiv ℝ Y t v a r z = spatial (dirs r)
          (fun x => l a (variation (R (C.idx (i a))) t v (axis H e x) (u a),
            variation (θ (C.idx (i a))) t v (axis H e x) (u a))) z.val := by
  have hs (a : α) (z : ℂ) (hz : z ∈ W a) : ∀ᶠ x in 𝓝 z,
      ContDiffAt ℝ ∞ (axis H e) x ∧ axis H e x ∈ (A.c (C.idx (i a))).target := by
    filter_upwards [(j.e (i a)).open_target.eventually_mem (w a hz)] with x hx
    exact ⟨contDiffAt_id.prodMk contDiffAt_const,C.mem (i a) x hx⟩
  choose y hy using fun a => single_chart h (u a) (l a) (μ a) n (hs a)
  let Y := fun t => WithLp.toLp 2 (fun a => y a t)
  refine ⟨Y,fun t ht => ?_⟩
  have hd : DifferentiableAt ℝ Y t :=
    (differentiableAt_piLp 2).mpr fun a => (hy a t ht).1
  refine ⟨hd,fun a => (hy a t ht).2.1,?_⟩
  intro v a r
  have ha := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y t) a).comp t hd.hasFDerivAt
  have he : fderiv ℝ Y t v a = fderiv ℝ (y a) t v :=
    DFunLike.congr_fun (ha.unique (hy a t ht).1.hasFDerivAt) v
  rw [he]
  exact (hy a t ht).2.2 v r

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
