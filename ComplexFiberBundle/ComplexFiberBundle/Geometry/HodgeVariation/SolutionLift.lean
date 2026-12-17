import ComplexFiberBundle.Geometry.HodgeVariation.SobolevSliceLift
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart Exponential Exponential.UnitSection CompactJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]

section
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
variable {ν δ : Type*} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {j : CurveAtlas S δ} {J : AdjointFrames j L}
    {K : PrincipalJet J}
    {A' : Atlas P (ℂ × Z) S G ν}

variable {q : Joint F A c H e} {m : ℕ} {b : Base m}
    {U : Set (Base m)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K' : ν → Base m × (ℂ × Z) → Base m →L[ℝ] (ℂ × Z)}
    {R : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → Base m × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    {C : Coordinates A' H e K} {φ : δ → ℂ → Z}

variable {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T₀ : Type*} [Zero T₀] {f : W → T₀}

omit [FiniteDimensional ℝ E] [T2Space S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [SecondCountableTopology P]
    [IsTopologicalGroup G] [CompleteSpace F] in
/-- For actual classifying representatives the labels of a high
slice supply a lift in the high solution space. Its central differential
factors through the prescribed smooth slice directions. -/
theorem SliceModel.solution_lift (M : SliceModel C φ (fixedTensorAt R θ b) q)
    (h : HolomorphicPair A' V U K' R θ) (hb : b ∈ U) (hn : Normal C R θ b φ)
    {w : Base m → Joint F A c H e}
    (hw : ∀ t ∈ U, Presents A' (w t) (fixedTensorAt R θ t))
    {s : (Fin d → ℂ) → W} (hso : s 0 = 0)
    {D₀ : (Fin d → ℂ) →L[ℂ] W} (ds : HasFDerivAt s D₀ 0)
    (hsol : ∀ᶠ y in 𝓝 0, f (s y) = 0)
    {π : W → Joint F A c H e}
    (l : (Fin M.product.d → ℂ) ≃L[ℂ] (Fin d → ℂ))
    (hπ : ∀ y, M.product.label y = π (s (l y))) :
    ∃ (v : Base m → W) (dv : Base m →L[ℂ] (Fin d → ℂ)),
      v b = 0 ∧ HasFDerivAt v (D₀.comp dv) b ∧
      ∀ᶠ t in 𝓝 b, f (v t) = 0 ∧ π (v t) = w t := by
  obtain ⟨z,hz,hd,he⟩ := M.lift h hb hn hw
  let g := l ∘ z
  have hg : g b = 0 := by simp [g,hz]
  have dg : DifferentiableAt ℂ g b :=
    l.toContinuousLinearMap.differentiableAt.comp b hd
  have ds' : HasFDerivAt s D₀ (g b) := by rw [hg]; exact ds
  have ht : Tendsto g (𝓝 b) (𝓝 0) := by simpa only [ContinuousAt,hg] using dg.continuousAt
  refine ⟨s ∘ g,fderiv ℂ g b,by simp [hg,hso],ds'.comp b dg.hasFDerivAt,?_⟩
  filter_upwards [ht.eventually hsol,he] with t ht he
  exact ⟨ht,(hπ (z t)).symm.trans he⟩

end
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
