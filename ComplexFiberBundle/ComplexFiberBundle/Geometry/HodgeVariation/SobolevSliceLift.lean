import ComplexFiberBundle.Geometry.HodgeVariation.SobolevSliceAtlas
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

omit [FiniteDimensional ℝ E] [T2Space S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [SecondCountableTopology P]
    [IsTopologicalGroup G] [CompleteSpace F] in
/-- In a centered quotient chart the actual classifying family lifts
locally to slice parameters with complex derivative at the center.
The input includes no differentiability of the classifying map. -/
theorem SliceModel.lift (M : SliceModel C φ (fixedTensorAt R θ b) q)
    (h : HolomorphicPair A' V U K' R θ) (hb : b ∈ U) (hn : Normal C R θ b φ)
    {w : Base m → Joint F A c H e}
    (hw : ∀ t ∈ U, Presents A' (w t) (fixedTensorAt R θ t)) :
    ∃ z : Base m → Fin M.product.d → ℂ,
      z b = 0 ∧ DifferentiableAt ℂ z b ∧ ∀ᶠ t in 𝓝 b, M.product.label (z t) = w t := by
  let α' := Fin M.k × Component Z
  let W := fun a : α' => M.W a.1
  let μ := fun a : α' => M.μ a.1
  let i := fun a : α' => M.i a.1
  let l := fun a : α' => projection Z a.2
  let _ : ∀ a, CompactSpace (W a) := fun a => M.compact a.1
  let _ : ∀ a, IsFiniteMeasure (μ a) := fun a => M.finite a.1
  have hm : ∀ a, W a ⊆ (j.e (i a)).target := fun a => M.domain a.1
  obtain ⟨Y,hy,he,_,hd⟩ := sobolev_orbit C h hb hn (W := W) i hm l μ M.n
  have hrot := orbitRows_rotate C h hb hn (W := W) i hm l μ M.n
  apply M.product.lifted_derivative hrot he.self_of_nhds.2.1 hy
  · intro v
    refine ⟨⟨orbitField K' b v,induced h hb v⟩,?_⟩
    rw [fixedOrbit_eq h hb]
    exact hd v
  · have hu : ∀ᶠ t in 𝓝 b, ∀ a, ∀ z ∈ M.W a, UnitDomain C R b (M.i a) t z := by
      apply eventually_all.mpr
      intro a
      obtain ⟨V,hb',ho,_,hu⟩ := uniform_unit C h hb (M.i a)
        (isCompact_iff_compactSpace.mpr (M.compact a)) (M.domain a)
      exact (ho.eventually_mem hb').mono fun t ht => hu t ht
    filter_upwards [he,hu] with t ht ht'
    exact ⟨_,hw t ht.1,ht',ht.2.2.1⟩

end
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
