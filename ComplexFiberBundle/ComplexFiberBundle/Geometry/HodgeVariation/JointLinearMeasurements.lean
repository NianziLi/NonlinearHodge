import ComplexFiberBundle.Geometry.HodgeVariation.CompletedGaugeRange
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
open CompactJet MeasureTheory
variable (C : Coordinates A H e D) (M : HitchinConnection P D)


open LinearizedHodge SmoothKernel


variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)}
    {k : ℕ} (i : α → ι)

section
variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]

theorem complete_measurement (t : V →ₗ[ℂ] E) : CompleteSpace (Measured t) :=
  (LinearMap.range t).isClosed_topologicalClosure.completeSpace_coe

theorem project_measurement (t : V →ₗ[ℂ] E) :
    ∃ L : E →L[ℂ] Measured t, Function.LeftInverse L (Measured t).subtypeL := by
  let _ := complete_measurement t
  exact ⟨(Measured t).orthogonalProjectionOnto,
    (Measured t).orthogonalProjectionOnto_mem_subspace_eq_self⟩

end

/-- Measurements of the two adjacent regularity levels and the extended
linear operators, all on closed subspaces of their actual disk arrays. -/
structure LinearMeasurements (C : Coordinates A H e D) (M : HitchinConnection P D)
    (p : FixedTensor ν (ℂ × Z) Z) (i : α → ι) (μ : ∀ a, Measure (W a)) (k : ℕ) where
  T : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ (k+1)
  T' : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ (k+2)
  t : MixedForm J →ₗ[ℂ] MixedArray L μ k
  t' : MixedForm J →ₗ[ℂ] MixedArray L μ (k+1)
  low_read : ∀ m b q, FullRows i (T (baseForm m,b,q)) (C.rawRead M m b q)
  high_read : ∀ m b q, FullRows i (T' (baseForm m,b,q)) (C.rawRead M m b q)
  low_mixed : ∀ η, MixedRows i (t η) η
  high_mixed : ∀ η, MixedRows i (t' η) η
  D₀ : Measured T →L[ℂ] Measured t
  K : Measured T' →L[ℂ] Measured t'
  l : Measured T' →L[ℂ] Measured T
  L₀ : FullArray Z μ (k+1) →L[ℂ] Measured T
  proj : Function.LeftInverse L₀ (Measured T).subtypeL
  low : ∀ x, D₀ (measureIn T x) = measureIn t (jointErrorMap P x)
  high : ∀ x, K (measureIn T' x) = measureIn t' (jointErrorMap P x)
  reduce : ∀ x, l (measureIn T' x) = measureIn T x
  onto : Function.Surjective D₀
  onto' : Function.Surjective K
  right : ∃ R : Measured t →L[ℂ] Measured T, Function.RightInverse R D₀ ∧
    ∀ η, ∃ v : Bar J × Hol J, R (measureIn t η) = measureIn T (0,v)
  right' : ∃ R : Measured t' →L[ℂ] Measured T', Function.RightInverse R K ∧
    ∀ η, ∃ v : Bar J × Hol J, R (measureIn t' η) = measureIn T' (0,v)
  orbit : range ((Measured T).subtypeL.comp (Measured (measuredGauge P T)).subtypeL) =
    closure (C.smoothVelocities (P := P) p i μ (k+1))
  dense : ∀ z, D₀ z = 0 → z.val ∈ closure {y | ∃ s : jointCycles P, FullRows i y (C.jointRead M s)}
  lift : ∀ s : semiharmonicTriples P, ∃ x, K x = 0 ∧ FullRows i (l x).val (C.semiRead M s)

variable (hg : ComplexSemisimple H e) {p : FixedTensor ν (ℂ × Z) Z}
    (hn : C.Normal P p) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hf : ∀ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
      ∃ X : fields A, ∀ i z, z ∈ (j.e i).target →
        C.field X.val i z = (V.v i z,C.τ.symm (r.val i z)))

include hg hn hw hf in
theorem linear_measurements [CompactSpace S] [T2Space S]
    [∀ a, CompactSpace (W a)] [∀ a, IsFiniteMeasure (μ a)]
    (hm : ∀ a, DiskArea (μ a))
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0) (k : ℕ) :
    Nonempty (LinearMeasurements C M p i μ k) := by
  obtain ⟨T,hT⟩ := C.rawReading M i hw μ (k+1)
  obtain ⟨T',hT'⟩ := C.rawReading M i hw μ (k+2)
  obtain ⟨t,ht⟩ := mixedReading (J := J) i hw μ k
  obtain ⟨t',ht'⟩ := mixedReading (J := J) i hw μ (k+1)
  obtain ⟨D₀,R,hD,hR,hi⟩ := C.joint_sobolev M i hm hw hc T t hT ht h
  obtain ⟨K,R',hK,hR',hi'⟩ := C.joint_sobolev M i hm hw hc T' t' hT' ht' h
  obtain ⟨l,hl⟩ := C.drop_measurement M i hT hT'
  obtain ⟨L₀,hm'⟩ := project_measurement T
  exact ⟨⟨T,T',t,t',hT,hT',ht,ht',D₀,K,l,L₀,hm',hD,hK,hl,hi.surjective,hi'.surjective,
    ⟨R,hi,fun η => ⟨_,hR η⟩⟩,⟨R',hi',fun η => ⟨_,hR' η⟩⟩,
    C.completed_velocity_image M i hT hg hn hw hf,
    C.smooth_kernel_density M i hT h D₀ R hD hR,
    C.smooth_high_lift M i hT K l hK hl⟩⟩

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
