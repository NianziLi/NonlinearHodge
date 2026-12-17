import ComplexFiberBundle.Geometry.HodgeVariation.InvariantGerm
import ComplexFiberBundle.Geometry.HodgeVariation.JointRealHolomorphic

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

variable {q : T.Pts → Joint F A c H e}
    {t₀ : T.Pts} {fr : Marked.Frames T (fun _ => P) α Z}
    {v : ∀ t : T.Pts, Subtype (stablePair A (c (q t).1) H e F)}

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P] in
theorem present_product
    {ν : Type*} {A' : Atlas P (ℂ × Z) S G ν}
    {J : ι → Coord T.dim × E → E →L[ℝ] E}
    {Φ : ι → Coord T.dim × E → E →L[ℝ] Z}
    {w : Coord T.dim → FixedTensor ν (ℂ × Z) Z}
    (X : FrameSelection T (fun _ => A) D H (fun t => c (q t).1) fr t₀)
    (hv : ∀ t, Quot.mk _ (v t) = (q t).2.val)
    (hi : X.Identifies J Φ (fun t => (v t).val))
    (ht : ∀ z ∈ X.Y.U, FrameAtlas.Carries A A' (fixedTensorAt J Φ z) (w z)) :
    ∀ z ∈ X.Y.U, Presents A' (q (ret t₀ z)) (w z) := by
  rintro _ ⟨t,hu,rfl⟩
  rw [ret_val]
  let g := X.Y.R.f t hu
  have he : transportsTensor A (fixedTensorAt J Φ t.val) (v t).val g := by
    intro i j x hx hj s
    have hx' := (X.Y.R.smooth t hu).1 _ i j ((A.c i).map_target hx) hj
    rw [(A.c i).right_inv hx] at hx'
    have hk := (hi t hu i j x hx hj).2
    exact ⟨hx',fun u => ⟨(hk u).1,(hk u).2.symm⟩⟩
  exact ⟨v t,_,hv t,⟨g,X.Y.R.proj t hu,X.Y.R.equivariant t hu,he,
    inverse_transport he (X.Y.R.smooth t hu).2⟩,ht _ ⟨t,hu,rfl⟩⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P] in
theorem present_center
    {ν : Type*} {A' : Atlas P (ℂ × Z) S G ν}
    {J : ι → Coord T.dim × E → E →L[ℝ] E}
    {Φ : ι → Coord T.dim × E → E →L[ℝ] Z}
    {w : Coord T.dim → FixedTensor ν (ℂ × Z) Z}
    (X : FrameSelection T (fun _ => A) D H (fun t => c (q t).1) fr t₀)
    (hi : X.Identifies J Φ (fun t => (v t).val))
    (ht : ∀ z ∈ X.Y.U, FrameAtlas.Carries A A' (fixedTensorAt J Φ z) (w z)) :
    FrameAtlas.Carries A A' (v t₀).val (w t₀.val) := by
  intro p i a hp ha T' y
  obtain ⟨hj',hφ'⟩ := ht _ X.Y.center_mem p i a hp ha y
  obtain ⟨h₁,h₂⟩ := X.center_eq hi i _ ((A.c i).map_source hp) y
  rw [← h₁,← h₂]
  exact ⟨hj',hφ'⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
