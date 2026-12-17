import ComplexFiberBundle.Geometry.HodgeVariation.QuotientComplexBeta

noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



namespace JointReading
variable {k} (τ : JointReading k M₀)
variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {y : Y} {θ : Y ≃ₗ[ℂ] SemiharmonicTangent M₀} {χ : Y → W}
    {F : Coord C.D.dim → Y} {ψ : W → Coord B.D.dim}

omit [T2Space X₀] [CompactSpace X₀] in
theorem from_marked_classes (p : W → FlatClass (LieCharts.ofComplex e L) (CurveFiber f s))
    (hy : F a.val = y) (hf : DifferentiableAt ℂ F a.val)
    (ht : ∀ v, τ.total v = θ (fderiv ℂ F a.val v))
    (hχ : DifferentiableAt ℝ χ y) (hψ : DifferentiableAt ℂ ψ (χ y))
    (hp : ∀ᶠ z in 𝓝 (χ y), ∃ (w : B.D.Pts) (hv : (chartPoint B w).val.1 = s),
      ψ z = w.val ∧ p z = flatValue (L := L) (A := A) ⟨chartPoint B w,hv⟩)
    (hr : ∀ᶠ u in 𝓝 a, ∀ hu : (H (C.c u)).val.val.1 ∈ N.domain,
      p (χ (F u.val)) = markedClass N (H (C.c u)).val hu) :
    τ.Slice F θ y χ ψ := by
  refine ⟨hy,hf,ht,hχ,hψ,?_⟩
  have hc : ContinuousAt (χ ∘ F) a.val := by
    exact (show ContinuousAt χ (F a.val) by rw [hy]; exact hχ.continuousAt).comp hf.continuousAt
  have hp' : ∀ᶠ z in 𝓝 ((χ ∘ F) a.val), ∃ (w : B.D.Pts) (hv : (chartPoint B w).val.1 = s),
      ψ z = w.val ∧ p z = flatValue (L := L) (A := A) ⟨chartPoint B w,hv⟩ := by
    simpa only [Function.comp_apply,hy] using hp
  have hr' := C.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hr
  filter_upwards [k.reads,hc.eventually hp',hr'] with z hz hc₀ hr₀
  obtain ⟨u,w,hu,h₁,h₂,h₃⟩ := hz
  obtain ⟨w',hv,h₄,h₅⟩ := hc₀
  obtain ⟨u',hm,hu'⟩ := hr₀
  have eu : u' = u := Subtype.ext (hu'.trans h₁.symm)
  subst u'
  have hh : markedClass N (H (C.c u)).val hu =
      flatValue (L := L) (A := A) (s := s) ⟨chartPoint B w',hv⟩ := by
    rw [← hm hu,h₁]
    exact h₅
  erw [markedClass_eq] at hh
  have he := flatValue_injective hh
  have ew : w = w' := B.inj (congrArg Subtype.val
    (h₂.symm.trans (congrArg Subtype.val he)))
  subst w'
  exact (congrArg Prod.snd h₃).trans h₄.symm

omit [T2Space X₀] [CompactSpace X₀] in
theorem corrections_of_slice (h : τ.Slice F θ y χ ψ)
    (hi : Function.Injective (fderiv ℂ ψ (χ y)))
    (hc : ∀ w : semiharmonicTriples P,
      fderiv ℝ χ y (θ.symm (tangentClass M₀ w)) = 0 →
        ∃ ζ : Sec J, Correction (oppositeTriple w) ζ) :
    τ.Corrections := by
  intro v hv
  obtain ⟨w,hw⟩ := tangentClass_surjective M₀ (τ.total v)
  have hz : fderiv ℝ χ y (θ.symm (tangentClass M₀ w)) = 0 := by
    apply hi
    rw [hw,← τ.read_velocity h,hv,map_zero]
    rfl
  obtain ⟨ζ,hζ⟩ := hc w hz
  exact ⟨w,ζ,hw,hζ⟩

omit [T2Space X₀] [CompactSpace X₀] in
theorem change_injective (hψ : DifferentiableAt ℂ ψ (χ y))
    (q : Coord B.D.dim → W) (hq : DifferentiableAt ℂ q (ψ (χ y)))
    (hi : q ∘ ψ =ᶠ[𝓝 (χ y)] id) :
    Function.Injective (fderiv ℂ ψ (χ y)) := by
  have hd := (hq.hasFDerivAt.comp (χ y) hψ.hasFDerivAt).congr_of_eventuallyEq hi.symm
  have he := hd.unique (hasFDerivAt_id (χ y) (𝕜 := ℂ))
  have hL : Function.LeftInverse (fderiv ℂ q (ψ (χ y))) (fderiv ℂ ψ (χ y)) :=
    fun v => DFunLike.congr_fun he v
  exact hL.injective

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
