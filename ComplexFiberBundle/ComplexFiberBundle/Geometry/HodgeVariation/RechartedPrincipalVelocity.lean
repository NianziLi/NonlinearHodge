import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalPrincipalAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFamilyVariation
import ComplexFiberBundle.Geometry.HodgeVariation.RechartPrincipalLaw

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open FramedJet
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable
    [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)

open TensorJet

variable [CompleteSpace F] [CompactSpace S] [T2Space P]
    (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    {m : ℕ} {Ω : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    (R : Raw.Coordinates A Ω (ℂ × Z) Z)

/-- The value of the tangent map on each velocity is given in the
principal frame deformation quotient of precisely the chosen central
pair. The carried tensors are compared for every parameter in the
domain of the smooth product. -/
def JointVariation (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u) (hj : CurveCompatible j D)
    (R : Raw.Coordinates A Ω (ℂ × Z) Z) (b : Fin m → ℂ) : Prop :=
  letI := hc.chartRing
  letI := hc.chartAlgebra
  let h := U.compatible pr hc hu hj
  let B := U.frameAtlas pr h
  let C := U.jetCoordinates pr h hc
  ∃ Y : Raw.Coordinates B Ω (ℂ × Z) Z,
    Raw.PrincipalLaw Y H e ∧
    (∀ t ∈ Ω, FrameAtlas.Carries A B (fixedTensorAt R.J R.Φ t) (fixedTensorAt Y.J Y.Φ t)) ∧
    ∀ r : CompactReduction (U.asAdjoint pr hc),
      let P₀ : HiggsData (U.asAdjoint pr hc) := ⟨U.asHiggs pr hc hu,r⟩
      C.Normal P₀ (fixedTensorAt Y.J Y.Φ b) ∧
      ∀ N : HitchinConnection P₀ (U.asJet pr hc),
        ∃ d : (Fin m → ℂ) →ₗ[ℂ] JointTangent P₀, ∀ v,
          (∃ a : FrameDeformation P₀ (U.asJet pr hc), C.Reads P₀ (speed B Y.J Y.Φ b v) a) ∧
          ∀ (w : Values B Z) (a : FrameDeformation P₀ (U.asJet pr hc)), C.Reads P₀ w a →
            w - speed B Y.J Y.Φ b v ∈ LinearMap.range (fixedOrbit B (fixedTensorAt Y.J Y.Φ b)) →
            tangentCoordinates N (jetClass N a) = d v

theorem recharted_variation (hl : Raw.PrincipalLaw R H e) (hb : b ∈ Ω)
    (he : ∀ i x, x ∈ (A.c i).target → ∀ y,
      R.J i (b,x) y = u.J i x y ∧ R.Φ i (b,x) y = u.Φ i x y) :
    U.JointVariation pr hc hu hj R b := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let h := U.compatible pr hc hu hj
  let B := U.frameAtlas pr h
  let C := U.jetCoordinates pr h hc
  obtain ⟨_,ha,hp,hs,ht,_,hf,hn⟩ := U.canonical pr hc hu hj
  obtain ⟨Y,hY,hT⟩ := R.rechart_principal hl B hs ht ha pr hc
  have hy : FrameAtlas.Carries A B u (fixedTensorAt Y.J Y.Φ b) := by
    intro p i a hi hq T v
    obtain ⟨_,hj',hφ'⟩ := hT b hb p i a hi hq
    obtain ⟨h₁,h₂⟩ := he i _ ((A.c i).map_source hi) v
    rw [← h₁,← h₂]
    exact ⟨hj' v,(hφ' v).symm⟩
  refine ⟨Y,hY,?_,fun r => ⟨hn _ hy r,?_⟩⟩
  · intro t hm p i a hi hq T v
    obtain ⟨_,hj',hφ'⟩ := hT t hm p i a hi hq
    exact ⟨hj' v,(hφ' v).symm⟩
  intro N
  obtain ⟨h₁,h₂,h₃,_⟩ := Raw.principalTensors Y hY hc hp
  exact C.family_variation hp hc h₁ h₂ h₃ hb (hn _ hy r) hf N

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
