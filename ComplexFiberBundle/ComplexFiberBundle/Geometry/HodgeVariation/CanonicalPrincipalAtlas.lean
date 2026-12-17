import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedFrameTensors
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothFrameEquivalence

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

variable (h : FrameAtlas.Compatible A (U.chartFamily pr))
    [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)

variable [CompleteSpace F] (hu : fixedPair A H e F u) (hj : CurveCompatible j D)

include hc hu hj in
theorem compatible : FrameAtlas.Compatible A (U.chartFamily pr) := by
  constructor
  · rintro ⟨i,k,g⟩ l p hl hp
    have he := U.frameCoords_smooth pr hc hu hj i k g l _ ((A.c l).map_source hl)
    exact he (by rw [(A.c l).left_inv hl];exact hp.1)
      (by rw [(A.c l).left_inv hl];exact hp.2)
  · rintro ⟨i,k,g⟩ l p hl hp
    let C := U.principalChart pr i k g
    have he : U.framePoint i k g (C p) = p := C.left_inv hp
    exact U.framePoint_smooth pr hc hu hj i k g l (C p) (C.map_source hp) (by rwa [he])

/-- On the original smooth total space the holomorphic frames and
their right translates give an atlas compatible with the original one.
They realize the normalized principal charts used for tensor readout. -/
theorem canonical :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let h := U.compatible pr hc hu hj
    let B := U.frameAtlas pr h
    let C := U.jetCoordinates pr h hc
    B.π = A.π ∧ B.R = A.R ∧ Principal B D H ∧
    SmoothBundleMap A B id ∧ SmoothBundleMap B A id ∧
    (∀ i z, (B.c (C.idx i)).symm (axis H e z) = U.σ i z) ∧
    C.UnitFrames ∧ ∀ w, FrameAtlas.Carries A B u w →
      ∀ r : CompactReduction (U.asAdjoint pr hc), C.Normal ⟨U.asHiggs pr hc hu,r⟩ w := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro h B C
  obtain ⟨ha,hb,hd⟩ := U.frameAtlas_principal pr h
  refine ⟨rfl,rfl,ha,hb,hd,?_,U.jet_unit pr h hc,fun _ hw => U.normal pr h hc hu hw⟩
  intro i z
  change ((U.frameAtlas pr h).c (i,e,1)).symm (z,H.c e 1) = U.σ i z
  rw [U.unit_inverse pr h]
  dsimp only
  rw [(H.c e).left_inv hc.identityChart,pr.unit]

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
