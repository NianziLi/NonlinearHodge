import ComplexFiberBundle.Geometry.ComplexBundles.VerticalTangentBundle
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinTwistBundle

/-! # The normalized twist on the smooth vertical tangent bundle -/

noncomputable section

open Bundle Filter ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault

universe u

variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

local notation "Vert" => VerticalFiber (E := E) (B := B) f
local notation "IX" => 𝓘(ℝ,E)

attribute [local instance] verticalTangentNorm

set_option maxHeartbeats 1200000 in
/-- A smooth Betti complex structure anticommuting with Dolbeault
multiplication by i gives the normalized twist on the actual kernel
bundle equipped with its adapted-chart smooth structure. -/
def verticalHitchinTwist
    (hinv : k.InverseHolomorphic) (A : ∀ x, Vert x →L[ℝ] Vert x)
    (hA : let p := k.verticalPrebundle hinv
      letI := p.totalSpaceTopology
      letI := p.toFiberBundle
      letI := p.toVectorBundle
      ∀ x : X, ContMDiffAt IX 𝓘(ℝ,V →L[ℝ] V) ∞
        (fun y => inCoordinates V Vert V Vert x y x y (A y)) x)
    (square : ∀ x v, A x (A x v) = -v)
    (anti : ∀ x v, verticalComplexI (E := E) (B := B) (f := f) x (A x v) =
      -(A x (verticalComplexI (E := E) (B := B) (f := f) x v))) :=
  let p := k.verticalPrebundle hinv
  @HitchinTwist.bundleDiffeomorph X E V Vert _ _ _ _ _ _
    (fun x => inferInstanceAs (NormedAddCommGroup (Vert x)))
    (verticalFiberRealNormedSpace (E := E) (B := B) (f := f))
    p.totalSpaceTopology p.toFiberBundle p.toVectorBundle
    A (verticalComplexI (E := E) (B := B) (f := f)) ∞ hA
    (k.verticalComplexI_contMDiffInCoordinates hinv) square
    (verticalComplexI_square (E := E) (B := B) (f := f)) anti

section Marked

variable {W Y : Type u}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace Y] [ChartedSpace W Y]

/-- On each marked product, the smooth twist on the actual vertical
tangent bundle is the operator used to recover the Higgs field. -/
theorem verticalHitchinTwist_eq_marked
    (hinv : k.InverseHolomorphic) (A : ∀ x, Vert x →L[ℝ] Vert x)
    (hA : let p := k.verticalPrebundle hinv
      letI := p.totalSpaceTopology
      letI := p.toFiberBundle
      letI := p.toVectorBundle
      ∀ x : X, ContMDiffAt IX 𝓘(ℝ,V →L[ℝ] V) ∞
        (fun y => inCoordinates V Vert V Vert x y x y (A y)) x)
    (square : ∀ x v, A x (A x v) = -v)
    (anti : ∀ x v, verticalComplexI (E := E) (B := B) (f := f) x (A x v) =
      -(A x (verticalComplexI (E := E) (B := B) (f := f) x v)))
    (mark : letI : NormedSpace ℝ E := NormedSpace.complexToReal
      letI : NormedSpace ℝ B := NormedSpace.complexToReal
      Diffeomorph 𝓘(ℝ,E) (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,W)) X (S × Y) ω)
    (over : ∀ z, (mark z).1 = f z) (x : X) (AW : W →ₗ[ℝ] W)
    (betti : (A x).toLinearMap =
      SemisimpleEnergy.markedVerticalComplexStructure (E := E) (B := B) (Y := Y) mark over x (k.holomorphic x) AW)
    (v : Vert x) :
    let p := k.verticalPrebundle hinv
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    (k.verticalHitchinTwist hinv A hA square anti).toEquiv (TotalSpace.mk' (E := Vert) V x v) =
      TotalSpace.mk' (E := Vert) V x
        (SemisimpleEnergy.markedVerticalTwist (E := E) (B := B) (Y := Y) mark over x (k.holomorphic x) AW v) := by
  intro p
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  change TotalSpace.mk' (E := Vert) V x
    (HitchinTwist.twist (A x).toLinearMap
      (verticalComplexI (E := E) (B := B) (f := f) x).toLinearMap v) = _
  rw [betti]
  rfl

end Marked

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℂ,E) 1 X] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- The complex kernel used for the fibers is the kernel of the real
differential of the same projection on the underlying smooth manifold. -/
theorem mem_verticalFiber_iff_real_mfderiv_zero (x : X)
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (v : E) :
    v ∈ TangentSequence.Vertical (E := E) (B := B) f x ↔ mfderiv IX 𝓘(ℝ,B) f x v = 0 := by
  rw [(ChernConnection.mfderiv_real_of_holomorphic hf).mfderiv]
  rfl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
