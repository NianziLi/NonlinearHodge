import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasHomTransitions
import ComplexFiberBundle.Analysis.ComplexAnalysis.HolomorphicColumns

/-! # Holomorphic frames of the pulled-back tangent and cotangent bundles on the total space -/

noncomputable section
set_option autoImplicit false

open CategoryTheory TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault HolomorphicFrames

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

/-- A holomorphic frame of f*TS on an open of the total space together with its dual frame. -/
structure PulledTangentFrame (O : Opens X) (n : ℕ) where
  basis (x : O) : Module.Basis (Fin n) ℂ (TangentSpace 𝓘(ℂ,B) (f x.val))
  columns (a : Fin n) : Regular (E := E) k.baseFrame (fun x : O => basis x a)
  rows (a : Fin n) : Regular (E := E) (dualFrames k.baseFrame) (fun x : O => (basis x).coord a)

namespace PulledTangentFrame

variable {k} {O D : Opens X} {n : ℕ}

/-- Restriction is pointwise restriction for both the tangent frame and its dual. -/
def restrict (b : PulledTangentFrame k O n) (h : D ≤ O) : PulledTangentFrame k D n where
  basis x := b.basis ⟨x.val,h x.property⟩
  columns a := regular_restrict k.baseFrame h _ (b.columns a)
  rows a := regular_restrict (dualFrames k.baseFrame) h _ (b.rows a)

end PulledTangentFrame

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- The transition for f*TS is holomorphic on the total-space chart overlap. -/
theorem mdifferentiableAt_baseChange (hinv : k.InverseHolomorphic) (i j : ι)
    (x : U.U i) (hx : x.val ∈ U.U j) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, B →L[ℂ] B) (k.baseChange i j) x.val := by
  let L : ((B × V) →L[ℂ] B × V) →L[ℂ] (B →L[ℂ] B) :=
    (ContinuousLinearMap.compL ℂ B (B × V) B (ContinuousLinearMap.fst ℂ B V)).comp
      ((ContinuousLinearMap.compL ℂ B (B × V) (B × V)).flip (ContinuousLinearMap.inl ℂ B V))
  exact (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt).comp x.val
    (k.mdifferentiableAt_totalChange hinv i j x hx)

/-- In an adapted chart the vectors obtained from a fixed model basis and the dual
covectors are holomorphic on the entire chart, including when tested in other charts. -/
def pulledFrameOfChart (hinv : k.InverseHolomorphic) {n : ℕ} (b : Module.Basis (Fin n) ℂ B)
    (i : ι) : PulledTangentFrame k (U.U i) n where
  basis x := b.map (k.baseD i x).symm.toLinearEquiv
  columns a := by
    intro x j hx
    let L : (B →L[ℂ] B) →L[ℂ] B := ContinuousLinearMap.apply ℂ B (b a)
    refine ⟨fun z => L (k.baseChange i j z),
      (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt).comp x.val
        (k.mdifferentiableAt_baseChange hinv i j x hx),
      U.U i ⊓ U.U j, ⟨x.property,hx⟩, inf_le_left, inf_le_right, ?_⟩
    intro y
    exact congrArg L (k.baseChange_eq hinv i j ⟨y.val,y.property.1⟩ y.property.2)
  rows a := by
    intro x j hx
    let q : B →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord a)
    let L : (B →L[ℂ] B) →L[ℂ] (B →L[ℂ] ℂ) := ContinuousLinearMap.compL ℂ B B ℂ q
    refine ⟨fun z => L (k.baseChange j i z),
      (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt).comp x.val
        (k.mdifferentiableAt_baseChange hinv j i ⟨x.val,hx⟩ x.property),
      U.U i ⊓ U.U j, ⟨x.property,hx⟩, inf_le_left, inf_le_right, ?_⟩
    intro y
    exact congrArg L (k.baseChange_eq hinv j i ⟨y.val,y.property.2⟩ y.property.1)

/-- Every adapted chart admits a holomorphic frame of rank dimℂ S. -/
def pulledFrame (hinv : k.InverseHolomorphic) (i : ι) :
    PulledTangentFrame k (U.U i) (Module.finrank ℂ B) :=
  k.pulledFrameOfChart hinv (Module.finBasis ℂ B) i

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
