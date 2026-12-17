import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasJacobianRegular
import ComplexFiberBundle.Geometry.ComplexBundles.HolomorphicHomSmooth

/-! # Holomorphic Hom transition matrices for the tangent sequence -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "Amb" => Ambient (E := E) (B := B) f
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

/-- The first diagonal block of the total Jacobian is the base transition
on the pullback tangent bundle. -/
def baseChange (i j : ι) (x : X) : B →L[ℂ] B :=
  (ContinuousLinearMap.fst ℂ B V).comp
    ((k.totalChange i j x).comp (ContinuousLinearMap.inl ℂ B V))

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
theorem baseChange_eq (hinv : k.InverseHolomorphic) (i j : ι) (x : U.U i)
    (hx : x.val ∈ U.U j) :
    k.baseChange i j x.val =
      (k.baseD j ⟨x.val,hx⟩).toContinuousLinearMap.comp (k.baseD i x).symm.toContinuousLinearMap := by
  ext b
  unfold baseChange
  rw [k.totalChange_eq hinv i j x hx]
  change (k.totalD j ⟨x.val,hx⟩ ((k.totalD i x).symm (b, 0))).1 =
    k.baseD j ⟨x.val,hx⟩ ((k.baseD i x).symm b)
  rw [k.base_block]
  apply congrArg (k.baseD j ⟨x.val,hx⟩)
  apply (k.baseD i x).injective
  rw [← k.base_block, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Coordinates of a fixed Hom matrix after changing both tangent frames. -/
def homChange (i j : ι) (a : B →L[ℂ] B × V) (x : X) : B →L[ℂ] B × V :=
  (k.totalChange i j x).comp (a.comp (k.baseChange j i x))

theorem homChange_mdifferentiableAt (hinv : k.InverseHolomorphic) (i j : ι) (a : B →L[ℂ] B × V)
    (x : U.U i) (hx : x.val ∈ U.U j) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, B →L[ℂ] B × V) (k.homChange i j a) x.val := by
  let mat := k.totalChange i j
  let rev := k.totalChange j i
  have H := k.mdifferentiableAt_totalChange hinv i j x hx
  have K := k.mdifferentiableAt_totalChange hinv j i ⟨x.val,hx⟩ x.property
  let L : ((B × V) →L[ℂ] (B × V)) →L[ℂ] (B →L[ℂ] B × V) :=
    (ContinuousLinearMap.compL ℂ B B (B × V) a).comp
      ((ContinuousLinearMap.compL ℂ B (B × V) B (ContinuousLinearMap.fst ℂ B V)).comp
        ((ContinuousLinearMap.compL ℂ B (B × V) (B × V)).flip (ContinuousLinearMap.inl ℂ B V)))
  have HK := (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt).comp x.val K
  have hb : IsBoundedBilinearMap ℂ (fun p : ((B × V) →L[ℂ] B × V) × (B →L[ℂ] B × V) => p.1.comp p.2) :=
    isBoundedBilinearMap_comp
  have hpair : MDifferentiableAt 𝓘(ℂ,E)
      𝓘(ℂ, ((B × V) →L[ℂ] B × V) × (B →L[ℂ] B × V))
      (fun z => (mat z, L (rev z))) x.val := (mdifferentiableAt_prod_module_iff _).2 ⟨H, HK⟩
  exact (mdifferentiableAt_iff_differentiableAt.mpr (hb.differentiableAt _)).comp x.val hpair

/-- All transition germs in the holomorphic tangent Hom sheaf follow from
the ordinary chain rule for adapted biholomorphic charts. -/
theorem homFrameTransitions (hinv : k.InverseHolomorphic) :
    HolomorphicFrames.HolomorphicTransitions (E := E) (hf) := by
  intro i a x j hx
  refine ⟨k.homChange i j a, k.homChange_mdifferentiableAt hinv i j a x hx,
    U.U i ⊓ U.U j, ⟨x.property,hx⟩, inf_le_left, inf_le_right, ?_⟩
  intro y
  let xi : U.U i := ⟨y.val, y.property.1⟩
  let xj : U.U j := ⟨y.val, y.property.2⟩
  apply ContinuousLinearMap.ext
  intro b
  unfold homChange
  rw [k.totalChange_eq hinv i j xi y.property.2, k.baseChange_eq hinv j i xj y.property.1]
  rfl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
