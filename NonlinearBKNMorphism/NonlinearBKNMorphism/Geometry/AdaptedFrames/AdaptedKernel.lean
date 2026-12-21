import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedDolbeaultLaw
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.HolomorphicKernelConverse

/-! # Degree-zero Dolbeault exactness in the actual adapted tangent frames -/

noncomputable section

open TopologicalSpace
open scoped Manifold

set_option maxHeartbeats 1100000

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u

variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

variable (k : Atlas (E := E) (B := B) f U V)
  (hinv : k.InverseHolomorphic)

variable {M : Forms (Ambient (E := E) (B := B) f)}
  {Q : Forms (TangentForms.Omega01 (E := E) (B := B) f)}
  {Z : X → Type u} [∀ x, AddCommGroup (Z x)] [∀ x, Module ℂ (Z x)] {T : Forms Z}

local notation "J" => k.tests hinv
local notation "framesHom" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame
local notation "baseBlock" => (ContinuousLinearMap.compL ℂ B (B × V) B)
  (ContinuousLinearMap.fst ℂ B V)

/-- All-open regularity at order one of the ambient matrix of a smooth
vertical coefficient. This assumption concerns differentiability alone. -/
def SmoothCoordinateMatrices : Prop :=
  ∀ (O : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) O)
    i (x : O), x.val ∈ U.U i →
      DifferentiableAt ℝ (coordinateMatrix J framesHom O s i) (k.chart i x.val)

theorem holomorphic_of_dbar
    (dbar : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q T)
    (law : k.SiteDolbeaultLaw dbar hinv)
    (smooth : k.SmoothCoordinateMatrices (M := M) hinv)
    (O : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) O)
    (h : dbar.d0 O s = 0) : k.holomorphicSequence.coefficient.pred s.val := by
  change HolomorphicFrames.Regular (E := E) framesHom
    (toAmbient (E := E) (B := B) (f := f) O s.val)
  refine regular_of_dbar_eq_zero J framesHom dbar law
    (fun i x => ?_) (fun _ => baseBlock) ?_ O s (smooth O s) ?_ h
  · have hm := (k.total_derivative i x).mdifferentiableAt
    change MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B × V) (k.chart i) x.val
    rw [mdifferentiableAt_iff] at hm ⊢
    refine ⟨hm.1, ?_⟩
    simpa [writtenInExtChartAt, mfld_simps] using hm.2
  · intro i w hb hs
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · exact congrArg (fun L : B →L[ℂ] B => L v) hb
    · apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro φ
      exact hs (v, φ)
  · intro i
    funext z
    classical
    simp only [Function.comp_apply, coordinateMatrix]
    split
    next hz =>
      apply ContinuousLinearMap.ext
      intro b
      change (k.totalD i ⟨(k.chart i).symm z, hz.2⟩
        ((s.val ⟨(k.chart i).symm z, hz.1⟩)
          ((k.baseD i ⟨(k.chart i).symm z, hz.2⟩).symm b)).val).1 = 0
      erw [k.base_block]
      let y : O := ⟨(k.chart i).symm z, hz.1⟩
      let x : U.U i := ⟨y.val, hz.2⟩
      have hv := (s.val y ((k.baseD i x).symm b)).property
      change k.baseD i x _ = 0
      erw [hv, map_zero]
    next _ => simp

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
