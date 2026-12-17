import ComplexFiberBundle.Geometry.ComplexBundles.OneFormMatrix
import ComplexFiberBundle.Geometry.DolbeaultOperators.CanonicalDbar

/-! # The full matrix of the canonical Dolbeault differential on a chart -/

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

local notation "P" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms
local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f
local notation "Ω" => TangentForms.Omega01 (E := E) (B := B) f
local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "W" => (B →L[ℂ] B × V)

local notation "frame" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

theorem oneFormMatrix_canonicalDbar_at (hinv : k.InverseHolomorphic) (O : Opens X)
    (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    k.oneFormMatrix O (k.canonicalDbar hinv O s).val i (k.chart i x.val) =
      LocalDolbeault.dbar (k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i)
        (k.chart i x.val) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [k.oneFormMatrix_at O _ i x hi v]
  let y : U.U i := ⟨x.val,hi⟩
  let M := k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i
  change (frame).coord i y (ambientCoeff x.val
    ((k.gluedDbarRaw O s x) ((k.totalD i y).symm v))) = LocalDolbeault.dbar M (k.chart i x.val) v
  rw [k.gluedDbarRaw_chart (k.dbarOverlap_of_holomorphic hinv (k.homFrameTransitions hinv)) O s i x hi]
  change (frame).coord i y (ambientCoeff x.val (k.unpackMatrix i y
    (LocalDolbeault.dbar M (k.chart i x.val) ((k.totalD i y) ((k.totalD i y).symm v))))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact k.pack_unpack i y _ (k.matrixDbar_vertical s i x hi v)

/-- Equality of complete matrix-valued germs, valid before taking the
second derivative. -/
theorem oneFormMatrix_canonicalDbar (hinv : k.InverseHolomorphic) (O : Opens X)
    (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    k.oneFormMatrix O (k.canonicalDbar hinv O s).val i =ᶠ[𝓝 (k.chart i x.val)]
      LocalDolbeault.dbar (k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i) := by
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  filter_upwards [k.eventually_inverse_mem O i x.property hi,
    k.eventually_inverse_mem (U.U i) i hi hi, (k.chart i).open_target.mem_nhds ((k.chart i).map_source hs)]
    with z hz hzi ht
  let y : O := ⟨(k.chart i).symm z,hz⟩
  exact (show k.chart i y.val = z from (k.chart i).right_inv ht) ▸
    k.oneFormMatrix_canonicalDbar_at hinv O s i y hzi

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
