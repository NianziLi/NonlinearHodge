import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedDbar
import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasTransitionDerivative
import ComplexFiberBundle.Analysis.ComplexAnalysis.DifferentiableColumns

/-! # Coordinate changes for the derivative of a vertical Hom section -/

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

private def transitionAtPoint (i j : ι) (y : X) : W →L[ℂ] W := by
  classical
  exact if h : y ∈ U.U i ∧ y ∈ U.U j then
    LinearMap.toContinuousLinearMap
      (((frame).coord i ⟨y,h.1⟩).symm.trans ((frame).coord j ⟨y,h.2⟩)).toLinearMap
  else 0

/-- Change of ambient Hom coordinates from chart i to chart j, evaluated in
the i-coordinate. -/
def matrixTransition (i j : ι) (z : B × V) : W →L[ℂ] W :=
  k.transitionAtPoint i j ((k.chart i).symm z)

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem transitionAtPoint_apply (i j : ι) (y : X) (hi : y ∈ U.U i) (hj : y ∈ U.U j) (w : W) :
    k.transitionAtPoint i j y w = (frame).coord j ⟨y,hj⟩ (((frame).coord i ⟨y,hi⟩).symm w) := by
  classical
  unfold transitionAtPoint
  rw [dif_pos (show y ∈ U.U i ∧ y ∈ U.U j from ⟨hi,hj⟩)]
  rfl

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem matrixTransition_at (i j : ι) (x : U.U i) (hj : x.val ∈ U.U j) (w : W) :
    k.matrixTransition i j (k.chart i x.val) w =
      (frame).coord j ⟨x.val,hj⟩ (((frame).coord i x).symm w) := by
  classical
  have hi : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  rw [matrixTransition, (k.chart i).left_inv hi]
  exact k.transitionAtPoint_apply i j x.val x.property hj w

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem differentiableAt_matrixTransition (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf)) (i j : ι)
    (x : U.U i) (hj : x.val ∈ U.U j) :
    DifferentiableAt ℂ (k.matrixTransition i j) (k.chart i x.val) := by
  classical
  apply differentiableAt_of_columns
  intro w
  obtain ⟨g, hg, J, hx, hJi, hJj, he⟩ := trans i w x j hj
  have hsource : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  have hthru := (k.chart i).left_inv hsource
  have hgm : MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,W) (g ∘ (k.chart i).symm) (k.chart i x.val) := by
    apply MDifferentiableAt.comp _ _ (hinv i x)
    rwa [hthru]
  apply (mdifferentiableAt_iff_differentiableAt.mp hgm).congr_of_eventuallyEq
  filter_upwards [k.eventually_inverse_mem J i hx x.property] with z hz
  change k.matrixTransition i j z w = g ((k.chart i).symm z)
  rw [matrixTransition, k.transitionAtPoint_apply i j _ (hJi hz) (hJj hz)]
  exact (he ⟨_,hz⟩).symm

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] in
theorem ambientMatrix_at (O : Opens X) (s : Raw Amb O) (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    k.ambientMatrix O s i (k.chart i x.val) = (frame).coord i ⟨x.val,hi⟩ (s x) := by
  classical
  have hsource : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  let F : X → W := fun y => if h : y ∈ O ∧ y ∈ U.U i then
    (frame).coord i ⟨y,h.2⟩ (s ⟨y,h.1⟩) else 0
  change F ((k.chart i).symm (k.chart i x.val)) = _
  rw [(k.chart i).left_inv hsource]
  change (if h : x.val ∈ O ∧ x.val ∈ U.U i then _ else _) = _
  rw [dif_pos (show x.val ∈ O ∧ x.val ∈ U.U i from ⟨x.property,hi⟩)]

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem ambientMatrix_overlap {O : Opens X} (s : Raw Amb O) (i j : ι)
    (x : O) (hi : x.val ∈ U.U i) (hj : x.val ∈ U.U j) :
    (k.ambientMatrix O s j) ∘ ((k.chart j) ∘ (k.chart i).symm) =ᶠ[𝓝 (k.chart i x.val)]
      fun z => k.matrixTransition i j z (k.ambientMatrix O s i z) := by
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  filter_upwards [k.eventually_inverse_mem O i x.property hi,
    k.eventually_inverse_mem (U.U j) i hj hi, (k.chart i).open_target.mem_nhds ((k.chart i).map_source hs)]
    with z hz hzj ht
  let y : O := ⟨(k.chart i).symm z, hz⟩
  have hyi : y.val ∈ U.U i := by
    change (k.chart i).symm z ∈ (U.U i : Set X)
    rw [← k.source i]
    exact (k.chart i).map_target ht
  have hright : k.chart i y.val = z := (k.chart i).right_inv ht
  change k.ambientMatrix O s j (k.chart j y.val) = _
  rw [k.ambientMatrix_at O s j y hzj]
  conv_rhs => rw [← hright]
  rw [k.ambientMatrix_at O s i y hyi, k.matrixTransition_at i j ⟨y.val,hyi⟩ hzj]
  rw [LinearEquiv.symm_apply_apply]

/-- The chartwise derivative transforms by the value of the holomorphic
frame change and by the derivative of the base chart change. -/
theorem matrixDbar_overlap (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf)) {O : Opens X}
    (s : Section k.smoothHomForms O) (i j : ι) (x : O)
    (hi : x.val ∈ U.U i) (hj : x.val ∈ U.U j) (w : E) :
    LocalDolbeault.dbar (k.ambientMatrix O s.val j) (k.chart j x.val) (k.totalD j ⟨x.val,hj⟩ w) =
      k.matrixTransition i j (k.chart i x.val)
        (LocalDolbeault.dbar (k.ambientMatrix O s.val i) (k.chart i x.val) (k.totalD i ⟨x.val,hi⟩ w)) := by
  let y : U.U i := ⟨x.val,hi⟩
  let v := k.totalD i y w
  let p := k.chart i x.val
  let g := (k.chart j) ∘ (k.chart i).symm
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  have ht : g p = k.chart j x.val := by simp [g, p, (k.chart i).left_inv hx]
  have hdg := k.transition_derivative hinv i j y hj
  have hMi := (s.property i x hi).differentiableAt (by simp)
  have hMj : DifferentiableAt ℝ (k.ambientMatrix O s.val j) (g p) := ht.symm ▸
    (s.property j x hj).differentiableAt (by simp)
  have eq := congrArg (fun L : B × V →L[ℝ] W => L v)
    (LocalDolbeault.dbar_congr_germ (k.ambientMatrix_overlap s.val i j x hi hj))
  change LocalDolbeault.dbar ((k.ambientMatrix O s.val j) ∘ g) p v =
    LocalDolbeault.dbar (fun z => (k.matrixTransition i j z) (k.ambientMatrix O s.val i z)) p v at eq
  have hT : DifferentiableAt ℂ (k.matrixTransition i j) p :=
    k.differentiableAt_matrixTransition hinv trans i j y hj
  have dT : fderiv ℂ g p = (k.totalD j ⟨x.val,hj⟩).toContinuousLinearMap.comp
    (k.totalD i y).symm.toContinuousLinearMap := hdg.fderiv
  rw [LocalDolbeault.dbar_comp_holomorphic hMj hdg.differentiableAt,
    LocalDolbeault.dbar_frame hT hMi,
    ht, dT] at eq
  simpa only [v, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using eq

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
