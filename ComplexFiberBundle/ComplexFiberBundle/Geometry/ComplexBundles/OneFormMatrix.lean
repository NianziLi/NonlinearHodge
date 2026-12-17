import ComplexFiberBundle.Geometry.DolbeaultOperators.GeometricDbar
import ComplexFiberBundle.Geometry.ComplexBundles.SmoothColumns

/-! # Full coordinate matrix of a vertical-Hom-valued (0,1)-form -/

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

/-- Pack a vertical coefficient into the ambient Hom frame. -/
def packCoeff (i : ι) (y : U.U i) : Coeff y.val →ₗ[ℂ] W where
  toFun c := (frame).coord i y (ambientCoeff y.val c)
  map_add' a b := by rw [← map_add]; rfl
  map_smul' c a := by rw [RingHom.id_apply, ← map_smul]; rfl

/-- The one-form in a fixed chart is semilinear in the chart tangent. -/
def oneFormPoint (i : ι) (y : U.U i) (r : Ω y.val) : (B × V) →ₛₗ[starRingEnd ℂ] W :=
  (k.packCoeff i y).comp (r.comp (k.totalD i y).symm.toLinearEquiv.toLinearMap)

private def realPoint (i : ι) (y : U.U i) (r : Ω y.val) : (B × V) →L[ℝ] W :=
  by
  letI : FiniteDimensional ℝ (B × V) := FiniteDimensional.trans ℝ ℂ (B × V)
  exact LinearMap.toContinuousLinearMap
    { toFun := k.oneFormPoint i y r
      map_add' := (k.oneFormPoint i y r).map_add
      map_smul' := by
        intro a v
        change k.oneFormPoint i y r (a • v) = a • k.oneFormPoint i y r v
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a v, map_smulₛₗ]
        change ((starRingEnd ℂ) (a : ℂ)) • _ = _
        rw [show (starRingEnd ℂ) (a : ℂ) = (a : ℂ) from Complex.conj_ofReal _]
        exact (RCLike.real_smul_eq_coe_smul (K := ℂ) a ((k.oneFormPoint i y r) v)).symm }

def oneFormMatrix (O : Opens X) (r : Raw Ω O) (i : ι) (z : B × V) :
    (B × V) →L[ℝ] W := by
  classical
  let y := (k.chart i).symm z
  exact if h : y ∈ O ∧ y ∈ U.U i then k.realPoint i ⟨y,h.2⟩ (r ⟨y,h.1⟩) else 0

theorem oneFormMatrix_at (O : Opens X) (r : Raw Ω O) (i : ι) (x : O)
    (hi : x.val ∈ U.U i) (v : B × V) :
    k.oneFormMatrix O r i (k.chart i x.val) v =
      (frame).coord i ⟨x.val,hi⟩ (ambientCoeff x.val (r x ((k.totalD i ⟨x.val,hi⟩).symm v))) := by
  classical
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  let F (y : X) : (B × V) →L[ℝ] W := if h : y ∈ O ∧ y ∈ U.U i then
    k.realPoint i ⟨y,h.2⟩ (r ⟨y,h.1⟩) else 0
  change F ((k.chart i).symm (k.chart i x.val)) v = _
  rw [(k.chart i).left_inv hs]
  dsimp only [F]
  rw [dif_pos (And.intro x.property hi)]
  rfl

theorem oneFormMatrix_smul (O : Opens X) (r : Raw Ω O) (i : ι) (z : B × V)
    (c : ℂ) (v : B × V) :
    k.oneFormMatrix O r i z (c • v) = (starRingEnd ℂ c) • k.oneFormMatrix O r i z v := by
  classical
  unfold oneFormMatrix
  dsimp only
  split
  next h => exact (k.oneFormPoint i _ _).map_smulₛₗ c v
  next => simp

theorem oneFormMatrix_vertical (O : Opens X) (r : Raw Ω O) (i : ι) (z v : B × V) (b : B) :
    ((k.oneFormMatrix O r i z v) b).1 = 0 := by
  classical
  unfold oneFormMatrix
  dsimp only
  split
  next h =>
    let x : O := ⟨(k.chart i).symm z,h.1⟩
    let y : U.U i := ⟨x.val,h.2⟩
    change (k.totalD i y ((r x ((k.totalD i y).symm v) ((k.baseD i y).symm b)).val)).1 = 0
    erw [k.base_block, (r x _ _).property, map_zero]
  next => rfl

theorem oneFormMatrix_component (O : Opens X) (r : Raw Ω O) (i : ι) (v : B × V)
    (a : B × Module.Dual ℂ V) (z : B × V) :
    a.2 (((k.oneFormMatrix O r i z v) a.1).2) = k.oneFormCoordinate O i a v r z := by
  classical
  change _ = (if h : (k.chart i).symm z ∈ O ∧ (k.chart i).symm z ∈ U.U i then _ else _)
  unfold oneFormMatrix
  dsimp only
  split
  next h =>
    rfl
  next h =>
    exact map_zero _

/-- Smoothness of all original scalar coefficients implies smoothness of
the complete coefficient-valued real-linear map. -/
theorem contDiffAt_oneFormMatrix (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) :
    ContDiffAt ℝ ∞ (k.oneFormMatrix O r.val i) (k.chart i x.val) := by
  letI : FiniteDimensional ℝ (B × V) := FiniteDimensional.trans ℝ ℂ (B × V)
  apply MultiComplexRegularity.contDiffAt_clm_of_apply (𝕜 := ℝ)
  intro v
  apply MultiComplexRegularity.contDiffAt_clm_of_apply (𝕜 := ℂ)
  intro b
  have fst : (fun z => ((k.oneFormMatrix O r.val i z v) b).1) = fun _ => 0 :=
    funext (fun z => k.oneFormMatrix_vertical O r.val i z v b)
  have snd : ContDiffAt ℝ ∞ (fun z => ((k.oneFormMatrix O r.val i z v) b).2) (k.chart i x.val) := by
    apply MultiComplexRegularity.contDiffAt_of_dual
    intro φ
    change ContDiffAt ℝ ∞ (fun z => φ (((k.oneFormMatrix O r.val i z v) b).2)) _
    have e : (fun z => φ (((k.oneFormMatrix O r.val i z v) b).2)) =
        k.oneFormCoordinate O i (b, φ.toLinearMap) v r.val :=
      funext (fun z => k.oneFormMatrix_component O r.val i v (b, φ.toLinearMap) z)
    rw [e]
    exact r.property i x hi _ v
  exact (fst.symm ▸ (contDiffAt_const (c := (0 : B)) (𝕜 := ℝ) (n := ∞)
    (x := k.chart i x.val))).prodMk snd

/-- The form transition law as an equality of germs on the incoming chart,
including transport of its tangent argument by the actual differential. -/
theorem oneFormMatrix_overlap (hinv : k.InverseHolomorphic) {O : Opens X}
    (r : Raw Ω O) (i j : ι) (x : O) (hi : x.val ∈ U.U i) (hj : x.val ∈ U.U j) (v : B × V) :
    (fun z => k.oneFormMatrix O r j (((k.chart j) ∘ (k.chart i).symm) z)
        (fderiv ℂ ((k.chart j) ∘ (k.chart i).symm) z v)) =ᶠ[𝓝 (k.chart i x.val)]
      fun z => k.matrixTransition i j z (k.oneFormMatrix O r i z v) := by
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
  change k.oneFormMatrix O r j (k.chart j y.val) (fderiv ℂ _ z v) =
    k.matrixTransition i j z (k.oneFormMatrix O r i z v)
  rw [← hright, (k.transition_derivative hinv i j ⟨y.val,hyi⟩ hzj).fderiv,
    k.oneFormMatrix_at O r j y hzj, k.oneFormMatrix_at O r i y hyi,
    k.matrixTransition_at i j ⟨y.val,hyi⟩ hzj, LinearEquiv.symm_apply_apply]
  simp

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
