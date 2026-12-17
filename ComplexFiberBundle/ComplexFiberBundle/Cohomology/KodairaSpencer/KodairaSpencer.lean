import ComplexFiberBundle.Geometry.ComplexBundles.FiberSequence
import ComplexFiberBundle.Cohomology.Dolbeault.AdaptedResolution

/-! # The Kodaira–Spencer connecting class of a holomorphic fiber -/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped Manifold

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains

universe u

variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

local notation "df" => TangentSequence.projection (E := E) (B := B) f

variable (s : S) (anchor : Atlas.Fiber f s)
local notation "F" => TopCat.of (Atlas.Fiber f s)
private abbrev Index := {i : ι // s ∈ (k.base i).source}

private abbrev sourcePoint (i : Index (k := k) s) (x : (k.fiberChart s i.val anchor i.property).source) :
    U.U i.val := ⟨x.val.val, x.property⟩

def fiberTotalFrames : FiberSheaf.Frames (X := F) (fun _ => E) V (B × V) (Index (k := k) s) where
  chart i := k.fiberChart s i.val anchor i.property
  frame i x := (k.totalD i.val (sourcePoint s anchor i x)).toLinearEquiv

def fiberBaseFrames : FiberSheaf.Frames (X := F) (fun _ => B) V B (Index (k := k) s) where
  chart i := k.fiberChart s i.val anchor i.property
  frame i x := (k.baseD i.val (sourcePoint s anchor i x)).toLinearEquiv

def fiberTangentSequence : FiberSheaf.Sequence (X := F) (fun x => df x.val) where
  total := (fiberTotalFrames (k := k) s anchor).regularSections
  base := (fiberBaseFrames (k := k) s anchor).regularSections
  regular_projection := by
    intro O a ha
    exact (fiberTotalFrames (k := k) s anchor).regular_map (fiberBaseFrames (k := k) s anchor)
      (fun x => df x.val) rfl (fun _ => ContinuousLinearMap.fst ℂ B V)
      (fun i x v => (k.base_block i.val (sourcePoint s anchor i x) v).symm) ha


omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
/-- The base frame restricted to a fixed fiber is constant. -/
theorem baseD_on_fiber (i : ι) (x : U.U i) (hx : f x.val = s) :
    (k.baseD i x).toContinuousLinearMap = mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (k.base i) s :=
  by
    let L (y : S) : B →L[ℂ] B := mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (k.base i) y
    exact (k.base_derivative i x).mfderiv.symm.trans (congrArg L hx)

/-- The base vector has a constant holomorphic section on the fiber. -/
def constantBaseVector (v : TangentSpace 𝓘(ℂ,B) s) : (fiberTangentSequence (k := k) s anchor).base.sections ⊤ :=
  ⟨fun _ => v, by
    intro x i hx
    let L : B →L[ℂ] B := mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (k.base i.val) s
    let D : Opens F := ⟨(k.fiberChart s i.val anchor i.property).source,
      (k.fiberChart s i.val anchor i.property).open_source⟩
    refine ⟨fun _ => L v, differentiableAt_const _, D, hx, le_top, fun _ h => h, ?_⟩
    intro y
    let z : U.U i.val := ⟨y.val.val, y.property⟩
    change L v = k.baseD i.val z v
    exact (congrArg (fun d : B →L[ℂ] B => d v) (baseD_on_fiber (k := k) s i.val z y.val.property)).symm⟩

theorem gammaVector_at (nabla : C.PureConnection) (i : ι) (x : U.U i) (b : B) :
    C.gammaVector nabla i b (k.chart i x.val) =
      (k.totalD i x ((nabla.oneZero.lift x.val).val ((k.baseD i x).symm b))).2 := by
  classical
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  have hinv := (k.chart i).left_inv hx
  unfold gammaVector HolomorphicKernel.coordinateMatrix
  change ((if h : (k.chart i).symm (k.chart i x.val) ∈ U.U i ∧
      (k.chart i).symm (k.chart i x.val) ∈ U.U i then _ else (0 : B →L[ℂ] B × V)) b).2 = _
  have hm : (k.chart i).symm (k.chart i x.val) ∈ U.U i ∧
      (k.chart i).symm (k.chart i x.val) ∈ U.U i := hinv.symm ▸ ⟨x.property, x.property⟩
  rw [dite_eq_left hm]
  let y : U.U i := ⟨(k.chart i).symm (k.chart i x.val), hm.1⟩
  have he : y = x := Subtype.ext hinv
  change (k.totalD i y ((nabla.oneZero.lift y.val).val ((k.baseD i y).symm b) -
    (k.standardSplitting i y).val ((k.baseD i y).symm b))).2 = _
  erw [he, map_sub, k.standard_coordinates]
  exact sub_zero _

/-- Relative holomorphicity makes the restriction of the horizontal lift
of a constant vector a *holomorphic* section on the actual fiber. -/
def horizontalFiberLift (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol) (nabla : C.PureConnection)
    (relative : C.RelativelyHolomorphic nabla) (v : TangentSpace 𝓘(ℂ,B) s) :
    (fiberTangentSequence (k := k) s anchor).total.sections ⊤ := by
  refine ⟨fun x => (nabla.oneZero.lift x.val.val).val v, ?_⟩
  intro x i hx
  let z : U.U i.val := ⟨x.val.val, hx⟩
  let b : B := mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (k.base i.val) s v
  let D : Opens F := ⟨(k.fiberChart s i.val anchor i.property).source,
    (k.fiberChart s i.val anchor i.property).open_source⟩
  have hz := C.differentiableAt_fiber_gammaVector smooth nabla relative i.val z b
  have hs := k.chart_fiber_fst s i.val x.val hx
  change DifferentiableAt ℂ (fun t => C.gammaVector nabla i.val b ((k.chart i.val z.val).1, t))
    (k.chart i.val z.val).2 at hz
  change (k.chart i.val z.val).1 = k.base i.val s at hs
  rw [hs] at hz
  refine ⟨fun t => (b, C.gammaVector nabla i.val b (k.base i.val s, t)),
    (differentiableAt_const b).prodMk hz, D, hx, le_top, fun _ hy => hy, ?_⟩
  intro y
  let o : U.U i.val := ⟨y.val.val, y.property⟩
  change (b, C.gammaVector nabla i.val b (k.base i.val s, (k.chart i.val o.val).2)) =
    k.totalD i.val o ((nabla.oneZero.lift o.val).val v)
  have eq : (k.base i.val s, (k.chart i.val o.val).2) = k.chart i.val o.val :=
    Prod.ext (k.chart_fiber_fst s i.val y.val y.property).symm rfl
  have hb : k.baseD i.val o v = b :=
    congrArg (fun d : B →L[ℂ] B => d v) (baseD_on_fiber (k := k) s i.val o y.val.property)
  rw [eq, C.gammaVector_at]
  apply Prod.ext
  · erw [k.base_block, (nabla.oneZero.lift o.val).property, hb]
  · erw [← hb, ContinuousLinearEquiv.symm_apply_apply]

include C in
/-- The ordinary restricted tangent sequence is short exact. A standard
holomorphic splitting on a total-space chart lifts any base section on the
corresponding fiber chart, and its holomorphicity is tested in every
overlapping fiber chart. -/
theorem fiberTangentSequence_shortExact :
    (fiberTangentSequence (k := k) s anchor).shortComplex.ShortExact := by
  apply (fiberTangentSequence (k := k) s anchor).shortExact_of_local_lifts
  intro O q x
  obtain ⟨i, hi⟩ := U.covers x.val.val
  let Uf : Opens F := ⟨Subtype.val ⁻¹' (U.U i : Set X),
    (U.U i).isOpen.preimage continuous_subtype_val⟩
  let J := O ⊓ Uf
  let m (t : J) : E := (k.standardSplitting i ⟨t.val.val, t.property.2⟩).val
    (q.val ⟨t.val, t.property.1⟩)
  refine ⟨J, inf_le_left, ⟨x.property, hi⟩, ⟨m, ?_⟩, ?_⟩
  · intro y j hy
    let t : U.U i := ⟨y.val.val, y.property.2⟩
    have hstd : HolomorphicFrames.Regular (E := E)
        (HolomorphicFrames.homFrames k.baseFrame k.totalFrame)
        (fun x : U.U i => (k.standardSplitting i x).val) :=
      k.standardRegular C.transitions i
    obtain ⟨g, hg, D, hd, d, e, eg⟩ := hstd t j.val hy
    obtain ⟨h, hh, R, hR, l, r, eh⟩ := q.property ⟨y.val, y.property.1⟩ j hy
    let Df : Opens F := ⟨Subtype.val ⁻¹' (D : Set X), D.isOpen.preimage continuous_subtype_val⟩
    let W := Df ⊓ R
    have hW : W ≤ J := fun z hz => ⟨l hz.2, d hz.1⟩
    let p := k.chart j.val y.val.val
    let base := k.base j.val s
    have hs : p.1 = base := k.chart_fiber_fst s j.val y.val hy
    have hys : y.val.val ∈ (k.chart j.val).source := (k.source j.val).symm ▸ hy
    have hinv := (k.chart j.val).left_inv hys
    have hG : MDifferentiableAt 𝓘(ℂ, B × V) 𝓘(ℂ, B →L[ℂ] B × V)
        (g ∘ (k.chart j.val).symm) p := by
      apply MDifferentiableAt.comp p _ (C.inverseHol j.val ⟨y.val.val, hy⟩)
      rw [hinv]
      exact hg
    have hslice := (hasFDerivAt_prodMk_right (𝕜 := ℂ) base p.2).differentiableAt
    have hG' : DifferentiableAt ℂ (fun z => g ((k.chart j.val).symm (base, z))) p.2 := by
      have hp : (base, p.2) = p := Prod.ext hs.symm rfl
      have hG'' := mdifferentiableAt_iff_differentiableAt.mp hG
      rw [← hp] at hG''
      exact hG''.comp p.2 hslice
    let G : V → B × V := fun z => g ((k.chart j.val).symm (base, z)) (h z)
    have hEval : IsBoundedBilinearMap ℂ (fun p : (B →L[ℂ] B × V) × B => p.1 p.2) :=
      isBoundedBilinearMap_apply
    have hGfinal : DifferentiableAt ℂ G p.2 :=
      DifferentiableAt.comp p.2 (hEval.differentiableAt _) (hG'.prodMk hh)
    refine ⟨G, hGfinal, W, ⟨hd, hR⟩, hW, fun _ hw => r hw.2, ?_⟩
    intro z
    let zz : U.U j.val := ⟨z.val.val, e z.property.1⟩
    have hzs : z.val.val ∈ (k.chart j.val).source := (k.source j.val).symm ▸ zz.property
    have hpair : (base, (k.chart j.val z.val.val).2) = k.chart j.val z.val.val :=
      Prod.ext (k.chart_fiber_fst s j.val z.val zz.property).symm rfl
    change g ((k.chart j.val).symm (base, (k.chart j.val z.val.val).2))
      (h (k.chart j.val z.val.val).2) = k.totalD j.val zz (m ⟨z.val, hW z.property⟩)
    rw [hpair, (k.chart j.val).left_inv hzs, eg ⟨z.val.val, z.property.1⟩]
    have hb := eh ⟨z.val, z.property.2⟩
    change h (k.chart j.val z.val.val).2 =
      k.baseD j.val zz (q.val ⟨z.val, l z.property.2⟩) at hb
    rw [hb, HolomorphicFrames.homFrames_apply]
    change k.totalD j.val zz ((k.standardSplitting i ⟨z.val.val, d z.property.1⟩).val
      ((k.baseD j.val zz).symm (k.baseD j.val zz (q.val ⟨z.val, l z.property.2⟩)))) = _
    erw [ContinuousLinearEquiv.symm_apply_apply]
  · intro y
    exact (k.standardSplitting i ⟨y.val.val, y.property.2⟩).property
      (q.val ⟨y.val, y.property.1⟩)

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} F) :=
  SheafComparison.standardHasExt F

/-- The Kodaira–Spencer class at s in the direction v is the boundary of
the constant section v of the quotient in the restricted tangent sequence. -/
def kodairaSpencerAt (v : TangentSpace 𝓘(ℂ,B) s) :
    Sheaf.H.{u+1} (fiberTangentSequence (k := k) s anchor).vertical.sheaf 1 :=
  (fiberTangentSequence (k := k) s anchor).connecting (C.fiberTangentSequence_shortExact s anchor) (constantBaseVector (k := k) s anchor v)

/-- A relatively holomorphic horizontal lift annihilates the actual sheaf
connecting class on every fiber and in every tangent direction. -/
theorem kodairaSpencerAt_eq_zero (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (nabla : C.PureConnection) (relative : C.RelativelyHolomorphic nabla)
    (v : TangentSpace 𝓘(ℂ,B) s) :
    C.kodairaSpencerAt s anchor v = 0 :=
  (fiberTangentSequence (k := k) s anchor).connecting_eq_zero_of_lift (C.fiberTangentSequence_shortExact s anchor) (constantBaseVector (k := k) s anchor v)
    (C.horizontalFiberLift s anchor smooth nabla relative v) (fun x => (nabla.oneZero.lift x.val.val).property v)

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- Theorem 1.1: the closed curvature represents the tangent extension
class. Relative holomorphicity gives zero Kodaira–Spencer map on all fibers,
and identifies the closed form with the pulled-back mixed curvature. -/
theorem theorem_1_1 (h : C.LocalAnalysis) (nabla : C.PureConnection) :
    C.extensionClass = C.curvatureSheafClass (h.resolution C) nabla ∧
      (∀ relative : C.RelativelyHolomorphic nabla,
        (∀ (s : S) (x : Atlas.Fiber f s) (v : TangentSpace 𝓘(ℂ,B) s),
          C.kodairaSpencerAt s x v = 0) ∧
        C.curvature nabla = C.mixedRepresentative nabla relative) := by
  refine ⟨C.extension_eq_curvature h nabla, fun relative => ⟨?_, ?_⟩⟩
  · intro s x v
    exact C.kodairaSpencerAt_eq_zero s x h.smoothMatrix nabla relative v
  · exact (C.mixedRepresentative_eq_curvature nabla relative).symm

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
