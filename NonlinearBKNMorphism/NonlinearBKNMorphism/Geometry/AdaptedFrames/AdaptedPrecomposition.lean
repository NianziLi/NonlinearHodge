import NonlinearBKNMorphism.Geometry.AtiyahClass.AdaptedChartComparison
import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedKernel
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultComposition

/-! # The degree-zero Leibniz law in the adapted tangent frames -/

noncomputable section

open TopologicalSpace Filter
open scoped Manifold Topology

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

local notation "P" => verticalForms (E := E) (B := B) (f := f) C.smoothHom
local notation "J" => k.tests C.inverseHol
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame
local notation "bf" => HolomorphicFrames.homFrames k.baseFrame k.baseFrame

/-- The local matrix of a holomorphic base endomorphism. -/
def baseMatrix (O : Opens X) (q : k.holomorphicSequence.base.sections O) (i : ι)
    (z : B × V) : B →L[ℂ] B := by
  classical
  let x := (k.chart i).symm z
  exact if h : x ∈ O ∧ x ∈ U.U i then (bf).coord i ⟨x, h.2⟩ (q.val ⟨x, h.1⟩) else 0

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] in
theorem baseMatrix_at (O : Opens X) (q : k.holomorphicSequence.base.sections O)
    (i : ι) (x : O) (hi : x.val ∈ U.U i) (b : B) :
    baseMatrix (k := k) O q i (k.chart i x.val) b =
      k.baseD i ⟨x.val, hi⟩ (q.val x ((k.baseD i ⟨x.val, hi⟩).symm b)) := by
  classical
  have hm : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  have h := (k.chart i).left_inv hm
  unfold baseMatrix
  simp only [dite_eq_left (h.symm ▸ And.intro x.property hi)]
  let y : O := ⟨(k.chart i).symm (k.chart i x.val), h.symm ▸ x.property⟩
  let yy : U.U i := ⟨y.val, by change (k.chart i).symm (k.chart i x.val) ∈ U.U i; rw [h]; exact hi⟩
  change k.baseD i yy (q.val y ((k.baseD i yy).symm b)) = _
  rw [show y = x from Subtype.ext h, show yy = ⟨x.val, hi⟩ from Subtype.ext h]

include C in
theorem differentiableAt_baseMatrix (O : Opens X) (q : k.holomorphicSequence.base.sections O)
    (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    DifferentiableAt ℂ (baseMatrix (k := k) O q i) (k.chart i x.val) := by
  classical
  have hq : HolomorphicFrames.Regular (E := E) bf q.val := q.property
  obtain ⟨g, hg, D, hD, d, di, eq⟩ := hq x i hi
  have hm : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  have hinv := (k.chart i).left_inv hm
  have hc := C.inverseHol i ⟨x.val, hi⟩
  have hglobal : MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,B →L[ℂ] B)
      (g ∘ (k.chart i).symm) (k.chart i x.val) := by
    apply MDifferentiableAt.comp _ _ hc
    rw [hinv]
    exact hg
  have hd : ∀ᶠ z in 𝓝 (k.chart i x.val), (k.chart i).symm z ∈ D :=
    hc.continuousAt (D.isOpen.mem_nhds (hinv.symm ▸ hD))
  apply (mdifferentiableAt_iff_differentiableAt.mp hglobal).congr_of_eventuallyEq
  filter_upwards [hd] with z hz
  simp only [baseMatrix, Function.comp_apply]
  split
  · exact (eq ⟨_, hz⟩).symm
  · rename_i hn
    exact (hn ⟨d hz, di hz⟩).elim

theorem coordinateMatrix_precomp (O : Opens X) (a : Section P O)
    (q : k.holomorphicSequence.base.sections O)
    (reg : (fun x : O => (a.val x).comp (q.val x)) ∈ (P).regular O) (i : ι) :
    coordinateMatrix J hf O ⟨fun x => (a.val x).comp (q.val x), reg⟩ i =
      fun z => (coordinateMatrix J hf O a i z).comp (baseMatrix (k := k) O q i z) := by
  funext z
  classical
  simp only [coordinateMatrix, baseMatrix, Atlas.tests]
  by_cases hz : (k.chart i).symm z ∈ O ∧ (k.chart i).symm z ∈ U.U i
  · erw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
    apply ContinuousLinearMap.ext
    intro w
    let x : U.U i := ⟨(k.chart i).symm z, hz.2⟩
    let y : O := ⟨x.val, hz.1⟩
    change k.totalD i x ((a.val y (q.val y ((k.baseD i x).symm w))).val) =
      k.totalD i x ((a.val y ((k.baseD i x).symm
        (k.baseD i x (q.val y ((k.baseD i x).symm w))))).val)
    erw [ContinuousLinearEquiv.symm_apply_apply]
  · erw [dite_eq_right hz, dite_eq_right hz, dite_eq_right hz]
    simp

/-- The degree-zero Leibniz identity is forced by the all-open coordinate
rule. The regularity of the precomposed section is a separate input. -/
theorem dbar_precomposition
    (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (O : Opens X) (a : Section P O) (q : k.holomorphicSequence.base.sections O)
    (reg : (fun x : O => (a.val x).comp (q.val x)) ∈ (P).regular O)
    (x : O) (v : TangentSpace 𝓘(ℂ,E) x.val) :
    ((C.dbar.d0 O ⟨fun y => (a.val y).comp (q.val y), reg⟩).val x) v =
      (((C.dbar.d0 O a).val x) v).comp (q.val x) := by
  obtain ⟨i, hi⟩ := U.covers x.val
  let y : U.U i := ⟨x.val, hi⟩
  let p := k.chart i x.val
  let w := k.totalD i y v
  let A := coordinateMatrix J hf O a i
  let Q := baseMatrix (k := k) O q i
  let aq : Section P O := ⟨fun y => (a.val y).comp (q.val y), reg⟩
  have ha : DifferentiableAt ℝ A p := smooth O a i x hi
  have hq : DifferentiableAt ℂ Q p := C.differentiableAt_baseMatrix O q i x hi
  have haq : DifferentiableAt ℝ (coordinateMatrix J hf O aq i) p := smooth O aq i x hi
  apply k.coefficient_ext i y
  rintro ⟨b, φ⟩
  let b' := Q p b
  have hb' : (k.baseD i y).symm b' = q.val x ((k.baseD i y).symm b) := by
    change (k.baseD i y).symm (baseMatrix (k := k) O q i (k.chart i x.val) b) = _
    erw [baseMatrix_at (k := k) O q i x hi b, ContinuousLinearEquiv.symm_apply_apply]
  have compare (r : Section P O) (hr : DifferentiableAt ℝ (coordinateMatrix J hf O r i) p)
      (idx : B × Module.Dual ℂ V) :
      k.coefficientEval i y idx (((C.dbar.d0 O r).val x) v) =
        (J).component i idx (LocalDolbeault.dbar (coordinateMatrix J hf O r i) p w) := by
    have hl := C.coordinateLaw O r i x hi idx w
    have hd := LocalDolbeault.dbar_holomorphic_comp ((J).component i idx).differentiableAt hr w
    rw [((J).component i idx).fderiv, component_coordinateMatrix] at hd
    have he : (J).test i y idx w ((C.dbar.d0 O r).val x) =
        k.coefficientEval i y idx (((C.dbar.d0 O r).val x) v) := by
      change k.coefficientEval i y idx
        (((C.dbar.d0 O r).val x) ((k.totalD i y).symm (k.totalD i y v))) = _
      erw [ContinuousLinearEquiv.symm_apply_apply]
    exact he.symm.trans (hl.trans hd)
  change k.coefficientEval i y (b, φ) (((C.dbar.d0 O aq).val x) v) = _
  rw [compare aq haq (b, φ), coordinateMatrix_precomp]
  change (J).component i (b, φ) (LocalDolbeault.dbar (fun z => (A z).comp (Q z)) p w) = _
  have hc := LocalDolbeault.dbar_operator_comp (f := A) (q := Q) ha hq w
  exact (congrArg ((J).component i (b, φ)) hc).trans (by
    have he : k.coefficientEval i y (b, φ) ((((C.dbar.d0 O a).val x) v).comp (q.val x)) =
        k.coefficientEval i y (b', φ) (((C.dbar.d0 O a).val x) v) := by
      change φ ((k.totalD i y ((((C.dbar.d0 O a).val x) v)
        (q.val x ((k.baseD i y).symm b))).val).2) =
        φ ((k.totalD i y ((((C.dbar.d0 O a).val x) v) ((k.baseD i y).symm b')).val).2)
      rw [hb']
    exact ((compare a ha (b', φ)).symm.trans he.symm))

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
