import ComplexFiberBundle.Geometry.DolbeaultOperators.GluedDbar
import ComplexFiberBundle.Geometry.DolbeaultOperators.DbarTransition

/-! # The intrinsic Dolbeault operator on vertical tangent Hom sections -/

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

def ambientCoeff (x : X) (c : Coeff x) : Amb x := (LinearMap.ker (df x)).subtype.comp c

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] in
/-- Reconstruction preserves any matrix taking values in the vertical block. -/
theorem pack_unpack (i : ι) (x : U.U i) (L : W) (h : ∀ b, (L b).1 = 0) :
    (frame).coord i x (ambientCoeff x.val (k.unpackMatrix i x L)) = L := by
  apply ContinuousLinearMap.ext
  intro b
  change (k.totalD i x) ((k.totalD i x).symm (0, (L ((k.baseD i x) ((k.baseD i x).symm b))).2)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (h b).symm rfl

omit [FiniteDimensional ℂ V] in
/-- The base row of the chart matrix of a vertical Hom section vanishes
identically, hence its antiholomorphic derivative also has zero base row. -/
theorem matrixDbar_vertical {O : Opens X} (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i)
    (v : B × V) (b : B) :
    ((LocalDolbeault.dbar (k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i)
      (k.chart i x.val) v) b).1 = 0 := by
  let M := k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i
  let L := ((ContinuousLinearMap.fst ℂ B V).comp (ContinuousLinearMap.apply ℂ (B × V) b))
  have hz : L ∘ M = 0 := by
    funext z
    classical
    simp only [Function.comp_apply, M, ambientMatrix]
    split
    next h =>
      let y : O := ⟨(k.chart i).symm z,h.1⟩
      let u : U.U i := ⟨y.val,h.2⟩
      change (k.totalD i u ((s.val y ((k.baseD i u).symm b)).val)).1 = 0
      erw [k.base_block, (s.val y _).property, map_zero]
    next => exact map_zero L
  have hM := (s.property i x hi).differentiableAt (by simp)
  have eq := LocalDolbeault.dbar_holomorphic_comp (f := M) L.differentiableAt hM v
  rw [hz, L.fderiv] at eq
  refine eq.symm.trans ?_
  change LocalDolbeault.dbar (fun _ : B × V => (0 : B)) (k.chart i x.val) v = 0
  rw [LocalDolbeault.dbar_eq_zero_of_differentiableAt (differentiableAt_const (0 : B))]
  rfl

/-- The coordinate local operators agree as actual semilinear forms on
every overlap. The frame transition multiplies the matrix derivative, while
the change of chart transports its tangent argument. -/
theorem dbarOverlap_of_holomorphic (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf)) : k.DbarOverlap := by
  intro O s i j x hi hj
  apply LinearMap.ext
  intro w
  let y : U.U i := ⟨x.val,hi⟩
  let z : U.U j := ⟨x.val,hj⟩
  let m := toAmbient (E := E) (B := B) (f := f) O s.val
  let a : Section k.smoothHomForms O := ⟨m,s.property⟩
  let Li := LocalDolbeault.dbar (k.ambientMatrix O m i) (k.chart i x.val) (k.totalD i y w)
  let Lj := LocalDolbeault.dbar (k.ambientMatrix O m j) (k.chart j x.val) (k.totalD j z w)
  have packi := k.pack_unpack i y Li (k.matrixDbar_vertical s i x hi _)
  have packj := k.pack_unpack j z Lj (k.matrixDbar_vertical s j x hj _)
  have h : Lj = k.matrixTransition i j (k.chart i x.val) Li :=
    k.matrixDbar_overlap hinv trans a i j x hi hj w
  rw [k.matrixTransition_at i j y hj, ← packi, LinearEquiv.symm_apply_apply, ← packj] at h
  have equal := ((frame).coord j z).injective h.symm
  apply LinearMap.ext
  intro b
  exact Subtype.ext (congrArg (fun l : Amb x.val => l b) equal)

/-- Canonical degree-zero differential on the actual smooth (0,1)-forms. -/
def geometricDbar (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf)) (O : Opens X) :=
  k.dbarZero hinv (k.dbarOverlap_of_holomorphic hinv trans) O

theorem geometricDbar_restrict (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf)) {O J : Opens X}
    (j : J ≤ O) (s : Section P O) :
    restrict k.smoothOneForms j (k.geometricDbar hinv trans O s) =
      k.geometricDbar hinv trans J (restrict P j s) :=
  k.dbarZero_restrict hinv _ j s

theorem geometricDbar_coordinate (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf))
    (O : Opens X) (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i)
    (a : B × Module.Dual ℂ V) (v : B × V) :
    (k.tests hinv).test i ⟨x.val,hi⟩ a v ((k.geometricDbar hinv trans O s).val x) =
      LocalDolbeault.dbar (coefficient (k.tests hinv) (hf) O s i a) (k.chart i x.val) v :=
  k.dbarZero_coordinate hinv _ O s i x hi a v

/-- Only the positive-degree differential and its two laws remain as
inputs on differential operators. -/
def calculusWithGeometricDbar (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf))
    (hs : ∀ O, k.holomorphicHomForms.regular O ≤ k.smoothHomForms.regular O)
    (T : Forms (TangentForms.Omega02 (E := E) (B := B) f))
    (d₁ : ∀ O, Section k.smoothOneForms O →ₗ[ℂ] Section T O)
    (natural : ∀ {O J : Opens X} (j : J ≤ O) (r : Section k.smoothOneForms O),
      restrict T j (d₁ O r) = d₁ J (restrict k.smoothOneForms j r))
    (square : ∀ O (s : Section P O), d₁ O (k.geometricDbar hinv trans O s) = 0) : Calculus k :=
  k.smoothChartCalculus T
    ⟨k.geometricDbar hinv trans, d₁, k.geometricDbar_restrict hinv trans, natural, square⟩
    hinv trans hs (k.geometricDbar_coordinate hinv trans)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
