import ComplexFiberBundle.Geometry.ComplexBundles.SmoothFormModel

/-! # The degree-zero Dolbeault differential in adapted tangent coordinates -/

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

/-- Convert a vertical coordinate vector into a vector in the kernel of
the actual tangent map. -/
def fromVerticalChart (i : ι) (x : U.U i) : V →ₗ[ℂ] LinearMap.ker (df x.val) :=
  ((k.totalD i x).symm.toLinearMap.comp (LinearMap.inr ℂ B V)).codRestrict _ (by
    intro v
    apply (k.baseD i x).injective
    erw [map_zero, ← k.base_block i x]
    exact congrArg Prod.fst ((k.totalD i x).apply_symm_apply (0,v)))

/-- Convert the vertical block of a coordinate Hom matrix back to the
coefficient bundle. -/
def unpackMatrix (i : ι) (x : U.U i) : W →ₗ[ℂ] Coeff x.val where
  toFun L := (k.fromVerticalChart i x).comp
    ((LinearMap.snd ℂ B V).comp (L.toLinearMap.comp (k.baseD i x).toLinearMap))
  map_add' L M := by
    apply LinearMap.ext
    intro b
    exact (k.fromVerticalChart i x).map_add (L (k.baseD i x b)).2 (M (k.baseD i x b)).2
  map_smul' c L := by
    apply LinearMap.ext
    intro b
    exact (k.fromVerticalChart i x).map_smul c (L (k.baseD i x b)).2

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
@[simp] theorem coefficientEval_unpack (i : ι) (x : U.U i) (a : B × Module.Dual ℂ V) (L : W) :
    k.coefficientEval i x a (k.unpackMatrix i x L) = a.2 ((L a.1).2) := by
  change a.2 ((k.totalD i x ((k.totalD i x).symm
    (0, (L (k.baseD i x ((k.baseD i x).symm a.1))).2))).2) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Actual local (0,1)-form computed from the antilinear part of the real
Fréchet derivative of the section matrix. -/
def localDbar (O : Opens X) (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    Ω x.val where
  toFun w := k.unpackMatrix i ⟨x.val,hi⟩
    (LocalDolbeault.dbar (k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i)
      ((k.chart i) x.val) (k.totalD i ⟨x.val,hi⟩ w))
  map_add' := by intro w v; erw [map_add, map_add, map_add]
  map_smul' := by
    intro c w
    erw [map_smul]
    change k.unpackMatrix i _ (LocalDolbeault.antiPart _ (c • _)) = _
    rw [LocalDolbeault.antiPart_smul, map_smul]
    rfl

theorem localDbar_component (hinv : k.InverseHolomorphic) (O : Opens X) (s : Section P O)
    (i : ι) (x : O) (hi : x.val ∈ U.U i) (a : B × Module.Dual ℂ V) (v : B × V) :
    k.frames.form i ⟨x.val,hi⟩ a v (k.localDbar O s i x hi) =
      LocalDolbeault.dbar (coefficient (k.tests hinv) (hf) O s i a) (k.chart i x.val) v := by
  let z := k.chart i x.val
  let x' : U.U i := ⟨x.val,hi⟩
  let M := k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i
  have hM : DifferentiableAt ℝ M z := (s.property i x hi).differentiableAt (by simp)
  let L := (k.tests hinv).component i a
  have eq := LocalDolbeault.dbar_holomorphic_comp (f := M) L.differentiableAt hM v
  rw [L.fderiv] at eq
  have hc : L ∘ M = coefficient (k.tests hinv) (hf) O s i a :=
    component_coordinateMatrix (k.tests hinv) (hf) O s i a
  rw [hc] at eq
  refine Eq.trans ?_ eq.symm
  change k.coefficientEval i x' a
    (k.unpackMatrix i x' (LocalDolbeault.dbar M z ((k.totalD i x') ((k.totalD i x').symm v)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, coefficientEval_unpack]
  rfl

omit [FiniteDimensional ℂ V] in
theorem localDbar_restrict {O J : Opens X} (j : J ≤ O) (s : Section P O)
    (i : ι) (x : J) (hi : x.val ∈ U.U i) :
    k.localDbar J (restrict P j s) i x hi = k.localDbar O s i ⟨x.val,j x.property⟩ hi := by
  apply LinearMap.ext
  intro v
  exact congrArg (fun L : B × V →L[ℝ] W => k.unpackMatrix i ⟨x.val,hi⟩
    (L (k.totalD i ⟨x.val,hi⟩ v))) (LocalDolbeault.dbar_congr_germ
      (k.ambientMatrix_restrict j (toAmbient (E := E) (B := B) (f := f) O s.val) i x hi))

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
