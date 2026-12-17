import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasExterior

/-! # Linearity, restriction and square zero of the glued differential -/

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


local notation "Ω₂" => TangentForms.Omega02 (E := E) (B := B) f

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
private theorem chart_germ {O : Opens X} (i : ι) (x : O) (hi : x.val ∈ U.U i)
    (pred : B × V → Prop) (h : ∀ y : O, y.val ∈ U.U i → pred (k.chart i y.val)) :
    ∀ᶠ z in 𝓝 (k.chart i x.val), pred z := by
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  filter_upwards [k.eventually_inverse_mem O i x.property hi, k.eventually_inverse_mem (U.U i) i hi hi,
    (k.chart i).open_target.mem_nhds ((k.chart i).map_source hx)] with z hO hU ht
  simpa only [(k.chart i).right_inv ht] using h ⟨(k.chart i).symm z,hO⟩ hU

private theorem oneMatrix_add_germ (O : Opens X) (r t : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (v : B × V) :
    (fun z => k.oneFormMatrix O (r + t).val i z v) =ᶠ[𝓝 (k.chart i x.val)]
      fun z => k.oneFormMatrix O r.val i z v + k.oneFormMatrix O t.val i z v := by
  apply k.chart_germ i x hi
  intro y hy
  dsimp only
  rw [k.oneFormMatrix_at O _ i y hy, k.oneFormMatrix_at O _ i y hy, k.oneFormMatrix_at O _ i y hy]
  change k.packCoeff i ⟨y.val,hy⟩ (r.val y _ + t.val y _) =
    k.packCoeff i ⟨y.val,hy⟩ _ + k.packCoeff i ⟨y.val,hy⟩ _
  exact map_add _ _ _

private theorem oneMatrix_smul_germ (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (c : ℂ) (v : B × V) :
    (fun z => k.oneFormMatrix O (c • r).val i z v) =ᶠ[𝓝 (k.chart i x.val)]
      fun z => c • k.oneFormMatrix O r.val i z v := by
  apply k.chart_germ i x hi
  intro y hy
  dsimp only
  rw [k.oneFormMatrix_at O _ i y hy, k.oneFormMatrix_at O _ i y hy]
  change k.packCoeff i ⟨y.val,hy⟩ (c • r.val y _) = c • k.packCoeff i ⟨y.val,hy⟩ _
  exact map_smul _ _ _

private theorem oneMatrix_restrict_germ {O J : Opens X} (j : J ≤ O) (r : Section k.smoothOneForms O)
    (i : ι) (x : J) (hi : x.val ∈ U.U i) (v : B × V) :
    (fun z => k.oneFormMatrix J (restrict k.smoothOneForms j r).val i z v) =ᶠ[𝓝 (k.chart i x.val)]
      fun z => k.oneFormMatrix O r.val i z v := by
  apply k.chart_germ i x hi
  intro y hy
  dsimp only
  rw [k.oneFormMatrix_at J _ i y hy, k.oneFormMatrix_at O _ i ⟨y.val,j y.property⟩ hy]
  rfl

private theorem oneMatrix_diff (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (w : B × V) :
    DifferentiableAt ℝ (fun z => k.oneFormMatrix O r.val i z w) (k.chart i x.val) :=
  ((k.contDiffAt_oneFormMatrix O r i x hi).clm_apply (contDiffAt_const (c := w))).differentiableAt (by simp)

theorem exteriorMatrix_add (O : Opens X) (r t : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (u v : B × V) :
    k.exteriorMatrix O (r + t) i (k.chart i x.val) u v =
      k.exteriorMatrix O r i (k.chart i x.val) u v + k.exteriorMatrix O t i (k.chart i x.val) u v :=
  (LocalDolbeault.dbarOne_congr_germ (k.oneMatrix_add_germ O r t i x hi) u v).trans
    (LocalDolbeault.dbarOne_add (k.oneMatrix_diff O r i x hi) (k.oneMatrix_diff O t i x hi) u v)

theorem exteriorMatrix_smul (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (c : ℂ) (u v : B × V) :
    k.exteriorMatrix O (c • r) i (k.chart i x.val) u v = c • k.exteriorMatrix O r i (k.chart i x.val) u v :=
  (LocalDolbeault.dbarOne_congr_germ (k.oneMatrix_smul_germ O r i x hi c) u v).trans
    (LocalDolbeault.dbarOne_const_smul (k.oneMatrix_diff O r i x hi) c u v)

theorem chartExterior_add (O : Opens X) (r t : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) :
    k.chartExterior O (r + t) i x hi = k.chartExterior O r i x hi + k.chartExterior O t i x hi := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  let y : U.U i := ⟨x.val, hi⟩
  exact (congrArg (k.unpackMatrix i y) (k.exteriorMatrix_add O r t i x hi
    (k.totalD i y u) (k.totalD i y v))).trans (map_add _ _ _)

theorem chartExterior_smul (O : Opens X) (c : ℂ) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) :
    k.chartExterior O (c • r) i x hi = c • k.chartExterior O r i x hi := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  let y : U.U i := ⟨x.val, hi⟩
  exact (congrArg (k.unpackMatrix i y) (k.exteriorMatrix_smul O r i x hi c
    (k.totalD i y u) (k.totalD i y v))).trans (map_smul _ _ _)

theorem chartExterior_restrict {O J : Opens X} (j : J ≤ O) (r : Section k.smoothOneForms O)
    (i : ι) (x : J) (hi : x.val ∈ U.U i) :
    k.chartExterior J (restrict k.smoothOneForms j r) i x hi =
      k.chartExterior O r i ⟨x.val,j x.property⟩ hi := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  let y : U.U i := ⟨x.val, hi⟩
  exact congrArg (k.unpackMatrix i y) (LocalDolbeault.dbarOne_congr_germ
    (k.oneMatrix_restrict_germ j r i x hi) (k.totalD i y u) (k.totalD i y v))

theorem chartExterior_square (hinv : k.InverseHolomorphic) (O : Opens X) (s : Section P O)
    (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    k.chartExterior O (k.canonicalDbar hinv O s) i x hi = 0 := by
  let M := k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i
  have hM : ContDiffAt ℝ ∞ M (k.chart i x.val) := s.property i x hi
  have hg (w : B × V) : (fun z => k.oneFormMatrix O (k.canonicalDbar hinv O s).val i z w) =ᶠ[𝓝 (k.chart i x.val)]
      fun z => LocalDolbeault.dbar M z w :=
    (k.oneFormMatrix_canonicalDbar hinv O s i x hi).mono (fun _ e => DFunLike.congr_fun e w)
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  erw [k.chartExterior_apply]
  change k.unpackMatrix i _ (LocalDolbeault.dbarOne _ _ _ _) = 0
  rw [LocalDolbeault.dbarOne_congr_germ hg, LocalDolbeault.dbarOne_dbar
    (hM.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))), map_zero]

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
