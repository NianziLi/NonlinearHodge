import ComplexFiberBundle.Geometry.DolbeaultOperators.GeometricDbar
import ComplexFiberBundle.Cohomology.Dolbeault.SecondDolbeault

/-! # The local Dolbeault two-form in the adapted charts -/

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


/-- The exterior derivative of the scalar component of a coefficient-valued
one-form, in adapted coordinates. -/
def exteriorComponent (O : Opens X) (r : Raw Ω O) (i : ι) (a : B × Module.Dual ℂ V)
    (z u v : B × V) : ℂ :=
  LocalDolbeault.dbarOne (fun y w => k.oneFormCoordinate O i a w r y) z u v

theorem geometricDbar_germ (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf))
    (O : Opens X) (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i)
    (a : B × Module.Dual ℂ V) (v : B × V) :
    k.oneFormCoordinate O i a v (k.geometricDbar hinv trans O s).val =ᶠ[𝓝 (k.chart i x.val)]
      fun z => LocalDolbeault.dbar (coefficient (k.tests hinv) (hf) O s i a) z v := by
  classical
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  filter_upwards [k.eventually_inverse_mem O i x.property hi,
    k.eventually_inverse_mem (U.U i) i hi hi,
    (k.chart i).open_target.mem_nhds ((k.chart i).map_source hx)] with z hO hU ht
  let y : O := ⟨(k.chart i).symm z, hO⟩
  change (if h : _ ∈ O ∧ _ ∈ U.U i then _ else _) = _
  rw [dif_pos (And.intro hO hU)]
  have eq := k.geometricDbar_coordinate hinv trans O s i y hU a v
  rw [show k.chart i y.val = z from (k.chart i).right_inv ht] at eq
  exact eq

/-- The computed geometric differential has zero second Dolbeault derivative
in every chart and for every pair of directions and coefficient tests. -/
theorem exteriorComponent_geometricDbar (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E) (hf))
    (O : Opens X) (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i)
    (a : B × Module.Dual ℂ V) (u v : B × V) :
    k.exteriorComponent O (k.geometricDbar hinv trans O s).val i a (k.chart i x.val) u v = 0 := by
  let g := coefficient (k.tests hinv) (hf) O s i a
  have hM : ContDiffAt ℝ ∞ (coordinateMatrix (k.tests hinv) (hf) O s i) (k.chart i x.val) := s.property i x hi
  have hg : ContDiffAt ℝ 2 g (k.chart i x.val) := by
    unfold g
    rw [← component_coordinateMatrix]
    exact (((k.tests hinv).component i a).restrictScalars ℝ).contDiff.contDiffAt.comp _
      (hM.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  exact (LocalDolbeault.dbarOne_congr_germ
    (B := fun z w => LocalDolbeault.dbar g z w)
    (fun w => k.geometricDbar_germ hinv trans O s i x hi a w) u v).trans
      (LocalDolbeault.dbarOne_dbar hg u v)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
