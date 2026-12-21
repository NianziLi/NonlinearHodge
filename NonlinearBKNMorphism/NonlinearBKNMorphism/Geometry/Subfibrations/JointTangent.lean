import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDifferential

/-!
# Detecting smoothness of a family of tangent vectors in a fiber product

The same test applies to smooth base change and to the product of
complex fiber bundles. A local extension of the preferred chart suffices.
-/

open scoped Manifold ContDiff Topology
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter Set

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

variable {D E F S M X : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace D M]
  [TopologicalSpace X] [ChartedSpace F X]
  {p : M → S} {f : X → S} [ChartedSpace E (Cartesian p f)]

local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

variable [IsManifold 𝓘(ℝ,D) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ (Cartesian p f)]
local notation "C" => Cartesian p f
local notation "TC" => TangentBundle IE C
local notation "TM" => TangentBundle IM M
local notation "TX" => TangentBundle IX X
local notation "IP" => ModelWithCorners.prod IM IX
local notation "TP" => TangentBundle IP (M × X)
local notation "TE" => ModelWithCorners.tangent IE
local notation "TD" => ModelWithCorners.tangent IM
local notation "TF" => ModelWithCorners.tangent IX
local notation "TQ" => ModelWithCorners.tangent IP

set_option maxHeartbeats 1300000

variable {G N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y₀ : Type*} [TopologicalSpace Y₀] [TopologicalSpace N] [ChartedSpace Y₀ N]
    {IN : ModelWithCorners ℝ G Y₀}

theorem Smooth.tangent_smooth_at (hi : Smooth D F E p f) (q : N → TC) (z : N)
    (ha : ContMDiffAt IN TD ∞ (tangentMap IE IM («over» p f) ∘ q) z)
    (hb : ContMDiffAt IN TF ∞ (tangentMap IE IX (forget p f) ∘ q) z) :
    ContMDiffAt IN TE ∞ q z := by
  let e := equivTangentBundleProd IM M IX X
  let i := (Subtype.val : C → M × X)
  have hQ : ContMDiffAt IN TQ ∞ (tangentMap IE IP i ∘ q) z := by
    have hh : ContMDiff ((TD).prod TF) TQ ∞ e.symm := contMDiff_equivTangentBundleProd_symm
    apply ((hh _).comp z (ha.prodMk hb)).congr_of_eventuallyEq
    filter_upwards with y
    change tangentMap IE IP i (q y) = e.symm _
    apply e.injective
    rw [e.apply_symm_apply]
    have d := mfderiv_prodMk ((hi.left (q y).1).mdifferentiableAt (by simp))
      ((hi.right (q y).1).mdifferentiableAt (by simp))
    change mfderiv IE IP i (q y).1 = _ at d
    unfold tangentMap
    simp only [Function.comp_apply,d]
    rfl
  let t := (q z).1
  let c := chartAt E t
  obtain ⟨r,hr,er⟩ := hi.read t
  have ht : t ∈ c.source := mem_chart_source E t
  have hd : ∀ᶠ y in 𝓝 t.val, MDifferentiableAt IP IE r y := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hr.of_le (by simp))] with y hy
    exact hy.mdifferentiableAt one_ne_zero
  have hT := (hr.contMDiffAt_tangentMap (X := tangentMap IE IP i (q z)) (m := ∞)
    (by simp)).comp z hQ
  have hl : ContinuousAt (fun y => (q y).1) z := by
    have h : ContinuousAt (fun y => (q y).1.val) z :=
      ((FiberBundle.continuousAt_totalSpace _ _).mp hQ.continuousAt).1
    exact tendsto_subtype_rng.mpr h
  have hc : ContMDiffAt IN TE ∞ (tangentMap IE IE c ∘ q) z := by
    change ContMDiffAt IN TE ∞ (tangentMap IE IE (chartAt E t) ∘ q) z
    rw [er]
    apply hT.congr_of_eventuallyEq
    filter_upwards [(continuous_subtype_val.continuousAt.comp hl).eventually hd] with y hy
    exact tangentMap_comp_at (q y) hy
      ((hi.inclusion _).mdifferentiableAt (by simp))
  have hi' := (contMDiffOn_chart_symm (I := IE) (x := t) (n := ∞)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source ht))
  apply ((hi'.contMDiffAt_tangentMap (X := tangentMap IE IE c (q z)) (m := ∞)
    (by simp)).comp z hc).congr_of_eventuallyEq
  filter_upwards [hl.eventually (c.open_source.eventually_mem ht)] with y hy
  have h₁ := (contMDiffOn_chart (I := IE) (x := t) (n := ∞)).contMDiffAt
    (c.open_source.mem_nhds hy)
  have h₂ := (contMDiffOn_chart_symm (I := IE) (x := t) (n := ∞)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hy))
  have hL := realD_left_inv c hy (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
  exact congrArg₂ (fun (x : C) (v : E) => (⟨x,v⟩ : TC)) (c.left_inv hy).symm
    (hL (show E from (q y).2)).symm

end NonlinearBKNMorphism.Subfibrations.Cartesian
