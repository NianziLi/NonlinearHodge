import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSmoothTotal
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleNormalizedChart
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleProductChart
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleIntegrableAtlas

/-! # Integration of the reconstructed Betti complex structure

The fixed Betti patch does not come with a complex structure on the
total space. The flat splitting first defines one on tangent spaces.
The product charts integrate it after restriction and a fixed linear
change of coordinates at the center of each chart.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2100000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (a : VariationAtlas.{u,v,w} D ι) {x y : D.total.carrier}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IP" => 𝓘(ℝ,S.model × V)

def bettiJ (x : D.total.carrier) : D.total.model →ₗ[ℝ] D.total.model :=
  (a.descend x).totalA

theorem bettiJ_square (x : D.total.carrier) (v : D.total.model) :
    a.bettiJ x (a.bettiJ x v) = -v := (a.laws x).totalA_square v

theorem bettiJ_marked (P : BettiPatch D V) (hc : a.CompatibleAt P y) (v : D.total.model) :
    P.db y (a.bettiJ y v) = P.J (P.db y v) := by
  let r := a.descend y
  have hs (μ : S.model) : P.db y (r.gm.val μ) = 0 :=
    (a.gm_horizontal_iff P.marking (a.compatible_marking P hc) _).mp ⟨μ,rfl⟩
  have hv : P.db y (r.verticalPart v).val = P.db y v := by
    change P.db y (v - (show D.total.model from r.gm.val (proj (D := D) y v))) = _
    rw [map_sub,hs,sub_zero]
  change P.db y (r.totalA v) = _
  erw [r.totalA_apply,map_add,hs,zero_add]
  exact (a.compatible_A P hc (r.verticalPart v)).trans (congrArg P.J hv)

theorem product_intertwines (P : BettiPatch D V)
    (hy : y ∈ (P.marking.productChart x).source) (hc : a.CompatibleAt P y) (v : D.total.model) :
    let d := mfderiv IX IP (P.marking.productChart x) y
    d (a.bettiJ y v) = ((Complex.I • (LinearMap.id : S.model →ₗ[ℝ] S.model)).prodMap
      P.J.toLinearMap) (d v) := by
  dsimp only
  erw [P.marking.productChart_deriv hy (a.bettiJ y v),P.marking.productChart_deriv hy v]
  apply Prod.ext
  · let e := mfderiv IB IB (chartAt S.model (D.projection x)) (D.projection y)
    change e (proj (D := D) y ((a.descend y).totalA v)) =
      Complex.I • (show S.model from e (proj (D := D) y v))
    have hp : proj (D := D) y ((a.descend y).totalA v) = Complex.I • proj (D := D) y v :=
      (a.descend y).totalA_projects v
    rw [hp]
    exact P.marking.product_base_complex hy _
  · exact a.bettiJ_marked P hc v

theorem exists_betti_chart (h : a.SmoothPatches) (x : D.total.carrier) :
    ∃ e : OpenPartialHomeomorph D.total.carrier D.total.model, x ∈ e.source ∧
      (∀ y ∈ e.source, ContMDiffAt IX IX ∞ e y) ∧
      (∀ z ∈ e.target, ContMDiffAt IX IX ∞ e.symm z) ∧
      ∀ y ∈ e.source, ∀ v : D.total.model, mfderiv IX IX e y (a.bettiJ y v) =
        Complex.I • (show D.total.model from mfderiv IX IX e y v) := by
  obtain ⟨i,hi,P,hP⟩ := h x
  have hx := (a.compatible_marking P hP.self_of_nhds).1
  exact exists_normalized_chart D.total (P.marking.productChart x) x
    {y | a.CompatibleAt P y} (a.laws x).totalTwist
    ((Complex.I • (LinearMap.id : S.model →ₗ[ℝ] S.model)).prodMap P.J.toLinearMap) a.bettiJ
    (P.marking.productChart_mem hx) hP
    (fun _ hy => P.marking.productChart_smooth hy)
    (fun _ hz => P.marking.productChart_inverse hz)
    (fun _ hy hc => a.product_intertwines P hy hc) (a.laws x).totalTwist_intertwines

/-- A genuine complex atlas with the prescribed action on the original
real tangent, obtained from just the compatible local Betti patches. -/
def bettiAtlas (h : a.SmoothPatches) : IntegrableAtlas D.total a.bettiJ where
  chart x := (a.exists_betti_chart h x).choose
  mem x := (a.exists_betti_chart h x).choose_spec.1
  forward x := (a.exists_betti_chart h x).choose_spec.2.1
  inverse x := (a.exists_betti_chart h x).choose_spec.2.2.1
  intertwine x := (a.exists_betti_chart h x).choose_spec.2.2.2

theorem betti_integrable (h : a.SmoothPatches) :
    Nonempty (IntegrableAtlas D.total a.bettiJ) := ⟨a.bettiAtlas h⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
