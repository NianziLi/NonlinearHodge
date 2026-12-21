import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneCurvature
import NonlinearBKNMorphism.Geometry.Correspondence.SectionBounds
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernIso

/-!
# The hyperplane line with its metric in projective coordinates

The chosen homogeneous representative need not vary continuously.
On the nonvanishing locus of a denominator the metric is computed
from the normalized lift. Its local changes of frame are holomorphic
ratios, and the metric agrees under the resulting frame isomorphisms.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
attribute [local instance] projRealModel projRealTower underlying

open Coupling.Global Subfibrations Bochner

namespace Coordinates

variable {Y : ComplexManifold.{u}} {I : Type} [Fintype I] (c : Coordinates Y I)

local notation "F" => (V I →L[ℂ] ℂ)
local notation "R" => 𝓘(ℝ,Y.model)

/-- Logarithmic density of the hyperplane metric in the chosen representatives. -/
def hyperplaneLog (y : Y.carrier) := -Real.log (‖c.lift y‖ ^ 2)

/-- Squared norm of a linear section. -/
def hyperplaneNorm (U : F) (y : Y.carrier) := ‖U (c.lift y)‖ ^ 2 / ‖c.lift y‖ ^ 2

theorem hyperplaneNorm_pos (U : F) (y : Y.carrier) (h : U (c.lift y) ≠ 0) :
    0 < c.hyperplaneNorm U y :=
  div_pos (pow_pos (norm_pos_iff.mpr h) _) (pow_pos (norm_pos_iff.mpr (c.nonzero y)) _)

theorem hyperplaneNorm_smooth (U : F) (y : Y.carrier) (h : U (c.lift y) ≠ 0) :
    ContMDiffAt R 𝓘(ℝ,ℝ) ∞ (c.hyperplaneNorm U) y := by
  let g := fun x => (U (c.lift x))⁻¹ • c.lift x
  have hd : MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,V I) g {x | U (c.lift x) ≠ 0} :=
    fun x hx => (c.normalized_diff x U hx).mdifferentiableWithinAt
  have hs := smoothAt_of_complex ((holomorphic_smoothOn (c.open_nonzero U) hd).contMDiffAt
    ((c.open_nonzero U).mem_nhds h))
  have hn : g y ≠ 0 := smul_ne_zero (inv_ne_zero h) (c.nonzero y)
  have hq : ContDiffAt ℝ ∞ (fun z : V I => (‖z‖ ^ 2)⁻¹) (g y) :=
    (contDiff_norm_sq ℂ).contDiffAt.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have eq : c.hyperplaneNorm U = (fun z : V I => (‖z‖ ^ 2)⁻¹) ∘ g := by
    funext z
    simp only [hyperplaneNorm,Function.comp_apply,g,norm_smul,norm_inv,mul_pow,inv_pow,
      mul_inv_rev,inv_inv,div_eq_inv_mul]
  rw [eq]
  exact (contMDiffAt_iff_contDiffAt.mpr hq).comp y hs

theorem hyperplaneNorm_change (U W : F) (y : Y.carrier) (h : U (c.lift y) ≠ 0) :
    c.hyperplaneNorm W y =
      c.hyperplaneNorm U y * ‖W (c.lift y) / U (c.lift y)‖ ^ 2 := by
  rw [hyperplaneNorm,hyperplaneNorm,norm_div,div_pow]
  field_simp [norm_ne_zero_iff.mpr h]

theorem ratio_regular (U W : F) (y : Y.carrier) (h : U (c.lift y) ≠ 0) :
    Line.Regular (B := Y.model) (fun z => W (c.lift z) / U (c.lift z)) y := by
  have hd := c.section_diff (c.linear_mem W) y U h
  have hc := holomorphic_smoothOn (c.open_nonzero U)
    (g := fun z => W (c.lift z) / U (c.lift z))
    (fun z hz => (c.section_diff (c.linear_mem W) z U hz).mdifferentiableWithinAt)
  have hs := smoothAt_of_complex (hc.contMDiffAt ((c.open_nonzero U).mem_nhds h))
  exact ⟨hs,fun v => complexJ_mfderiv hd (hs.mdifferentiableAt (by simp)) v⟩

variable (a b : Y.carrier → (V I →L[ℂ] ℂ))
    (ha : ∀ x, a x (c.lift x) ≠ 0) (hb : ∀ x, b x (c.lift x) ≠ 0)

/-- Hyperplane line in any system of admissible linear frames. -/
def hyperplaneAtlas : Line.Atlas Y.model Y.carrier where
  U i := {x | a i (c.lift x) ≠ 0}
  opened i := c.open_nonzero (a i)
  center := ha
  g i j x := a j (c.lift x) / a i (c.lift x)
  reg i j x hi _ := c.ratio_regular (a i) (a j) x hi
  diag i x hi := div_self hi
  cocycle i j k x _ hj _ := by
    change a j (c.lift x) ≠ 0 at hj
    exact div_mul_div_cancel₀' hj _ _
  h i := c.hyperplaneNorm (a i)
  pos i x hi := c.hyperplaneNorm_pos (a i) x hi
  smooth i x hi := c.hyperplaneNorm_smooth (a i) x hi
  metric i j x hi _ := c.hyperplaneNorm_change (a i) (a j) x hi

def hyperplaneFrameIso : Line.Atlas.FrameIso
    (c.hyperplaneAtlas a ha) (c.hyperplaneAtlas b hb) where
  u i j x := a j (c.lift x) / b i (c.lift x)
  regular i j x hi _ := c.ratio_regular (b i) (a j) x hi
  ne _ _ _ hi hj := div_ne_zero hj hi
  left i j k x _ hj _ := by
    change b j (c.lift x) ≠ 0 at hj
    exact div_mul_div_cancel₀' hj _ _
  right i j k x _ hj _ := by
    change a j (c.lift x) ≠ 0 at hj
    exact div_mul_div_cancel₀' hj _ _

theorem hyperplane_c₁_eq :
    (c.hyperplaneAtlas a ha).c₁ = (c.hyperplaneAtlas b hb).c₁ := by
  let e := c.hyperplaneFrameIso a b ha hb
  have he : e.transport.h = (c.hyperplaneAtlas a ha).h := by
    funext i x
    exact (c.hyperplaneNorm_change (b x) (a i) x (hb x)).symm
  refine Eq.trans ?_ e.transport_c₁
  funext x
  simp only [Line.Atlas.c₁,Line.Atlas.weightChart,Line.Atlas.logWeight,he]
  rfl

def hyperplaneFrame (y : Y.carrier) : F := innerSL ℂ (c.lift y)

theorem hyperplaneFrame_ne (y : Y.carrier) : c.hyperplaneFrame y (c.lift y) ≠ 0 :=
  inner_self_ne_zero.mpr (c.nonzero y)

def hyperplaneLine : Line.Atlas Y.model Y.carrier :=
  c.hyperplaneAtlas c.hyperplaneFrame c.hyperplaneFrame_ne

end Coordinates
end NonlinearBKNMorphism.ProjectiveMonodromy
