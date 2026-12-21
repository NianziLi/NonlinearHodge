import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Splitting off the distinguished line and extending a smooth germ -/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault
open Filter Set Metric Topology
open scoped BoundedContinuousFunction ContDiff
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

namespace ParametricBar

/-- Extend a smooth germ before applying the parameter-dependent disk construction. -/
theorem globalize {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X} {f : X → Y} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨s, hs, _, hc, _, hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  let c : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let t := fun y => s y - 1
  have ht : ContDiff ℝ ∞ t := hc.sub contDiff_const
  refine ⟨fun y => c (t y) • f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport s
    · exact (c.contDiff.comp ht).contDiffAt.smul (hs hy)
    · apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      have hz' : c (t z) = 0 := c.zero_of_le_dist (by
        change s z = 0 at hz
        simp [c, t, hz])
      rw [hz', zero_smul]
  · have ht0 : Tendsto t (𝓝 x) (𝓝 0) := by
      simpa [t, hx] using ht.continuous.continuousAt (x := x) |>.tendsto
    filter_upwards [ht0.eventually c.eventuallyEq_one] with y hy
    change c (t y) = 1 at hy
    rw [hy, one_smul]

/-- An affine change of variables separating the line and the parameter. -/
def lineMap (v : E) (l : E →L[ℂ] ℂ) (r : ℝ) : E →L[ℂ] ℂ × E :=
  (r⁻¹ • l).prod (ContinuousLinearMap.id ℂ E - l.smulRight v)

def splitLine (x v : E) (l : E →L[ℂ] ℂ) (r : ℝ) (y : E) : ℂ × E :=
  lineMap v l r (y - x) + (0,x)

variable (x v : E) (l : E →L[ℂ] ℂ) (r : ℝ)

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ E] in
@[simp] theorem splitLine_self : splitLine x v l r x = (0,x) := by
  simp [splitLine]

theorem splitLine_join (hr : r ≠ 0) (y : E) :
    (splitLine x v l r y).2 + r • (splitLine x v l r y).1 • v = y := by
  change (y - x - l (y - x) • v + x) + r • (r⁻¹ • l (y - x) + 0) • v = y
  rw [add_zero, smul_assoc, smul_inv_smul₀ hr]
  abel

theorem splitLine_smooth : ContDiff ℝ ∞ (splitLine x v l r) := by
  unfold splitLine
  exact (((lineMap v l r).contDiff.restrict_scalars ℝ).comp
    (contDiff_id.sub contDiff_const)).add contDiff_const

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ E] in
theorem splitLine_deriv (y : E) :
    HasFDerivAt (splitLine x v l r) (lineMap v l r) y := by
  have hi : HasFDerivAt (fun z => z - x) (ContinuousLinearMap.id ℂ E) y :=
    (hasFDerivAt_id (𝕜 := ℂ) y).sub_const x
  exact (((lineMap v l r).hasFDerivAt).comp y hi).add_const (0,x)

theorem bar_splitLine_axis (hl : l v = 1) {f : ℂ × E → B} {y : E}
    (hf : DifferentiableAt ℝ f (splitLine x v l r y)) :
    barD (f ∘ splitLine x v l r) y v =
      r⁻¹ • barD (fun z => f (z, (splitLine x v l r y).2)) (splitLine x v l r y).1 1 := by
  let q := splitLine x v l r y
  have hd := splitLine_deriv x v l r y
  have hv : lineMap v l r v = r⁻¹ • ((1 : ℂ), (0 : E)) := by
    ext <;> simp [lineMap, hl]
  have hi : HasFDerivAt (fun z => (z,q.2))
      ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] E)) q.1 :=
    (hasFDerivAt_id (𝕜 := ℂ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have he := barD_comp_holomorphic (f := f) (g := fun z => (z,q.2)) (x := q.1)
    hf hi.differentiableAt 1
  rw [hi.fderiv] at he
  change barD (fun z => f (z,q.2)) q.1 1 = barD f q (1,0) at he
  rw [barD_comp_holomorphic hf hd.differentiableAt, hd.fderiv, hv, barD_smul_real_dir]
  exact congrArg (fun a : B => r⁻¹ • a) he.symm

theorem bar_splitLine_param {w : E} (hw : l w = 0) {f : ℂ × E → B} {y : E}
    (hf : DifferentiableAt ℝ f (splitLine x v l r y)) :
    barD (f ∘ splitLine x v l r) y w =
      barD (fun p => f ((splitLine x v l r y).1,p)) (splitLine x v l r y).2 w := by
  let q := splitLine x v l r y
  have hd := splitLine_deriv x v l r y
  have hv : lineMap v l r w = (0,w) := by
    ext <;> simp [lineMap, hw]
  have hi : HasFDerivAt (fun p => (q.1,p))
      ((0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
  have he := barD_comp_holomorphic (f := f) (g := fun p => (q.1,p)) (x := q.2)
    hf hi.differentiableAt w
  rw [hi.fderiv] at he
  rw [barD_comp_holomorphic hf hd.differentiableAt, hd.fderiv, hv]
  exact he.symm

end ParametricBar
end NonlinearBKNMorphism.Dolbeault
