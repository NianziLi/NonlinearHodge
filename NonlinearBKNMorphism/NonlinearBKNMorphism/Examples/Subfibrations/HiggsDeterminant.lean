import NonlinearBKNMorphism.Examples.Subfibrations.HiggsDegreeChoices

/-!
# The determinant line of the split rank-two bundle

The transition is the determinant of the full bundle transition. Its
metric is induced by the orthogonal sum of the two reference line metrics.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers

open Filter Complex Bochner Coupling.Global Subfibrations Arrow
open scoped Topology Manifold ContDiff

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (c : E.Centers) (h : E.Split) {a b : ι → ℂ → ℂ}
    (ha : LineMetric E 0 a) (hb : LineMetric E 1 b)

local instance detReal : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S
local notation "L₁" => c.line h ha
local notation "L₂" => c.line h hb

def determinant : Bochner.Line.Atlas ℂ S where
  U := (L₁).U
  opened := (L₁).opened
  center := (L₁).center
  g i j x := (E.g (c.idx j) (c.idx i) x).det
  reg i j x hi hj := by
    apply c.regular (i := c.idx j) hj
    simp only [Matrix.det_fin_two]
    have ht := E.hol (c.idx j) (c.idx i) x hj hi
    exact ((ht 0 0).mul (ht 1 1)).sub ((ht 0 1).mul (ht 1 0))
  diag i x hi := by rw [E.identity _ _ hi, Matrix.det_one]
  cocycle i j k x hi hj hk := by
    rw [← Matrix.det_mul,E.cocycle _ _ _ x hk hj hi]
  h i x := (L₁).h i x * (L₂).h i x
  pos i x hi := mul_pos ((L₁).pos i x hi) ((L₂).pos i x hi)
  smooth i x hi := ((L₁).smooth i x hi).mul ((L₂).smooth i x hi)
  metric i j x hi hj := by
    have ed : (E.g (c.idx j) (c.idx i) x).det = (L₁).g i j x * (L₂).g i j x := by
      rw [Matrix.det_fin_two,(h _ _ x hj hi).1,zero_mul,sub_zero]
      rfl
    rw [(L₁).metric i j x hi hj,(L₂).metric i j x hi hj,ed,norm_mul,mul_pow]
    ring

private theorem levi_sum {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) :
    levi (f + g) z = levi f z + levi g z := by
  have he : fderiv ℝ (f + g) =ᶠ[𝓝 z] fun w => fderiv ℝ f w + fderiv ℝ g w := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hg.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hy'
    exact fderiv_fun_add (hy.differentiableAt one_ne_zero) (hy'.differentiableAt one_ne_zero)
  have hs := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ht := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  apply two_ext
  intro v w
  rw [levi_apply (f := f + g) (hf.add hg),ContinuousAlternatingMap.add_apply,levi_apply hf,
    levi_apply hg,he.fderiv_eq,fderiv_fun_add hs ht]
  simp only [_root_.add_apply]
  ring

theorem determinant_c₁ : (c.determinant h ha hb).c₁ = (L₁).c₁ + (L₂).c₁ := by
  funext x
  have hx := mem_chart_source ℂ x
  have hh : (chartAt ℂ x).symm (chartAt ℂ x x) ∈ (L₁).U x := by
    rw [(chartAt ℂ x).left_inv hx]
    exact (L₁).center x
  have he : (c.determinant h ha hb).weightChart x x =ᶠ[𝓝 (chartAt ℂ x x)]
      (L₁).weightChart x x + (L₂).weightChart x x := by
    filter_upwards [((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hx)).eventually
      (((L₁).opened x).eventually_mem hh)] with w hw
    exact Real.log_mul ((L₁).pos _ _ hw).ne' ((L₂).pos _ _ hw).ne'
  have hs := (L₁).chart_log x ((chartAt ℂ x).map_source hx) hh
  have ht := (L₂).chart_log x ((chartAt ℂ x).map_source hx) hh
  simp only [Bochner.Line.Atlas.c₁,Pi.add_apply,levi_congr he,levi_sum hs ht,smul_add]
  rfl

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [CompactSpace S]
    (Ω : Subfibrations.TwoForm ℂ S)
    (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)

def totalDegree : ℝ := twoDegree Ω hΩ (c.determinant h ha hb).c₁

theorem totalDegree_eq :
    c.totalDegree h ha hb Ω hΩ = c.degree h ha Ω hΩ + c.degree h hb Ω hΩ := by
  have ha' := twoDegree_addScaled Ω hΩ (by simp) (L₁).smooth_c₁ (L₂).smooth_c₁ 1
  rw [totalDegree,determinant_c₁]
  simpa only [one_smul,one_mul] using! ha'

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers
