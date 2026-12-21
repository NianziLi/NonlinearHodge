import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryReconstruction

/-!
# Smooth adapted coefficients in a fixed real symmetry bundle

The Chern shift is taken in the real form of the unitary charts.
The parameter derivatives of every order of a difference remain in
that same real form. Hence both directions of the shift respect the
smoothness requirements of the ordinary Simpson mechanism.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson
open Filter
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric.ChernShift

universe u

variable {S Y : ComplexManifold.{u}} {K : SymmetrySpace Y} {U : Set S.carrier}

private theorem eval_center (V : FieldOn Y) (y : Y.carrier) :
    fieldInChart Y V y (center Y y) = V y := by
  have he : unchart Y y (center Y y) = y :=
    (chartAt Y.model y).left_inv (mem_chart_source _ _)
  have h : (fun z => chartAt Y.model y (unchart Y y z)) =ᶠ[𝓝 (center Y y)] id := by
    filter_upwards [(chartAt Y.model y).open_target.eventually_mem
      ((chartAt Y.model y).map_source (mem_chart_source _ _))] with z hz
    exact (chartAt Y.model y).right_inv hz
  simp only [fieldInChart,he,changeTangent]
  unfold center at h
  rw [h.fderiv_eq,fderiv_id]
  rfl

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {a b : E → K.model.carrier}

private theorem eval_smooth (ha : SmoothInSpace K a x) (y : Y.carrier) :
    let _ := NormedSpace.restrictScalars ℝ ℂ Y.model
    ContDiffAt ℝ ∞ (fun z => K.realize (a z) y) x := by
  let _ : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  have h : ContDiffAt ℝ ∞ (fun p : E × Y.model =>
      fieldInChart Y (K.realize (a p.1)) y p.2) (x,center Y y) := ha.1 y
  have f : ContDiffAt ℝ ∞ (fun z : E => (z,center Y y)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  refine (h.comp x f).congr_of_eventuallyEq (.of_forall fun z => ?_)
  exact (eval_center (K.realize (a z)) y).symm

theorem smoothInSpace_sub (ha : SmoothInSpace K a x) (hb : SmoothInSpace K b x) :
    SmoothInSpace K (fun z => a z - b z) x := by
  let _ : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  constructor
  · intro y
    refine ((ha.1 y).sub (hb.1 y)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only [realize_sub,fieldInChart,Pi.sub_apply,map_sub]
  · intro n v
    have h :
        parameterDerivative Y (fun z => K.realize (a z - b z)) x n v =
        parameterDerivative Y (fun z => K.realize (a z)) x n v -
        parameterDerivative Y (fun z => K.realize (b z)) x n v := by
      funext y
      have h₁ : ContDiffAt ℝ n (fun z => K.realize (a z) y) x :=
        (eval_smooth ha y).of_le (by simp)
      have h₂ : ContDiffAt ℝ n (fun z => K.realize (b z) y) x :=
        (eval_smooth hb y).of_le (by simp)
      simp only [parameterDerivative,realize_sub,Pi.sub_apply]
      exact congrArg (fun M => M v) (iteratedFDeriv_sub_apply h₁ h₂)
    rw [h]
    exact K.sub_mem (ha.2 n v) (hb.2 n v)

end

theorem model_sub {a b : ModelForm S K.model}
    (ha : SmoothModelForm S K U a) (hb : SmoothModelForm S K U b) :
    SmoothModelForm S K U (a - b) := by
  let _ : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  intro s hs
  refine ⟨?_,?_,fun v => smoothInSpace_sub ((ha s hs).2.2 v) ((hb s hs).2.2 v)⟩
  · intro v w
    simp only [Pi.sub_apply,(ha s hs).1,(hb s hs).1]
    abel
  · intro r v
    simp only [Pi.sub_apply,(ha s hs).2.1,(hb s hs).2.1,smul_sub]

theorem model_add {a b : ModelForm S K.model}
    (ha : SmoothModelForm S K U a) (hb : SmoothModelForm S K U b) :
    SmoothModelForm S K U (a + b) := by
  simpa only [sub_self,zero_sub,sub_neg_eq_add] using
    model_sub ha (model_sub (model_sub ha ha) hb)

variable {t : ℂ} {a b : FieldForm S Y}

private theorem smoothAt_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : E → F} {x : E}
    (hf : smoothAtR f x) (hg : smoothAtR g x) : smoothAtR (fun z => f z - g z) x := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  exact (show ContDiffAt ℝ ∞ f x from hf).sub (show ContDiffAt ℝ ∞ g x from hg)

theorem type_sub (ha : FormOfType S Y U t a) (hb : FormOfType S Y U t b) :
    FormOfType S Y U t (a - b) := by
  constructor
  · intro s hs v y
    simp only [fieldInChart,Pi.sub_apply,map_sub]
    exact smoothAt_sub (ha.1 s hs v y) (hb.1 s hs v y)
  · intro s hs y
    obtain ⟨⟨ha₁,ha₂⟩,ha₃⟩ := ha.2 s hs y
    obtain ⟨⟨hb₁,hb₂⟩,hb₃⟩ := hb.2 s hs y
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro v w
      simp only [Pi.sub_apply,ha₁,hb₁]
      abel
    · intro r v
      simp only [Pi.sub_apply,ha₂,hb₂,smul_sub]
    · intro v
      simp only [Pi.sub_apply,ha₃,hb₃,smul_sub]

theorem type_add (ha : FormOfType S Y U t a) (hb : FormOfType S Y U t b) :
    FormOfType S Y U t (a + b) := by
  simpa only [sub_self,zero_sub,sub_neg_eq_add] using
    type_sub ha (type_sub (type_sub ha ha) hb)

end NonlinearBKNMorphism.HarmonicMetric.ChernShift
