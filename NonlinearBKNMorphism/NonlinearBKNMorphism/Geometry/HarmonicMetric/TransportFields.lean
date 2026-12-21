import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChartCenter

/-!
# Transport by section-centered coordinates

The frame depends smoothly on the base. We push forward arbitrary
fields with constant base component. Their first derivatives contain
a Hessian term that cancels in every commutator. Complex linearity of
the vertical derivatives is also preserved, including for the new
horizontal lifts of constant base directions.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace NonlinearBKNMorphism.HarmonicMetric.Gauge

set_option maxHeartbeats 900000

universe u
variable {B E : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℝ E] {U : Set B} (F : Gauge U E) (σ : B → E)
  (ho : IsOpen U) (hσ : ∀ t ∈ U, ContDiffAt ℝ ∞ σ t)
  {x : B × E} (hx : x.1 ∈ U)


def coord (x : B × E) : E := (F.forward σ x).2

def transport (v : B) (W : FieldCoeff B E) (y : B × E) : E :=
  let p := F.backward σ y
  fderiv ℝ (F.coord σ) p (v,W p)

def horizontal (v : B) := F.transport σ v 0

def verticalField (T : FieldForm B E) (v : B) := F.transport σ 0 (T v)

omit [FiniteDimensional ℝ E] in
theorem inverse_apply (x : B × E) : F.backward σ (F.forward σ x) = x := by
  simp [backward,forward]

omit [FiniteDimensional ℝ E] in
theorem transport_apply (v : B) (W : FieldCoeff B E) (x : B × E) :
    F.transport σ v W (F.forward σ x) = fderiv ℝ (F.coord σ) x (v,W x) := by
  simp only [transport,F.inverse_apply]

include hσ hx in
omit [FiniteDimensional ℝ E] in
theorem regular : ContDiffAt ℝ ∞ (F.coord σ) x :=
  (F.forward_smooth σ hσ x hx).snd

include hσ hx in
theorem verticalDerivative (a : E) :
    fderiv ℝ (F.coord σ) x (0,a) = F.map x.1 a := F.vertical σ hσ x hx a

include hσ hx in
omit [FiniteDimensional ℝ E] in
theorem forwardDerivative (v : B) (a : E) :
    fderiv ℝ (F.forward σ) x (v,a) = (v,fderiv ℝ (F.coord σ) x (v,a)) := by
  have h := (F.regular σ hσ hx).differentiableAt (by simp)
  exact DFunLike.congr_fun (hasFDerivAt_fst.prodMk h.hasFDerivAt).fderiv (v,a)

include hσ hx in
omit [FiniteDimensional ℝ E] in
theorem transport_diff (v : B) {W : FieldCoeff B E} (hW : DifferentiableAt ℝ W x) :
    DifferentiableAt ℝ (F.transport σ v W) (F.forward σ x) := by
  have hh := ((F.regular σ hσ hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h := hh.clm_apply ((differentiableAt_const v).prodMk hW)
  have d := (F.backward_smooth σ hσ (F.forward σ x) hx).differentiableAt (by simp)
  have h' : DifferentiableAt ℝ (fun y => fderiv ℝ (F.coord σ) y (v,W y))
      (F.backward σ (F.forward σ x)) := by rwa [F.inverse_apply σ x]
  exact h'.comp _ d

include hσ hx in
theorem transport_deriv (v : B) {W : FieldCoeff B E} (hW : DifferentiableAt ℝ W x)
    (w : B) (a : E) :
    fderiv ℝ (F.transport σ v W) (F.forward σ x)
      (w,fderiv ℝ (F.coord σ) x (w,a)) =
        fderiv ℝ (fderiv ℝ (F.coord σ)) x (w,a) (v,W x) +
          F.map x.1 (fderiv ℝ W x (w,a)) := by
  have hh := ((F.regular σ hσ hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h := hh.hasFDerivAt.clm_apply ((hasFDerivAt_const v x).prodMk hW.hasFDerivAt)
  have h' := (F.transport_diff σ hσ hx v hW).hasFDerivAt.comp x
    ((F.forward_smooth σ hσ x hx).differentiableAt (by simp)).hasFDerivAt
  have he : F.transport σ v W ∘ F.forward σ =
      fun p => fderiv ℝ (F.coord σ) p (v,W p) := funext (F.transport_apply σ v W)
  rw [he] at h'
  have e := DFunLike.congr_fun (h'.unique h) (w,a)
  rw [ContinuousLinearMap.comp_apply,F.forwardDerivative σ hσ hx] at e
  rw [← F.verticalDerivative σ hσ hx, add_comm]
  exact e

include hσ ho hx in
theorem hessian_vertical (v : B × E) (a : E) :
    fderiv ℝ (fderiv ℝ (F.coord σ)) x (0,Complex.I • a) v =
      Complex.I • fderiv ℝ (fderiv ℝ (F.coord σ)) x (0,a) v := by
  have hr := F.regular σ hσ hx
  have sym := hr.isSymmSndFDerivAt (by simp [minSmoothness]; infer_instance)
  have hh := (hr.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd (b : E) := hh.hasFDerivAt.clm_apply (hasFDerivAt_const ((0:B),b) x)
  have he : (fun p => fderiv ℝ (F.coord σ) p (0,Complex.I • a)) =ᶠ[𝓝 x]
      fun p => Complex.I • fderiv ℝ (F.coord σ) p (0,a) := by
    filter_upwards [(ho.preimage continuous_fst).eventually_mem hx] with p hp
    rw [F.verticalDerivative σ hσ hp,F.verticalDerivative σ hσ hp,map_smul]
  have e := (hd (Complex.I • a)).unique (((hd a).const_smul Complex.I).congr_of_eventuallyEq he)
  have h := DFunLike.congr_fun e v
  simp only [add_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply,smul_apply,zero_apply,
    map_zero,zero_add] at h
  rw [sym.eq,sym.eq (0,a) v]
  exact h

include hσ ho hx in
theorem transport_complex (v : B) {W : FieldCoeff B E} (hW : DifferentiableAt ℂ W x)
    (a : E) : fderiv ℝ (F.transport σ v W) (F.forward σ x) (0,Complex.I • a) =
      Complex.I • fderiv ℝ (F.transport σ v W) (F.forward σ x) (0,a) := by
  obtain ⟨b,rfl⟩ := (F.map x.1).surjective a
  have hh (d : E) := F.transport_deriv σ hσ hx v (hW.restrictScalars ℝ) 0 d
  have h (d : E) := hh d
  simp only [F.verticalDerivative σ hσ hx] at h
  have e : fderiv ℝ W x (0,Complex.I • b) = Complex.I • fderiv ℝ W x (0,b) := by
    rw [hW.fderiv_restrictScalars ℝ]
    simpa using (fderiv ℂ W x).map_smul Complex.I ((0:B),b)
  rw [← map_smul,h,h,F.hessian_vertical σ ho hσ hx,e,map_smul,smul_add]


include hσ hx in
theorem deriv_commutator (v w : B) {Y Z : FieldCoeff B E}
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    let y := F.forward σ x
    fderiv ℝ (F.transport σ w Z) y (v,F.transport σ v Y y) -
      fderiv ℝ (F.transport σ v Y) y (w,F.transport σ w Z y) =
        F.map x.1 (fderiv ℝ Z x (v,Y x) - fderiv ℝ Y x (w,Z x)) := by
  have sym := (F.regular σ hσ hx).isSymmSndFDerivAt (by simp [minSmoothness]; infer_instance)
  dsimp only
  rw [F.transport_apply,F.transport_apply,F.transport_deriv σ hσ hx _ hZ,
    F.transport_deriv σ hσ hx _ hY,sym.eq,map_sub]
  abel

include hσ hx in
theorem flat_horizontal (v w : B) :
    curvature (F.horizontal σ) v w (F.forward σ x) = 0 := by
  have h := F.deriv_commutator σ hσ hx v w
    (differentiableAt_const (0:E)) (differentiableAt_const (0:E))
  simp only [fderiv_fun_const,Pi.zero_apply,zero_apply,sub_self,map_zero] at h
  have split (b : B) (e : E) (A : (B × E) →L[ℝ] E) : A (b,e) = A (b,0) + A (0,e) := by
    rw [← map_add]
    simp
  rw [split v,split w] at h
  simp only [curvature,horizontal,base,vbracket,act,Pi.add_apply,Pi.sub_apply]
  rw [show (0 : FieldCoeff B E) = fun _ => (0:E) from rfl]
  convert h using 1
  abel

end NonlinearBKNMorphism.HarmonicMetric.Gauge
