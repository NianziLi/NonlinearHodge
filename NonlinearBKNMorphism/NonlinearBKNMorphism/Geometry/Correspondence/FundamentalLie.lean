import NonlinearBKNMorphism.Geometry.Coupling.NormalizedMoment
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Fundamental vector fields of a smooth left action

For the inverse orbit convention in `NormalizedMoment`, fundamental
fields preserve the bracket defined by differentiating conjugation.
We use smooth local coordinates and symmetry of the second derivative.
No symplectic form, compactness or effectiveness is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Bundle Filter Set VectorField
open scoped Manifold Topology ContDiff

variable {K L Y E : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [MulAction K Y]
    [LieGroup 𝓘(ℝ,L) ∞ K] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ K Y]

local notation "IL" => 𝓘(ℝ,L)
local notation "JE" => 𝓘(ℝ,E)


section Coordinates
omit [LieGroup 𝓘(ℝ,L) ∞ K] [IsManifold 𝓘(ℝ,E) ∞ Y] [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ K Y]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

theorem pull_deriv {x y : X} (hy : y ∈ (chartAt E x).source)
    {g : X → F} (hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) g y) (v : E) :
    fderiv ℝ (g ∘ (chartAt E x).symm) (chartAt E x y)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) y v) =
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g y v := by
  let e := chartAt E x
  have hi := (mdifferentiable_chart (I := 𝓘(ℝ,E)) x).symm.mdifferentiableAt (e.map_source hy)
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ,E)) x).mdifferentiableAt hy
  have hb : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) (g ∘ e.symm) (e y) :=
    MDifferentiableAt.comp (e y) (by rw [e.left_inv hy]; exact hg) hi
  have hd := mfderiv_comp y hb hc
  have he : (g ∘ e.symm) ∘ e =ᶠ[𝓝 y] g := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    simp only [Function.comp_apply,e.left_inv hz]
  rw [he.mfderiv_eq,mfderiv_eq_fderiv] at hd
  exact (DFunLike.congr_fun hd v).symm

theorem chart_self (x : X) (v : E) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) x v = v :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := x)) v

theorem coord_deriv {x : X} {g : X → F}
    (hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) g x) (v : E) :
    fderiv ℝ (g ∘ (chartAt E x).symm) (chartAt E x x) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x v := by
  simpa only [chart_self] using pull_deriv (mem_chart_source E x) hg v
end Coordinates


section Mixed
omit [LieGroup IL ∞ K] [IsManifold JE ∞ Y] [ContMDiffSMul IL JE ∞ K Y]

private theorem mixed {p : L} {F : L × L → E} {w : L → L}
    (hF : ContDiffAt ℝ ∞ F (p,p)) (hw : DifferentiableAt ℝ w p)
    (a : L) :
    fderiv ℝ (fun x => fderiv ℝ (fun t => F (x,t)) p (w x)) p a -
      fderiv ℝ (fun x => fderiv ℝ (fun t => F (t,x)) p a) p (w p) =
      fderiv ℝ (fun t => F (p,t)) p (fderiv ℝ w p a) := by
  have h : ∀ᶠ z in 𝓝 (p,p), DifferentiableAt ℝ F z :=
    ((hF.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ F) (p,p) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hF.isSymmSndFDerivAt (by simp)
  have l (x : L) := (hasFDerivAt_id (𝕜 := ℝ) (x := p)).prodMk (hasFDerivAt_const x p (𝕜 := ℝ))
  have r (x : L) := (hasFDerivAt_const x p (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x := p))
  have el : (fun x => fderiv ℝ (fun t => F (t,x)) p a) =ᶠ[𝓝 p]
      (fun x => fderiv ℝ F (p,x) (a,0)) := by
    filter_upwards [(r p).continuousAt.eventually h] with x hx
    exact DFunLike.congr_fun (hx.hasFDerivAt.comp p (l x)).fderiv a
  have er : (fun x => fderiv ℝ (fun t => F (x,t)) p (w x)) =ᶠ[𝓝 p]
      (fun x => fderiv ℝ F (x,p) (0,w x)) := by
    filter_upwards [(l p).continuousAt.eventually h] with x hx
    exact DFunLike.congr_fun (hx.hasFDerivAt.comp p (r x)).fderiv (w x)
  have hl := (hf.hasFDerivAt.comp p (r p)).clm_apply (hasFDerivAt_const (a,0) p)
  have hr := (hf.hasFDerivAt.comp (f := fun x => (x,p)) p (l p)).clm_apply
    ((hasFDerivAt_const (0 : L) p).prodMk hw.hasFDerivAt)
  rw [el.fderiv_eq, er.fderiv_eq]
  rw [show fderiv ℝ (fun t => F (p,t)) p = _ from
    ((h.self_of_nhds.hasFDerivAt.comp p (r p)).fderiv)]
  erw [hl.fderiv, hr.fderiv]
  change fderiv ℝ F (p,p) (0,fderiv ℝ w p a) +
      fderiv ℝ (fderiv ℝ F) (p,p) (a,0) (0,w p) -
    (fderiv ℝ F (p,p) 0 + fderiv ℝ (fderiv ℝ F) (p,p) (0,w p) (a,0)) = _
  rw [map_zero, zero_add, hs (a,0) (0,w p), add_sub_cancel_right]
  rfl
end Mixed


omit [MulAction K Y] [ContMDiffSMul IL JE ∞ K Y] in
private theorem parametrized {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Y} (f : Y → K → F) (b : L)
    (hf : ContDiffAt ℝ ∞
      (fun t : E × L => f ((chartAt E x).symm t.1) ((chartAt L (1 : K)).symm t.2))
      (chartAt E x x, chartAt L (1 : K) 1))
    (hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt IL 𝓘(ℝ,F) (f y) 1) :
    ContMDiffAt JE 𝓘(ℝ,F) ∞ (fun y => mfderiv IL 𝓘(ℝ,F) (f y) 1 b) x := by
  let c := chartAt L (1 : K)
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hg : ContDiffAt ℝ ∞
      (fun v => fderiv ℝ (f (e.symm v) ∘ c.symm) (c 1) b) (e x) :=
    (ContDiffAt.fderiv (f := fun v => f (e.symm v) ∘ c.symm)
      (g := fun _ => c 1) (m := ∞) hf contDiffAt_const (by simp)).clm_apply contDiffAt_const
  apply (hg.contMDiffAt.comp x
    ((contMDiffOn_chart (I := JE) (x := x) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds hx))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx, hd] with y hy h
  simp only [Function.comp_apply, e.left_inv hy]
  exact (coord_deriv h b).symm


omit [IsManifold JE ∞ Y] in
theorem smooth_inverse_orbit (y : Y) :
    ContMDiff IL JE ∞ (fun g : K => g⁻¹ • y) :=
  (contMDiff_id (I := IL) (M := K) (n := ∞)).inv.smul contMDiff_const

private theorem smooth_conjugation (g : K) :
    ContMDiff IL IL ∞ (fun k : K => g * k * g⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

omit [MulAction K Y] [ContMDiffSMul IL JE ∞ K Y] [LieGroup IL ∞ K] [IsManifold JE ∞ Y] in
private theorem coord_comp {f : Y → E} {g : K → Y}
    (hf : MDifferentiableAt JE JE f (g 1)) (hg : MDifferentiableAt IL JE g 1) (b : L) :
    mfderiv IL JE (f ∘ g) 1 b =
      mfderiv JE JE f (g 1) (mfderiv IL JE g 1 b) :=
  DFunLike.congr_fun (mfderiv_comp 1 hf hg) b

private theorem smooth_center_inv (x : Y) :
    ContMDiffAt JE JE ∞ (chartAt E x).symm (chartAt E x x) :=
  (contMDiffOn_chart_symm (I := JE) (x := x)).contMDiffAt
    ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source _ _)))

private theorem smooth_center (x : Y) :
    ContMDiffAt JE JE ∞ (chartAt E x) x :=
  (contMDiffOn_chart (I := JE) (x := x)).contMDiffAt
    ((chartAt E x).open_source.mem_nhds (mem_chart_source _ _))


private theorem conj_chart (g : K) (b : L) :
    mfderiv IL IL ((chartAt L (1 : K)) ∘ (fun h => g * h * g⁻¹)) 1 b = adjoint L g b := by
  have hm := (smooth_conjugation (L := L) g).mdifferentiable (by simp) 1
  have hc : MDifferentiableAt IL IL (chartAt L (1 : K)) (g * 1 * g⁻¹) := by
    simpa using (smooth_center (E := L) (1 : K)).mdifferentiableAt (by simp)
  rw [coord_comp hc hm]
  change mfderiv IL IL (chartAt L (1 : K)) (g * 1 * g⁻¹) (adjoint L g b) = _
  rw [mul_one, mul_inv_cancel, chart_self]

theorem smooth_adjoint_apply (b : L) :
    ContMDiff IL IL ∞ (fun g : K => adjoint L g b) := by
  intro x
  let f : K → K → L := fun g h => chartAt L (1 : K) (g * h * g⁻¹)
  have h : (fun g : K => adjoint L g b) = (fun g : K => mfderiv IL IL (f g) 1 b) :=
    funext fun g => (conj_chart g b).symm
  rw [h]
  apply parametrized
  · let u := chartAt L x
    let c := chartAt L (1 : K)
    let p := (u x, c 1)
    have hx : ContMDiffAt 𝓘(ℝ,L × L) IL ∞ (fun t => u.symm t.1) p :=
      (smooth_center_inv (E := L) x).comp (f := Prod.fst) p contDiffAt_fst.contMDiffAt
    have hk : ContMDiffAt 𝓘(ℝ,L × L) IL ∞ (fun t => c.symm t.2) p :=
      (smooth_center_inv (E := L) (1 : K)).comp (f := Prod.snd) p contDiffAt_snd.contMDiffAt
    have hm : ContMDiffAt 𝓘(ℝ,L × L) IL ∞
        (fun t => u.symm t.1 * c.symm t.2 * (u.symm t.1)⁻¹) p :=
      (hx.mul hk).mul hx.inv
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp (g := ⇑c) p ?_ hm
    change ContMDiffAt IL IL ∞ c (u.symm (u x) * c.symm (c 1) * (u.symm (u x))⁻¹)
    rw [c.left_inv (mem_chart_source _ _), mul_one, mul_inv_cancel]
    exact smooth_center (E := L) (1 : K)
  · filter_upwards with g
    have hm := (smooth_conjugation (L := L) g).mdifferentiable (by simp) 1
    refine MDifferentiableAt.comp (g := ⇑(chartAt L (1 : K))) (1 : K) ?_ hm
    simpa using (smooth_center (E := L) (1 : K)).mdifferentiableAt (by simp)


omit [IsManifold JE ∞ Y] in
private theorem orbit_comp {f : Y → E} {y : Y}
    (hf : MDifferentiableAt JE JE f y) (a : L) :
    mfderiv IL JE (fun g : K => f (g⁻¹ • y)) 1 a =
      mfderiv JE JE f y (fundamental K L E y a) := by
  have ho := (smooth_inverse_orbit (K := K) (L := L) (E := E) y).mdifferentiable (by simp) 1
  have hp : MDifferentiableAt JE JE f ((1 : K)⁻¹ • y) := by simpa using hf
  refine (coord_comp hp ho a).trans ?_
  change mfderiv JE JE f ((1 : K)⁻¹ • y) (fundamental K L E y a) = _
  rw [inv_one, one_smul]

theorem smooth_components (x : Y) (a : L) :
    ContMDiffAt JE JE ∞
      (fun y => mfderiv JE JE (chartAt E x) y (fundamental K L E y a)) x := by
  let e := chartAt E x
  let c := chartAt L (1 : K)
  let p := (e x, c 1)
  let f : Y → K → E := fun y g => e (g⁻¹ • y)
  have hd (y : Y) (hy : y ∈ e.source) : MDifferentiableAt JE JE e y :=
    (mdifferentiable_chart x).mdifferentiableAt hy
  refine (parametrized (x := x) f a ?_ ?_).congr_of_eventuallyEq ?_
  · have hx : ContMDiffAt 𝓘(ℝ,E × L) JE ∞ (fun t => e.symm t.1) p :=
      (smooth_center_inv (E := E) x).comp (f := Prod.fst) p contDiffAt_fst.contMDiffAt
    have hk : ContMDiffAt 𝓘(ℝ,E × L) IL ∞ (fun t => c.symm t.2) p :=
      (smooth_center_inv (E := L) (1 : K)).comp (f := Prod.snd) p contDiffAt_snd.contMDiffAt
    have hm : ContMDiffAt 𝓘(ℝ,E × L) JE ∞
        (fun t => (c.symm t.2)⁻¹ • e.symm t.1) p := hk.inv.smul hx
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp (g := ⇑e) p ?_ hm
    change ContMDiffAt JE JE ∞ e ((c.symm (c 1))⁻¹ • e.symm (e x))
    rw [c.left_inv (mem_chart_source _ _), e.left_inv (mem_chart_source _ _),
      inv_one, one_smul]
    exact smooth_center (E := E) x
  · filter_upwards [e.open_source.mem_nhds (mem_chart_source _ _)] with y hy
    have ho := (smooth_inverse_orbit (K := K) (L := L) (E := E) y).mdifferentiable (by simp) 1
    refine MDifferentiableAt.comp (g := ⇑e) (1 : K) ?_ ho
    simpa using hd y hy
  · filter_upwards [e.open_source.mem_nhds (mem_chart_source _ _)] with y hy
    exact (orbit_comp (K := K) (hd y hy) a).symm

/-- Smoothness as a tangent section, with no choice of a global frame. -/
theorem smooth_fundamental (a : L) :
    ContMDiff JE (JE).tangent ∞
      (fun y : Y => (⟨y, fundamental K L E y a⟩ : TangentBundle JE Y)) := by
  intro x
  let e := chartAt E x
  let t := trivializationAt E (TangentSpace JE) x
  apply (contMDiffAt_section_iff (IB := JE) (E := fun y : Y => TangentSpace JE y)
    (s := fun y : Y => fundamental K L E y a) x).mpr
  apply (smooth_components (E := E) (K := K) x a).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source _ _)] with y hy
  erw [← t.continuousLinearMapAt_apply_of_mem ℝ (show y ∈ t.baseSet from hy)]
  exact congrArg (fun A => A (fundamental K L E y a))
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := JE) hy)


/-- Compute the bracket from the chart components, considered as maps on
the original manifold. Only their derivatives at the center enter. -/
theorem bracket_in_chart (x : Y) (V W : (y : Y) → TangentSpace JE y)
    (A B : Y → E) (hA : MDifferentiableAt JE JE A x)
    (hB : MDifferentiableAt JE JE B x)
    (hv : ∀ y, mfderiv JE JE (chartAt E x) y (V y) = A y)
    (hw : ∀ y, mfderiv JE JE (chartAt E x) y (W y) = B y) :
    mlieBracket JE V W x = (show E from mfderiv JE JE B x (V x)) - (show E from mfderiv JE JE A x (W x)) := by
  let c := chartAt E x
  have h (U : (y : Y) → TangentSpace JE y) (H : Y → E)
      (hU : ∀ y, mfderiv JE JE c y (U y) = H y) :
      (show E → E from mpullbackWithin JE JE (extChartAt JE x).symm U (Set.range JE))
        =ᶠ[𝓝 (c x)] H ∘ c.symm := by
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ _))] with p hp
    have hp' : p ∈ (extChartAt JE x).target := by
      rw [extChartAt_target]
      exact ⟨hp, p, rfl⟩
    refine Eq.trans ?_ (hU (c.symm p))
    apply (isInvertible_mfderivWithin_extChartAt_symm hp').inverse_apply_eq.mpr
    exact (DFunLike.congr_fun
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hp') (U (c.symm p))).symm
  have hr : Set.range JE = Set.univ := Set.range_id
  rw [mlieBracket,mlieBracketWithin_apply,Set.preimage_univ,Set.univ_inter]
  apply (isInvertible_mfderiv_extChartAt (I := JE) (mem_extChartAt_source x)).inverse_apply_eq.mpr
  rw [mfderiv_extChartAt_self,hr]
  let pb (U : (y : Y) → TangentSpace JE y) : E → E :=
    mpullbackWithin JE JE (extChartAt JE x).symm U Set.univ
  change lieBracketWithin ℝ (pb V) (pb W) Set.univ (c x) =
    (show E from mfderiv JE JE B x (V x)) - (show E from mfderiv JE JE A x (W x))
  rw [lieBracketWithin_univ]
  rw [hr] at h
  refine ((h V A hv).lieBracket_vectorField_eq (h W B hw)).trans ?_
  rw [lieBracket, Function.comp_apply, Function.comp_apply, c.left_inv (mem_chart_source _ _),
    ← hv, ← hw]
  exact congrArg₂ (fun v w : E => v - w)
    (pull_deriv (mem_chart_source E x) hB (V x)) (pull_deriv (mem_chart_source E x) hA (W x))


/-- The tangent trivialization computes the coordinate components of
a differentiable vector field. -/
theorem mdifferentiableAt_components (x : Y) (V : (y : Y) → TangentSpace JE y)
    (hV : MDifferentiableAt JE (JE).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle JE Y)) x) :
    MDifferentiableAt JE JE
      (fun y => (show E from mfderiv JE JE (chartAt E x) y (V y))) x := by
  let e := chartAt E x
  let t := trivializationAt E (TangentSpace JE) x
  have hx : x ∈ t.baseSet := mem_chart_source _ _
  apply ((t.mdifferentiableAt_section_iff JE V hx).mp hV).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source _ _)] with y hy
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ (show y ∈ t.baseSet from hy)]
  exact (congrArg (fun A => A (V y))
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := JE) hy)).symm


omit [LieGroup IL ∞ K] in
theorem adjoint_one_apply (b : L) : adjoint L (1 : K) b = b := by
  have h : (fun g : K => (1 : K) * g * (1 : K)⁻¹) = id := by ext; simp
  rw [adjoint, h, mfderiv_id]
  rfl

omit [IsManifold JE ∞ Y] in
private theorem derivative_orbit {f : Y → E} {y : Y}
    (hf : MDifferentiableAt JE JE f y) (a : L) :
    fderiv ℝ (fun t => f (((chartAt L (1 : K)).symm t)⁻¹ • y)) (chartAt L (1 : K) 1) a =
      mfderiv JE JE f y (fundamental K L E y a) := by
  refine Eq.trans ?_ (orbit_comp hf a)
  apply coord_deriv (g := fun g : K => f (g⁻¹ • y))
  have ho := (smooth_inverse_orbit (K := K) (L := L) (E := E) y).mdifferentiable (by simp) 1
  refine MDifferentiableAt.comp (g := f) 1 ?_ ho
  simpa using hf


omit [IsManifold JE ∞ Y] in
private theorem derivative_conjugated {f : Y → E} {y : Y} (g : K)
    (hf : MDifferentiableAt JE JE f (g⁻¹ • y)) (b : L) :
    fderiv ℝ (fun t => f (g⁻¹ • (((chartAt L (1 : K)).symm t)⁻¹ • y)))
      (chartAt L (1 : K) 1) (adjoint L g b) =
    mfderiv JE JE f (g⁻¹ • y) (fundamental K L E (g⁻¹ • y) b) := by
  let u : K → E := fun k => f (g⁻¹ • (k⁻¹ • y))
  let A : K → K := fun k => g * k * g⁻¹
  have hA : A 1 = 1 := by simp [A]
  have hA' := (smooth_conjugation (L := L) g).mdifferentiable (by simp) 1
  have hu : MDifferentiableAt IL JE u 1 := by
    have ho := smooth_inverse_orbit (K := K) (L := L) (E := E) y
    have hs : ContMDiff IL JE ∞ (fun k : K => g⁻¹ • (k⁻¹ • y)) :=
      (contMDiff_const (I' := IL) (c := g⁻¹)).smul ho
    refine MDifferentiableAt.comp (g := f) 1 ?_ (hs.mdifferentiable (by simp) 1)
    simpa using hf
  have h : u ∘ A = (fun k : K => f (k⁻¹ • (g⁻¹ • y))) := by
    funext k
    simp [u,A,mul_smul]
  refine (coord_deriv hu (adjoint L g b)).trans ?_
  refine Eq.trans ?_ (orbit_comp (K := K) hf b)
  rw [← h, mfderiv_comp (g := u) (f := A) (1 : K) (by rw [hA]; exact hu) hA']
  change mfderiv IL JE u 1 (adjoint L g b) = mfderiv IL JE u (A 1) (adjoint L g b)
  rw [hA]


private theorem double_orbit (y : Y) :
    let e := chartAt E y
    let c := chartAt L (1 : K)
    let p := c 1
    ContDiffAt ℝ ∞ (fun t : L × L =>
      e ((c.symm t.1)⁻¹ • ((c.symm t.2)⁻¹ • y))) (p,p) := by
  intro e c p
  have hx : ContMDiffAt 𝓘(ℝ,L × L) IL ∞ (fun t => c.symm t.1) (p,p) :=
    (smooth_center_inv (E := L) (1 : K)).comp (f := Prod.fst) (p,p) contDiffAt_fst.contMDiffAt
  have hk : ContMDiffAt 𝓘(ℝ,L × L) IL ∞ (fun t => c.symm t.2) (p,p) :=
    (smooth_center_inv (E := L) (1 : K)).comp (f := Prod.snd) (p,p) contDiffAt_snd.contMDiffAt
  have hm : ContMDiffAt 𝓘(ℝ,L × L) JE ∞
      (fun t => (c.symm t.1)⁻¹ • ((c.symm t.2)⁻¹ • y)) (p,p) :=
    hx.inv.smul (hk.inv.smul contMDiffAt_const)
  apply ContMDiffAt.contDiffAt
  refine ContMDiffAt.comp (g := ⇑e) (p,p) ?_ hm
  change ContMDiffAt JE JE ∞ e ((c.symm (c 1))⁻¹ • ((c.symm (c 1))⁻¹ • y))
  rw [c.left_inv (mem_chart_source _ _), inv_one, one_smul, one_smul]
  exact smooth_center (E := E) y


/-- The inverse orbit convention gives a Lie algebra homomorphism.
The mixed derivative of the two successive orbit maps occurs in both
orders and cancels. The variation of the conjugated input remains. -/
theorem mlieBracket_fundamental (y : Y) (a b : L) :
    mlieBracket JE (fun x : Y => fundamental K L E x a)
      (fun x : Y => fundamental K L E x b) y =
      fundamental K L E y (commutator K a b) := by
  let e := chartAt E y
  let c := chartAt L (1 : K)
  let p := c 1
  let X : L → Y → E := fun v x => mfderiv JE JE e x (fundamental K L E x v)
  have hd (v : L) : MDifferentiableAt JE JE (X v) y :=
    (smooth_components (K := K) (E := E) y v).mdifferentiableAt (by simp)
  refine (bracket_in_chart y _ _ (X a) (X b) (hd a) (hd b)
    (fun _ => rfl) (fun _ => rfl)).trans ?_
  let F : L × L → E := fun t => e ((c.symm t.1)⁻¹ • ((c.symm t.2)⁻¹ • y))
  let w : L → L := fun t => adjoint L (c.symm t) b
  have hc : c.symm p = 1 := c.left_inv (mem_chart_source _ _)
  have hw : w p = b := by simp only [w, hc, adjoint_one_apply]
  have ha := (smooth_adjoint_apply (K := K) b).mdifferentiable (by simp)
  have hw' : DifferentiableAt ℝ w p :=
    ((ha (c.symm p)).comp p
      ((smooth_center_inv (E := L) (1 : K)).mdifferentiableAt (by simp))).differentiableAt
  have hdw : fderiv ℝ w p a = commutator K a b := coord_deriv (ha 1) a
  have hx : ∀ᶠ t in 𝓝 p, MDifferentiableAt JE JE e ((c.symm t)⁻¹ • y) := by
    have ho := (smooth_inverse_orbit (K := K) (L := L) (E := E) y).continuous
    have ht : ContinuousAt (fun t => (c.symm t)⁻¹ • y) p :=
      ho.continuousAt.comp (smooth_center_inv (E := L) (1 : K)).continuousAt
    have he : (c.symm p)⁻¹ • y ∈ e.source := by
      rw [hc,inv_one,one_smul]
      exact mem_chart_source _ _
    filter_upwards [ht.eventually (e.open_source.eventually_mem he)] with t h
    exact (mdifferentiable_chart y).mdifferentiableAt h
  have hl : (fun t => fderiv ℝ (fun r => F (r,t)) p a) =ᶠ[𝓝 p]
      (fun t => X a ((c.symm t)⁻¹ • y)) :=
    hx.mono fun _ ht => derivative_orbit (K := K) ht a
  have hr : (fun t => fderiv ℝ (fun r => F (t,r)) p (w t)) =ᶠ[𝓝 p]
      (fun t => X b ((c.symm t)⁻¹ • y)) :=
    hx.mono fun t ht => derivative_conjugated (c.symm t) ht b
  have he : fderiv ℝ (fun t => F (p,t)) p (commutator K a b) =
      fundamental K L E y (commutator K a b) := by
    have hf : (fun t => F (p,t)) = (fun t => e ((c.symm t)⁻¹ • y)) := by
      funext t
      simp only [F, hc, inv_one, one_smul]
    rw [hf]
    exact (derivative_orbit (K := K)
      ((smooth_center (E := E) y).mdifferentiableAt (by simp)) _).trans (chart_self y _)
  have hm := mixed (p := p) (F := F) (double_orbit (K := K) (E := E) (L := L) y) hw' a
  rw [hl.fderiv_eq, hr.fderiv_eq, hw, hdw, he] at hm
  exact (congrArg₂ (fun v w : E => v - w) (derivative_orbit (K := K) (hd b) a).symm
    (derivative_orbit (K := K) (hd a) b).symm).trans hm

end NonlinearBKNMorphism.Coupling.Associated
