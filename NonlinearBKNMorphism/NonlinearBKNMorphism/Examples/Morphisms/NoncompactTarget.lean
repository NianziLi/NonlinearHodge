import NonlinearBKNMorphism.Examples.Morphisms.NoncompactMorphism
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# The product metric on the target of Example 6.13

The Fubini–Study form is written in the preferred tangent coordinates
of the Riemann sphere. Inversion gives the chart identity, including
the real differential. Smoothness and closedness are checked on all
plots. The horizontal kernel of its pullback is the product connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Subfibrations
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)

/-- The same normalization as `DegreeChange.fs`, of total area π. -/
def localFS (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  fs z • Examples.Square.areaForm

theorem localFS_apply (z v w : ℂ) :
    localFS z ![v,w] = fs z * (v.re * w.im - v.im * w.re) := by
  change fs z * Examples.Square.areaForm ![v,w] = _
  rw [Examples.Square.areaForm_apply]
  rfl

theorem localFS_smooth : ContDiff ℝ ∞ localFS := by
  have h : ContDiff ℝ ∞ fs :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℂ)).pow 2)
      (fun z : ℂ => by positivity)
  exact h.smul contDiff_const

theorem localFS_closed (z : ℂ) : extDeriv localFS z = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply (extDeriv localFS z).toAlternatingMap.map_linearDependent v
  intro hv
  have h := hv.fintype_card_le_finrank
  norm_num [Complex.finrank_real_complex] at h

private theorem area_scale (v w c : ℂ) :
    Examples.Square.areaForm ![v*c,w*c] = ‖c‖ ^ 2 * Examples.Square.areaForm ![v,w] := by
  rw [Examples.Square.areaForm_apply,Examples.Square.areaForm_apply]
  change (v*c).re * (w*c).im - (v*c).im * (w*c).re =
    ‖c‖ ^ 2 * (v.re * w.im - v.im * w.re)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

private theorem inversion {z : ℂ} (hz : z ≠ 0) :
    (localFS z⁻¹).compContinuousLinearMap (fderiv ℝ (fun w : ℂ => w⁻¹) z) = localFS z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) z := differentiableAt_id.inv hz
  let c := deriv (fun w : ℂ => w⁻¹) z
  rw [(hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  apply ContinuousAlternatingMap.ext
  intro v
  change fs z⁻¹ * Examples.Square.areaForm (fun i => v i * c) =
    fs z * Examples.Square.areaForm v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  have hw : (fun i => v i * c) = ![v 0 * c,v 1 * c] := by funext i; fin_cases i <;> rfl
  rw [hw, area_scale, ← mul_assoc, show fs z⁻¹ * ‖c‖ ^ 2 = fs z from fs_overlap hz]
  exact congrArg (fun t => fs z * Examples.Square.areaForm t) hv.symm

/-- The form in the preferred real tangent coordinates of the sphere. -/
def sphereFS : TwoForm ℂ Sphere := fun y => localFS (chartAt ℂ y y)

theorem sphereFS_chart (x y : Sphere) (hy : y ∈ (chartAt ℂ x).source) :
    (localFS (chartAt ℂ x y)).compContinuousLinearMap
      (show ℂ →L[ℝ] ℂ from mfderiv R₁ R₁ (chartAt ℂ x) y) =
      (show ℂ [⋀^Fin 2]→L[ℝ] ℝ from sphereFS y) := by
  have hc := ((contMDiffOn_chart (I := R₁) (n := ∞) (x := x)).contMDiffAt
    ((chartAt ℂ x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have he : (show ℂ →L[ℝ] ℂ from mfderiv R₁ R₁ (chartAt ℂ x) y) =
      fderiv ℝ (chartAt ℂ x ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) := by
    unfold mfderiv
    rw [ite_eq_left hc]
    change fderivWithin ℝ (chartAt ℂ x ∘ (chartAt ℂ y).symm)
      (Set.range (id : ℂ → ℂ)) (chartAt ℂ y y) = _
    rw [Set.range_id, fderivWithin_univ]
  rw [he]
  change _ = localFS (chartAt ℂ y y)
  by_cases hs : chartAt ℂ x = chartAt ℂ y
  · rw [hs]
    let e := chartAt ℂ y
    have h : e ∘ e.symm =ᶠ[𝓝 (e y)] id := by
      filter_upwards [e.open_target.eventually_mem (e.map_source (mem_chart_source _ _))]
        with z hz using e.right_inv hz
    rw [h.fderiv_eq, fderiv_id]
    rfl
  induction y using OnePoint.rec with
  | infty =>
    induction x using OnePoint.rec with
    | infty => exact (hs rfl).elim
    | coe z => exact (show (OnePoint.infty : Sphere) ≠ OnePoint.infty from hy).elim rfl
  | coe z =>
    induction x using OnePoint.rec with
    | coe w => exact (hs rfl).elim
    | infty =>
      have hz : z ≠ 0 := by
        intro h
        have h' : switchChart ↑z ≠ OnePoint.infty := hy.2
        exact h' ((congrArg (fun t : ℂ => switchChart ↑t) h).trans switch_zero)
      change (localFS (affineChart (switchChart ↑z))).compContinuousLinearMap
        (fderiv ℝ (fun t : ℂ => affineChart (switchChart ↑t)) z) = localFS z
      have ht : (fun t : ℂ => affineChart (switchChart ↑t)) = fun t => t⁻¹ :=
        funext fun t => affine_switch ↑t
      rw [ht, affine_switch]
      exact inversion hz

private theorem plot_FS {n : ℕ} {p : (Fin n → ℝ) → Sphere} {z : Fin n → ℝ}
    {S : Set (Fin n → ℝ)} (ho : IsOpen S) (hz : z ∈ S)
    (hp : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) R₁ ∞ p S) :
    ContDiffAt ℝ ∞ (onPlot sphereFS p) z ∧ extDeriv (onPlot sphereFS p) z = 0 := by
  let c := chartAt ℂ (p z)
  let g := c ∘ p
  have h : ContMDiffOn R₁ R₁ ∞ c c.source := contMDiffOn_chart
  have hc : p z ∈ c.source := mem_chart_source _ _
  have hpz := hp.contMDiffAt (ho.mem_nhds hz)
  have hg : ContDiffAt ℝ ∞ g z := contMDiffAt_iff_contDiffAt.mp
    ((h.contMDiffAt (c.open_source.mem_nhds hc)).comp z hpz)
  have he : onPlot sphereFS p =ᶠ[𝓝 z]
      fun t => (localFS (g t)).compContinuousLinearMap (fderiv ℝ g t) := by
    filter_upwards [ho.eventually_mem hz,hpz.continuousAt.eventually
      (c.open_source.eventually_mem hc)] with t ht hct
    have he₁ : (localFS (g t)).compContinuousLinearMap
        (show ℂ →L[ℝ] ℂ from mfderiv R₁ R₁ c (p t)) =
          localFS (chartAt ℂ (p t) (p t)) := sphereFS_chart (p z) _ hct
    have he₂ := mfderiv_comp t
      ((h.contMDiffAt (c.open_source.mem_nhds hct)).mdifferentiableAt (by simp))
      ((hp.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he₂
    have he₃ : fderiv ℝ g t = (show ℂ →L[ℝ] ℂ from mfderiv R₁ R₁ c (p t)).comp
      (show (Fin n → ℝ) →L[ℝ] ℂ from mfderiv 𝓘(ℝ,Fin n → ℝ) R₁ p t) := he₂
    change (localFS (chartAt ℂ (p t) (p t))).compContinuousLinearMap
      (show (Fin n → ℝ) →L[ℝ] ℂ from mfderiv 𝓘(ℝ,Fin n → ℝ) R₁ p t) = _
    rw [← he₁,he₃]
    rfl
  constructor
  · have hd := (contMDiffAt_iff_contDiffAt.mpr (hg.fderiv_right (m := ∞) (by simp)))
      |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
    have hΩ := contMDiffAt_iff_contDiffAt.mpr (localFS_smooth.contDiffAt.comp z hg)
    exact (contMDiffAt_iff_contDiffAt.mp (hd.clm_apply hΩ)).congr_of_eventuallyEq he
  · rw [he.extDeriv_eq, extDeriv_pullback (localFS_smooth.differentiable
      (by simp) _) hg (by simp [minSmoothness]; infer_instance), localFS_closed]
    exact ContinuousAlternatingMap.ext fun _ => rfl

theorem sphereFS_type : TypeEleven (complexJ ℂ Sphere) sphereFS := by
  intro y v w
  let a : ℂ := v
  let b : ℂ := w
  change localFS (chartAt ℂ y y) ![I*a,I*b] = localFS (chartAt ℂ y y) ![a,b]
  rw [localFS_apply,localFS_apply]
  simp
  left
  ring

theorem sphereFS_eval (x : Sphere) (v : ℂ) :
    sphereFS x ![v,(complexJ ℂ Sphere).J x v] = fs (chartAt ℂ x x) * ‖v‖ ^ 2 := by
  change fs (chartAt ℂ x x) * Examples.Square.areaForm ![v,I*v] = _
  rw [Examples.Square.areaForm_apply]
  exact congrArg (fs (chartAt ℂ x x) * ·) (area_complex v)

/-- The real Fubini–Study form on the compact sphere is Kähler. -/
theorem sphereFS_kahler : Hermitian (complexJ ℂ Sphere) sphereFS ∧ ClosedTwo sphereFS := by
  refine ⟨⟨fun _ _ ho hp _ hz => (plot_FS ho hz hp).1.contDiffWithinAt,
    sphereFS_type, ?_⟩, fun _ _ ho hp _ hz => (plot_FS ho hz hp).2⟩
  intro z hz
  let v : ℂ := z.2
  have hn : v ≠ 0 := hz
  exact lt_of_lt_of_eq (mul_pos (fs_pos _) (pow_pos (norm_pos_iff.mpr hn) 2))
    (sphereFS_eval z.1 v).symm

/-- The full two-form of the trivial target bundle. -/
def targetForm : TwoForm (ℂ × ℂ) Target :=
  pullTwo (ℂ × ℂ) (@Prod.snd Torus Sphere) sphereFS

private theorem smooth_snd :
    ContMDiff R₂ R₁ ∞ (@Prod.snd Torus Sphere) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

private theorem differential_snd (p : Target) :
    (show ℂ × ℂ →L[ℝ] ℂ from mfderiv R₂ R₁ Prod.snd p) =
      ContinuousLinearMap.snd ℝ ℂ ℂ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_snd

private theorem differential_fst (p : Target) :
    (show ℂ × ℂ →L[ℝ] ℂ from mfderiv R₂ R₁ Prod.fst p) =
      ContinuousLinearMap.fst ℝ ℂ ℂ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

theorem target_smooth_closed : SmoothTwo targetForm ∧ ClosedTwo targetForm :=
  ⟨SmoothTwo.pull smooth_snd sphereFS_kahler.1.1, ClosedTwo.pull smooth_snd sphereFS_kahler.2⟩

theorem target_eval (p : Target) (v w : ℂ × ℂ) :
    targetForm p ![v,w] = sphereFS p.2 ![v.2,w.2] := by
  change pullTwo (ℂ × ℂ) (@Prod.snd Torus Sphere) sphereFS p ![v,w] = _
  refine (pullTwo_apply (A := ℂ × ℂ) sphereFS (@Prod.snd Torus Sphere) p v w).trans ?_
  have h (a : ℂ × ℂ) : mfderiv R₂ R₁ Prod.snd p a = a.2 :=
    DFunLike.congr_fun (differential_snd p) a
  exact congrArg₂ (fun a b : TangentSpace R₁ p.2 => sphereFS p.2 ![a,b]) (h v) (h w)

theorem target_type : TypeEleven (complexJ (ℂ × ℂ) Target) targetForm := by
  intro x v w
  let a : ℂ × ℂ := v
  let b : ℂ × ℂ := w
  exact (target_eval x (I • a) (I • b)).trans
    ((sphereFS_type x.2 a.2 b.2).trans (target_eval x a b).symm)

theorem target_diagonal (p : Target) (v : ℂ × ℂ) :
    targetForm p ![v,(complexJ (ℂ × ℂ) Target).J p v] = fs (chartAt ℂ p.2 p.2) * ‖v.2‖ ^ 2 :=
  (target_eval p v (I • v)).trans (sphereFS_eval p.2 v.2)

theorem target_vertical_positive (p : Target) (v : ℂ × ℂ)
    (hv : mfderiv R₂ R₁ Prod.fst p v = 0) (hne : v ≠ 0) :
    0 < targetForm p ![v,(complexJ (ℂ × ℂ) Target).J p v] := by
  have h : v.1 = 0 := (DFunLike.congr_fun (differential_fst p) v).symm.trans hv
  have hz : v.2 ≠ 0 := fun e => hne (Prod.ext h e)
  rw [target_diagonal]
  exact mul_pos (fs_pos _) (pow_pos (norm_pos_iff.mpr hz) 2)

/-- Orthogonality to all vertical tangents uniquely recovers the product lift. -/
theorem target_kernel_iff (p : Target) (v : ℂ × ℂ) :
    (∀ w : ℂ, targetForm p ![v,(0,w)] = 0) ↔ v = productConnection.lift p v.1 := by
  constructor
  · intro h
    have hz : v.2 = 0 := by
      by_contra hn
      have he := h (I * v.2)
      rw [target_eval] at he
      have hp : 0 < sphereFS p.2 ![v.2,(complexJ ℂ Sphere).J p.2 v.2] := by
        rw [sphereFS_eval]
        exact mul_pos (fs_pos _) (pow_pos (norm_pos_iff.mpr hn) 2)
      exact hp.ne' he
    exact Prod.ext rfl hz
  · intro h w
    have hz : v.2 = 0 := congrArg Prod.snd h
    rw [target_eval]
    change localFS (chartAt ℂ p.2 p.2) ![v.2,w] = 0
    rw [localFS_apply,hz]
    simp

/-- For this pullback form the kernel on all tangent vectors is also
exactly the product horizontal subspace. -/
theorem target_full_kernel_iff (p : Target) (v : ℂ × ℂ) :
    (∀ w : ℂ × ℂ, targetForm p ![v,w] = 0) ↔ v = productConnection.lift p v.1 := by
  rw [← target_kernel_iff]
  refine ⟨fun h w => h (0,w), fun h w => ?_⟩
  exact (target_eval p v w).trans ((target_eval p v (0,w.2)).symm.trans (h _))

/-- The orthogonal complement of the kernel of the base differential
is the image of the prescribed product lift. -/
theorem target_horizontal_iff (p : Target) (v : TangentSpace R₂ p) :
    (∀ w : TangentSpace R₂ p, mfderiv R₂ R₁ Prod.fst p w = 0 →
      targetForm p ![v,w] = 0) ↔
      v = productConnection.lift p (mfderiv R₂ R₁ Prod.fst p v) := by
  let a : ℂ × ℂ := v
  have h (b : ℂ × ℂ) : mfderiv R₂ R₁ Prod.fst p b = b.1 :=
    DFunLike.congr_fun (differential_fst p) b
  have he : productConnection.lift p (mfderiv R₂ R₁ Prod.fst p v) =
      productConnection.lift p a.1 := congrArg (productConnection.lift p) (h a)
  rw [he]
  constructor
  · intro hv
    exact (target_kernel_iff p a).mp fun w => hv (0,w) (h (0,w))
  · intro hv w _
    exact (target_full_kernel_iff p a).mpr hv w

/-- In each chart the diagonal is the Fubini–Study weight times the squared
norm of the chart differential. -/
theorem sphereFS_diagonal_chart (x y : Sphere) (hy : y ∈ (chartAt ℂ x).source) (v : ℂ) :
    diagonal (complexJ ℂ Sphere) sphereFS ⟨y,v⟩ =
      fs (chartAt ℂ x y) * ‖(show ℂ from mfderiv R₁ R₁ (chartAt ℂ x) y v)‖ ^ 2 := by
  let d : ℂ →L[ℝ] ℂ := mfderiv R₁ R₁ (chartAt ℂ x) y
  have hR := ((contMDiffOn_chart (I := R₁) (n := ∞) (x := x)).contMDiffAt
    ((chartAt ℂ x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hC := ((contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ∞) (x := x)).contMDiffAt
    ((chartAt ℂ x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc : d (I*v) = I*d v := complexJ_mfderiv hC hR v
  have he : d ∘ ![v,I*v] = ![d v,I*d v] := by
    funext j
    fin_cases j
    · rfl
    · exact hc
  change (show ℂ [⋀^Fin 2]→L[ℝ] ℝ from sphereFS y) ![v,I*v] = _
  rw [← sphereFS_chart x y hy, ContinuousAlternatingMap.compContinuousLinearMap_apply,he]
  change fs (chartAt ℂ x y) * Examples.Square.areaForm ![d v,I*d v] = _
  rw [Examples.Square.areaForm_apply]
  exact congrArg (fs (chartAt ℂ x y) * ·) (area_complex (d v))

theorem sphereFS_continuous : Continuous (diagonal (complexJ ℂ Sphere) sphereFS) := by
  rw [continuous_iff_continuousAt]
  intro z
  let c := chartAt ℂ z.1
  have hc : z.1 ∈ c.source := mem_chart_source _ _
  have h := ((contMDiffOn_chart (I := R₁) (n := ∞) (x := z.1)).contMDiffAt
    (c.open_source.mem_nhds hc)).continuousAt_tangentMap (x₀ := z) (by simp)
  have ha : ContinuousAt (fun t : TangentBundle R₁ Sphere =>
      (tangentBundleModelSpaceHomeomorph R₁) (tangentMap R₁ R₁ c t)) z :=
    (tangentBundleModelSpaceHomeomorph R₁).continuous.continuousAt.comp h
  refine ((fs_continuous.continuousAt.comp ha.fst).mul (ha.snd.norm.pow 2)).congr_of_eventuallyEq ?_
  have hp : ContinuousAt (fun t : TangentBundle R₁ Sphere => t.1) z :=
    ((FiberBundle.continuousAt_totalSpace ℂ _).mp (continuousAt_id (x := z))).1
  filter_upwards [hp.eventually (c.open_source.eventually_mem hc)] with t ht
  exact sphereFS_diagonal_chart z.1 t.1 ht t.2

theorem target_continuous : Continuous (diagonal (complexJ (ℂ × ℂ) Target) targetForm) := by
  have h : PseudoHolomorphic (complexJ (ℂ × ℂ) Target) (complexJ ℂ Sphere)
      (@Prod.snd Torus Sphere) := by
    intro p v
    exact complexJ_mfderiv (by
      rw [modelWithCornersSelf_prod]
      exact mdifferentiableAt_snd) ((smooth_snd p).mdifferentiableAt (by simp)) v
  unfold targetForm
  rw [diagonal_pull h]
  exact sphereFS_continuous.comp (smooth_snd.continuous_tangentMap (by simp))

end NonlinearBKNMorphism.GraphDegree.Noncompact

