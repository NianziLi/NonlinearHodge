import NonlinearBKNMorphism.Geometry.Subfibrations.Positive
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Real Levi forms in holomorphic coordinates

We use the convention `dᶜ f = -df ∘ J`. The exterior derivative is computed
in holomorphic charts. Naturality under changes of coordinates gives a
two-form on the manifold, which we test on arbitrary real smooth plots.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

open Filter Complex ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

variable {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The canonical almost complex structure in preferred tangent coordinates. -/
def complexJ (D T : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [TopologicalSpace T]
    [ChartedSpace D T] : AlmostComplex D T where
  J _ := (ContinuousLinearMap.lsmul ℝ ℂ (E := D) I).toLinearMap
  sq _ v := by
    change I • I • (show D from v) = -(show D from v)
    rw [smul_smul, I_mul_I, neg_smul, one_smul]

private def dcL : (D →L[ℝ] ℝ) →L[ℝ] (D [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := D) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp
      (-((ContinuousLinearMap.compL ℝ D D ℝ).flip (ContinuousLinearMap.lsmul ℝ ℂ I)))

private def dc (f : D → ℝ) (x : D) : D [⋀^Fin 1]→L[ℝ] ℝ := dcL (fderiv ℝ f x)

private theorem dc_smooth {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dc f) x :=
  (dcL (D := D)).contDiff.contDiffAt.comp x (hf.fderiv_right (m := ∞) (by simp))

/-- The Euclidean real Levi form. -/
def levi (f : D → ℝ) : D → D [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (dc f)

theorem levi_smooth {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (levi f) x :=
  by
    have h : ContDiff ℝ ∞ (alternatizeUncurryFinCLM (n := 1) ℝ D ℝ) :=
      ContinuousLinearMap.contDiff _
    exact h.contDiffAt.comp x ((dc_smooth hf).fderiv_right (m := ∞) (by simp))

theorem levi_closed {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x) :
    extDeriv (levi f) x = 0 :=
  extDeriv_extDeriv_apply (dc_smooth hf) (by simp [minSmoothness]; infer_instance)

theorem levi_apply {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x) (v w : D) :
    levi f x ![v,w] =
      fderiv ℝ (fderiv ℝ f) x w (I • v) - fderiv ℝ (fderiv ℝ f) x v (I • w) := by
  have hd : fderiv ℝ (dc f) x = dcL.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (dcL.hasFDerivAt.comp x ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  unfold levi extDeriv
  rw [hd, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  change -fderiv ℝ (fderiv ℝ f) x v (I • w) + - -fderiv ℝ (fderiv ℝ f) x w (I • v) = _
  rw [neg_neg, add_comm, sub_eq_add_neg]

theorem levi_diag {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x) (v : D) :
    levi f x ![v,I • v] = fderiv ℝ (fderiv ℝ f) x v v +
      fderiv ℝ (fderiv ℝ f) x (I • v) (I • v) := by
  rw [levi_apply hf, smul_smul, I_mul_I, neg_smul, one_smul, map_neg, sub_neg_eq_add, add_comm]

theorem levi_type {f : D → ℝ} {x : D} (hf : ContDiffAt ℝ ∞ f x) (v w : D) :
    levi f x ![I • v,I • w] = levi f x ![v,w] := by
  have hs := hf.isSymmSndFDerivAt (by simp [minSmoothness]; infer_instance)
  simp only [levi_apply hf, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  rw [hs (I • w) v, hs (I • v) w, sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- Naturality with respect to a holomorphic map, using the actual
Fréchet derivative of the pulled back one-form. -/
theorem levi_pull {f : E → ℝ} {g : D → E} {x : D}
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℂ ∞ g x) :
    levi (f ∘ g) x = (levi f (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  have hr := hg.restrict_scalars ℝ
  have he : dc (f ∘ g) =ᶠ[𝓝 x] fun y =>
      (dc f (g y)).compContinuousLinearMap (fderiv ℝ g y) := by
    filter_upwards [((hg.of_le (m := 1) (by simp)).eventually (by simp)),
      hg.continuousAt.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
      with y hy hf'
    have hg' := hy.differentiableAt one_ne_zero
    have hc := hg'.hasFDerivAt.restrictScalars ℝ
    apply ContinuousAlternatingMap.ext
    intro v
    change -fderiv ℝ (f ∘ g) y (I • v 0) = -fderiv ℝ f (g y) (I • fderiv ℝ g y (v 0))
    rw [fderiv_comp y (hf'.differentiableAt one_ne_zero) hc.differentiableAt,
      hc.fderiv, ContinuousLinearMap.comp_apply]
    change -fderiv ℝ f _ (fderiv ℂ g y (I • v 0)) = -fderiv ℝ f _ (I • fderiv ℂ g y (v 0))
    rw [map_smul]
  rw [levi, he.extDeriv_eq, extDeriv_pullback ((dc_smooth hf).differentiableAt (by simp))
    hr (by simp [minSmoothness]; infer_instance)]
  rfl

theorem levi_congr {f g : D → ℝ} {x : D} (he : f =ᶠ[𝓝 x] g) :
    levi f x = levi g x := by
  apply Filter.EventuallyEq.extDeriv_eq
  exact he.eventuallyEq_nhds.mono fun _ h => congrArg dcL h.fderiv_eq

variable {T : Type*} [TopologicalSpace T] [ChartedSpace D T]

/-- `ddᶜ` of a real function, evaluated in the preferred chart. -/
def ddc (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type*} [TopologicalSpace T] [ChartedSpace D T]
    (f : T → ℝ) : TwoForm D T :=
  fun x => levi (D := D) (f ∘ (chartAt D x).symm) (chartAt D x x)

omit [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem deriv_inChart {g : T → E} {x : T}
    (hg : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) g x) :
    fderiv ℝ (g ∘ (chartAt D x).symm) (chartAt D x x) =
      (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) g x) := by
  unfold mfderiv
  rw [ite_eq_left hg, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

variable [IsManifold 𝓘(ℝ,D) ∞ T] [IsManifold 𝓘(ℂ,D) ∞ T]

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
theorem ddc_local {f : T → ℝ} {g : T → E} {k : E → ℝ} {x : T}
    (he : f =ᶠ[𝓝 x] k ∘ g) (hk : ContDiffAt ℝ ∞ k (g x))
    (hg : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ g x)
    (hr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ g x) :
    (show D [⋀^Fin 2]→L[ℝ] ℝ from ddc D f x) =
      (levi k (g x)).compContinuousLinearMap
        (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) g x) := by
  let c := chartAt D x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℂ,D)) (n := ∞) (x := x)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx))
  have hgc : ContDiffAt ℂ ∞ (g ∘ c.symm) (c x) :=
    contMDiffAt_iff_contDiffAt.mp (hg.comp_of_eq hc (c.left_inv hx))
  have hkg : ContDiffAt ℝ ∞ k ((g ∘ c.symm) (c x)) := by
    rwa [Function.comp_apply, c.left_inv hx]
  have he' : f ∘ c.symm =ᶠ[𝓝 (c x)] k ∘ (g ∘ c.symm) :=
    he.comp_tendsto (by
      have h : Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) := hc.continuousAt.tendsto
      rwa [c.left_inv hx] at h)
  change levi (f ∘ c.symm) (c x) = _
  rw [levi_congr he', levi_pull hkg hgc, deriv_inChart (hr.mdifferentiableAt (by simp)),
    Function.comp_apply, c.left_inv hx]

omit [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [IsManifold 𝓘(ℂ,D) ∞ T] in
private theorem chart_regular {f : T → ℝ}
    (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f) (a x : T)
    (hx : x ∈ (chartAt D a).source) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt D a).symm) (chartAt D a x) := by
  let c := chartAt D a
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,D)) (n := ∞) (x := a)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx))
  exact contMDiffAt_iff_contDiffAt.mp ((hf _).comp _ hc)

private theorem ddc_chart {f : T → ℝ} (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f)
    (a x : T) (hx : x ∈ (chartAt D a).source) :
    (show D [⋀^Fin 2]→L[ℝ] ℝ from ddc D f x) =
      (levi (f ∘ (chartAt D a).symm) (chartAt D a x)).compContinuousLinearMap
        (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D a) x) := by
  let c := chartAt D a
  refine ddc_local ?_ (chart_regular hf a x hx)
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx))
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx))
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  exact congrArg f (c.left_inv hy).symm

private theorem ddc_plot {f : T → ℝ} (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f)
    {n : ℕ} {p : (Fin n → ℝ) → T} {z : Fin n → ℝ}
    {S : Set (Fin n → ℝ)} (ho : IsOpen S) (hz : z ∈ S)
    (hp : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,D) ∞ p S) :
    ContDiffAt ℝ ∞ (onPlot (ddc D f) p) z ∧ extDeriv (onPlot (ddc D f) p) z = 0 := by
  let c := chartAt D (p z)
  let g := c ∘ p
  let k := f ∘ c.symm
  have h : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c c.source := contMDiffOn_chart
  have hc : p z ∈ c.source := mem_chart_source _ _
  have hpz := hp.contMDiffAt (ho.mem_nhds hz)
  have hg : ContDiffAt ℝ ∞ g z := contMDiffAt_iff_contDiffAt.mp
    ((h.contMDiffAt (c.open_source.mem_nhds hc)).comp z hpz)
  have hk : ContDiffAt ℝ ∞ k (g z) := chart_regular hf (p z) (p z) hc
  have he : onPlot (ddc D f) p =ᶠ[𝓝 z]
      fun t => (levi k (g t)).compContinuousLinearMap (fderiv ℝ g t) := by
    filter_upwards [ho.eventually_mem hz,hpz.continuousAt.eventually
      (c.open_source.eventually_mem hc)] with t ht hct
    have he₁ := ddc_chart hf (p z) (p t) hct
    have he₂ := mfderiv_comp t
      ((h.contMDiffAt (c.open_source.mem_nhds hct)).mdifferentiableAt (by simp))
      ((hp.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he₂
    have he₃ : fderiv ℝ g t =
        (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (p t)).comp
          (show (Fin n → ℝ) →L[ℝ] D from mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,D) p t) := he₂
    change (show D [⋀^Fin 2]→L[ℝ] ℝ from ddc D f (p t)).compContinuousLinearMap
      (show (Fin n → ℝ) →L[ℝ] D from mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,D) p t) = _
    rw [he₁, he₃]
    rfl
  constructor
  · have hd := (contMDiffAt_iff_contDiffAt.mpr (hg.fderiv_right (m := ∞) (by simp)))
      |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
    have hΩ := contMDiffAt_iff_contDiffAt.mpr ((levi_smooth hk).comp z hg)
    exact (contMDiffAt_iff_contDiffAt.mp (hd.clm_apply hΩ)).congr_of_eventuallyEq he
  · rw [he.extDeriv_eq, extDeriv_pullback ((levi_smooth hk).differentiableAt (by simp))
      hg (by simp [minSmoothness]; infer_instance), levi_closed hk]
    exact ContinuousAlternatingMap.ext fun _ => rfl

theorem ddc_regular {f : T → ℝ} (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f) :
    SmoothTwo (ddc D f) ∧ ClosedTwo (ddc D f) ∧ TypeEleven (complexJ D T) (ddc D f) :=
  ⟨fun _ _ ho hp _ hz => (ddc_plot hf ho hz hp).1.contDiffWithinAt,
    fun _ _ ho hp _ hz => (ddc_plot hf ho hz hp).2,
    fun x v w => levi_type (chart_regular hf x x (mem_chart_source _ _)) v w⟩

omit [IsManifold 𝓘(ℝ,D) ∞ T] [IsManifold 𝓘(ℂ,D) ∞ T] in
theorem ddc_zero {f : T → ℝ} {x : T} (he : f =ᶠ[𝓝 x] fun _ => 0) :
    ddc D f x = 0 := by
  let c := chartAt D x
  have hx : x ∈ c.source := mem_chart_source _ _
  have h : Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) :=
    (c.continuousAt_symm (c.map_source hx)).tendsto
  rw [c.left_inv hx] at h
  have he' : f ∘ c.symm =ᶠ[𝓝 (c x)] fun _ => 0 := he.comp_tendsto h
  change levi (f ∘ c.symm) (c x) = 0
  rw [levi_congr he']
  have hdc : dc (fun _ : D => (0 : ℝ)) = fun _ => 0 := by
    funext y
    rw [dc, fderiv_fun_const, Pi.zero_apply, _root_.map_zero]
  rw [levi, hdc, extDeriv, fderiv_fun_const, Pi.zero_apply, ← alternatizeUncurryFinCLM_apply, _root_.map_zero]

omit [IsManifold 𝓘(ℝ,D) ∞ T] [IsManifold 𝓘(ℂ,D) ∞ T] in
theorem complexJ_mfderiv {S : Type*} [TopologicalSpace S] [ChartedSpace E S]
    {g : T → S} {x : T} (hg : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,E) g x)
    (hr : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) g x) (v : D) :
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) g x ((complexJ D T).J x v) =
      (complexJ E S).J (g x) (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) g x v) := by
  have h := ((mdifferentiableAt_iff g x).mp hg).2
  rw [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h
  let a := chartAt D x
  let k := (chartAt E (g x)) ∘ g ∘ a.symm
  have hk : DifferentiableAt ℂ k (a x) := h
  unfold mfderiv
  rw [ite_eq_left hr, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ k (a x) (I • v) = I • fderiv ℝ k (a x) v
  rw [(hk.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ k (a x)) I v

end NonlinearBKNMorphism.Subfibrations
