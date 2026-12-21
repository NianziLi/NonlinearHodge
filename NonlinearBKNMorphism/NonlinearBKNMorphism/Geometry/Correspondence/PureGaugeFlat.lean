import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots
import NonlinearBKNMorphism.Geometry.Correspondence.MovingAction

/-!
# Maurer–Cartan in a flat gauge

For a smooth map g into a real Lie group, use the chart of
g(t)⁻¹g(s) near the fixed base point s. Its derivative transports
constant fields to the moving fundamental fields for g⁻¹dg. Symmetry
of the second derivative gives their vanishing bracket, with the sign
of the inverse orbit convention in the associated bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Filter Global FiberFrame VectorField
open scoped Manifold Topology ContDiff

variable {G E B : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : B → G} {s : B} {α : B → B →ₗ[ℝ] E}

local notation "JG" => 𝓘(ℝ,E)
local notation "JB" => 𝓘(ℝ,B)
local notation "c₁" => chartAt E (1 : G)

private theorem gauged_deriv {t : B} (hg : MDifferentiableAt JB JG g t) (a : B) :
    fderiv ℝ (fun u => c₁ ((g t)⁻¹ * g u)) t a =
      D E E (fun v : G => (g t)⁻¹ * v) (g t) (D B E g t a) := by
  let k : G → G := fun v => (g t)⁻¹ * v
  have hk : ContMDiff JG JG ∞ k := contMDiff_const.mul contMDiff_id
  have he : k (g t) = 1 := inv_mul_cancel _
  have hc : MDifferentiableAt JG JG c₁ (k (g t)) := by
    rw [he]
    exact (mdifferentiable_chart _).mdifferentiableAt (mem_chart_source _ _)
  have hu := hk.mdifferentiable (by simp) (g t)
  have h := mfderiv_comp t hc (hu.comp t hg)
  rw [mfderiv_eq_fderiv,mfderiv_comp t hu hg] at h
  refine (DFunLike.congr_fun h a).trans ?_
  change D E E c₁ (k (g t)) (D E E k (g t) (D B E g t a)) = _
  rw [he]
  exact chart_self _ _

private theorem nearby_diff (hg : ContMDiffAt JB JG ∞ g s) :
    ∀ᶠ t in 𝓝 s, MDifferentiableAt JB JG g t :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hg.of_le (by simp))).mono fun _ h => h.mdifferentiableAt (by simp)

/-- The left logarithmic derivative in the tangent model at the identity. -/
def gaugeForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    (g : B → G) (s : B) : B →ₗ[ℝ] E :=
  ((D E E (fun v : G => (g s)⁻¹ * v) (g s)).comp (D B E g s)).toLinearMap

omit [LieGroup JG ∞ G] in
theorem gaugeForm_apply (g : B → G) (s a : B) :
    gaugeForm E g s a = D E E (fun v : G => (g s)⁻¹ * v) (g s) (D B E g s a) := rfl

theorem gaugeForm_smooth (hg : ContMDiffAt JB JG ∞ g s) (a : B) :
    ContDiffAt ℝ ∞ (fun t => gaugeForm E g t a) s := by
  let f : B → B → E := fun t u => c₁ ((g t)⁻¹ * g u)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (s,s) := by
    have hx : ContMDiffAt 𝓘(ℝ,B × B) JG ∞ (fun z => g z.1) (s,s) :=
      hg.comp (f := Prod.fst) (s,s) contDiffAt_fst.contMDiffAt
    have hy : ContMDiffAt 𝓘(ℝ,B × B) JG ∞ (fun z => g z.2) (s,s) :=
      hg.comp (f := Prod.snd) (s,s) contDiffAt_snd.contMDiffAt
    have hm : ContMDiffAt 𝓘(ℝ,B × B) JG ∞ (fun z => (g z.1)⁻¹ * g z.2) (s,s) :=
      hx.inv.mul hy
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp (g := ⇑c₁) (s,s) ?_ hm
    change ContMDiffAt JG JG ∞ c₁ ((g s)⁻¹ * g s)
    rw [inv_mul_cancel]
    exact (contMDiffOn_chart (I := JG) (x := (1 : G))).contMDiffAt
      ((c₁).open_source.mem_nhds (mem_chart_source _ _))
  have h : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (f t) t a) s :=
    (ContDiffAt.fderiv (f := f) (g := id) (m := ∞) hf contDiffAt_id
      (by simp)).clm_apply contDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [nearby_diff hg] with t ht
  exact (gauged_deriv ht a).symm

theorem pureGauge_regular (hg : ContMDiffAt JB JG ∞ g s)
    (hα : ∀ᶠ t in 𝓝 s, ∀ a, (2 : ℕ) • α t a =
      D E E (fun v : G => (g t)⁻¹ * v) (g t) (D B E g t a)) (a : B) :
    ContDiffAt ℝ ∞ (fun t => α t a) s := by
  apply ((gaugeForm_smooth hg a).const_smul ((2 : ℝ)⁻¹)).congr_of_eventuallyEq
  filter_upwards [hα] with t ht
  rw [gaugeForm_apply,← ht,two_smul,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

private theorem inv_orbit_deriv {t : B} (hg : MDifferentiableAt JB JG g t) (q : G) (a : B) :
    D B E (fun u => (g u)⁻¹ * q) t a =
      fundamental G E E ((g t)⁻¹ * q)
        (D E E (fun v : G => (g t)⁻¹ * v) (g t) (D B E g t a)) := by
  let l : G → G := fun v => (g t)⁻¹ * v
  let y := (g t)⁻¹ * q
  let O : G → G := fun k => k⁻¹ * y
  have hl : ContMDiff JG JG ∞ l := contMDiff_const.mul contMDiff_id
  have ho : ContMDiff JG JG ∞ O := contMDiff_id.inv.mul contMDiff_const
  have e : O ∘ (l ∘ g) = (fun u => (g u)⁻¹ * q) := by
    funext u
    simp [O,l,y,mul_assoc]
  have hd := hl.mdifferentiable (by simp) (g t)
  have h := mfderiv_comp t (ho.mdifferentiable (by simp) (l (g t))) (hd.comp t hg)
  rw [e,mfderiv_comp t hd hg] at h
  refine (DFunLike.congr_fun h a).trans ?_
  change D E E O (l (g t)) (D E E l (g t) (D B E g t a)) = _
  rw [show l (g t) = 1 from inv_mul_cancel _]
  rfl

private theorem chartField_injective :
    Function.Injective (chartField G E c₁ (c₁ 1)) := by
  intro a b hab
  rw [MovingAction.at_center,MovingAction.at_center] at hab
  have he : (fun k : G => k⁻¹ * 1) = Inv.inv := by ext; simp
  unfold fundamental at hab
  change D E E (fun k : G => k⁻¹ * 1) 1 a = D E E (fun k : G => k⁻¹ * 1) 1 b at hab
  rw [he] at hab
  have hd : ContMDiff JG JG ∞ (Inv.inv : G → G) := contMDiff_id.inv
  have h := mfderiv_comp (1 : G) (hd.mdifferentiable (by simp) (1 : G)⁻¹)
    (hd.mdifferentiable (by simp) 1)
  rw [show (Inv.inv : G → G) ∘ Inv.inv = id from funext inv_inv,mfderiv_id] at h
  exact (DFunLike.congr_fun h a).trans
    ((congrArg (D E E Inv.inv (1 : G)⁻¹) hab).trans (DFunLike.congr_fun h.symm b))

/-- If the derivative of a map carries constant fields to two given
fields, their bracket vanishes at the image of the point. -/
private theorem bracket_transport_const {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : B → Z} {U W : Z → Z} {a b : B}
    (hf : ContDiffAt ℝ ∞ F s) (hu : DifferentiableAt ℝ U (F s))
    (hw : DifferentiableAt ℝ W (F s))
    (ha : ∀ᶠ t in 𝓝 s, fderiv ℝ F t a = U (F t))
    (hb : ∀ᶠ t in 𝓝 s, fderiv ℝ F t b = W (F t)) :
    lieBracket ℝ U W (F s) = 0 := by
  have hd := hf.differentiableAt (by simp)
  have hd' := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have chain {A : Z → Z} {v : B} (h : DifferentiableAt ℝ A (F s))
      (he : ∀ᶠ t in 𝓝 s, fderiv ℝ F t v = A (F t)) (w : B) :
      fderiv ℝ A (F s) (fderiv ℝ F s w) = fderiv ℝ (fderiv ℝ F) s w v := by
    have hx : (fun t => fderiv ℝ F t v) =ᶠ[𝓝 s] A ∘ F := he
    have e := (hd'.hasFDerivAt.clm_apply (hasFDerivAt_const v s)).congr_of_eventuallyEq hx.symm
    have d := DFunLike.congr_fun (e.fderiv.symm.trans (fderiv_comp s h hd)) w
    change fderiv ℝ F s 0 + fderiv ℝ (fderiv ℝ F) s w v = _ at d
    rw [map_zero, zero_add] at d
    exact d.symm
  rw [lieBracket,← ha.self_of_nhds,← hb.self_of_nhds,chain hw hb,chain hu ha,
    (hf.isSymmSndFDerivAt (by simp)).eq a b, sub_self]

private theorem gauge_transport (hg : ContMDiffAt JB JG ∞ g s) (a : B) :
    ∀ᶠ t in 𝓝 s, fderiv ℝ (fun u => (u,c₁ ((g u)⁻¹ * g s))) t a =
      MovingAction.field G (1 : G) a (fun u => gaugeForm E g u a) (t,c₁ ((g t)⁻¹ * g s)) := by
  let y : B → G := fun t => (g t)⁻¹ * g s
  have hm : ContMDiffAt JB JG ∞ y s := hg.inv.mul contMDiffAt_const
  have hs : y s ∈ (c₁).source := by
    rw [show y s = 1 from inv_mul_cancel _]
    exact mem_chart_source _ _
  filter_upwards [nearby_diff hg,nearby_diff hm,
    hm.continuousAt.eventually ((c₁).open_source.eventually_mem hs)] with t ht hd hy
  have hc := (mdifferentiable_chart (I := JG) (1 : G)).mdifferentiableAt hy
  have eq : fderiv ℝ (c₁ ∘ y) t a = chartField G E c₁ (c₁ (y t)) (gaugeForm E g t a) := by
    have h := mfderiv_comp t hc hd
    rw [mfderiv_eq_fderiv] at h
    refine (DFunLike.congr_fun h a).trans ?_
    change D E E c₁ (y t) (D B E y t a) =
      D E E c₁ ((c₁).symm (c₁ (y t))) (fundamental G E E ((c₁).symm (c₁ (y t)))
        (gaugeForm E g t a))
    rw [(c₁).left_inv hy]
    exact congrArg (D E E c₁ (y t)) (inv_orbit_deriv ht (g s) a)
  have h := (hasFDerivAt_id (𝕜 := ℝ) (x := t)).prodMk
    (hc.comp t hd).differentiableAt.hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv a).trans (Prod.ext rfl eq)

private theorem smooth_lift (hg : ContMDiffAt JB JG ∞ g s) :
    ContDiffAt ℝ ∞ (fun t => (t,c₁ ((g t)⁻¹ * g s))) s := by
  have hm : ContMDiffAt JB JG ∞ (fun t => (g t)⁻¹ * g s) s := hg.inv.mul contMDiffAt_const
  apply contDiffAt_id.prodMk
  apply ContMDiffAt.contDiffAt
  refine ContMDiffAt.comp (g := ⇑c₁) s ?_ hm
  rw [inv_mul_cancel]
  exact (contMDiffOn_chart (I := JG) (x := (1 : G))).contMDiffAt
    ((c₁).open_source.mem_nhds (mem_chart_source _ _))

variable [FiniteDimensional ℝ E]

private theorem moving_zero {u v : B → E} (hu : DifferentiableAt ℝ u s)
    (hv : DifferentiableAt ℝ v s) {a b : B}
    (h : lieBracket ℝ (MovingAction.field G (1 : G) a u)
        (MovingAction.field G (1 : G) b v) (s,c₁ 1) = 0) :
    fderiv ℝ v s a - fderiv ℝ u s b + commutator G (u s) (v s) = 0 := by
  have hw := congrArg Prod.snd h
  rw [lieBracket, MovingAction.derivative G (1 : G) b hv,
    MovingAction.derivative G (1 : G) a hu] at hw
  simp only [MovingAction.field,Prod.snd_sub,Prod.snd_zero] at hw
  have hb := MovingAction.field_bracket G (1 : G) (E := E) (u s) (v s)
  apply chartField_injective (G := G)
  rw [map_zero,map_add,map_sub,← hb,lieBracket]
  refine Eq.trans ?_ hw
  abel

theorem gaugeForm_flat (hg : ContMDiffAt JB JG ∞ g s) (a b : B) :
    fderiv ℝ (fun t => gaugeForm E g t b) s a - fderiv ℝ (fun t => gaugeForm E g t a) s b +
      commutator G (gaugeForm E g s a) (gaugeForm E g s b) = 0 := by
  have hd (v : B) := (gaugeForm_smooth hg v).differentiableAt (by simp)
  have hu (v : B) : DifferentiableAt ℝ
      (MovingAction.field G (1 : G) v (fun t => gaugeForm E g t v))
      (s,c₁ ((g s)⁻¹ * g s)) := by
    rw [inv_mul_cancel]
    exact MovingAction.diff_field G (1 : G) v (hd v)
  have h := bracket_transport_const (smooth_lift hg) (hu a) (hu b)
    (gauge_transport hg a) (gauge_transport hg b)
  rw [inv_mul_cancel] at h
  exact moving_zero (hd a) (hd b) h

omit [FiniteDimensional ℝ E] in
private theorem commutator_double (a b : E) :
    commutator G ((2 : ℕ) • a) ((2 : ℕ) • b) =
      (2 : ℕ) • ((2 : ℕ) • commutator G a b) := by
  have hd := (smooth_adjoint_apply (K := G) b).mdifferentiable (by simp) 1
  have h : (fun k : G => adjoint E k (b+b)) =
      (fun k : G => adjoint E k b) + (fun k : G => adjoint E k b) :=
    funext fun k => map_add _ _ _
  rw [two_smul,two_smul,commutator,h,mfderiv_add hd hd]
  let T := D E E (fun k : G => adjoint E k b) 1
  change (T + T) (a+a) = (2 : ℕ) • ((2 : ℕ) • T a)
  rw [map_add,add_apply,two_smul,two_smul]

/-- Flatness of the connection d + 2α follows from its expression
as a pure gauge on a neighborhood of the point. -/
theorem pureGauge_flat (hg : ContMDiffAt JB JG ∞ g s)
    (hα : ∀ᶠ t in 𝓝 s, ∀ a, (2 : ℕ) • α t a =
      D E E (fun v : G => (g t)⁻¹ * v) (g t) (D B E g t a)) (a b : B) :
    fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • commutator G (α s a) (α s b) = 0 := by
  have hd (v : B) : fderiv ℝ (fun t => gaugeForm E g t v) s =
      fderiv ℝ (fun t => α t v) s + fderiv ℝ (fun t => α t v) s := by
    have he : (fun t => gaugeForm E g t v) =ᶠ[𝓝 s] fun t => α t v + α t v := by
      filter_upwards [hα] with t ht
      rw [gaugeForm_apply,← ht,two_smul]
    have hv := (pureGauge_regular hg hα v).differentiableAt (by simp)
    exact he.fderiv_eq.trans (fderiv_fun_add hv hv)
  have hw (v : B) : gaugeForm E g s v = (2 : ℕ) • α s v := (hα.self_of_nhds v).symm
  have h := gaugeForm_flat hg a b
  rw [hd,hd,hw,hw,commutator_double] at h
  apply smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • _ = (2 : ℝ) • (0 : E)
  rw [smul_zero,two_smul]
  simp only [add_apply,two_smul] at h
  refine Eq.trans ?_ h
  abel

end NonlinearBKNMorphism.Coupling.Associated
