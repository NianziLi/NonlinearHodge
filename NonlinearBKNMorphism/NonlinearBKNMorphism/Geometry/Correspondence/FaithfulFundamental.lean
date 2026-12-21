import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Faithful actions are infinitesimally faithful

A local integral curve of the left invariant field through the identity
works on the same interval for every orbit map. If the associated
fundamental field vanishes, all the orbit curves are constant on this
interval. Faithfulness then forces the original curve to be constant.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Filter Set
open scoped Manifold Topology ContDiff

variable {H E Y V : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E H]
    [LieGroup 𝓘(ℝ,E) ∞ H]
    [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,V) 1 Y]

local notation "IH" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem constant_on_ball {γ : ℝ → Y} {ε : ℝ} (hε : 0 < ε)
    (hγ : ∀ t ∈ Metric.ball (0 : ℝ) ε, HasMFDerivAt IR IY γ t 0)
    (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) : γ t = γ 0 := by
  let U := Metric.ball (0 : ℝ) ε
  have hU : IsPreconnected U := (convex_ball (0 : ℝ) ε).isPreconnected
  let _ := isPreconnected_iff_preconnectedSpace.mp hU
  let W : (y : Y) → TangentSpace IY y := 0
  have hv : ContMDiff IY (IY).tangent 1 (fun y => (⟨y,W y⟩ : TangentBundle IY Y)) :=
    Bundle.contMDiff_zeroSection ℝ (fun y : Y => TangentSpace IY y)
  have hl : IsLocallyConstant (fun u : U => γ u.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    have hi : IsMIntegralCurveAt γ W u.val := by
      filter_upwards [Metric.isOpen_ball.mem_nhds u.property] with r hr
      simpa only [W,Pi.zero_apply,ContinuousLinearMap.smulRight_zero] using! hγ r hr
    have hc : IsMIntegralCurve (fun _ => γ u.val) W := isMIntegralCurve_const rfl
    have he := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hv _) hi (hc.isMIntegralCurveAt _) rfl
    exact (continuous_subtype_val.tendsto u).eventually he
  exact hl.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨0,Metric.mem_ball_self hε⟩

variable [FiniteDimensional ℝ E]

private theorem invariant_curve (a : GroupLieAlgebra IH H) :
    ∃ γ : ℝ → H, γ 0 = 1 ∧ IsMIntegralCurveAt γ (mulInvariantVectorField a) 0 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ : LieGroup IH (minSmoothness ℝ 3) H := by
    simp only [minSmoothness, ite_eq_left (show IsRCLikeNormedField ℝ from inferInstance)]
    infer_instance
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
    ((contMDiff_mulInvariantVectorField a).of_le (by simp [minSmoothness,
      show IsRCLikeNormedField ℝ from inferInstance]) 1)

omit [FiniteDimensional ℝ E] [LieGroup IH ∞ H] in
private theorem invariant_at_one (a : GroupLieAlgebra IH H) :
    mulInvariantVectorField a (1 : H) = a := by
  unfold mulInvariantVectorField
  rw [show (fun x : H => 1 * x) = id from funext one_mul,mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [LieGroup IH ∞ H] in
private theorem invariant_vanishes {a : GroupLieAlgebra IH H} {γ : ℝ → H}
    (hγ : IsMIntegralCurveAt γ (mulInvariantVectorField a) 0) (h₀ : γ 0 = 1)
    (he : γ =ᶠ[𝓝 (0 : ℝ)] fun _ => 1) : a = 0 := by
  have hh := hγ.hasMFDerivAt.mfderiv
  rw [he.mfderiv_eq, mfderiv_const] at hh
  have hd : mulInvariantVectorField a (γ 0) = 0 := by
    have h := DFunLike.congr_fun hh.symm (1 : ℝ)
    change (1 : ℝ) • mulInvariantVectorField a (γ 0) = 0 at h
    rwa [one_smul] at h
  rw [h₀,invariant_at_one] at hd
  exact hd

/-- A family that separates points may transform by changing the index
as well as by a differentiable target map under left translation. -/
theorem zero_of_reindexed_family {ι : Type*} (J : ι → H → Y)
    (sep : ∀ h h', (∀ i, J i h = J i h') → h = h')
    (hd : ∀ i, MDifferentiable IH IY (J i))
    (ht : ∀ i h, ∃ j : ι, ∃ T : Y → Y,
      MDifferentiableAt IY IY T (J j 1) ∧ ∀ k, J i (h*k) = T (J j k))
    (a : E) (ha : ∀ i, mfderiv IH IY (J i) 1 a = 0) : a = 0 := by
  let W := mulInvariantVectorField (I := IH) (G := H) a
  have hz (h : H) (i : ι) : mfderiv IH IY (J i) h (W h) = 0 := by
    obtain ⟨j,T,hT,he⟩ := ht i h
    have hl : ContMDiff IH IH ∞ (fun k : H => h * k) := contMDiff_const.mul contMDiff_id
    have e := mfderiv_comp (1 : H) (hd i (h*1)) (hl.mdifferentiable (by simp) 1)
    have eq : J i ∘ (fun k : H => h*k) = T ∘ J j := funext he
    rw [eq,mfderiv_comp 1 hT (hd j 1),mul_one] at e
    have hw := DFunLike.congr_fun e.symm a
    change mfderiv IH IY (J i) h (W h) = mfderiv IY IY T (J j 1) (mfderiv IH IY (J j) 1 a) at hw
    rw [ha,map_zero] at hw
    exact hw
  obtain ⟨γ,h₀,hγ⟩ := invariant_curve (H := H) (E := E) a
  apply invariant_vanishes hγ h₀
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff_ball.mp hγ
  have hc (i : ι) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) :
      HasMFDerivAt IR IY (J i ∘ γ) t 0 := by
    have d := (hd i (γ t)).hasMFDerivAt.comp t (h t ht)
    have he : (mfderiv IH IY (J i) (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t))) = 0 := by
      apply ContinuousLinearMap.ext
      intro r
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul,
        hz,smul_zero,zero_apply]
    erw [he] at d
    exact d
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  apply sep
  intro i
  exact (constant_on_ball hε (hc i) t ht).trans (congrArg (J i) h₀)

/-- A separating family with an ordinary translation law detects
every tangent vector at the identity. -/
theorem zero_of_separating_family {ι : Type*} (J : ι → H → Y)
    (sep : ∀ h h', (∀ i, J i h = J i h') → h = h')
    (hd : ∀ i, MDifferentiable IH IY (J i))
    (ht : ∀ i h, ∃ T : Y → Y,
      MDifferentiableAt IY IY T (J i 1) ∧ ∀ k, J i (h*k) = T (J i k))
    (a : E) (ha : ∀ i, mfderiv IH IY (J i) 1 a = 0) : a = 0 :=
  zero_of_reindexed_family J sep hd (fun i h => ⟨i,ht i h⟩) a ha

/-- An injective map whose left translates factor through differentiable
maps of the target has injective differential at the identity. -/
theorem injective_of_translates {f : H → Y} (hi : Function.Injective f)
    (hd : MDifferentiable IH IY f)
    (ht : ∀ h, ∃ T : Y → Y, MDifferentiableAt IY IY T (f 1) ∧ ∀ k, f (h*k) = T (f k)) :
    Function.Injective (mfderiv IH IY f 1) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply zero_of_separating_family (E := E) (V := V) (fun _ : Unit => f)
    (fun _ _ h => hi (h ())) (fun _ => hd) (fun _ => ht) (a-b)
  intro _
  exact (map_sub _ a b).trans (sub_eq_zero.mpr hab)

/-- A group homomorphism needs only differentiable left translations
on its image. The target can be a group lacking a Lie group structure. -/
theorem injective_mfderiv_one [Group Y] (f : H →* Y)
    (hi : Function.Injective f) (hd : MDifferentiable IH IY f)
    (ht : ∀ h : H, MDifferentiableAt IY IY (fun y => f h * y) 1) :
    Function.Injective (mfderiv IH IY f 1) :=
  injective_of_translates hi hd fun h =>
    ⟨fun y => f h * y,by rw [map_one]; exact ht h,fun k => map_mul f h k⟩

/-- If left translations by elements of the image are differentiable,
the same injectivity holds at every point of the source. -/
theorem injective_mfderiv_hom [Group Y] (f : H →* Y)
    (hi : Function.Injective f) (hd : MDifferentiable IH IY f)
    (ht : ∀ h : H, MDifferentiable IY IY (fun y => f h * y)) (h : H) :
    Function.Injective (mfderiv IH IY f h) := by
  have h₁ := injective_mfderiv_one f hi hd (fun g => ht g 1)
  have hl (g : H) : MDifferentiable IH IH (fun k : H => g * k) :=
    (show ContMDiff IH IH ∞ (fun k : H => g * k) from
      contMDiff_const.mul contMDiff_id).mdifferentiable (by simp)
  have he : f ∘ (fun k => h⁻¹ * k) = (fun y => f h⁻¹ * y) ∘ f :=
    funext fun k => map_mul f h⁻¹ k
  have e := mfderiv_comp h (hd (h⁻¹ * h)) (hl h⁻¹ h)
  rw [he,mfderiv_comp h (ht h⁻¹ (f h)) (hd h), inv_mul_cancel] at e
  have hleft : Function.Injective (mfderiv IH IH (fun k => h⁻¹ * k) h) := by
    have eq : (fun k => h*k) ∘ (fun k => h⁻¹*k) = id := funext fun k => mul_inv_cancel_left h k
    have d := mfderiv_comp h (hl h (h⁻¹*h)) (hl h⁻¹ h)
    rw [eq,mfderiv_id] at d
    exact Function.LeftInverse.injective
      (g := mfderiv IH IH (fun k => h*k) (h⁻¹*h)) (fun v => DFunLike.congr_fun d.symm v)
  intro a b hab
  apply hleft
  apply h₁
  exact (DFunLike.congr_fun e.symm a).trans
    ((congrArg (mfderiv IY IY (fun y => f h⁻¹*y) (f h)) hab).trans (DFunLike.congr_fun e b))

variable [MulAction H Y] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ H Y]

theorem fundamental_eq_zero (faithful : ∀ h k : H, (∀ y : Y, h • y = k • y) → h = k)
    (a : E) (ha : ∀ y : Y, fundamental H E V y a = 0) : a = 0 := by
  apply zero_of_reindexed_family (E := E) (V := V) (fun y : Y => fun g : H => g⁻¹ • y)
    ?_ (fun y => (smooth_inverse_orbit (K := H) (E := V) (L := E) y).mdifferentiable
      (by simp)) ?_ a ha
  · intro h k he
    exact inv_injective (faithful _ _ he)
  · intro y h
    refine ⟨h⁻¹ • y,id,mdifferentiableAt_id,fun k => ?_⟩
    rw [mul_inv_rev,mul_smul]
    rfl

theorem fundamental_injective
    (faithful : ∀ h k : H, (∀ y : Y, h • y = k • y) → h = k) :
    Function.Injective (HamiltonianAction.action H E Y V) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply fundamental_eq_zero (E := E) (V := V) faithful
  intro y
  exact (map_sub _ a b).trans (sub_eq_zero.mpr (congrFun hab y))

end NonlinearBKNMorphism.Coupling.Associated
