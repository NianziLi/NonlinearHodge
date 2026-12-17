import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilGroupCurve
import ComplexFiberBundle.Algebra.LieGroups.HolomorphicActionCharts
import Mathlib.Algebra.Group.Action.Faithful

/-! # Faithfulness of the infinitesimal action in the nonlinear Weil criterion -/

noncomputable section
open Set Filter Metric Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open FlatCharts FlatCharts.PrincipalGeometry AssociatedHiggs

local notation "IC" => 𝓘(ℂ, ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)

variable {G Y X B : ComplexManifold} [Group G.carrier]

/-- A holomorphic curve into a manifold with zero velocity on a disc
is constant on the entire disc. The chart can vary with the point. -/
theorem constant_curve_of_zero_velocity {r : ℝ} (hr : 0 < r) {c : ℂ → Y.carrier}
    (hol : ∀ z ∈ ball (0 : ℂ) r, MDifferentiableAt IC J(Y) c z)
    (zero : ∀ z ∈ ball (0 : ℂ) r, mfderiv IC J(Y) c z (1 : ℂ) = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : c z = c 0 := by
  let U := ball (0 : ℂ) r
  have localEq (w : ℂ) (hw : w ∈ U) : ∀ᶠ t in 𝓝 w, c t = c w := by
    let y := c w
    let V := (chartAt Y.model y).source
    have hv : V ∈ 𝓝 (c w) := (chartAt _ _).open_source.mem_nhds (mem_chart_source _ _)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (isOpen_ball.mem_nhds hw) ((hol w hw).continuousAt hv))
    let f := encode Y y ∘ c
    have hd (t : ℂ) (ht : t ∈ ball w ε) : DifferentiableAt ℂ f t :=
      mdifferentiableAt_iff_differentiableAt.mp
        ((encode_hol Y ((hsub ht).2 : c t ∈ V)).comp t (hol t (hsub ht).1))
    have hzero : EqOn (fderiv ℂ f) 0 (ball w ε) := by
      intro t ht
      apply ContinuousLinearMap.ext_ring
      have d := mvfderiv_comp t (encode_hol Y ((hsub ht).2 : c t ∈ V)) (hol t (hsub ht).1)
      rw [mvfderiv_eq_fderiv] at d
      refine (DFunLike.congr_fun d (1 : ℂ)).trans ?_
      change mfderiv J(Y) J(Y) (encode Y y) (c t) (mfderiv IC J(Y) c t (1 : ℂ)) = 0
      rw [zero t (hsub ht).1, map_zero]
    filter_upwards [Metric.ball_mem_nhds w hε] with t ht
    have hft := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball w ε).isPreconnected
      (fun t ht => (hd t ht).differentiableWithinAt) hzero ht (mem_ball_self hε)
    exact (decode_encode Y ((hsub ht).2 : c t ∈ V)).symm.trans
      ((congrArg (decode Y y) hft).trans (decode_encode Y (mem_chart_source _ _)))
  have lc : IsLocallyConstant (fun x : U => c x.val) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (fun x =>
      continuous_subtype_val.continuousAt.eventually (localEq x.val x.property))
  letI : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) r).isPreconnected
  exact lc.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (⟨z,hz⟩ : U)) (mem_univ (⟨0,mem_ball_self hr⟩ : U))

variable [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
  (bundle : PrincipalGeometry X B G)

include bundle in
/-- All orbit maps of the same integral curve have zero velocity if
the infinitesimal action vanishes identically. Faithfulness then
forces the curve itself to be constant. -/
theorem right_curve_constant_of_zero_action
    (act : ∀ y : Y.carrier, MDifferentiable J(G) J(Y) (fun g : G.carrier => g • y))
    {v : G.model}
    (hv : ∀ y : Y.carrier, mfderiv J(G) J(Y) (fun g : G.carrier => g • y) 1 v = 0)
    {r : ℝ} (hr : 0 < r) {γ : ℂ → G.carrier} (h0 : γ 0 = 1)
    (hγ : ∀ z ∈ ball (0 : ℂ) r, MDifferentiableAt IC J(G) γ z ∧
      mfderiv IC J(G) γ z (1 : ℂ) = rightTangent G (γ z) v)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : γ z = 1 := by
  apply eq_of_smul_eq_smul (α := Y.carrier)
  intro y
  let a := fun g : G.carrier => g • y
  have h (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : mfderiv IC J(Y) (a ∘ γ) w (1 : ℂ) = 0 := by
    have ha : MDifferentiableAt J(G) J(Y) a (γ w) := act y _
    rw [mfderiv_comp w ha (hγ w hw).1]
    change mfderiv J(G) J(Y) a (γ w) (mfderiv IC J(G) γ w (1 : ℂ)) = 0
    rw [(hγ w hw).2]
    let R := fun g : G.carrier => g * γ w
    have hR : MDifferentiableAt J(G) J(G) R 1 := bundle.rightMultiplication_holomorphic _ _
    have h1 : R 1 = γ w := one_mul _
    have ha' : MDifferentiableAt J(G) J(Y) a (R 1) := act y _
    have comp := mfderiv_comp (1 : G.carrier) ha' hR
    have eq : a ∘ R = fun g : G.carrier => g • (γ w • y) := funext fun g => mul_smul g (γ w) y
    rw [eq, h1] at comp
    exact (DFunLike.congr_fun comp v).symm.trans (hv _)
  have h' := constant_curve_of_zero_velocity (Y := Y) hr (c := a ∘ γ)
    (fun w hw => (act y _).comp w (hγ w hw).1) h hz
  rw [Function.comp_apply, Function.comp_apply, h0] at h'
  exact h'

include bundle in
/-- A faithful action with holomorphic orbit maps separates tangent
vectors at the identity by their infinitesimal orbit fields. -/
theorem zero_of_zero_orbit_derivatives
    (act : ∀ y : Y.carrier, MDifferentiable J(G) J(Y) (fun g : G.carrier => g • y))
    (v : G.model)
    (hv : ∀ y : Y.carrier, mfderiv J(G) J(Y) (fun g : G.carrier => g • y) 1 v = 0) :
    v = 0 := by
  obtain ⟨r,hr,γ,h0,hγ⟩ := bundle.exists_right_curve v
  have heq : γ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : G.carrier) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    exact right_curve_constant_of_zero_action bundle act hv hr h0 hγ hz
  have hd := heq.mfderiv_eq (I := IC) (I' := J(G))
  rw [mfderiv_const] at hd
  have h := (hγ 0 (mem_ball_self hr)).2
  rw [hd, h0] at h
  have idR : (fun g : G.carrier => g * 1) = id := funext mul_one
  rw [rightTangent, idR, mfderiv_id] at h
  exact h.symm

include bundle in
/-- In any coordinates on the infinitesimal action, evaluation against
the orbit derivatives gives the injectivity used in Corollary 1.5. -/
theorem infinitesimal_injective_of_faithful
    {P W : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [Module (MonoidAlgebra ℂ G.carrier) P] [Module (MonoidAlgebra ℂ G.carrier) W]
    (frame : P ≃L[ℂ] G.model) (τ : P →ₗ[MonoidAlgebra ℂ G.carrier] W)
    (act : ∀ y : Y.carrier, MDifferentiable J(G) J(Y) (fun g : G.carrier => g • y))
    (ev : Y.carrier → W →L[ℂ] Y.model)
    (represents : ∀ y v, ev y (τ v) =
      mfderiv J(G) J(Y) (fun g : G.carrier => g • y) 1 (frame v)) :
    Function.Injective τ := by
  intro v w h
  apply sub_eq_zero.mp
  apply frame.injective
  rw [map_zero]
  apply zero_of_zero_orbit_derivatives bundle act
  intro y
  change (mfderiv J(G) J(Y) (fun g : G.carrier => g • y) 1 (frame (v - w)) : Y.model) = 0
  refine (represents y (v - w)).symm.trans ?_
  rw [map_sub, h, sub_self, map_zero]
  rfl

end NonlinearHodge.PaperGeometry.Weil
