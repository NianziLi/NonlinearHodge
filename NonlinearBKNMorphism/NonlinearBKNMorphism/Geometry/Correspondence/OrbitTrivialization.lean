import NonlinearBKNMorphism.Geometry.Correspondence.PolarizedOrbits

/-!
# Local homogeneous representatives for the orbit equations

The lifts agree with the chosen lifts at the center. Away from its
affine chart we keep the original lifts. Thus the linear constraints
are defined everywhere, and each one is holomorphic near the center.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I J : Type} [Fintype I] [Fintype J] {K : KahlerBase.{u}}
    (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)

local notation "T" => L.G.Lie
local notation "E" => (I → ℂ)

def Realizes (g : L.G.Points) : Prop :=
  ∃ R : E ≃ₗ[ℂ] E, ∀ y, ∃ a : ℂ, a ≠ 0 ∧ R (c.lift y).ofLp = a • (c.lift (L.act g y)).ofLp

variable {L c}

theorem Realizes.mul {g h : L.G.Points} (hg : Realizes L c g) (hh : Realizes L c h) :
    Realizes L c (g*h) := by
  obtain ⟨R,hr⟩ := hg
  obtain ⟨S,hs⟩ := hh
  refine ⟨S.trans R,fun y => ?_⟩
  obtain ⟨a,ha,ea⟩ := hs y
  obtain ⟨b,hb,eb⟩ := hr (L.act h y)
  have hm : L.act (g*h) y = L.act g (L.act h y) := by
    unfold ReductiveOfKahlerType.act
    rw [map_mul]
    rfl
  exact ⟨a*b,mul_ne_zero ha hb,by rw [LinearEquiv.trans_apply,ea,map_smul,eb,smul_smul,hm]⟩

namespace OrbitChart

variable (L c)

def point (z : T) (y : L.Y.carrier) := L.act (L.G.param 1 z) y

@[simp] theorem point_zero (y : L.Y.carrier) : point L 0 y = y := by
  rw [point,L.orbit_param_zero,ReductiveOfKahlerType.act,map_one]
  rfl

def functional (x : T) (y : L.Y.carrier) : V I →L[ℂ] ℂ :=
  innerSL ℂ (c.lift (point L x y))

theorem nz (x : T) (y : L.Y.carrier) : functional L c x y (c.lift (point L x y)) ≠ 0 :=
  inner_self_ne_zero.mpr (c.nonzero _)

open scoped Classical in
def factor (x z : T) (y : L.Y.carrier) : ℂ :=
  let U := functional L c x y
  let d := U (c.lift (point L z y))
  if d = 0 then 1 else U (c.lift (point L x y)) / d

theorem factor_ne (x z : T) (y : L.Y.carrier) : factor L c x z y ≠ 0 := by
  unfold factor
  dsimp only
  split
  · exact one_ne_zero
  · exact div_ne_zero (nz L c x y) (by assumption)

def lift (x z : T) (y : L.Y.carrier) : E :=
  factor L c x z y • (c.lift (point L z y)).ofLp

theorem lift_at (x : T) (y : L.Y.carrier) :
    lift L c x x y = (c.lift (point L x y)).ofLp := by
  simp only [lift,factor,ite_eq_right (nz L c x y),div_self (nz L c x y),one_smul]

@[simp] theorem lift_zero : lift L c 0 0 = fun y => (c.lift y).ofLp := by
  funext y
  rw [lift_at,point_zero]

theorem lift_ne (x z : T) (y : L.Y.carrier) : lift L c x z y ≠ 0 := by
  refine smul_ne_zero (factor_ne L c x z y) ?_
  intro h
  exact c.nonzero _ (by ext j; exact congrFun h j)

theorem lift_near (x : T) (y : L.Y.carrier) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun u => lift L c x u y) z := by
  let U := functional L c x y
  let a := U (c.lift (point L x y))
  let f := fun z => point L z y
  have hf : MDifferentiable 𝓘(ℂ,T) 𝓘(ℂ,L.Y.model) f := L.orbit_param_holomorphic 1 y
  have ho : IsOpen {z | U (c.lift (f z)) ≠ 0} := (c.open_nonzero U).preimage hf.continuous
  filter_upwards [ho.eventually_mem (nz L c x y)] with z hz
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  have hn := mdifferentiableAt_iff_differentiableAt.mp
    ((c.normalized_diff (f z) U hz).comp z (hf z))
  apply ((e.differentiableAt.comp z hn).const_smul a).congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hz] with t ht
  change factor L c x t y • _ = a • e ((U (c.lift (f t)))⁻¹ • c.lift (f t))
  rw [map_smul,smul_smul]
  dsimp only [factor]
  rw [ite_eq_right ht,div_eq_mul_inv]
  rfl

theorem lift_realizes (x z : T) (hr : Realizes L c (L.G.param 1 z)) :
    ∃ R : E ≃ₗ[ℂ] E, ∀ y, ∃ a : ℂ, a ≠ 0 ∧ R (c.lift y).ofLp = a • lift L c x z y := by
  obtain ⟨R,hR⟩ := hr
  refine ⟨R,fun y => ?_⟩
  obtain ⟨a,ha,ea⟩ := hR y
  refine ⟨a / factor L c x z y,div_ne_zero ha (factor_ne _ _ _ _ _),?_⟩
  rw [ea,lift,smul_smul,div_mul_cancel₀ _ (factor_ne _ _ _ _ _)]
  rfl

end OrbitChart
end NonlinearBKNMorphism.ProjectiveMonodromy
