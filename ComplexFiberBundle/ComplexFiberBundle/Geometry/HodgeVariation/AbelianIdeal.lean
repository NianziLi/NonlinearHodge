import ComplexFiberBundle.Geometry.HodgeVariation.GroupAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.CartanIntegralDirection
import Mathlib.Analysis.ODE.Gronwall

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
open ComplexFiberBundle.Algebra.LieGroups.IntegralDirection
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] (c : ExpChart G E)
    (W : Submodule ℂ E)

omit [ConnectedSpace G] in
/-- A solution of the adjoint equation with initial condition in W stays in W.
The complementary projection satisfies a homogeneous differential inequality. -/
private theorem exp_preserves (hW : ∀ x y : E, y ∈ W → c.ad x y ∈ W)
    (x y : E) (hy : y ∈ W) : c.Ad (c.exp x) y ∈ W := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let P : E →L[ℂ] E := (LinearMap.id - W.subtype.comp r).toContinuousLinearMap
  have pzero (z : E) (hz : z ∈ W) : P z = 0 := by
    have h : r z = ⟨z,hz⟩ := LinearMap.congr_fun hr ⟨z,hz⟩
    change z - (r z).val = 0
    rw [h,sub_self]
  let A : E →L[ℂ] E := LinearMap.toContinuousLinearMap (c.ad x)
  let f := fun t : ℝ => c.Ad (c.exp (t • x)) y
  let Q := P.restrictScalars ℝ
  have eq (z : E) : P (A z) = (P.comp A) (P z) := by
    change P (A z) = P (A (z - (r z).val))
    rw [map_sub,map_sub,pzero (A (r z).val) (hW x _ (r z).property),sub_zero]
  have d (t : ℝ) : HasDerivAt (Q ∘ f) (P (A (f t))) t :=
    Q.hasFDerivAt.comp_hasDerivAt t (adRayDerivative c x y t)
  have h0 : (Q ∘ f) 0 = 0 := by
    change P (c.Ad (c.exp ((0:ℝ) • x)) y) = 0
    rw [zero_smul,c.exp_zero,adOne,pzero y hy]
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := Q ∘ f) (f' := fun t => P (A (f t))) (K := ‖P.comp A‖) (b := 1)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) h0
    (fun t _ => by rw [eq]; exact (P.comp A).le_opNorm (P (f t))) 1 ⟨zero_le_one,le_rfl⟩
  change f 1 - (r (f 1)).val = 0 at hz
  have hm : f 1 ∈ W := (sub_eq_zero.mp hz).symm ▸ (r (f 1)).property
  simpa only [f,one_smul] using hm

/-- Connectedness promotes infinitesimal invariance to group invariance. -/
theorem ideal_invariant (hW : ∀ x y : E, y ∈ W → c.ad x y ∈ W) :
    ∀ g : G, ∀ y ∈ W, c.Ad g y ∈ W := by
  apply generate (fun g : G => ∀ y ∈ W, c.Ad g y ∈ W)
  · intro y hy
    rwa [adOne]
  · filter_upwards [c.exp.open_target.mem_nhds (oneTarget c)] with a ha
    intro b hb y hy
    rw [adMul]
    have h := exp_preserves c W hW (c.exp.symm a) _ (hb y hy)
    rwa [c.exp.right_inv ha] at h

/-- Exponentiation of an abelian ideal gives a connected abelian normal
subgroup even without any closedness hypothesis on the image. -/
theorem abelianIdeal_zero (ss : SemisimpleGroup G)
    (hi : ∀ x y : E, y ∈ W → c.ad x y ∈ W)
    (ha : ∀ x y : E, x ∈ W → y ∈ W → c.ad x y = 0) : W = ⊥ := by
  let H : Subgroup G := {
    carrier := c.exp '' (W : Set E)
    one_mem' := ⟨0,W.zero_mem,c.exp_zero⟩
    mul_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x+y,W.add_mem hx hy,exp_add_commuting c x y (ha x y hx hy)⟩
    inv_mem' := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨-x,W.neg_mem hx,expMinus c x⟩ }
  have hn : H.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨c.Ad g x,ideal_invariant c W hi g x hx,expAd c g x⟩
  have hc : IsPreconnected (H : Set G) :=
    (W.restrictScalars ℝ).convex.isPreconnected.image _ (expContinuous c).continuousOn
  have hab : ∀ a b : G, a ∈ H → b ∈ H → a*b = b*a := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [← exp_add_commuting c x y (ha x y hx hy),add_comm,
      exp_add_commuting c y x (ha y x hy hx)]
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  apply rayUnique c
  intro t
  rw [smul_zero,c.exp_zero]
  exact ss H hn hc hab _ ⟨t • x,(W.restrictScalars ℝ).smul_mem t hx,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
