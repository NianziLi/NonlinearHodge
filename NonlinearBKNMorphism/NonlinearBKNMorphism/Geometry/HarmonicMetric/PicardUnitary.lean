import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardHolomorphic
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedCharacter
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedDualPoints

/-!
# Identifying the modified bundle on each elliptic fiber

The chart index is fixed along the entire elliptic curve. In this frame
a holomorphic gauge gives the flat unitary presentation. The family of
gauges need not be continuous in the base parameter.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff Classical
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare Twisted.Dual
local notation "J" => 𝓘(ℂ,ℂ)
local notation "V" => ℂ × ℂ
set_option maxHeartbeats 750000

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (B : Branch S)

def multiplier (i s : S) : ℂ := exp (2 * Real.pi * I * B.w i s) ^ 2

theorem multiplier_ne (i s : S) : B.multiplier i s ≠ 0 := pow_ne_zero _ (exp_ne_zero _)

theorem multiplier_central {s : S} (h : s ∈ B.U B.o) :
    B.multiplier B.o s = Lattice.a (B.t s) / Lattice.b (B.t s) := by
  rw [multiplier,B.center s h,exp_branch (B.good s h)]
  have hb := div_ne_zero (B.good s h).2 (B.good s h).1
  rw [eq_div_iff (show Lattice.b (B.t s) ≠ 0 from hb),sq,mul_assoc,Lattice.ab (B.good s h),mul_one]

theorem gauge_ne (u z : ℂ) : Lattice.gauge u z ≠ 0 := exp_ne_zero _

def unitary (i s : S) (hi : s ∈ B.U i) (u z : ℂ) : V ≃ₗ[ℂ] V where
  toLinearMap := (diagonal (Lattice.gauge u z)).comp (B.toPair i s)
  invFun v := B.ofPair i s (diagonal (Lattice.gauge u z)⁻¹ v)
  left_inv v := by
    change B.ofPair i s ((Lattice.gauge u z)⁻¹ * (Lattice.gauge u z * (B.toPair i s v).1),
      (B.toPair i s v).2) = v
    rw [inv_mul_cancel_left₀ (gauge_ne _ _)]
    exact B.of_to i s hi v
  right_inv v := by
    change diagonal _ (B.toPair i s (B.ofPair i s _)) = _
    rw [B.to_of i s hi]
    exact Prod.ext (mul_inv_cancel_left₀ (gauge_ne u z) v.1) rfl

theorem unitary_apply (i s : S) (hi : s ∈ B.U i) (u z : ℂ) (v : V) :
    B.unitary i s hi u z v =
      (Lattice.gauge u z * (B.toPair i s v).1,(B.toPair i s v).2) := rfl

theorem unitary_change (i s : S) (hi : s ∈ B.U i) {u : ℂ} (hu : u = B.multiplier i s)
    (c : ℂ) (hc : c ∈ Square.lattice) (z : ℂ) (v : V) :
    B.unitary i s hi u (z+c) (B.transport i i c s z v) =
      D u c (B.unitary i s hi u z v) := by
  have hne : u ≠ 0 := hu.symm ▸ B.multiplier_ne i s
  obtain ⟨m,hm⟩ := ((Square.lattice_iff _).mp hc).1
  have e : Lattice.gauge u c * u ^ m = (Twisted.ρ u c)⁻¹ := by
    apply mul_left_cancel₀ (Twisted.ρ_ne u c)
    rw [← mul_assoc, mul_inv_cancel₀ (Twisted.ρ_ne _ _)]
    exact Twisted.character_int u hne c m hm
  have he : g c 0 z (B.w i s) ^ 2 = u ^ m := by
    rw [g_period hm,hu,multiplier,← zpow_ofNat,← zpow_mul,← zpow_ofNat,← zpow_mul,mul_comm m]
  rw [unitary_apply,unitary_apply,transport_eq,sub_self,he,B.to_of _ _ hi,D_apply,← e]
  refine Prod.ext ?_ rfl
  change Lattice.gauge u (z+c) * (u ^ m * (B.toPair i s v).1) =
    Lattice.gauge u c * u ^ m * (Lattice.gauge u z * (B.toPair i s v).1)
  rw [Lattice.gauge,mul_add,exp_add]
  unfold Lattice.gauge
  ring

theorem hol_frame (i s : S) (hi : s ∈ B.U i) (u : ℂ) :
    ContDiff ℂ ∞ (fun p : ℂ × V => B.unitary i s hi u p.1 p.2) := by
  have hv : ContDiff ℂ ∞ (fun p : ℂ × V => B.toPair i s p.2) :=
    (B.toPair i s).toContinuousLinearMap.contDiff.comp contDiff_snd
  simp only [unitary_apply,Lattice.gauge]
  exact ((by fun_prop : ContDiff ℂ ∞ (fun p : ℂ × V =>
    exp (-(Real.log ‖u‖ : ℂ) * p.1))).mul hv.fst).prodMk hv.snd

theorem hol_frame_inv (i s : S) (hi : s ∈ B.U i) (u : ℂ) :
    ContDiff ℂ ∞ (fun p : ℂ × V => (B.unitary i s hi u p.1).symm p.2) := by
  change ContDiff ℂ ∞ (fun p : ℂ × V =>
    B.ofPair i s ((Lattice.gauge u p.1)⁻¹*p.2.1,p.2.2))
  simp only [Lattice.gauge,← exp_neg]
  apply (B.ofPair i s).toContinuousLinearMap.contDiff.comp
  fun_prop

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
