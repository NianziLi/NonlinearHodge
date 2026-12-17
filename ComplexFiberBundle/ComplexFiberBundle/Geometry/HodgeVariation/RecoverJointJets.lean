import ComplexFiberBundle.Geometry.HodgeVariation.MixedJetBound
import ComplexFiberBundle.Geometry.HodgeVariation.JointErrorJet

noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace FramedJet
open TensorJet
variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}

namespace Coordinates
open CompactJet LinearizedHodge
open private chartSmooth from ComplexFiberBundle.Geometry.HodgeVariation.LinearJointMeasurements
variable (C : Coordinates A H e D) (M : HitchinConnection P D)


open SmoothKernel

variable {α : Type*} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {k : ℕ}

private theorem array_bound (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (f : ℕ → ι → ℂ → (ℂ × Z) × Z)
    (hf : ∀ n t z, z ∈ (j.e t).target → ContDiffAt ℝ ∞ (f n t) z)
    (x : ℕ → FullArray Z μ k) (hx : ∀ n, FullRows i (x n) (f n))
    {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B)
    (a : α) (l : (ℂ × Z) × Z →ₗ[ℂ] ℂ) :
    JetBound (interior (W a)) k (fun n z => l (f n (i a) z)) := by
  let e := Module.finBasis ℂ ((ℂ × Z) × Z)
  have hcoord (b : Component Z) :
      JetBound (interior (W a)) k (fun n z => e.coord b (f n (i a) z)) := by
    let g := fun n z => projection Z b (f n (i a) z)
    have hs (n : ℕ) (z) (hz : z ∈ W a) : ContDiffAt ℝ ∞ (g n) z :=
      ((projection Z b).contDiff.restrict_scalars ℝ).contDiffAt.comp z (hf n _ z (hw a hz))
    apply JetBound.of_axes isOpen_interior (fun n z hz => hs n z (interior_subset hz))
    intro r K _ hi
    have hW : IsCompact (W a) := by
      obtain ⟨y,R,_,he⟩ := (hm a).1
      rw [he]
      exact isCompact_closedBall _ _
    refine ⟨B,fun n => ?_⟩
    have hL : ContinuousOn (spatial (dirs r) (g n)) (W a) :=
      fun z hz => (spatial_smooth (hs n z hz) _).continuousAt.continuousWithinAt
    refine (lp_subset (lp_compact hW hL) (hi.trans interior_subset)).trans ?_
    rw [← disk_area_norm (hm a) (x n (a,b) r) (f := spatial (dirs r) (g n)) (hx n (a,b) r)]
    exact (PiLp.norm_apply_le (x n (a,b)) r).trans
      ((PiLp.norm_apply_le (x n) (a,b)).trans (hB n))
  apply (JetBound.sum isOpen_interior
    (v := fun r n z => l (e r) * e.coord r (f n (i a) z))
    (fun r => (hcoord r).mul isOpen_interior (a := fun _ => l (e r))
      (fun _ _ => contDiffAt_const))).congr isOpen_interior
  intro n z _
  conv_rhs => rw [← e.sum_repr (f n (i a) z)]
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Bounded raw measurements control each of the three original
coefficients, including the contribution of the moving base. -/
theorem recover_raw_jets (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (m : ℕ → BeltramiRep j) (b : ℕ → Bar J) (p : ℕ → Hol J)
    (x : ℕ → FullArray Z μ k)
    (hx : ∀ n, FullRows i (x n) (C.rawRead M (m n) (b n) (p n)))
    {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B) :
    (∀ q, JetBound (j.e q).target k (fun n => (m n).v q)) ∧
    (∀ q, ScalarJets (j.e q).target k (fun n => (b n).val q)) ∧
    (∀ q, ScalarJets (j.e q).target k (fun n => (p n).val q)) := by
  have hs (n : ℕ) (t : ι) (z : ℂ) (hz : z ∈ (j.e t).target) :
      ContDiffAt ℝ ∞ (C.rawRead M (m n) (b n) (p n) t) z := by
    have h (l : L →ₗ[ℂ] ℂ) :
        ContDiffAt ℝ ∞ (fun w => l ((b n).val t w - (m n).v t w • M.A t w)) z := by
      simp only [map_sub,map_smul,smul_eq_mul]
      exact ((b n).property.2.1 t z hz l).sub (((m n).smooth t z hz).mul (M.smooth t z hz l))
    exact (((m n).smooth t z hz).prodMk (chartSmooth C h)).prodMk
      (chartSmooth C ((p n).property.2.1 t z hz))
  have hread := array_bound (j := j) i hm hw _ hs x hx hB
  let π := LinearMap.fst ℂ (ℂ × Z) Z
  have hμ (a) : JetBound (interior (W a)) k (fun n => (m n).v (i a)) :=
    hread a ((LinearMap.fst ℂ ℂ Z).comp π)
  refine ⟨JetBound.from_beltrami_windows i hc m hμ,?_,?_⟩
  · apply ScalarJets.from_bar_windows i hc b
    intro a l
    let t := i a
    have ha (z : ℂ) (hz : z ∈ interior (W a)) :
        ContDiffAt ℝ ∞ (fun w => l (M.A t w)) z :=
      M.smooth t z (hw a (interior_subset hz)) l
    have hb := hread a ((l.comp C.τ.toLinearMap).comp ((LinearMap.snd ℂ ℂ Z).comp π))
    apply (hb.add ((hμ a).mul isOpen_interior ha) isOpen_interior).congr isOpen_interior
    intro n z _
    change l (C.τ (C.τ.symm ((b n).val t z - (m n).v t z • M.A t z))) +
      l (M.A t z) * (m n).v t z = l ((b n).val t z)
    rw [LinearEquiv.apply_symm_apply,map_sub,map_smul,smul_eq_mul,mul_comm,sub_add_cancel]
  · apply ScalarJets.from_hol_windows i hc p
    intro a l
    have hp := hread a ((l.comp C.τ.toLinearMap).comp (LinearMap.snd ℂ (ℂ × Z) Z))
    apply hp.congr isOpen_interior
    intro n z _
    exact congrArg l (C.τ.apply_symm_apply _)

end Coordinates
end FramedJet
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end