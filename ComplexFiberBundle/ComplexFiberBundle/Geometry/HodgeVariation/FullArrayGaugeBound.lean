import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSobolevInverse
import ComplexFiberBundle.Geometry.HodgeVariation.JointReadDecay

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

namespace CompactJet

theorem piLp_bound {α : Type*} [Fintype α] {V : α → Type*} [∀ a, NormedAddCommGroup (V a)]
    (x : ℕ → PiLp 2 V) (h : ∀ a, ∃ C : ℝ, ∀ n, ‖x n a‖ ≤ C) :
    ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C := by
  choose C hC using h
  refine ⟨Real.sqrt (∑ a, C a ^ 2),fun n => ?_⟩
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hC a n) 2

theorem disk_area_norm {W : Set ℂ} {μ : Measure W} (hm : DiskArea μ)
    (x : Lp ℂ 2 μ) {f : ℂ → ℂ} (hx : ⇑x =ᵐ[μ] f ∘ (Subtype.val : W → ℂ)) :
    ‖x‖ = lpNorm f 2 (volume.restrict W) := by
  have hs : MeasurableSet W := by
    obtain ⟨u,r,_,he⟩ := hm.1
    rw [he]
    exact Metric.isClosed_closedBall.measurableSet
  have hmap : Measure.map (Subtype.val : W → ℂ) μ = volume.restrict W := by
    rw [hm.2]
    exact map_comap_subtype_coe hs _
  rw [Lp.norm_def,← toReal_eLpNorm,eLpNorm_congr_ae hx,← hmap,
    (MeasurableEmbedding.subtype_coe hs).eLpNorm_map_measure]

/-- On a finite system of chart disks the local spatial estimates control
the Hilbert norm of the array of all measured components. -/
theorem full_rows_bound {α Z ι : Type*} [Fintype α]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {k : ℕ}
    (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    (U : ι → Set ℂ) (hw : ∀ a, W a ⊆ U (i a)) (x : ℕ → FullArray Z μ k)
    (f : ℕ → ι → ℂ → (ℂ × Z) × Z)
    (hx : ∀ r, FullRows i (x r) (f r))
    (hf : ∀ a l, JetBound (U (i a)) k (fun n z => projection Z l (f n (i a) z))) :
    ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C := by
  apply piLp_bound x
  rintro ⟨a,l⟩
  apply piLp_bound (fun n => x n (a,l))
  intro r
  have hk : (dirs r).length ≤ k := by
    simp only [dirs,List.length_ofFn]
    exact Nat.le_of_lt_succ r.1.isLt
  have hK : IsCompact (W a) := by
    obtain ⟨u,t,_,he⟩ := (hm a).1
    rw [he]
    exact isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := (hf a l).2 _ hk _ hK (hw a)
  refine ⟨C,fun n => ?_⟩
  exact (disk_area_norm (hm a) (x n (a,l) r)
    (f := spatial (dirs r) (fun z => projection Z l (f n (i a) z))) (hx n (a,l) r)).trans_le (hC n)

end CompactJet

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

/-- Local coordinate bounds on the two adjoint fields bound their
full measured jet array for any fixed Beltrami field. -/
theorem raw_bound {α : Type*} [Fintype α] {W : α → Set ℂ}
    {μ : ∀ a, Measure (W a)} {k : ℕ}
    (i : α → ι) (hm : ∀ a, DiskArea (μ a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (m : BeltramiRep j) (x : ℕ → FullArray Z μ k) (u : ℕ → Bar J × Hol J)
    (hx : ∀ r, FullRows i (x r) (C.rawRead M m (u r).1 (u r).2))
    (hu : ∀ i, ScalarJets (j.e i).target k (fun n => (u n).1.val i) ∧
      ScalarJets (j.e i).target k (fun n => (u n).2.val i)) :
    ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B := by
  apply full_rows_bound i hm (fun j' => (j.e j').target) hw x _ hx
  intro a l
  let t := i a
  let p := projection Z l
  let b : L →ₗ[ℂ] (ℂ × Z) × Z :=
    ((0 : L →ₗ[ℂ] ℂ).prod C.τ.symm.toLinearMap).prod (0 : L →ₗ[ℂ] Z)
  let q : L →ₗ[ℂ] (ℂ × Z) × Z :=
    (0 : L →ₗ[ℂ] ℂ × Z).prod C.τ.symm.toLinearMap
  have hU := (j.e t).open_target
  have ha : JetBound (j.e t).target k
      (fun _ z => p ((m.v t z,C.τ.symm (-(m.v t z • M.A t z))),0)) := by
    apply JetBound.fixed
    intro z hz
    have h (π : L →ₗ[ℂ] ℂ) :
        ContDiffAt ℝ ∞ (fun w => π (-(m.v t w • M.A t w))) z := by
      simp only [map_neg,map_smul,smul_eq_mul]
      exact ((m.smooth t z hz).mul (M.smooth t z hz π)).neg
    exact (p.contDiff.restrict_scalars ℝ).contDiffAt.comp z
      (((m.smooth t z hz).prodMk (chartSmooth C h)).prodMk contDiffAt_const)
  have hb := (hu t).1 (p.toLinearMap.comp b)
  have hp := (hu t).2 (p.toLinearMap.comp q)
  apply ((ha.add hb hU).add hp hU).congr hU
  intro n z _
  change p _ + p (b _) + p (q _) = p (C.rawRead M m (u n).1 (u n).2 t z)
  rw [← map_add,← map_add]
  congr 1
  simp [rawRead,b,q,sub_eq_add_neg,add_comm]

end Coordinates
end FramedJet
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end