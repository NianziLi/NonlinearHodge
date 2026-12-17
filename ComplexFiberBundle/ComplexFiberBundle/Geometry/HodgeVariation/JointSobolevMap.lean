import ComplexFiberBundle.Geometry.HodgeVariation.RecoverJointJets
import ComplexFiberBundle.Geometry.HodgeVariation.JointSmoothError
import ComplexFiberBundle.Geometry.HodgeVariation.MeasuredGaugeSurjection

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


variable {α : Type*} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {k : ℕ}

/-- Measure of the mixed form is bounded by coordinate bounds of
the same order. -/
theorem mixed_array_bound (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (η : ℕ → MixedForm J) (x : ℕ → MixedArray L μ k)
    (hx : ∀ n, MixedRows i (x n) (η n))
    (hη : ∀ q, ScalarJets (j.e q).target k (fun n => (η n).val q)) :
    ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B := by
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
  let π := (Module.finBasis ℂ L).coord l
  obtain ⟨B,hB⟩ := (hη (i a) π).2 _ hk _ hK (hw a)
  refine ⟨B,fun n => ?_⟩
  exact (disk_area_norm (hm a) (x n (a,l) r)
    (f := spatial (dirs r) (fun z => π ((η n).val (i a) z))) (hx n (a,l) r)).trans_le (hB n)

variable (i : α → ι) (hm : ∀ a, DiskArea (μ a))
    (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (T : (baseForms j × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ (k+1))
    (t : MixedForm J →ₗ[ℂ] MixedArray L μ k)
    (hT : ∀ m b p, FullRows i (T (baseForm m,b,p)) (C.rawRead M m b p))
    (ht : ∀ η, MixedRows i (t η) η)

include hm hw hc hT ht in
/-- The linearized joint equation on the completion, without a
hypothesis on stabilizers. -/
theorem joint_sobolev_map :
    ∃ W : Measured T →L[ℂ] Measured t,
      ∀ x, W (measureIn T x) = measureIn t (jointErrorMap P x) := by
  apply lift_to_measured T t (jointErrorMap P)
  intro x hx
  let m := fun n => baseRead (x n).1
  let b := fun n => (x n).2.1
  let p := fun n => (x n).2.2
  let η := fun n => jointErrorMap P (x n)
  obtain ⟨hm',hb,hp⟩ := C.recover_raw_jets M i hm hw hc m b p (T ∘ x)
    (fun n => hT (m n) (b n) (p n)) hx
  have hη := joint_error_bound P m b p η
    (fun n => jointErrorMap_spec P (m n) (b n) (p n)) hm' hb hp
  exact mixed_array_bound i hm hw η (t ∘ η) (fun n => ht (η n)) hη

variable [CompactSpace S] [T2Space S]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)

/-- The smooth vertical right inverse also solves the full joint
equation with zero infinitesimal variation of the base. -/
theorem joint_vertical (η : MixedForm J) :
    jointErrorMap P (0,GaugeSource.rightInverse P h η) = η := by
  let m := baseRead (0 : baseForms j)
  let u := GaugeSource.rightInverse P h η
  apply (jointErrorMap_spec P m u.1 u.2).unique
  intro a z hz
  refine ⟨0,?_,?_⟩
  · change DbarAt (fun w => P.dag a w ((0 : ℂ) • higgsPart P a w)) z (P.dag a z 0)
    simp only [zero_smul,map_zero]
    exact DbarAt.zero z
  rw [add_zero]
  exact GaugeSource.rightInverse_spec P h η a z hz

include hm hw hc hT ht in
/-- A split continuous surjection between the actual closures of the
full principal array and the mixed-form array. The splitting is
vertical on smooth input. -/
theorem joint_sobolev :
    ∃ W : Measured T →L[ℂ] Measured t, ∃ R : Measured t →L[ℂ] Measured T,
      (∀ x, W (measureIn T x) = measureIn t (jointErrorMap P x)) ∧
      (∀ η, R (measureIn t η) = measureIn T (0,GaugeSource.rightInverse P h η)) ∧
      Function.RightInverse R W := by
  obtain ⟨D₀,hD⟩ := C.joint_sobolev_map M i hm hw hc T t hT ht
  let F := (0 : MixedForm J →ₗ[ℂ] baseForms j).prod (GaugeSource.rightInverse P h)
  have hF (η : ℕ → MixedForm J) (hη : ∀ n, ‖t (η n)‖ ≤ 1) :
      ∃ B : ℝ, ∀ n, ‖T (F (η n))‖ ≤ B := by
    have hη' := GaugeSource.mixed_bound i hm hw hc t
      (ContinuousLinearMap.id ℂ _) ht η hη
    have hu := GaugeSource.solution_jets P h η k hη'
    let u := GaugeSource.rightInverse P h ∘ η
    apply C.raw_bound M i hm hw (baseRead (0 : baseForms j)) (T ∘ F ∘ η) u
      (fun n => hT (baseRead (0 : baseForms j)) (u n).1 (u n).2)
    intro q
    obtain ⟨hv,hp⟩ := hu q
    refine ⟨?_,hp⟩
    have hU := (j.e q).open_target
    apply (((hv.bracket hU (WeakSmoothOn.q P q)).dag P).neg hU).congr hU
    intro n z _
    change _ = -P.dag q z ((gaugeD P (GaugeSource.solution P h (η n))).2.val q z)
    rw [gaugeD_bracket]
  obtain ⟨R,hR⟩ := lift_to_measured t T F hF
  refine ⟨D₀,R,hD,hR,?_⟩
  refine isClosed_property (p := fun y : Measured t => D₀ (R y) = y)
    (dense_measureIn t) (isClosed_eq (D₀.continuous.comp R.continuous) continuous_id) ?_
  intro η
  rw [hR,hD]
  exact congrArg (measureIn t) (joint_vertical h η)

end Coordinates
end FramedJet
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end