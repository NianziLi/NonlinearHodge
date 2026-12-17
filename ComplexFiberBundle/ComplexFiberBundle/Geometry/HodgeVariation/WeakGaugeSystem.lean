import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCoordinateNorm
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeWeakTests
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeWeakLimit
import ComplexFiberBundle.Geometry.HodgeVariation.BarPointwise

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


def WeakSmoothOn (U : Set ℂ) (f : ℂ → L) : Prop :=
  ∀ z ∈ U, ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (f w)) z

namespace WeakSmoothOn
variable {U : Set ℂ} {u v : ℂ → L}

omit [FiniteDimensional ℂ L] in
theorem const (a : L) : WeakSmoothOn U (fun _ => a) :=
  fun _ _ _ => contDiffAt_const

omit [FiniteDimensional ℂ L] in
theorem sub (hu : WeakSmoothOn U u) (hv : WeakSmoothOn U v) :
    WeakSmoothOn U (fun w => u w - v w) := by
  intro z hz l
  simp only [map_sub]
  exact (hu z hz l).sub (hv z hz l)

theorem bracket (hu : WeakSmoothOn U u) (hv : WeakSmoothOn U v) :
    WeakSmoothOn U (fun w => ⁅u w,v w⁆) := by
  intro z hz l
  let e := Module.finBasis ℂ L
  have ex (x y : L) : l ⁅x,y⁆ = ∑ k, e.coord k y * l ⁅x,e k⁆ := by
    calc
      _ = l ⁅x,∑ k, e.coord k y • e k⁆ := (congrArg (fun a : L => l ⁅x,a⁆) (e.sum_repr y)).symm
      _ = _ := by
        change l ((bracketLin L x) _) = _
        simp only [map_sum,map_smul,smul_eq_mul]
        rfl
  rw [show (fun w => l ⁅u w,v w⁆) = (fun w => ∑ k, e.coord k (v w) * l ⁅u w,e k⁆) from
    funext (fun w => ex _ _)]
  apply ContDiffAt.sum
  intro k _
  exact (hv z hz (e.coord k)).mul (hu z hz (l.comp ((bracketLin L).flip (e k))))

variable {P} {i : ι}

theorem dag (hu : WeakSmoothOn (j.e i).target u) (P : HiggsData J) :
    WeakSmoothOn (j.e i).target (fun w => P.dag i w (u w)) :=
  fun z hz l => dag_smooth P i z hz l u (hu z hz)

omit [FiniteDimensional ℂ L] in
theorem form (i : ι) {r : ℂ → ℂ} (s : forms J r) : WeakSmoothOn (j.e i).target (s.val i) :=
  fun z hz => s.property.2.1 i z hz

theorem q (P : HiggsData J) (i : ι) : WeakSmoothOn (j.e i).target (higgsPart P i) :=
  fun z hz => (q_form P).2.1 i z hz

theorem qstar (P : HiggsData J) (i : ι) : WeakSmoothOn (j.e i).target (adjointPart P i) :=
  (q P i).dag P

end WeakSmoothOn

/-- The finite system consists of the section and the adjoint of the
Dolbeault residual. It only has zeroth order conjugate-linear couplings. -/
abbrev GaugeIndex (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  Fin (Module.finrank ℂ L) ⊕ Fin (Module.finrank ℂ L)

namespace GaugeSystem

variable (i : ι) (b : Bar J) (p : Hol J) (S A : ℂ → L)

def residual (z : ℂ) : L := P.dag i z (b.val i z - A z)

def state : GaugeIndex L → ℂ → ℂ := Sum.elim
  (fun k z => (Module.finBasis ℂ L).coord k (S z))
  (fun k z => (Module.finBasis ℂ L).coord k (residual P i b A z))

def rhs : GaugeIndex L → ℂ → ℂ := Sum.elim
  (fun k z => (Module.finBasis ℂ L).coord k (A z))
  (fun k z => (Module.finBasis ℂ L).coord k
    (P.dag i z ⁅adjointPart P i z,p.val i z - ⁅higgsPart P i z,S z⁆⁆))

def source : GaugeIndex L → ℂ → ℂ := Sum.elim
  (fun k z => (Module.finBasis ℂ L).coord k (b.val i z))
  (fun k z => (Module.finBasis ℂ L).coord k (P.dag i z ⁅adjointPart P i z,p.val i z⁆))

def coupling : GaugeIndex L → GaugeIndex L → ℂ → ℂ :=
  let e := Module.finBasis ℂ L
  Sum.elim
    (fun k => Sum.elim (fun _ _ => 0) (fun a z => -e.coord k (P.dag i z (e a))))
    (fun k => Sum.elim (fun a z => -e.coord k
      (P.dag i z ⁅adjointPart P i z,⁅higgsPart P i z,e a⁆⁆)) (fun _ _ => 0))

theorem source_smooth (k : GaugeIndex L) :
    ContDiffOn ℝ ∞ (source P i b p k) (j.e i).target := by
  intro z hz
  cases k with
  | inl k => exact (b.property.2.1 i z hz ((Module.finBasis ℂ L).coord k)).contDiffWithinAt
  | inr k =>
    have h := ((WeakSmoothOn.qstar P i).bracket (WeakSmoothOn.form i p)).dag P
    exact (h z hz ((Module.finBasis ℂ L).coord k)).contDiffWithinAt

theorem coupling_smooth (k a : GaugeIndex L) :
    ContDiffOn ℝ ∞ (coupling P i k a) (j.e i).target := by
  intro z hz
  let e := Module.finBasis ℂ L
  cases k <;> cases a
  · exact contDiffWithinAt_const
  · rename_i k a
    have h := (WeakSmoothOn.const (U := (j.e i).target) (e a)).dag P
    exact (h z hz (e.coord k)).neg.contDiffWithinAt
  · rename_i k a
    have h := ((WeakSmoothOn.qstar P i).bracket
      ((WeakSmoothOn.q P i).bracket (WeakSmoothOn.const (e a)))).dag P
    exact (h z hz (e.coord k)).neg.contDiffWithinAt
  · exact contDiffWithinAt_const

theorem dag_expand (l : L →ₗ[ℂ] ℂ) (z : ℂ) (u : L) :
    l (P.dag i z u) =
      ∑ a, l (P.dag i z (Module.finBasis ℂ L a)) * conj ((Module.finBasis ℂ L).coord a u) := by
  let e := Module.finBasis ℂ L
  conv_lhs => rw [← e.sum_repr u]
  simp only [map_sum, gaugeDag_smul, map_smul, smul_eq_mul,Module.Basis.coord_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem nested_expand (l : L →ₗ[ℂ] ℂ) (z : ℂ) (u v w : L) :
    l (P.dag i z ⁅u,⁅v,w⁆⁆) =
      ∑ a, l (P.dag i z ⁅u,⁅v,Module.finBasis ℂ L a⁆⁆) *
        conj ((Module.finBasis ℂ L).coord a w) := by
  let e := Module.finBasis ℂ L
  let H := (bracketLin L u).comp (bracketLin L v)
  change l (P.dag i z (H w)) = _
  conv_lhs => rw [← e.sum_repr w]
  simp only [map_sum, map_smul, gaugeDag_smul, smul_eq_mul,Module.Basis.coord_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem rhs_eq (k : GaugeIndex L) (z : ℂ) :
    rhs P i p S A k z = source P i b p k z +
      ∑ a, coupling P i k a z * conj (state P i b S A a z) := by
  rw [Fintype.sum_sum_type]
  cases k with
  | inl k =>
    simp only [rhs,coupling,state,source,Sum.elim_inl,Sum.elim_inr,
      zero_mul,Finset.sum_const_zero,zero_add,neg_mul,Finset.sum_neg_distrib]
    rw [← dag_expand,residual,dag_square,map_sub]
    abel
  | inr k =>
    simp only [rhs,coupling,state,source,Sum.elim_inl,Sum.elim_inr,
      zero_mul,Finset.sum_const_zero,add_zero,neg_mul,Finset.sum_neg_distrib]
    rw [← nested_expand,lie_sub,map_sub,map_sub,sub_eq_add_neg]

end GaugeSystem
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


omit [FiniteDimensional ℂ L] in
theorem ChartL2Limit.congr {U : Set ℂ} {s : ℕ → ℂ → L} {S T : ℂ → L}
    (h : ChartL2Limit U s S) (he : S =ᵐ[volume.restrict U] T) :
    ChartL2Limit U s T := by
  intro K hK hk l
  obtain ⟨h₁,h₂⟩ := h K hK hk l
  have h' : S =ᵐ[volume.restrict K] T := he.filter_mono (ae_mono (Measure.restrict_mono hk le_rfl))
  refine ⟨h₁.ae_eq (h'.mono fun z hz => congrArg l hz),h₂.congr' ?_⟩
  filter_upwards with n
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae <| h'.mono fun z hz =>
    congrArg (fun x => l (s n z) - l x) hz)

private theorem compact_memLp {K : Set ℂ} (hK : IsCompact K) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ K) : MemLp φ 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq_norm
    (hφ.aestronglyMeasurable_of_isCompact hK hK.measurableSet)).mpr
    (ContinuousOn.integrableOn_compact hK (hφ.norm.pow 2))

private theorem mul_conj_memLp {K : Set ℂ} (hK : IsCompact K) {φ f : ℂ → ℂ}
    (hφ : ContinuousOn φ K) (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (fun z => φ z * conj (f z)) 2 (volume.restrict K) := by
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn hφ
  exact (memLp_top_of_bound (hφ.aestronglyMeasurable_of_isCompact hK hK.measurableSet)
    c ((ae_restrict_mem hK.measurableSet).mono hc)).fun_mul hf.star

namespace GaugeSystem

variable (i : ι) (b : Bar J) (p : Hol J) (S A : ℂ → L)

theorem state_memLp {s a : ℕ → ℂ → L} (hs : ChartL2Limit (j.e i).target s S)
    (ha : ChartL2Limit (j.e i).target a A) (k : GaugeIndex L)
    (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ (j.e i).target) :
    MemLp (state P i b S A k) 2 (volume.restrict K) := by
  let e := Module.finBasis ℂ L
  cases k with
  | inl k => exact (hs K hK hk (e.coord k)).1
  | inr k =>
    change MemLp (fun z => e.coord k (P.dag i z (b.val i z - A z))) 2 _
    rw [show (fun z => e.coord k (P.dag i z (b.val i z - A z))) =
      (fun z => ∑ r, e.coord k (P.dag i z (e r)) * conj (e.coord r (b.val i z - A z)))
      from funext fun z => dag_expand P i (e.coord k) z _]
    apply memLp_finsetSum
    intro r _
    apply mul_conj_memLp hK
    · have hd := (WeakSmoothOn.const (U := (j.e i).target) (e r)).dag P
      exact fun z hz => (hd z (hk hz) (e.coord k)).continuousAt.continuousWithinAt
    · simp only [map_sub]
      have hb : ContinuousOn (fun z => e.coord r (b.val i z)) K :=
        fun z hz => (b.property.2.1 i z (hk hz) _).continuousAt.continuousWithinAt
      exact (compact_memLp hK hb).sub (ha K hK hk (e.coord r)).1

def IsWeak : Prop :=
  (∀ l : L →ₗ[ℂ] ℂ, WeakBar (j.e i).target (l ∘ S) (l ∘ A)) ∧
  ∀ l : L →ₗ[ℂ] ℂ, WeakBar (j.e i).target (l ∘ residual P i b A)
    (fun z => l (P.dag i z ⁅adjointPart P i z,p.val i z - ⁅higgsPart P i z,S z⁆⁆))

theorem state_equation (h : IsWeak P i b p S A) (k : GaugeIndex L) :
    WeakBar (j.e i).target (state P i b S A k) (rhs P i p S A k) := by
  cases k with
  | inl k => exact h.1 ((Module.finBasis ℂ L).coord k)
  | inr k => exact h.2 ((Module.finBasis ℂ L).coord k)

/-- Reassemble the smooth scalar representatives into a smooth
Lie-algebra-valued function, without imposing any norm on the Lie algebra. -/
theorem reassemble {U : Set ℂ} (hU : IsOpen U) (f : ℂ → L)
    (hf : ∀ k, ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧
      g =ᵐ[volume.restrict U] ((Module.finBasis ℂ L).coord k ∘ f)) :
    ∃ F : ℂ → L, WeakSmoothOn U F ∧ f =ᵐ[volume.restrict U] F := by
  choose g hg he using hf
  let e := Module.finBasis ℂ L
  refine ⟨fun z => ∑ k, g k z • e k,?_,?_⟩
  · intro z hz l
    simp only [map_sum,map_smul,smul_eq_mul]
    exact ContDiffAt.sum fun k _ => ((hg k).contDiffAt (hU.mem_nhds hz)).mul contDiffAt_const
  · filter_upwards [ae_all_iff.mpr he] with z hz
    simp_rw [hz]
    exact (e.sum_repr (f z)).symm

theorem upgrade (h : ∀ k, ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g (j.e i).target ∧
      g =ᵐ[volume.restrict (j.e i).target] state P i b S A k) :
    ∃ S' A' : ℂ → L, WeakSmoothOn (j.e i).target S' ∧ WeakSmoothOn (j.e i).target A' ∧
      S =ᵐ[volume.restrict (j.e i).target] S' ∧ A =ᵐ[volume.restrict (j.e i).target] A' := by
  obtain ⟨S',hS',he⟩ := reassemble (j.e i).open_target S fun k => h (.inl k)
  obtain ⟨T,hT,ht⟩ := reassemble (j.e i).open_target (residual P i b A) fun k => h (.inr k)
  refine ⟨S',fun z => b.val i z - P.dag i z (T z),hS',
    (WeakSmoothOn.form i b).sub (hT.dag P),he,?_⟩
  filter_upwards [ht] with z hz
  dsimp
  rw [← hz,residual,dag_square,sub_sub_cancel]

end GaugeSystem
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


namespace GaugeSystem

variable {P} {i : ι} {b : Bar J} {p : Hol J} {S A S' A' : ℂ → L}

theorem IsWeak.congr (h : IsWeak P i b p S A)
    (hs : S =ᵐ[volume.restrict (j.e i).target] S')
    (ha : A =ᵐ[volume.restrict (j.e i).target] A') : IsWeak P i b p S' A' := by
  constructor
  · intro l
    exact (h.1 l).congr (hs.mono fun _ hz => congrArg l hz) (ha.mono fun _ hz => congrArg l hz)
  · intro l
    apply (h.2 l).congr
    · filter_upwards [ha] with z hz
      simp only [Function.comp_apply,residual,hz]
    · filter_upwards [hs] with z hz
      rw [hz]

omit [FiniteDimensional ℂ L] in
private theorem smooth_bar_classical {U : Set ℂ} (hU : IsOpen U)
    (hs : WeakSmoothOn U S) (ha : WeakSmoothOn U A)
    (he : ∀ l : L →ₗ[ℂ] ℂ, WeakBar U (l ∘ S) (l ∘ A))
    (z : ℂ) (hz : z ∈ U) : DbarAt S z (A z) := by
  intro l
  have hd := (hs z hz l).differentiableAt (by simp)
  have de := (he l).dbar_eq hU (fun w hw => (hs w hw l).contDiffWithinAt)
    (fun w hw => (ha w hw l).contDiffWithinAt) hz
  refine ⟨_,hd.hasFDerivAt,?_⟩
  change _ = I * (_ - 2 * l (A z))
  change dbar (fun w => l (S w)) z = l (A z) at de
  rw [← de]
  simp only [dbar,smul_eq_mul]
  ring_nf
  simp [I_sq]

theorem IsWeak.classical (h : IsWeak P i b p S A)
    (hs : WeakSmoothOn (j.e i).target S) (ha : WeakSmoothOn (j.e i).target A)
    (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt S z (A z) ∧ ChernAt P i (fun w => b.val i w - A w) z
        ⁅adjointPart P i z,p.val i z - ⁅higgsPart P i z,S z⁆⁆ := by
  refine ⟨smooth_bar_classical (j.e i).open_target hs ha h.1 z hz,?_⟩
  have h₁ := ((WeakSmoothOn.form i b).sub ha).dag P
  have h₂ := ((WeakSmoothOn.qstar P i).bracket
    ((WeakSmoothOn.form i p).sub ((WeakSmoothOn.q P i).bracket hs))).dag P
  exact smooth_bar_classical (j.e i).open_target h₁ h₂ h.2 z hz

end GaugeSystem
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


namespace GaugeSystem

variable [CompactSpace X] [T2Space X]

theorem isWeak_of_variations (i : ι) (b : Bar J) (p : Hol J) (s : ℕ → Sec J) (S A : ℂ → L)
    (hs : ChartL2Limit (j.e i).target (fun n => (s n).val i) S)
    (ha : ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) A)
    (h : ∀ t, Tendsto (fun n => gaugePair P (gaugeD P t) ((b,p) - gaugeD P (s n)))
      atTop (𝓝 0)) : IsWeak P i b p S A := by
  refine ⟨gauge_weak_first P i Subset.rfl s S A hs ha,?_⟩
  intro l
  obtain ⟨w,rfl⟩ := P.reduction.pair.surjective l
  exact gauge_weak_second P i Subset.rfl s S A hs ha b p
    (gauge_test_complex P (fun n => b - (gaugeD P (s n)).1)
      (fun n => p - (gaugeD P (s n)).2) h i) w

end GaugeSystem
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

