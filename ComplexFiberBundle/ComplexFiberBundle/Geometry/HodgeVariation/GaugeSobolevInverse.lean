import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSourceEnergy
import ComplexFiberBundle.Geometry.HodgeVariation.UniformGaugeSourceBound
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetBound
import ComplexFiberBundle.Geometry.HodgeVariation.WeakGaugeSystem
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetRaise

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


namespace JetBound

variable {U : Set ℂ} {k : ℕ} {f g : ℕ → ℂ → ℂ}

private theorem memLp_of_cont {K : Set ℂ} (hK : IsCompact K) {u : ℂ → ℂ}
    (hu : ContinuousOn u K) : MemLp u 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq_norm
    (hu.aestronglyMeasurable_of_isCompact hK hK.measurableSet)).mpr
    (ContinuousOn.integrableOn_compact hK (hu.norm.pow 2))

theorem fixed {u : ℂ → ℂ} (hu : ∀ z ∈ U, ContDiffAt ℝ ∞ u z) :
    JetBound U k (fun _ => u) :=
  ⟨fun _ => hu,fun _ _ _ _ _ => ⟨_,fun _ => le_rfl⟩⟩

theorem compact (h : JetBound U k f) {K : Set ℂ} (hK : IsCompact K)
    (hi : K ⊆ U) (n : ℕ) : MemLp (f n) 2 (volume.restrict K) :=
  memLp_of_cont hK fun z hz => (h.1 n z (hi hz)).continuousAt.continuousWithinAt

private theorem domination (h : JetBound U k f)
    (hg : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (g n) z)
    (hC : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ,
      ∀ n z, z ∈ K → ‖g n z‖ ≤ C * ‖f n z‖) : JetBound U 0 g := by
  apply of_order_zero hg
  intro K hK hi
  obtain ⟨C,hc⟩ := hC K hK hi
  obtain ⟨B,hb⟩ := h.order_zero K hK hi
  refine ⟨‖C‖ * B,fun n => ?_⟩
  have hi' := h.compact hK hi n
  calc
    _ ≤ lpNorm (C • f n) 2 (volume.restrict K) := by
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      apply ENNReal.toReal_mono (hi'.const_smul C).eLpNorm_ne_top
      have hg' : ContinuousOn (g n) K :=
        fun z hz => (hg n z (hi hz)).continuousAt.continuousWithinAt
      apply eLpNorm_mono_ae (hg'.aestronglyMeasurable hK.measurableSet)
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
      exact (hc n z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    _ ≤ _ := by rw [lpNorm_const_smul]; exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)

private theorem add_zero_bound (hf : JetBound U k f) (hg : JetBound U k g) :
    JetBound U 0 (fun n z => f n z + g n z) := by
  apply of_order_zero (fun n z hz => (hf.1 n z hz).add (hg.1 n z hz))
  intro K hK hi
  obtain ⟨A,ha⟩ := hf.order_zero K hK hi
  obtain ⟨B,hb⟩ := hg.order_zero K hK hi
  exact ⟨A+B,fun n => (lpNorm_add_le (g := g n) (hf.compact hK hi n)
    (by norm_num)).trans (add_le_add (ha n) (hb n))⟩

theorem add (hf : JetBound U k f) (hg : JetBound U k g) (hU : IsOpen U) :
    JetBound U k (fun n z => f n z + g n z) := by
  induction k generalizing f g with
  | zero => exact add_zero_bound hf hg
  | succ k ih =>
    apply succ (add_zero_bound hf hg)
    intro v
    apply (ih (hf.first v) (hg.first v)).congr hU
    intro n z hz
    change _ = fderiv ℝ (f n + g n) z v
    rw [fderiv_add ((hf.1 n z hz).differentiableAt (by simp))
      ((hg.1 n z hz).differentiableAt (by simp))]
    rfl

theorem sum {ι : Type*} [Fintype ι] {v : ι → ℕ → ℂ → ℂ}
    (hU : IsOpen U) (hv : ∀ i, JetBound U k (v i)) :
    JetBound U k (fun n z => ∑ i, v i n z) := by
  classical
  have h (s : Finset ι) : JetBound U k (fun n z => ∑ i ∈ s, v i n z) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fixed fun _ _ => contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hv i).add ih hU
  exact h _

theorem conjugate (hf : JetBound U k f) (hU : IsOpen U) :
    JetBound U k (fun n z => conj (f n z)) := by
  induction k generalizing f with
  | zero =>
    apply hf.domination
    · exact fun n z hz => Complex.conjCLE.contDiff.contDiffAt.comp z (hf.1 n z hz)
    exact fun _ _ _ => ⟨1,fun _ _ _ => by simp⟩
  | succ k ih =>
    apply succ (hf.domination
      (fun n z hz => Complex.conjCLE.contDiff.contDiffAt.comp z (hf.1 n z hz))
      (fun _ _ _ => ⟨1,fun _ _ _ => by simp⟩))
    intro v
    apply (ih (hf.first v)).congr hU
    intro n z hz
    exact (DFunLike.congr_fun ((Complex.conjCLE.hasFDerivAt.comp z
      ((hf.1 n z hz).differentiableAt (by simp)).hasFDerivAt).fderiv) v).symm

private theorem mul_zero_bound (hf : JetBound U k f) {a : ℂ → ℂ}
    (ha : ∀ z ∈ U, ContDiffAt ℝ ∞ a z) :
    JetBound U 0 (fun n z => a z * f n z) := by
  apply hf.domination (fun n z hz => (ha z hz).mul (hf.1 n z hz))
  intro K hK hi
  have hc : ContinuousOn a K := fun z hz => (ha z (hi hz)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C,fun n z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)

theorem mul (hf : JetBound U k f) (hU : IsOpen U) {a : ℂ → ℂ}
    (ha : ∀ z ∈ U, ContDiffAt ℝ ∞ a z) :
    JetBound U k (fun n z => a z * f n z) := by
  induction k generalizing f a with
  | zero => exact mul_zero_bound hf ha
  | succ k ih =>
    apply succ (mul_zero_bound hf ha)
    intro v
    have hd (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ (fun w => fderiv ℝ a w v) z :=
      spatial_smooth (ha z hz) [v]
    apply ((ih (hf.first v) ha).add (ih (hf.mono (Nat.le_succ k)) hd) hU).congr hU
    intro n z hz
    change _ = fderiv ℝ (a * f n) z v
    rw [fderiv_mul ((ha z hz).differentiableAt (by simp))
      ((hf.1 n z hz).differentiableAt (by simp))]
    simp only [add_apply,smul_apply,smul_eq_mul]
    rw [mul_comm (f n z)]

end JetBound
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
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


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

/-- Apply the local estimates in every complex linear coordinate.
This definition does not require any fixed norm on the adjoint algebra. -/
def ScalarJets (U : Set ℂ) (k : ℕ) (f : ℕ → ℂ → L) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, JetBound U k (fun n z => l (f n z))

namespace ScalarJets

variable {U : Set ℂ} {k : ℕ} {f g : ℕ → ℂ → L}

omit [FiniteDimensional ℂ L] in
theorem congr (h : ScalarJets U k f) (hU : IsOpen U)
    (he : ∀ n z, z ∈ U → f n z = g n z) : ScalarJets U k g :=
  fun l => (h l).congr hU (fun n z hz => congrArg l (he n z hz))

omit [FiniteDimensional ℂ L] in
theorem mono (h : ScalarJets U k f) {m : ℕ} (hm : m ≤ k) : ScalarJets U m f :=
  fun l => (h l).mono hm

omit [FiniteDimensional ℂ L] in
theorem add (h : ScalarJets U k f) (hg : ScalarJets U k g) (hU : IsOpen U) :
    ScalarJets U k (fun n z => f n z + g n z) := by
  intro l
  simp only [map_add]
  exact (h l).add (hg l) hU

omit [FiniteDimensional ℂ L] in
theorem neg (h : ScalarJets U k f) (hU : IsOpen U) :
    ScalarJets U k (fun n z => -f n z) := by
  intro l
  apply ((h l).mul hU (a := fun _ => (-1:ℂ)) (fun _ _ => contDiffAt_const)).congr hU
  intro n z _
  rw [map_neg,neg_one_mul]

theorem of_basis (hU : IsOpen U)
    (h : ∀ r, JetBound U k (fun n z => (Module.finBasis ℂ L).coord r (f n z))) :
    ScalarJets U k f := by
  intro l
  let e := Module.finBasis ℂ L
  have he (x : L) : l x = ∑ r, l (e r) * e.coord r x := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  apply (JetBound.sum hU (v := fun r n z => l (e r) * e.coord r (f n z))
    (fun r => (h r).mul hU (a := fun _ => l (e r)) (fun _ _ => contDiffAt_const))).congr hU
  exact fun _ _ _ => (he _).symm

theorem bracket (h : ScalarJets U k f) (hU : IsOpen U)
    {a : ℂ → L} (ha : WeakSmoothOn U a) :
    ScalarJets U k (fun n z => ⁅a z,f n z⁆) := by
  intro l
  let e := Module.finBasis ℂ L
  have he (x y : L) : l ⁅x,y⁆ = ∑ r, l ⁅x,e r⁆ * e.coord r y := by
    change l ((bracketLin L x) y) = _
    conv_lhs => rw [← e.sum_repr y]
    simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  apply (JetBound.sum hU (v := fun r n z => l ⁅a z,e r⁆ * e.coord r (f n z))
    (fun r => (h (e.coord r)).mul hU (a := fun z => l ⁅a z,e r⁆)
      (fun z hz => ha z hz (l.comp ((bracketLin L).flip (e r)))))).congr hU
  exact fun _ _ _ => (he _ _).symm

variable {i : ι}

theorem dag (h : ScalarJets (j.e i).target k f) (P : HiggsData J) :
    ScalarJets (j.e i).target k (fun n z => P.dag i z (f n z)) := by
  intro l
  let e := Module.finBasis ℂ L
  have hU := (j.e i).open_target
  have hd (r) := (WeakSmoothOn.const (U := (j.e i).target) (e r)).dag P
  apply (JetBound.sum hU (v := fun r n z => l (P.dag i z (e r)) * conj (e.coord r (f n z)))
    (fun r => ((h (e.coord r)).conjugate hU).mul hU (a := fun z => l (P.dag i z (e r)))
      (fun z hz => hd r z hz l))).congr hU
  exact fun n z _ => (GaugeSystem.dag_expand P i l z (f n z)).symm

end ScalarJets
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


namespace GaugeSource
variable {P} {η ξ : MixedForm J} {u v : Sec J}

theorem Solves.add (hu : Solves P η u) (hv : Solves P ξ v) : Solves P (η+ξ) (u+v) := by
  intro i z hz
  rw [map_add]
  change DbarAt (fun w => P.dag i w ((gaugeD P u).1.val i w + (gaugeD P v).1.val i w))
    z (P.dag i z ⁅adjointPart P i z,⁅higgsPart P i z,u.val i z + v.val i z⁆⁆ +
      (η.val i z + ξ.val i z))
  simp only [map_add,lie_add]
  rw [add_add_add_comm]
  exact (hu i z hz).add (hv i z hz)

theorem Solves.scale (hu : Solves P η u) (c : ℂ) : Solves P (c • η) (conj c • u) := by
  intro i z hz
  rw [map_smul]
  change DbarAt (fun w => P.dag i w (conj c • (gaugeD P u).1.val i w))
    z (P.dag i z ⁅adjointPart P i z,⁅higgsPart P i z,conj c • u.val i z⁆⁆ +
      c • η.val i z)
  simp only [gaugeDag_smul,starRingEnd_self_apply,lie_smul,← smul_add]
  exact (hu i z hz).scale c

variable [CompactSpace X] [T2Space X]

theorem Solves.ker (hu : Solves P 0 u) : gaugeD P u = 0 := by
  let a := (gaugeD P u).1
  let p : Hol J := ⟨_,dag_mem P a (r' := id) fun z => star_star z⟩
  have he := energy P u p a.val (by
    intro i z hz
    refine ⟨gaugeD_bar P u i z hz,rfl,?_⟩
    have hd := hu i z hz
    rw [term,dag_bracket P i z hz,adjointPart,dag_square] at hd
    change DbarAt _ _ (_ + (0 : L)) at hd
    rw [add_zero] at hd
    rw [lie_skew]
    exact hd)
  apply Prod.ext
  · apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact (he i z hz).1
    exact (gaugeD P u).1.property.1 i z hz
  · apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact (gaugeD_bracket P u i z).trans (he i z hz).2
    exact (gaugeD P u).2.property.1 i z hz

theorem Solves.unique (hu : Solves P η u) (hv : Solves P η v)
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0) : u = v := by
  have hz : Solves P 0 (u-v) := by
    have e : (-1 : ℂ) • η = -η := neg_one_smul ℂ η
    have f : conj (-1 : ℂ) • v = -v := by
      rw [map_neg,map_one]
      exact neg_one_smul ℂ v
    have hg := hu.add (hv.scale (-1))
    rw [e,f,add_neg_cancel,← sub_eq_add_neg] at hg
    exact hg
  exact sub_eq_zero.mp (h _ hz.ker)

variable (P) (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)

def solution : MixedForm J →ₛₗ[starRingEnd ℂ] Sec J where
  toFun η := (exists_solution P η h).choose
  map_add' η ξ := (exists_solution P _ h).choose_spec.unique
    ((exists_solution P η h).choose_spec.add (exists_solution P ξ h).choose_spec) h
  map_smul' c η := (exists_solution P _ h).choose_spec.unique
    ((exists_solution P η h).choose_spec.scale c) h

theorem solution_spec (η : MixedForm J) : Solves P η (solution P h η) :=
  (exists_solution P η h).choose_spec

def rotatePair (x : Bar J × Hol J) : Bar J × Hol J :=
  (-⟨_,dag_mem P x.2 (r' := star) fun _ => rfl⟩, ⟨_,dag_mem P x.1 (r' := id) fun z => star_star z⟩)

def rotate (u : Sec J) : Bar J × Hol J := rotatePair P (gaugeD P u)

def rightInverse : MixedForm J →ₗ[ℂ] Bar J × Hol J where
  toFun η := rotate P (solution P h η)
  map_add' η ξ := by
    rw [map_add]
    let x := (gaugeD P) (solution P h η)
    let y := (gaugeD P) (solution P h ξ)
    unfold rotate
    rw [map_add]
    apply Prod.ext
    · apply Subtype.ext
      funext i z
      change -P.dag i z (x.2.val i z + y.2.val i z) =
        -P.dag i z (x.2.val i z) + -P.dag i z (y.2.val i z)
      rw [map_add,neg_add]
    · apply Subtype.ext
      funext i z
      change P.dag i z (x.1.val i z + y.1.val i z) =
        P.dag i z (x.1.val i z) + P.dag i z (y.1.val i z)
      rw [map_add]
  map_smul' c η := by
    rw [map_smulₛₗ]
    let x := (gaugeD P) (solution P h η)
    unfold rotate
    rw [map_smul]
    apply Prod.ext
    · apply Subtype.ext
      funext i z
      change -P.dag i z (conj c • x.2.val i z) = c • -P.dag i z (x.2.val i z)
      rw [gaugeDag_smul,starRingEnd_self_apply,smul_neg]
    · apply Subtype.ext
      funext i z
      change P.dag i z (conj c • x.1.val i z) = c • P.dag i z (x.1.val i z)
      rw [gaugeDag_smul,starRingEnd_self_apply]

theorem rightInverse_spec (η : MixedForm J)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt ((rightInverse P h η).2.val i) z
      (⁅higgsPart P i z,(rightInverse P h η).1.val i z⁆ + η.val i z) := by
  let u := solution P h η
  change DbarAt (fun w => P.dag i w ((gaugeD P u).1.val i w)) z
    (⁅higgsPart P i z,-P.dag i z ((gaugeD P u).2.val i z)⁆ + η.val i z)
  have h₀ := solution_spec P h η i z hz
  rw [term,dag_bracket P i z hz,adjointPart,dag_square] at h₀
  rw [gaugeD_bracket,lie_neg,lie_skew]
  exact h₀

end GaugeSource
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


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

namespace GaugeSource

variable [CompactSpace X] [T2Space X] (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
  (η : ℕ → MixedForm J)

theorem energy_bound (hη : ∀ i, ScalarJets (j.e i).target 0 (fun n => (η n).val i)) :
    ∃ C : ℝ, ∀ n, gaugePair P (gaugeD P (solution P h (η n)))
      (gaugeD P (solution P h (η n))) ≤ C := by
  obtain ⟨C,hC⟩ := uniform_source_bound P h η
    (fun i K hK hi l => (hη i l).order_zero K hK hi)
  refine ⟨|C|,fun n => ?_⟩
  let u := solution P h (η n)
  have he : gaugePair P (gaugeD P u) (gaugeD P u) = -sourceTerm P (η n) u :=
    eq_neg_of_add_eq_zero_left (energy_identity P _ u (solution_spec P h (η n)))
  have hb := hC n u
  rw [← neg_sq,← he] at hb
  by_cases hz : gaugePair P (gaugeD P u) (gaugeD P u) = 0
  · exact hz.le.trans (abs_nonneg C)
  rw [sq] at hb
  exact ((mul_le_mul_iff_left₀ (lt_of_le_of_ne (gaugePair_nonneg P _) (Ne.symm hz))).mp hb).trans
    (le_abs_self C)

theorem solution_zero (hη : ∀ i, ScalarJets (j.e i).target 0 (fun n => (η n).val i)) :
    ∀ i, ScalarJets (j.e i).target 0 (fun n => (solution P h (η n)).val i) ∧
      ScalarJets (j.e i).target 0 (fun n => (gaugeD P (solution P h (η n))).1.val i) := by
  let u := fun n => solution P h (η n)
  obtain ⟨C,hC⟩ := energy_bound P h η hη
  have hb (i : ι) (K : Set ℂ) (hK : IsCompact K) (hi : K ⊆ (j.e i).target)
      (l : Fin (Module.finrank ℂ L)) : ∃ B : ℝ, ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord l ((gaugeD P (u n)).1.val i z))
        2 (volume.restrict K) ≤ B ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord l ⁅higgsPart P i z,(u n).val i z⁆)
        2 (volume.restrict K) ≤ B := by
    obtain ⟨M,hM,hm⟩ := gaugeCoordinateNorm P i K hK hi
    refine ⟨Real.sqrt (M*C),fun n => ?_⟩
    obtain ⟨ha,hb'⟩ := hm (gaugeD P (u n)) l
    have he := mul_le_mul_of_nonneg_left (hC n) hM.le
    simp only [← gaugeD_bracket]
    exact ⟨Real.le_sqrt_of_sq_le (ha.trans he), Real.le_sqrt_of_sq_le (hb'.trans he)⟩
  obtain ⟨t,ht,hb'⟩ := SmoothKernel.bounded_sections P u (fun n => (gaugeD P (u n)).1)
    (fun n => gaugeD_bar P (u n)) hb
  have he : t = u := by
    funext n
    apply sub_eq_zero.mp
    apply h
    rw [map_sub,SmoothKernel.gauge_eq_of_test P _ _ (ht n),sub_self]
  rw [he] at hb'
  intro i
  constructor
  · refine ScalarJets.of_basis (j.e i).open_target (fun l => JetBound.of_order_zero ?_ ?_)
    · exact fun n z hz => (u n).property.2.1 i z hz _
    exact fun K hK hi => hb' i K hK hi l
  · refine ScalarJets.of_basis (j.e i).open_target (fun l => JetBound.of_order_zero ?_ ?_)
    · exact fun n z hz => (gaugeD P (u n)).1.property.2.1 i z hz _
    intro K hK hi
    obtain ⟨M,hm⟩ := hb i K hK hi l
    exact ⟨M,fun n => (hm n).1⟩

end GaugeSource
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


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

omit [FiniteDimensional ℂ L] in
theorem ScalarJets.raise {U : Set ℂ} {k : ℕ} {f g : ℕ → ℂ → L}
    (hf : ScalarJets U k f) (hg : ScalarJets U k g) (hU : IsOpen U)
    (he : ∀ n z, z ∈ U → DbarAt (f n) z (g n z)) :
    ScalarJets U (k+1) f := by
  intro l
  apply JetBound.raise hU (hf l)
  apply (hg l).congr hU
  intro n z hz
  obtain ⟨D,hD,hI⟩ := he n z hz l
  unfold dbar
  simp only [hD.fderiv,hI,smul_eq_mul]
  rw [← mul_assoc I I,I_mul_I]
  ring

namespace GaugeSource

variable [CompactSpace X] [T2Space X] (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
  (η : ℕ → MixedForm J)

private theorem bound_bar {r : ℕ} (i : ι)
    (hu : ScalarJets (j.e i).target r (fun n => (solution P h (η n)).val i)) :
    ScalarJets (j.e i).target r (fun n => (rightInverse P h (η n)).1.val i) := by
  have hU := (j.e i).open_target
  apply (((hu.bracket hU (WeakSmoothOn.q P i)).dag P).neg hU).congr hU
  intro n z _
  change _ = -P.dag i z ((gaugeD P (solution P h (η n))).2.val i z)
  rw [gaugeD_bracket]

/-- The normal solution and its canonical-form component gain one
local derivative over the mixed source, in the spatial derivatives
used by the Sobolev chart. -/
theorem solution_jets (k : ℕ)
    (hη : ∀ i, ScalarJets (j.e i).target k (fun n => (η n).val i)) :
    ∀ i, ScalarJets (j.e i).target (k+1) (fun n => (solution P h (η n)).val i) ∧
      ScalarJets (j.e i).target (k+1) (fun n => (rightInverse P h (η n)).2.val i) := by
  suffices hb : ∀ r, r ≤ k+1 → ∀ i,
      ScalarJets (j.e i).target r (fun n => (solution P h (η n)).val i) ∧
      ScalarJets (j.e i).target r (fun n => (rightInverse P h (η n)).2.val i) from hb _ le_rfl
  intro r
  induction r with
  | zero =>
    intro _ i
    obtain ⟨hu,ha⟩ := solution_zero P h η (fun j => (hη j).mono (Nat.zero_le _)) i
    exact ⟨hu,ha.dag P⟩
  | succ r ih =>
    intro hr i
    obtain ⟨hu,hp⟩ := ih (Nat.le_of_succ_le hr) i
    have hU := (j.e i).open_target
    constructor
    · apply hu.raise (hp.dag P) hU
      intro n z hz
      change DbarAt _ _ (P.dag i z (P.dag i z ((gaugeD P (solution P h (η n))).1.val i z)))
      rw [dag_square]
      exact gaugeD_bar P _ _ _ hz
    · have hg := (bound_bar P h η i hu).bracket hU (WeakSmoothOn.q P i)
      exact hp.raise (hg.add ((hη i).mono (Nat.le_of_succ_le_succ hr)) hU) hU
        (fun n => rightInverse_spec P h (η n) i)

/-- Complex linear right inverse with simultaneous local Sobolev estimates
at all finite orders for smooth input sequences. -/
theorem right_inverse_sobolev
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0) :
    ∃ R : MixedForm J →ₗ[ℂ] Bar J × Hol J,
      (∀ η i z, z ∈ (j.e i).target →
        DbarAt ((R η).2.val i) z (⁅higgsPart P i z,(R η).1.val i z⁆ + η.val i z)) ∧
      ∀ k : ℕ, ∀ η : ℕ → MixedForm J,
        (∀ i, ScalarJets (j.e i).target k (fun n => (η n).val i)) →
        ∀ i, ScalarJets (j.e i).target (k+1) (fun n => (R (η n)).1.val i) ∧
          ScalarJets (j.e i).target (k+1) (fun n => (R (η n)).2.val i) := by
  refine ⟨rightInverse P h,rightInverse_spec P h,?_⟩
  intro k η hη i
  obtain ⟨hu,hp⟩ := solution_jets P h η k hη i
  exact ⟨bound_bar P h η i hu,hp⟩

end GaugeSource
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

