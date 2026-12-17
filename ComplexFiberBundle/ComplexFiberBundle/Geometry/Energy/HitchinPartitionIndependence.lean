import ComplexFiberBundle.Geometry.Energy.HitchinWeightedIntegral
import ComplexFiberBundle.Geometry.Energy.KillingContractionSlopes
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGreen

/-!
Integration of real densities on the marked curve.  A common refinement
by products of cutoff functions permits a change of holomorphic coordinates
on each overlap.  The final application is to the Killing pairing of the
Higgs field with its reduction adjoint.
-/

noncomputable section
open Filter MeasureTheory Set LieAlgebra
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

namespace Partition

private def mixed (A B : Partition j) (F : ι → ℂ → ℝ) (a b : X) (z : ℂ) : ℝ :=
  let i := (A.win a).idx
  A.wt a z * F i z * B.weight b ((j.e i).symm z)

private theorem refine_integral (A B : Partition j) (F : ι → ℂ → ℝ)
    (hcont : ∀ i z, z ∈ (j.e i).target → ContinuousAt (F i) z) :
    A.integral F =
      ∑ a ∈ A.patches, ∑ b ∈ B.patches, ∫ z in A.support a, mixed A B F a b z := by
  apply Finset.sum_congr rfl
  intro a _
  let i := (A.win a).idx
  have hm (b : X) : IntegrableOn (mixed A B F a b) (A.support a) := by
    apply ContinuousOn.integrableOn_compact (A.compact a)
    intro z hz
    have ht := A.inside a hz
    exact ((((A.smoothWeight a i z ht).continuousAt).mul (hcont i z ht)).mul
      (B.smoothWeight b i z ht).continuousAt).continuousWithinAt
  rw [← integral_finsetSum B.patches (fun b _ => hm b)]
  refine setIntegral_congr_fun (A.compact a).measurableSet fun z _ => ?_
  simp only [mixed, ← Finset.mul_sum, B.weight_sum, mul_one]

private theorem restrict_mixed (A B : Partition j) (F : ι → ℂ → ℝ) (a b : X) :
    (∫ z in A.support a, mixed A B F a b z) =
      ∫ z in (overlap j (A.win a).idx (B.win b).idx).source, mixed A B F a b z := by
  let i := (A.win a).idx
  let k := (B.win b).idx
  let e := overlap j i k
  rw [← integral_indicator (A.compact a).measurableSet,
    ← integral_indicator e.open_source.measurableSet]
  congr 1
  funext z
  by_cases hs : z ∈ A.support a
  · rw [Set.indicator_of_mem hs]
    by_cases hz : z ∈ e.source
    · exact (Set.indicator_of_mem hz _).symm
    have hh : (j.e i).symm z ∉ (B.win b).K :=
      fun hx => hz ⟨A.inside a hs, (B.win b).inside hx⟩
    rw [Set.indicator_of_notMem hz]
    simp only [mixed, B.weight_off b _ hh, mul_zero, i]
  · rw [Set.indicator_of_notMem hs]
    by_cases hz : z ∈ e.source
    · rw [Set.indicator_of_mem hz]
      simp only [mixed, A.off a z hz.1 hs, zero_mul]
    · exact (Set.indicator_of_notMem hz _).symm

private theorem swap_mixed (A B : Partition j) (F : ι → ℂ → ℝ)
    (hglue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      F i (j.e i x) = ‖j.jac i k x‖ ^ 2 * F k (j.e k x)) (a b : X) :
    (∫ z in A.support a, mixed A B F a b z) =
      ∫ z in B.support b, mixed B A F b a z := by
  let i := (A.win a).idx
  let k := (B.win b).idx
  let e := overlap j i k
  rw [restrict_mixed A B, restrict_mixed B A]
  change (∫ z in e.source, mixed A B F a b z) = ∫ z in e.target, mixed B A F b a z
  have hd : ∀ z ∈ e.source, HasFDerivAt e (fderiv ℝ e z) z :=
    fun z hz => ((overlap_diff j i k z hz).restrictScalars ℝ).hasFDerivAt
  rw [integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    (f := e) (f' := fun z => fderiv ℝ e z) hd (mixed B A F b a)]
  refine setIntegral_congr_fun e.open_source.measurableSet fun z hz => ?_
  have hinv : (j.e k).symm (e z) = (j.e i).symm z := (j.e k).left_inv hz.2
  have hg := hglue i k ((j.e i).symm z) ((j.e i).map_target hz.1) hz.2
  unfold CurveAtlas.jac at hg
  rw [(j.e i).right_inv hz.1] at hg
  change F i z = ‖_root_.deriv e z‖ ^ 2 * F k (e z) at hg
  have he : |(fderiv ℝ e z).det| = ‖_root_.deriv e z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact hol_abs_det (overlap_diff j i k z hz)
  change A.weight a ((j.e i).symm z) * F i z * B.weight b ((j.e i).symm z) =
    |(fderiv ℝ e z).det| * (B.weight b ((j.e k).symm (e z)) * F k (e z) *
      A.weight a ((j.e k).symm (e z)))
  rw [hg, he, hinv]
  ring

/-- A continuous real density of weight (1,1) has the same integral
for any two smooth partitions in the given atlas. -/
theorem integral_independent (A B : Partition j) (F : ι → ℂ → ℝ)
    (hcont : ∀ i z, z ∈ (j.e i).target → ContinuousAt (F i) z)
    (hglue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      F i (j.e i x) = ‖j.jac i k x‖ ^ 2 * F k (j.e k x)) :
    A.integral F = B.integral F := by
  rw [refine_integral A B F hcont, refine_integral B A F hcont, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    swap_mixed A B F hglue a b

end Partition

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

open HiggsJets.QuadraticInvariant (killingExpansion)

/-- The holomorphic Killing square of the central Higgs field. -/
def higgsSquare (P : HiggsData J) : quadratic j := by
  refine ⟨fun i z => killingForm ℂ L (P.H.a i z) (P.H.a i z), ?_, ?_, ?_⟩
  · intro i z hz
    change killingForm ℂ L (P.H.a i z) (P.H.a i z) = 0
    rw [P.H.off i z hz, map_zero]
  · intro i z hz
    let e := Module.finBasis ℂ L
    have h := P.H.hol i z hz
    have eq : (fun w => killingForm ℂ L (P.H.a i w) (P.H.a i w)) =
        fun w => ∑ a, e.coord a (P.H.a i w) * killingForm ℂ L (e a) (P.H.a i w) :=
      funext fun _ => killingExpansion e _ _
    change DifferentiableAt ℂ (fun w => killingForm ℂ L (P.H.a i w) (P.H.a i w)) z
    rw [eq]
    exact DifferentiableAt.fun_sum fun a _ =>
      (h (e.coord a)).mul (h (killingForm ℂ L (e a)))
  · intro i k x hi hk
    change killingForm ℂ L (P.H.a i (j.e i x)) (P.H.a i (j.e i x)) =
      j.jac i k x ^ 2 * killingForm ℂ L (P.H.a k (j.e k x)) (P.H.a k (j.e k x))
    rw [P.H.glue i k x hi hk, killing_smul, map_smul, smul_eq_mul,
      killing_transport (J.g i k x) (J.bracket i k x hi hk), ← mul_assoc, sq]

/-- Pointwise Lie frame changes do not change the quadratic differential. -/
theorem higgsSquare_eq {J' : AdjointFrames j L} (P : HiggsData J) (Q : HiggsData J')
    (h : ∀ i x, x ∈ (j.e i).source → ∃ A : L ≃ₗ[ℂ] L,
      (∀ a b : L, A ⁅a,b⁆ = ⁅A a,A b⁆) ∧ Q.H.a i (j.e i x) = A (P.H.a i (j.e i x))) :
    higgsSquare P = higgsSquare Q := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · obtain ⟨A,hA,he⟩ := h i ((j.e i).symm z) ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at he
    change killingForm ℂ L (P.H.a i z) (P.H.a i z) =
      killingForm ℂ L (Q.H.a i z) (Q.H.a i z)
    rw [he,killing_transport A hA]
  · exact ((higgsSquare P).property.1 i z hz).trans ((higgsSquare Q).property.1 i z hz).symm

omit [FiniteDimensional ℂ L] in
private theorem higgs_coefficients_smooth (P : HiggsData J) : P.H.a ∈ forms J id := by
  refine ⟨P.H.off, ?_, P.H.glue⟩
  intro i z hz l
  have hp : DifferentiableOn ℂ (fun w => l (P.H.a i w)) (j.e i).target :=
    fun w hw => (P.H.hol i w hw l).differentiableWithinAt
  exact ((hp.analyticOnNhd (j.e i).open_target z hz).contDiffAt (n := ∞)).restrict_scalars ℝ

theorem higgsDensity_continuous (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    ContinuousAt (fun w => (killingForm ℂ L (P.H.a i w) (P.dag i w (P.H.a i w))).re) z := by
  let u : forms J id := ⟨P.H.a, higgs_coefficients_smooth P⟩
  have hd := dag_mem P (r' := star) u (fun _ => rfl)
  let e := Module.finBasis ℂ L
  have eq : (fun w => killingForm ℂ L (P.H.a i w) (P.dag i w (P.H.a i w))) =
      fun w => ∑ a, e.coord a (u.val i w) * killingForm ℂ L (e a) (dagger P u.val i w) :=
    funext fun _ => killingExpansion e _ _
  have h : DifferentiableAt ℝ
      (fun w => killingForm ℂ L (P.H.a i w) (P.dag i w (P.H.a i w))) z := by
    rw [eq]
    refine DifferentiableAt.fun_sum fun a _ => ?_
    exact ((u.property.2.1 i z hz (e.coord a)).differentiableAt (by simp)).mul
      ((hd.2.1 i z hz (killingForm ℂ L (e a))).differentiableAt (by simp))
  exact Complex.continuous_re.continuousAt.comp h.continuousAt

theorem higgsDensity_glue (P : HiggsData J) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    (killingForm ℂ L (P.H.a i (j.e i x)) (P.dag i (j.e i x) (P.H.a i (j.e i x)))).re =
      ‖j.jac i k x‖ ^ 2 *
        (killingForm ℂ L (P.H.a k (j.e k x)) (P.dag k (j.e k x) (P.H.a k (j.e k x)))).re := by
  rw [P.H.glue i k x hi hk, map_smulₛₗ (P.dag i (j.e i x)), dag_glue P i k x hi hk,
    killing_smul, map_smul, smul_eq_mul, killing_transport _ (J.bracket i k x hi hk),
    ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The central energy density of any Higgs field with compact reduction
has a partition-independent integral in holomorphic frames. -/
theorem Partition.higgs_integral_independent (A B : Partition j) (P : HiggsData J) :
    A.integral (fun i z => (killingForm ℂ L (P.H.a i z) (P.dag i z (P.H.a i z))).re) =
      B.integral (fun i z => (killingForm ℂ L (P.H.a i z) (P.dag i z (P.H.a i z))).re) :=
  A.integral_independent B _ (higgsDensity_continuous P) (higgsDensity_glue P)

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
