import ComplexFiberBundle.Geometry.HodgeVariation.MarkedPotential

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {j' : CurveAtlas Y κ}

private def mixed_term (A : Partition j) (B : Partition j')
    (f : X ≃ₜ Y) (h : ι → ℂ → ℝ) (a : X) (b : Y) (z : ℂ) : ℝ :=
  let i := (A.win a).idx
  A.wt a z * h i z * B.weight b (f ((j.e i).symm z))

private theorem split_integral (A : Partition j) (B : Partition j') (f : X ≃ₜ Y)
    (h : ι → ℂ → ℝ) (hc : ∀ i z, z ∈ (j.e i).target → ContinuousAt (h i) z) :
    A.integral h =
      ∑ a ∈ A.patches, ∑ b ∈ B.patches, ∫ z in A.support a, mixed_term A B f h a b z := by
  apply Finset.sum_congr rfl
  intro a _
  let i := (A.win a).idx
  have hw (b : Y) : Continuous (B.weight b) := by
    have hm : Continuous B.mass := continuous_finsetSum _ fun y _ => (B.win y).continuous
    exact (B.win b).continuous.div hm (fun y => (B.mass_pos y).ne')
  have hm (b : Y) : IntegrableOn (mixed_term A B f h a b) (A.support a) := by
    apply ContinuousOn.integrableOn_compact (A.compact a)
    intro z hz
    have ht := A.inside a hz
    exact ((((A.smoothWeight a i z ht).continuousAt).mul (hc i z ht)).mul
      (((hw b).comp f.continuous).continuousAt.comp ((j.e i).symm.continuousAt ht))).continuousWithinAt
  rw [← integral_finsetSum B.patches (fun b _ => hm b)]
  refine setIntegral_congr_fun (A.compact a).measurableSet fun z _ => ?_
  simp only [mixed_term, ← Finset.mul_sum, B.weight_sum, mul_one]

private theorem restrict_term (A : Partition j) (B : Partition j') (f : X ≃ₜ Y)
    (h : ι → ℂ → ℝ) (a : X) (b : Y) (S : Set ℂ) (hm : MeasurableSet S)
    (he : ∀ z, z ∈ S ↔ z ∈ (j.e (A.win a).idx).target ∧
      f ((j.e (A.win a).idx).symm z) ∈ (j'.e (B.win b).idx).source) :
    (∫ z in A.support a, mixed_term A B f h a b z) =
      ∫ z in S, mixed_term A B f h a b z := by
  rw [← integral_indicator (A.compact a).measurableSet,← integral_indicator hm]
  congr 1
  funext z
  by_cases ha : z ∈ A.support a
  · rw [Set.indicator_of_mem ha]
    by_cases hz : z ∈ S
    · exact (Set.indicator_of_mem hz _).symm
    have hb : f ((j.e (A.win a).idx).symm z) ∉ (B.win b).K :=
      fun hx => hz ((he z).mpr ⟨A.inside a ha,(B.win b).inside hx⟩)
    rw [Set.indicator_of_notMem hz]
    simp only [mixed_term,B.weight_off b _ hb,mul_zero]
  · rw [Set.indicator_of_notMem ha]
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      simp only [mixed_term,A.off a z ((he z).mp hz).1 ha,zero_mul]
    · exact (Set.indicator_of_notMem hz _).symm

private theorem swap_term (A : Partition j) (B : Partition j') (f : X ≃ₜ Y)
    (h : ι → ℂ → ℝ) (h' : κ → ℂ → ℝ)
    (hd : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      DifferentiableAt ℂ (fun w => j'.e k (f ((j.e i).symm w))) z)
    (hg : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      h i z =
        Complex.normSq (_root_.deriv (fun w => j'.e k (f ((j.e i).symm w))) z) *
        h' k (j'.e k (f ((j.e i).symm z))))
    (a : X) (b : Y) :
    (∫ z in A.support a, mixed_term A B f h a b z) =
      ∫ z in B.support b, mixed_term B A f.symm h' b a z := by
  let i := (A.win a).idx
  let k := (B.win b).idx
  let e := ((j.e i).symm.trans f.toOpenPartialHomeomorph).trans (j'.e k)
  have hs (z : ℂ) : z ∈ e.source ↔
      z ∈ (j.e i).target ∧ f ((j.e i).symm z) ∈ (j'.e k).source :=
    ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,Set.mem_univ _⟩,hz.2⟩⟩
  have ht (z : ℂ) : z ∈ e.target ↔
      z ∈ (j'.e k).target ∧ f.symm ((j'.e k).symm z) ∈ (j.e i).source :=
    ⟨fun hz => ⟨hz.1,hz.2.2⟩,fun hz => ⟨hz.1,Set.mem_univ _,hz.2⟩⟩
  rw [restrict_term A B f h a b e.source e.open_source.measurableSet hs,
    restrict_term B A f.symm h' b a e.target e.open_target.measurableSet ht]
  have he (z : ℂ) (hz : z ∈ e.source) : DifferentiableAt ℂ e z := hd i k z hz.1.1 hz.2
  have hf : ∀ z ∈ e.source, HasFDerivAt e (fderiv ℝ e z) z :=
    fun z hz => ((he z hz).restrictScalars ℝ).hasFDerivAt
  rw [integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    (f := e) (f' := fun z => fderiv ℝ e z) hf (mixed_term B A f.symm h' b a)]
  refine setIntegral_congr_fun e.open_source.measurableSet fun z hz => ?_
  have hinv : (j'.e k).symm (e z) = f ((j.e i).symm z) := (j'.e k).left_inv hz.2
  have hh : h i z = Complex.normSq (_root_.deriv e z) * h' k (e z) := hg i k z hz.1.1 hz.2
  have hj : |(fderiv ℝ e z).det| = Complex.normSq (_root_.deriv e z) := by
    rw [Complex.normSq_apply]
    exact hol_abs_det (he z hz)
  change A.weight a ((j.e i).symm z) * h i z * B.weight b (f ((j.e i).symm z)) =
    |(fderiv ℝ e z).det| * (B.weight b ((j'.e k).symm (e z)) * h' k (e z) *
      A.weight a (f.symm ((j'.e k).symm (e z))))
  rw [hh,hj,hinv,f.symm_apply_apply]
  ring

/-- Change the holomorphic charts and both partitions in a single step. -/
theorem partition_integral_transfer (A : Partition j) (B : Partition j') (f : X ≃ₜ Y)
    (h : ι → ℂ → ℝ) (h' : κ → ℂ → ℝ)
    (hc : ∀ i z, z ∈ (j.e i).target → ContinuousAt (h i) z)
    (hc' : ∀ k z, z ∈ (j'.e k).target → ContinuousAt (h' k) z)
    (hd : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      DifferentiableAt ℂ (fun w => j'.e k (f ((j.e i).symm w))) z)
    (hg : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      h i z = Complex.normSq (_root_.deriv (fun w => j'.e k (f ((j.e i).symm w))) z) *
        h' k (j'.e k (f ((j.e i).symm z)))) :
    A.integral h = B.integral h' := by
  rw [split_integral A B f h hc,split_integral B A f.symm h' hc',Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    swap_term A B f h h' hd hg a b

open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open BeltramiEnergy Dirichlet Dirichlet.Reduction

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {J' : AdjointFrames j' L}

/-- The fixed norm agrees whenever the local densities transform by
the holomorphic area factor on every chart overlap. -/
theorem fixedNorm_transfer (A : Partition j) (B : Partition j') (f : X ≃ₜ Y)
    (P : HiggsData J) (Q : HiggsData J')
    (hd : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      DifferentiableAt ℂ (fun w => j'.e k (f ((j.e i).symm w))) z)
    (hg : ∀ i k z, z ∈ (j.e i).target → f ((j.e i).symm z) ∈ (j'.e k).source →
      Dirichlet.density P (central P) (zeroBase j) 0 i z = Complex.normSq (_root_.deriv (fun w => j'.e k (f ((j.e i).symm w))) z) *
        Dirichlet.density Q (central Q) (zeroBase j') 0 k (j'.e k (f ((j.e i).symm z)))) :
    fixedNorm A P = fixedNorm B Q :=
  partition_integral_transfer A B f _ _
    (density_cont P _ (admissible_zero (zeroBase j)))
    (density_cont Q _ (admissible_zero (zeroBase j'))) hd hg

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
