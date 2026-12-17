import ComplexFiberBundle.Geometry.HodgeVariation.GraphSingularCoordinates


noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.Rees
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open TConnection ZeroHiggs

open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


section IntegralBasis
variable {C : Type} [TopologicalSpace C] (b : Mark C)
    (p : ZVec k ≃ₗ[ℤ] FlatPeriods.Lattice C)

def dual (i : Fin b.rank) : FlatPeriods.Lattice C where
  toFun z := b.coords z i
  map_zero' := by simp
  map_add' _ _ := by simp

theorem dual_gen (i j : Fin b.rank) : dual b i (b.gen j) = if i = j then 1 else 0 := by
  change b.coords (b.coords.symm _) i = _
  rw [AddEquiv.apply_symm_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h,flag_miss h]

theorem dual_expand (v : FlatPeriods.Lattice C) : ∑ i, v (b.gen i) • dual b i = v := by
  apply b.agree
  intro j
  rw [AddMonoidHom.finsetSum_apply,Finset.sum_eq_single j]
  · simp [dual_gen]
  · intro i _ hij
    simp [dual_gen,hij]
  · simp

theorem integral_expand (v : Periods C) : ∑ i, v (b.gen i) • integral (dual b i) = v := by
  apply b.agree
  intro j
  rw [AddMonoidHom.finsetSum_apply,Finset.sum_eq_single j]
  · change v (b.gen j) * ((dual b j (b.gen j) : ℤ) : ℂ) = _
    simp [dual_gen]
  · intro i _ hij
    change v (b.gen i) * ((dual b i (b.gen j) : ℤ) : ℂ) = 0
    simp [dual_gen,hij]
  · simp

def inversePeriods : Periods C →ₗ[ℂ] PeriodCharts.H k where
  toFun v := ∑ i, v (b.gen i) • integerIn k (p.symm (dual b i))
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

theorem inversePeriods_integral (v : FlatPeriods.Lattice C) :
    inversePeriods b p (integral v) = integerIn k (p.symm v) := by
  have h := congrArg (fun w => integerIn k (p.symm w)) (dual_expand b v)
  simp only [map_sum,map_zsmul] at h
  change (∑ i, (v (b.gen i) : ℂ) • integerIn k (p.symm (dual b i))) = _
  simpa only [Int.cast_smul_eq_zsmul] using h

theorem complex_expand (x : PeriodCharts.H k) :
    ∑ j, x j • integerIn k (intAxis k j) = x := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · change x i * (((intAxis k i i : ℤ) : ℝ) : ℂ) = _
    simp [intAxis]
  · intro j _ h
    change x j * (((intAxis k j i : ℤ) : ℝ) : ℂ) = 0
    simp [intAxis,h]
  · simp

include b in
theorem complex_period_basis (L : PeriodCharts.H k →ₗ[ℂ] Periods C)
    (hl : ∀ n, L (integerIn k n) = integral (p n)) : Function.Bijective L := by
  let Q := inversePeriods b p
  have hlq (v : Periods C) : L (Q v) = v := by
    change L (∑ i, v (b.gen i) • integerIn k (p.symm (dual b i))) = _
    simp only [map_sum,map_smul,hl,LinearEquiv.apply_symm_apply]
    exact integral_expand b v
  have hql (x : PeriodCharts.H k) : Q (L x) = x := by
    rw [← complex_expand x]
    simp only [Q,map_sum,map_smul,hl,inversePeriods_integral,LinearEquiv.symm_apply_apply]
  exact ⟨Function.LeftInverse.injective hql,Function.RightInverse.surjective hlq⟩

end IntegralBasis

variable [ConnectedSpace (CurveFiber f r)]

def integralCoordinates : ZVec k ≃ₗ[ℤ] FlatPeriods.Lattice (CurveFiber f r) :=
  (m.m.z r (m.sub hr)).symm.trans
    (latticeEquiv (productsOfCurve family) r (fiberGeometry family r).1)

theorem unpaired_integral_coordinates (n : ZVec k) :
    m.unpaired r hr (integerIn k n) = integral (m.integralCoordinates r hr n) := by
  obtain ⟨x,rfl⟩ := (m.m.z r (m.sub hr)).surjective n
  rw [m.unpaired_integral,integralCoordinates,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

theorem singular_bijective : Function.Bijective (m.singular r hr) := by
  let P := family.localChart r
  let _ : T2Space (CurveFiber f r) := FiberChart.hausdorff P
  let _ : CompactSpace (CurveFiber f r) := FiberChart.compact P
  obtain ⟨C,H⟩ := FiberChart.manifold P (family.compatible r r)
  let _ := C
  let _ : IsManifold 𝓘(ℂ,ℂ) ∞ (CurveFiber f r) := H
  obtain ⟨n,⟨b⟩⟩ := curveIntegralHomologyFiniteFree (CurveFiber f r)
  have hp := complex_period_basis (C:=CurveFiber f r) ⟨n,b⟩
    (m.integralCoordinates r hr) (m.unpaired r hr) (m.unpaired_integral_coordinates r hr)
  exact hp.comp (ungroup m.e).bijective

def singularEquiv : Two k ≃ₗ[ℂ] Periods (CurveFiber f r) :=
  LinearEquiv.ofBijective (m.singular r hr) (m.singular_bijective r hr)

theorem singular_equiv_apply (x : Two k) : m.singularEquiv r hr x = m.singular r hr x := rfl

theorem group_integer (e : Perm k) (n : ZVec k) :
    groupPair e (integerIn k n) =
      ((fun i => ((groupPair e n).1 i : ℂ)), (fun i => ((groupPair e n).2 i : ℂ))) := by
  apply Prod.ext
  · funext i
    change (((n (e.symm (.inl i)) : ℤ) : ℝ) : ℂ) = _
    rw [Complex.ofReal_intCast]
    rfl
  · funext i
    change (((n (e.symm (.inr i)) : ℤ) : ℝ) : ℂ) = _
    rw [Complex.ofReal_intCast]
    rfl

theorem singular_lattice (v : Two k) :
    FlatPeriods.reduce (m.singular r hr v) = FlatPeriods.reduce 0 ↔
      ∃ n : (Fin k → ℤ) × (Fin k → ℤ),
        v = ((fun i => (n.1 i : ℂ)), (fun i => (n.2 i : ℂ))) := by
  have lift (n : ZVec k) :
      m.singular r hr (groupPair m.e (integerIn k n)) = integral (m.integralCoordinates r hr n) := by
    change m.unpaired r hr (mergePair m.e (groupPair m.e _)) = _
    rw [merge_group,m.unpaired_integral_coordinates]
  constructor
  · intro h
    have hh : ∃ w, m.singular r hr v = 0 + integral w := Quotient.exact h
    obtain ⟨w,hw⟩ := hh
    obtain ⟨n,rfl⟩ := (m.integralCoordinates r hr).surjective w
    refine ⟨groupPair m.e n,?_⟩
    rw [← group_integer]
    apply (m.singular_bijective r hr).1
    rwa [lift,← zero_add (integral _)]
  · rintro ⟨n,rfl⟩
    have e := lift (mergePair m.e n)
    rw [group_integer,group_merge] at e
    apply Quotient.sound
    exact ⟨_,e.trans (zero_add _).symm⟩

theorem singular_translate (v w : Two k) :
    FlatPeriods.reduce (m.singular r hr v) = FlatPeriods.reduce (m.singular r hr w) ↔
      ∃ n : (Fin k → ℤ) × (Fin k → ℤ),
        v - w = ((fun i => (n.1 i : ℂ)), (fun i => (n.2 i : ℂ))) := by
  rw [← m.singular_lattice r hr (v-w),map_sub]
  constructor
  · intro h
    have hh : ∃ a, m.singular r hr v = m.singular r hr w + integral a := Quotient.exact h
    obtain ⟨a,ha⟩ := hh
    apply Quotient.sound
    refine ⟨a,?_⟩
    rw [ha,add_sub_cancel_left,zero_add]
  · intro h
    have hh : ∃ a, m.singular r hr v - m.singular r hr w = 0 + integral a := Quotient.exact h
    obtain ⟨a,ha⟩ := hh
    rw [zero_add] at ha
    apply Quotient.sound
    exact ⟨a,(sub_eq_iff_eq_add'.mp ha)⟩

theorem singular_period_chart :
    Function.Bijective (m.singular r hr) ∧
    (∀ v : holomorphic E (productsOfCurve family) r,
      m.singular r hr (m.vector r hr v r) =
        complexEval _ (specialization E (productsOfCurve family) r v)) ∧
    (∀ n : lattice (productsOfCurve family) r,
      m.singular r hr (groupPair m.e (integerIn k (m.m.z r (m.sub hr) n))) =
        integral (evaluateStalk (productsOfCurve family) r n)) ∧
    ∀ v w : Two k, FlatPeriods.reduce (m.singular r hr v) =
      FlatPeriods.reduce (m.singular r hr w) ↔
      ∃ n : (Fin k → ℤ) × (Fin k → ℤ),
        v - w = ((fun i => (n.1 i : ℂ)), (fun i => (n.2 i : ℂ))) :=
  ⟨m.singular_bijective r hr,m.singular_value r hr,m.singular_integral r hr,
    m.singular_translate r hr⟩

end LocalGraph
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
