import ComplexFiberBundle.Geometry.HodgeVariation.GraphFrame
import ComplexFiberBundle.Geometry.PeriodMaps.NonzeroPeriods

/-! Singular periods in a local graph frame. The chart vector is
specialized in the original Čech cohomology before exponentiation. -/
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

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)

def column (j : Fin (k+k)) : lattice (productsOfCurve family) r :=
  (m.m.z r (m.sub hr)).symm (intAxis k j)

theorem axis (j l : Fin (k+k)) :
    m.m.v r (m.sub hr) (coefficient E (productsOfCurve family) r (m.column r hr j)) l =
      if j = l then 1 else 0 := by
  apply Subtype.ext
  rw [← entries_eq]
  have h := m.m.integral_eq r (m.sub hr) (m.column r hr j)
  have hcol : m.m.z r (m.sub hr) (m.column r hr j) = intAxis k j :=
    (m.m.z r (m.sub hr)).apply_symm_apply _
  split <;> rename_i e
  · apply Germ.coe_eq.mpr
    filter_upwards [h] with y hy
    rw [hy,hcol]
    change ((intAxis k j l : ℤ) : ℝ) = (1 : ℂ)
    simp [intAxis,e]
  · apply Germ.coe_eq.mpr
    filter_upwards [h] with y hy
    rw [hy,hcol]
    change ((intAxis k j l : ℤ) : ℝ) = (0 : ℂ)
    simp [intAxis,e]

theorem expand (v : holomorphic E (productsOfCurve family) r) :
    (∑ j : Fin (k+k), (m.m.v r (m.sub hr) v j) •
      coefficient E (productsOfCurve family) r (m.column r hr j)) = v := by
  apply (m.m.v r (m.sub hr)).injective
  rw [map_sum]
  funext l
  rw [Finset.sum_apply,Finset.sum_eq_single l]
  · rw [map_smul,Pi.smul_apply,m.axis,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro j _ hj
    rw [map_smul,Pi.smul_apply,m.axis,ite_eq_right hj,smul_zero]
  · simp

def unpaired : PeriodCharts.H k →ₗ[ℂ] Periods (CurveFiber f r) where
  toFun z := ∑ j : Fin (k+k), z j • integral
    (evaluateStalk (productsOfCurve family) r (m.column r hr j))
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,smul_smul]

theorem unpaired_value (v : holomorphic E (productsOfCurve family) r) :
    m.unpaired r hr (entries (m.m.v r (m.sub hr) v) r) =
      complexEval _ (specialization E (productsOfCurve family) r v) := by
  let p := productsOfCurve family
  have h := congrArg (fun w => complexEval _ (specialization E p r w)) (m.expand r hr v)
  rw [← h,map_sum,map_sum]
  change (∑ j : Fin (k+k), entries (m.m.v r (m.sub hr) v) r j • integral
    (evaluateStalk (productsOfCurve family) r (m.column r hr j))) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ,map_smul,specialize_integral]
  rw [analyticValue_rep (entries_eq (m.m.v r (m.sub hr) v) j).symm]

theorem unpaired_integral (n : lattice (productsOfCurve family) r) :
    m.unpaired r hr (integerIn k (m.m.z r (m.sub hr) n)) =
      integral (evaluateStalk (productsOfCurve family) r n) := by
  rw [← (m.m.integral_eq r (m.sub hr) n).self_of_nhds,m.unpaired_value,specialize_integral]

def ungroup (e : Perm k) : Two k ≃ₗ[ℂ] PeriodCharts.H k where
  toFun := mergePair e
  invFun := groupPair e
  left_inv := group_merge e
  right_inv := merge_group e
  map_add' u v := by
    funext j
    simp only [mergePair,Pi.add_apply]
    cases e j <;> rfl
  map_smul' a u := by
    funext j
    simp only [mergePair,Pi.smul_apply]
    cases e j <;> rfl

def singular : Two k →ₗ[ℂ] Periods (CurveFiber f r) :=
  (m.unpaired r hr).comp (ungroup m.e).toLinearMap

theorem singular_value (v : holomorphic E (productsOfCurve family) r) :
    m.singular r hr (m.vector r hr v r) =
      complexEval _ (specialization E (productsOfCurve family) r v) := by
  change m.unpaired r hr (mergePair m.e (groupPair m.e _)) = _
  rw [merge_group]
  exact m.unpaired_value r hr v

theorem singular_integral (n : lattice (productsOfCurve family) r) :
    m.singular r hr (groupPair m.e (integerIn k (m.m.z r (m.sub hr) n))) =
      integral (evaluateStalk (productsOfCurve family) r n) := by
  change m.unpaired r hr (mergePair m.e (groupPair m.e _)) = _
  rw [merge_group]
  exact m.unpaired_integral r hr n

def flatCoord (L : flatModule E family W) (y : S) :=
  m.vector s.val hs (((eta_iso E (productsOfCurve family)).onOpen W L).val s) y

theorem flat_near (L : flatModule E family W) :
    ∀ᶠ y in 𝓝 s.val, ∀ hy : y ∈ W, ∀ h : y ∈ m.dom,
      m.flatCoord s hs L y = m.flatCoord ⟨y,hy⟩ h L y := by
  let v := (eta_iso E (productsOfCurve family)).onOpen W L
  obtain ⟨x,hx,he⟩ := v.property s
  obtain ⟨z,hz,he'⟩ := (m.m.v_reg s.val (m.sub hs) x).mp hx
  have e₀ : v.val s = x s.val := he.self_of_nhds s.property
  have H : ∀ᶠ y in 𝓝 s.val, ∀ j, entries (fun l => z l s.val) y j =
      entries (fun l => z l y) y j := by
    apply Filter.eventually_all.mpr
    intro j
    obtain ⟨u,hu⟩ := hz j
    have h₀ : (z j s.val).val = ↑u := hu.self_of_nhds
    filter_upwards [Germ.coe_eq.mp ((entries_eq (fun l => z l s.val) j).trans h₀),hu]
      with y hy hu'
    have h₁ : (z j y).val = ↑u := hu'
    exact hy.trans (Germ.coe_eq.mp ((entries_eq (fun l => z l y) j).trans h₁)).self_of_nhds.symm
  filter_upwards [he,he',H] with y hy₁ hy₂ hy₃
  intro hy h
  apply congrArg (groupPair m.e)
  change entries (m.m.v s.val (m.sub hs) (v.val s)) y =
    entries (m.m.v y (m.sub h) (v.val ⟨y,hy⟩)) y
  rw [e₀,hy₁ hy,funext (he'.self_of_nhds (m.sub hs)),funext (hy₂ (m.sub h))]
  exact funext hy₃

theorem holonomy_near (r : ℂ) (c : BasicCocycle hf W) :
    ∀ᶠ y in 𝓝 s.val, ∃ (hy : y ∈ W) (h : y ∈ m.dom)
      (L : FlatPeriods.AbsoluteLine (CurveFiber f y)),
      FiberTransitions hf (fun _ => r) c ⟨y,hy⟩ L ∧
      FlatPeriods.monodromy (FlatPeriods.line (FlatPeriods.transport L)) =
        FlatPeriods.exponential (m.singular y h
          (r⁻¹ • m.flatCoord s hs (TConnection.flatClass hf family c) y)) := by
  filter_upwards [W.isOpen.eventually_mem s.property,m.dom.isOpen.eventually_mem hs,
    m.flat_near s hs (TConnection.flatClass hf family c)] with y hy h he
  obtain ⟨L,hL,hM⟩ := horizontal_restriction hf family (fun _ => r) c ⟨y,hy⟩
  refine ⟨hy,h,L,hL,?_⟩
  rw [he hy h,map_smul,flatCoord,m.singular_value,fiberCode_specialization hf family c ⟨y,hy⟩]
  exact hM

theorem flat_class (t : S → ℂ) (c : BasicCocycle hf W) (B : HolomorphicComparison f) :
    ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
      FiberTransitions hf t c s L ∧ FlatPeriods.flatClass L =
        B.C.atlas B.localContractions s.val
          (FlatPeriods.reduce (m.singular s.val hs
            ((t s.val)⁻¹ • m.flatCoord s hs (TConnection.flatClass hf family c) s.val))) := by
  rw [map_smul,flatCoord,m.singular_value]
  exact scaled_periods hf family t c B s

end LocalGraph
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
