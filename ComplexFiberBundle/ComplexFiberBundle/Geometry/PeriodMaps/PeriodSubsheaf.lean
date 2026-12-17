import ComplexFiberBundle.Geometry.PeriodMaps.HodgeQuotientPullback

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


abbrev periodModule (V : Opens S) :=
  (kerReg_module E D hf (productsOfCurve family)).sectionModule (ring_O E) V

section Inclusion
variable (V : Opens S)

/-- Sections of the stalkwise kernel, read as sections of the middle term. -/
def forgetKernel :
    periodModule hf family V →ₗ[(ring_O E).sectionRing V] hSection E family V where
  toFun a := ⟨fun t => (a.val t).val, fun t => by
    obtain ⟨v,hv,he⟩ := a.property t
    exact ⟨fun y => (v y).val,hv,he.mono fun y hy hy' => congrArg Subtype.val (hy hy')⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inclusion :
    periodModule hf family V →ₗ[(ring_O E).sectionRing V] flatModule E family V :=
  ((eta_iso E (productsOfCurve family)).onOpen V).symm.toLinearMap.comp
    (forgetKernel hf family V)

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem inclusion_injective : Function.Injective (inclusion hf family V) := by
  intro a b he
  have h : forgetKernel hf family V a = forgetKernel hf family V b :=
    ((eta_iso E (productsOfCurve family)).onOpen V).symm.injective he
  exact Subtype.ext (funext fun t => Subtype.ext
    (congrArg (fun u : hSection E family V => u.val t) h))

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem inclusion_exact :
    LinearMap.range (inclusion hf family V) = LinearMap.ker (hodgeLinear D E family hf V) := by
  let p := productsOfCurve family
  let e := (eta_iso E p).onOpen V
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    change analyticToOxSections E D hf p V (e (e.symm (forgetKernel hf family V a))) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (funext fun t => (a.val t).property)
  intro x hx
  let y := e x
  have hm (t : ↥V) : y.val t ∈ hodgeKernel E D hf p t.val :=
    congrArg (fun v : oxModule D E hf V => v.val t) (LinearMap.mem_ker.mp hx)
  let z := fun t : ↥V => (⟨y.val t,hm t⟩ : ↥(hodgeKernel E D hf p t.val))
  have hz : z ∈ (kerReg_module E D hf p).sectionModule (ring_O E) V := by
    intro t
    obtain ⟨a,ha,he⟩ := y.property t
    obtain ⟨b,hb,hb'⟩ := (kerReg_good E D hf p).full t.val (z t)
    have h := (good_H E p).separated (u := a) (v := fun r => (b r).val) ha hb
      ((he.self_of_nhds t.property).symm.trans (congrArg Subtype.val hb').symm)
    exact ⟨b,hb,(he.and h).mono fun r hr hr' => Subtype.ext ((hr.1 hr').trans hr.2)⟩
  exact ⟨⟨z,hz⟩,e.symm_apply_apply x⟩

omit [T2Space X] in
/-- The sections of the kernel sheaf are exactly the periods, with
both directions of the correspondence stated on arbitrary opens. -/
theorem period_sections (x : flatModule E family V) :
    (∃! z, inclusion hf family V z = x) ↔
      ∃! w : RelativeDifferential.Omega D E f (preOpen hf.continuous V),
        periods D E family hf surj dim V w = x := by
  rw [← periods_kernel_linear,← inclusion_exact]
  exact ⟨fun h => h.exists,fun ⟨a,ha⟩ => ⟨a,ha,fun _ hb =>
    inclusion_injective hf family V (hb.trans ha.symm)⟩⟩

end Inclusion

variable (V : Opens S)

omit [T2Space X] in
theorem period_coordinates (w : RelativeDifferential.Omega D E f (preOpen hf.continuous V)) :
    ∃! z, inclusion hf family V z = periods D E family hf surj dim V w := by
  apply (period_sections hf family surj dim V _).mpr
  exact ⟨w,rfl,fun _ h => periods_injective D E family hf surj dim V h⟩

/-- The comparison with the kernel has no choice of a basis. -/
def periodsEquiv : RelativeDifferential.Omega D E f (preOpen hf.continuous V) ≃
    periodModule hf family V := by
  let A := fun w => (period_coordinates hf family surj dim V w).exists.choose
  have hA (w) : inclusion hf family V (A w) = periods D E family hf surj dim V w :=
    (period_coordinates hf family surj dim V w).exists.choose_spec
  apply Equiv.ofBijective A
  constructor
  · intro a b h
    apply periods_injective D E family hf surj dim V
    exact (hA a).symm.trans ((congrArg (inclusion hf family V) h).trans (hA b))
  · intro b
    obtain ⟨w,hw,_⟩ := (period_sections hf family surj dim V
      (inclusion hf family V b)).mp ⟨b,rfl,fun _ h => inclusion_injective hf family V h⟩
    exact ⟨w,inclusion_injective hf family V ((hA w).trans hw)⟩

omit [T2Space X] in
theorem periodsEquiv_apply (w : RelativeDifferential.Omega D E f (preOpen hf.continuous V)) :
    inclusion hf family V (periodsEquiv hf family surj dim V w) =
      periods D E family hf surj dim V w :=
  (period_coordinates hf family surj dim V w).exists.choose_spec

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
