import ComplexFiberBundle.Geometry.HodgeVariation.GraphFrame
import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionLift

/-!
An arbitrary constant value (q,p) in a graph chart admits a local
t-connection representative, for every parameter t including zero.
The punctured and zero coordinates both come from the same classifying
incidence relation on actual first direct images.
-/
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

open TConnection ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve
namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


theorem abel_scale (b : fiberQuotient hf family r) (t : S → ℂ) (ht : analyticGerms E r ↑t) :
    ∀ᶠ y in 𝓝 r, m.abel r hr ((⟨↑t,ht⟩ : AnalyticStalk E r) • b) y =
      t y • m.abel r hr b y := by
  filter_upwards [entries_scale (m.m.b r (m.sub hr) b) t ht] with y hy
  rw [abel,map_smul,hy,map_smul,abel]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

theorem vector_full (u : S → Two k)
    (h : ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Two k) u y) :
    ∃ x, m.vector r hr x =ᶠ[𝓝 r] u := by
  let v := fun y => mergePair m.e (u y)
  have hv (j : Fin (k+k)) : analyticGerms E r ↑(fun y => v y j) := by
    apply germ_of_mdiff
    filter_upwards [h] with y hy
    have hi : DifferentiableAt ℂ (fun z : Two k => z) (u y) := differentiableAt_id
    unfold v mergePair
    cases m.e j with
    | inl a => exact (mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_pi.mp hi.fst a)).comp y hy
    | inr a => exact (mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_pi.mp hi.snd a)).comp y hy
  let L := m.m.v r (m.sub hr)
  refine ⟨L.symm (germFrameVec v hv),?_⟩
  filter_upwards [entries_frame v hv] with y hy
  change groupPair m.e (entries (L (L.symm (germFrameVec v hv))) y) = _
  rw [L.apply_symm_apply,hy]
  exact group_merge _ _

theorem abel_full (q : PeriodCharts.D k) :
    ∃ b, m.abel r hr b =ᶠ[𝓝 r] fun _ => q := by
  let v := fun y => (m.B y).symm q
  have hv (j : Fin k) : analyticGerms E r ↑(fun y => v y j) := by
    apply germ_of_mdiff
    filter_upwards [m.dom.isOpen.eventually_mem hr] with y hy
    let A := (m.B y).symm.toContinuousLinearMap
    have hi : DifferentiableAt ℂ
        (fun L : PeriodCharts.D k →L[ℂ] PeriodCharts.D k => L q) A :=
      differentiableAt_id.clm_apply (differentiableAt_const _)
    exact (mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_pi.mp hi j)).comp y
      ((m.hi y hy).mdifferentiableAt (by simp))
  let L := m.m.b r (m.sub hr)
  refine ⟨L.symm (germFrameVec v hv),?_⟩
  filter_upwards [entries_frame v hv] with y hy
  change m.B y (entries (L (L.symm (germFrameVec v hv))) y) = _
  rw [L.apply_symm_apply,hy]
  exact (m.B y).apply_symm_apply q

theorem numer_full (t : ℂ) (z : Two k) :
    ∃ x, m.vector r hr x =ᶠ[𝓝 r] fun y => numer (m.π y) t z := by
  apply m.vector_full r hr
  filter_upwards [m.dom.isOpen.eventually_mem hr] with y hy
  have h : DifferentiableAt ℂ (fun M : MarkedPeriodMatrix k => numer M t z) (m.π y) := by
    have hm : DifferentiableAt ℂ (fun M : MarkedPeriodMatrix k => mat M z.2) (m.π y) :=
      (matrixAction z.2).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => (matrixAction_apply _ _).symm)
    exact (differentiableAt_const _).sub ((differentiableAt_const _).prodMk
      (hm.const_smul scale).neg)
  exact (mdifferentiableAt_iff_differentiableAt.mpr h).comp y
    ((m.hol y hy).mdifferentiableAt (by simp))

theorem represents (t : ℂ) (z : Two k) :
    ∃ (x : holomorphic E (productsOfCurve family) r) (b : fiberQuotient hf family r),
      (m.vector r hr x =ᶠ[𝓝 r] fun y => numer (m.π y) t z) ∧
      (m.abel r hr b =ᶠ[𝓝 r] fun _ => z.1) ∧
      (Submodule.Quotient.mk x : fiberQuotient hf family r) =
        (⟨↑(fun _ : S => t),parameter_const E m.dom t _ hr⟩ : AnalyticStalk E r) • b := by
  obtain ⟨x,hx⟩ := m.numer_full r hr t z
  obtain ⟨b,hb⟩ := m.abel_full r hr z.1
  refine ⟨x,b,hx,hb,m.abel_inj r hr ?_⟩
  filter_upwards [m.projection r hr x,hx,hb,
    m.abel_scale r hr b _ (parameter_const E m.dom t _ hr)] with y h h₁ h₂ h₃
  rw [h,h₁,proj_numer,h₃,h₂]

theorem field_full (p : PeriodCharts.D k) :
    ∃ u, m.field r hr u =ᶠ[𝓝 r] fun _ => p := by
  obtain ⟨x,b,hx,hb,he⟩ := m.represents r hr 0 (0,-p)
  have hb₀ : b = 0 := by
    apply m.abel_inj r hr
    have he₀ : ∀ᶠ y in 𝓝 r, ∀ j, entries (0 : Fin k → AnalyticStalk E r) y j = 0 :=
      Filter.eventually_all.mpr fun j => Germ.coe_eq.mp (entries_eq _ j)
    filter_upwards [he₀,hb] with y hy h
    rw [h,abel,map_zero,funext hy]
    exact (map_zero _).symm
  rw [hb₀,smul_zero] at he
  have hu : x ∈ hodgeKernel E D hf (productsOfCurve family) r :=
    (Submodule.Quotient.mk_eq_zero _).mp he
  refine ⟨⟨x,hu⟩,?_⟩
  filter_upwards [hx] with y hy
  change scale⁻¹ • (m.vector r hr x y).1 = p
  rw [hy]
  simp [numer,incl,inv_smul_smul₀ scale_ne]

theorem kernel_value (v : Two k) (hv : proj (m.π r) v = 0) :
    ∃ u : ↥(hodgeKernel E D hf (productsOfCurve family) r), m.vector r hr u.val r = v := by
  obtain ⟨u,h⟩ := m.field_full r hr (scale⁻¹ • v.1)
  refine ⟨u,?_⟩
  rw [(m.incl_eq r hr u).self_of_nhds,h.self_of_nhds]
  unfold proj at hv
  simp [incl,smul_inv_smul₀ scale_ne]
  exact Prod.ext rfl (eq_neg_of_add_eq_zero_right hv).symm

variable [T2Space X] [FiniteDimensional ℂ D]
    [IsManifold 𝓘(ℂ,D) 1 X]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

def flatVector (c : BasicCocycle hf W) (y : S) : Two k :=
  m.vector s.val hs (((eta_iso E (productsOfCurve family)).onOpen W
    (TConnection.flatClass hf family c)).val s) y

def lineVector (a : Logarithms hf W) (y : S) : PeriodCharts.D k :=
  m.abel s.val hs ((bOfCocycle hf family surj dim a).val s) y

theorem actual (t : ℂ) (z : Two k) :
    ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
      (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U),
      LineConnection hf (fun _ => t) (expTransitions D a) α ∧
      Nonempty (Resolves hf (fun _ => t) a α c) ∧
      (m.flatVector ⟨s.val,hu⟩ hs c =ᶠ[𝓝 s.val] fun y => numer (m.π y) t z) ∧
      (m.lineVector ⟨s.val,hu⟩ hs surj dim a =ᶠ[𝓝 s.val] fun _ => z.1) := by
  obtain ⟨x,b,hx,hb,e⟩ := m.represents s.val hs t z
  obtain ⟨U,hu,j,a,α,c,h,P,hc,ha⟩ := local_flat_and_line s surj dim
    (parameter_const E W t) x b e
  refine ⟨U,hu,j,a,α,c,(exp_operator_iff hf a α).mpr h,P,?_,?_⟩
  · unfold flatVector
    rw [hc]
    exact hx
  · unfold lineVector
    rw [ha]
    exact hb
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
