import ComplexFiberBundle.Geometry.HodgeVariation.GraphPeriodCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.LocalPeriodFrame
import ComplexFiberBundle.Geometry.PeriodMaps.CurveReesCharts

/-! Local graph presentations of the Hodge coefficient exact sequence. -/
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

abbrev Perm (k : ℕ) := Fin (k+k) ≃ Fin k ⊕ Fin k

def groupPair {A : Type*} (e : Perm k) (x : Fin (k+k) → A) :
    (Fin k → A) × (Fin k → A) :=
  (fun j => x (e.symm (.inl j)),fun j => x (e.symm (.inr j)))

def mergePair {A : Type*} (e : Perm k) (x : (Fin k → A) × (Fin k → A)) (j : Fin (k+k)) :=
  Sum.elim x.1 x.2 (e j)

theorem group_merge {A : Type*} (e : Perm k) (x : (Fin k → A) × (Fin k → A)) :
    groupPair e (mergePair e x) = x := by
  simp [groupPair,mergePair]

theorem merge_group {A : Type*} (e : Perm k) (x : Fin (k+k) → A) :
    mergePair e (groupPair e x) = x := by
  funext j
  obtain ⟨u,rfl⟩ := e.symm.surjective j
  cases u <;> simp [groupPair,mergePair]

structure LocalGraph (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
    (k : ℕ) where
  W : Opens S
  m : LocalPeriodFrame hf family k W
  dom : Opens S
  sub : dom ≤ W
  e : Perm k
  π : S → MarkedPeriodMatrix k
  B : S → (PeriodCharts.D k ≃L[ℂ] PeriodCharts.D k)
  hol : ∀ t ∈ dom, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,MarkedPeriodMatrix k) ⊤ π t
  hb : ∀ t ∈ dom, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k →L[ℂ] PeriodCharts.D k) ⊤
    (fun u => (B u).toContinuousLinearMap) t
  hi : ∀ t ∈ dom, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k →L[ℂ] PeriodCharts.D k) ⊤
    (fun u => (B u).symm.toContinuousLinearMap) t
  unit : ∀ t ∈ dom, IsUnit (periodMatrixParts (π t)).2
  norm : ∀ t ∈ dom, ∀ x : PeriodCharts.H k, B t ((m.M t).mulVec x) = proj (π t) (groupPair e x)

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)

def vector (x : holomorphic E (productsOfCurve family) r) (y : S) : Two k :=
  groupPair m.e (entries (m.m.v r (m.sub hr) x) y)

def abel (b : fiberQuotient hf family r) (y : S) : PeriodCharts.D k :=
  m.B y (entries (m.m.b r (m.sub hr) b) y)

def field (u : ↥(hodgeKernel E D hf (productsOfCurve family) r)) (y : S) : PeriodCharts.D k :=
  scale⁻¹ • (m.vector r hr u.val y).1

theorem projection (x : holomorphic E (productsOfCurve family) r) :
    ∀ᶠ y in 𝓝 r, m.abel r hr (Submodule.Quotient.mk x) y = proj (m.π y) (m.vector r hr x y) := by
  filter_upwards [m.dom.isOpen.eventually_mem hr,m.m.p_eq r (m.sub hr) x] with y hy he
  rw [abel,he]
  exact m.norm y hy _

theorem incl_eq (u : ↥(hodgeKernel E D hf (productsOfCurve family) r)) :
    ∀ᶠ y in 𝓝 r, m.vector r hr u.val y = incl (m.π y) (m.field r hr u y) := by
  have e : (Submodule.Quotient.mk u.val : fiberQuotient hf family r) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr u.property
  have h := m.projection r hr u.val
  rw [e] at h
  have h₀ : ∀ᶠ y in 𝓝 r, entries (m.m.b r (m.sub hr) 0) y = 0 := by
    rw [map_zero]
    have h₁ : ∀ᶠ y in 𝓝 r, ∀ j, entries (0 : Fin k → AnalyticStalk E r) y j = 0 :=
      Filter.eventually_all.mpr fun j => Germ.coe_eq.mp (entries_eq _ j)
    exact h₁.mono fun _ hy => funext hy
  filter_upwards [h,h₀] with y hy h₁
  rw [abel,h₁,map_zero,proj] at hy
  simp [incl,field,smul_inv_smul₀ scale_ne]
  exact Prod.ext rfl (eq_neg_of_add_eq_zero_right hy.symm)

theorem vector_inj {x y : holomorphic E (productsOfCurve family) r}
    (he : m.vector r hr x =ᶠ[𝓝 r] m.vector r hr y) : x = y := by
  apply (m.m.v r (m.sub hr)).injective
  apply entries_injective
  filter_upwards [he] with t ht
  have h := congrArg (mergePair m.e) ht
  simpa only [vector,merge_group] using h

theorem abel_inj {x y : fiberQuotient hf family r}
    (he : m.abel r hr x =ᶠ[𝓝 r] m.abel r hr y) : x = y := by
  apply (m.m.b r (m.sub hr)).injective
  apply entries_injective
  exact he.mono fun t h => (m.B t).injective h

theorem field_inj {u v : ↥(hodgeKernel E D hf (productsOfCurve family) r)}
    (he : m.field r hr u =ᶠ[𝓝 r] m.field r hr v) : u = v := by
  apply Subtype.ext
  apply m.vector_inj r hr
  filter_upwards [he,m.incl_eq r hr u,m.incl_eq r hr v] with y h h₁ h₂
  rw [h₁,h₂,h]

end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
