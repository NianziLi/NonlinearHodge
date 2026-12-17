import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionGauge
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a : Logarithms hf V} {α : LocalForms hf a}
    {c : BasicCocycle hf V}


theorem basic_param_mul (ht : Parameter E V t) {z : X} (hz : z ∈ preOpen hf.continuous V)
    {u : X → ℂ} (hu : u ∈ basic E f z) : (t ∘ f) * u ∈ basic E f z := by
  obtain ⟨v,hv,e⟩ := hu
  refine ⟨t * v,(analyticRing E (f z)).mul_mem (ht _ hz) hv,?_⟩
  filter_upwards [e] with y hy
  exact congrArg (t (f y) * ·) hy

theorem inverse_parameter (ht : Parameter E V t) (hn : ∀ s ∈ V, t s ≠ 0) :
    Parameter E V t⁻¹ := by
  intro x hx
  apply (analyticGerms_iff E _ _).mpr
  filter_upwards [(analyticGerms_iff E _ _).mp (ht x hx),V.isOpen.eventually_mem hx] with y hy hy'
  exact hy.inv₀ (hn y hy')

def basicScale (ht : Parameter E V t) (c : BasicCocycle hf V) : BasicCocycle hf V where
  I := c.I
  patch := c.patch
  cover := c.cover
  val i j := (t ∘ f) * c.val i j
  reg i j x hx hi hj := basic_param_mul hf ht hx (c.reg i j x hx hi hj)
  cycle i j k x hx hi hj hk := by
    simp only [Pi.mul_apply,← mul_add,c.cycle i j k x hx hi hj hk]

def basicDivide (ht : Parameter E V t) (hn : ∀ s ∈ V, t s ≠ 0) (c : BasicCocycle hf V) :
    BasicCocycle hf V := basicScale hf (inverse_parameter ht hn) c

def asLog (c : BasicCocycle hf V) : Logarithms hf V where
  I := c.I
  patch := c.patch
  cover := c.cover
  val := c.val
  reg i j x hx hi hj := analyticToOx E D hf x _ (c.reg i j x hx hi hj)
  cycle := c.cycle

def zeroForms (a : Logarithms hf V) : LocalForms hf a :=
  fun _ =>
    { coeff := fun _ _ _ => 0
      support := fun _ _ _ _ => rfl
      hol := fun _ _ _ _ _ => (analyticGerms_iff D _ _).mpr
        (Eventually.of_forall fun _ => contMDiffAt_const)
      change := fun _ _ _ _ _ _ _ _ => (mul_zero _).symm }

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

/-- On the punctured parameter line, changing frame by −hᵢ/t
trivializes all local operators and leaves the additive flat cocycle c/t. -/
def horizontal (ht : Parameter E V t) (hn : ∀ s ∈ V, t s ≠ 0)
    (P : Resolves hf t a α c) :
    Gauge hf t a α (asLog hf (basicDivide hf ht hn c))
      (zeroForms hf (asLog hf (basicDivide hf ht hn c))) where
  r := P.r
  sub := P.sub
  b i := ((-t⁻¹) ∘ f) * P.h i
  hol i z hz hi := by
    have hneg : Parameter E V (-t⁻¹) := fun s hs =>
      (analyticRing E s).neg_mem (inverse_parameter ht hn s hs)
    exact mul_mem (param_mem hf hneg hz) (P.hol i z hz hi)
  jump i j z hz hi hj := by
    change (t (f z))⁻¹ * c.val i j z = a.val (P.r i) (P.r j) z +
      (-(t (f z))⁻¹ * P.h j z - -(t (f z))⁻¹ * P.h i z)
    rw [P.val i j z hz hi hj,mul_sub,inv_mul_cancel_left₀ (hn _ hz)]
    ring
  form i x d z hz hi hd := by
    have hneg : Parameter E V (-t⁻¹) := fun s hs =>
      (analyticRing E s).neg_mem (inverse_parameter ht hn s hs)
    rw [deriv_param_mul hf hneg d hd hz (P.hol i z hz hi),P.dh i x d z hz hi hd]
    simp only [Pi.neg_apply,Pi.inv_apply,neg_mul,mul_neg,mul_inv_cancel_left₀ (hn _ hz),
      add_neg_cancel]
    rfl

theorem horizontal_compatible (ht : Parameter E V t) (hn : ∀ s ∈ V, t s ≠ 0)
    (P : Resolves hf t a α c) (e : Compatible hf t a α) :
    Compatible hf t (asLog hf (basicDivide hf ht hn c))
      (zeroForms hf (asLog hf (basicDivide hf ht hn c))) :=
  gauge_compatible hf (horizontal hf ht hn P) e

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
