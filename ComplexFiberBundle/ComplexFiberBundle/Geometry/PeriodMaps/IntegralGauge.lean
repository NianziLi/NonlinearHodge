import ComplexFiberBundle.Geometry.PeriodMaps.PuncturedGauge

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

abbrev IntegralCocycle (V : Opens S) :=
  Cech.Cocycle (invCoeff f integerGerms integerCoordinates) (preOpen hf.continuous V)

/-- Add an integral cocycle after passing to the product of the two covers. -/
def logPlus (a : Logarithms hf V) (n : IntegralCocycle hf V) : Logarithms hf V where
  I := a.I × n.I
  patch i := a.patch i.1 ⊓ n.patch i.2
  cover x hx := by
    obtain ⟨i,hi⟩ := a.cover x hx
    obtain ⟨j,hj⟩ := n.cover x hx
    exact ⟨(i,j),hi,hj⟩
  val i j := a.val i.1 j.1 + intFun (n.val i.2 j.2)
  reg i j z hz hi hj := (oxCoeff D X z).add_mem (a.reg _ _ z hz hi.1 hj.1)
    (integerToOx D hf.continuous z _ (n.reg _ _ z hz hi.2 hj.2))
  cycle i j k z hz hi hj hk := by
    change (a.val i.1 j.1 z + (n.val i.2 j.2 z : ℂ)) +
      (a.val j.1 k.1 z + (n.val j.2 k.2 z : ℂ)) =
      a.val i.1 k.1 z + (n.val i.2 k.2 z : ℂ)
    rw [add_add_add_comm,a.cycle _ _ _ z hz hi.1 hj.1 hk.1,← Int.cast_add,
      n.cycle _ _ _ z hz hi.2 hj.2 hk.2]

def formsPlus (a : Logarithms hf V) (α : LocalForms hf a) (n : IntegralCocycle hf V) :
    LocalForms hf (logPlus hf a n) :=
  fun i => Omega.res
    (U := preOpen hf.continuous V ⊓ a.patch i.1)
    (V := preOpen hf.continuous V ⊓ (logPlus hf a n).patch i)
    (fun _ h => ⟨h.1,h.2.1⟩) (α i.1)

theorem formsPlus_apply (a : Logarithms hf V) (α : LocalForms hf a)
    (n : IntegralCocycle hf V) (i : (logPlus hf a n).I)
    (x : X) (d : Projection D E f x) (z : X)
    (hz : z ∈ preOpen hf.continuous V) (hi : z ∈ (logPlus hf a n).patch i) :
    (formsPlus hf a α n i).coeff x d z = (α i.1).coeff x d z := by
  classical
  exact ite_eq_left (show z ∈ preOpen hf.continuous V ⊓ (logPlus hf a n).patch i from ⟨hz,hi⟩)

theorem expPlus (a : Logarithms hf V) (n : IntegralCocycle hf V) :
    Cech.cl (expTransitions D a) = Cech.cl (expTransitions D (logPlus hf a n)) := by
  apply Quot.sound
  refine ⟨fun i => i.1,fun _ => 0,fun _ _ hi => hi.1,
    fun _ x _ _ => (unitCoeff D X x).zero_mem,?_⟩
  intro i j z _ _ _
  change expUnit (a.val i.1 j.1 z + (n.val i.2 j.2 z : ℂ)) =
    expUnit (a.val i.1 j.1 z) + (0 - 0)
  rw [map_add,expUnit_int,sub_self]

/-- The numerator changes by t n over the *same* parameter, including t = 0. -/
def flatPlus (ht : Parameter E V t) (c : BasicCocycle hf V)
    (n : IntegralCocycle hf V) : BasicCocycle hf V where
  I := c.I × n.I
  patch i := c.patch i.1 ⊓ n.patch i.2
  cover x hx := by
    obtain ⟨i,hi⟩ := c.cover x hx
    obtain ⟨j,hj⟩ := n.cover x hx
    exact ⟨(i,j),hi,hj⟩
  val i j := c.val i.1 j.1 + (t ∘ f) * intFun (n.val i.2 j.2)
  reg i j z hz hi hj := (basic E f z).add_mem (c.reg _ _ z hz hi.1 hj.1)
    (basic_param_mul hf ht hz (integerToAnalytic E f z _ (n.reg _ _ z hz hi.2 hj.2)))
  cycle i j k z hz hi hj hk := by
    change (c.val i.1 j.1 z + t (f z) * (n.val i.2 j.2 z : ℂ)) +
      (c.val j.1 k.1 z + t (f z) * (n.val j.2 k.2 z : ℂ)) =
      c.val i.1 k.1 z + t (f z) * (n.val i.2 k.2 z : ℂ)
    rw [add_add_add_comm,c.cycle _ _ _ z hz hi.1 hj.1 hk.1,← mul_add,← Int.cast_add,
      n.cycle _ _ _ z hz hi.2 hj.2 hk.2]

def resolves_plus (ht : Parameter E V t) (P : Resolves hf t a α c)
    (n : IntegralCocycle hf V) :
    Resolves hf t (logPlus hf a n) (formsPlus hf a α n) (flatPlus hf ht c n) where
  r i := (P.r i.1,i.2)
  sub i _ hi := ⟨P.sub i.1 hi.1,hi.2⟩
  h i := P.h i.1
  hol i z hz hi := P.hol i.1 z hz hi.1
  dh i x d z hz hi hd := by
    exact (P.dh i.1 x d z hz hi.1 hd).trans
      (formsPlus_apply hf a α n (P.r i.1,i.2) x d z hz ⟨P.sub i.1 hi.1,hi.2⟩).symm
  val i j z hz hi hj := by
    change c.val i.1 j.1 z + t (f z) * (n.val i.2 j.2 z : ℂ) =
      t (f z) * (a.val (P.r i.1) (P.r j.1) z + (n.val i.2 j.2 z : ℂ)) -
        (P.h j.1 z - P.h i.1 z)
    rw [P.val i.1 j.1 z hz hi.1 hj.1,mul_add]
    abel

theorem punctured_plus (ht : Parameter E V t) (hn : ∀ s ∈ V, t s ≠ 0)
    (c : BasicCocycle hf V) (n : IntegralCocycle hf V)
    (i j : c.I × n.I) (z : X) (hz : z ∈ preOpen hf.continuous V) :
    (basicDivide hf ht hn (flatPlus hf ht c n)).val i j z =
      (basicDivide hf ht hn c).val i.1 j.1 z + (n.val i.2 j.2 z : ℂ) := by
  change (t (f z))⁻¹ * (c.val i.1 j.1 z + t (f z) * (n.val i.2 j.2 z : ℂ)) =
    (t (f z))⁻¹ * c.val i.1 j.1 z + (n.val i.2 j.2 z : ℂ)
  rw [mul_add,inv_mul_cancel_left₀ (hn _ hz)]

theorem central_plus (ht : Parameter E V t)
    (c : BasicCocycle hf V) (n : IntegralCocycle hf V)
    (i j : c.I × n.I) (z : X) (hz : t (f z) = 0) :
    (flatPlus hf ht c n).val i j z = c.val i.1 j.1 z := by
  change c.val i.1 j.1 z + t (f z) * (n.val i.2 j.2 z : ℂ) = _
  rw [hz,zero_mul,add_zero]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

theorem compatible_plus (e : Compatible hf t a α) (n : IntegralCocycle hf V) :
    Compatible hf t (logPlus hf a n) (formsPlus hf a α n) := by
  intro i j x d z hz hi hj hd
  have h := n.reg i.2 j.2 z hz hi.2 hj.2
  have h' : intFun (n.val i.2 j.2) ∈ oxCoeff D X z := integerToOx D hf.continuous z _ h
  have hzero : d.deriv (intFun (n.val i.2 j.2)) =ᶠ[𝓝 z] 0 :=
    (d.deriv_kernel_of_mem hd ((oxCoeff_iff D z _).mp h')).mpr (integerToAnalytic E f z _ h)
  rw [formsPlus_apply hf a α n j x d z hz hj,formsPlus_apply hf a α n i x d z hz hi,
    e i.1 j.1 x d z hz hi.1 hj.1 hd]
  change _ = t (f z) * d.deriv (a.val i.1 j.1 + intFun (n.val i.2 j.2)) z
  rw [deriv_add d hd (a.reg _ _ z hz hi.1 hj.1) h',hzero.eq_of_nhds,Pi.zero_apply,add_zero]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
