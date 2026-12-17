import ComplexFiberBundle.Geometry.PeriodMaps.CurveReesCharts
import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionLogAmbiguity
import ComplexFiberBundle.Geometry.PeriodMaps.NonzeroPeriods

/-! Both ambiguities of logarithmic t-connection coordinates. -/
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
open ComplexFiberBundle.Geometry.PeriodMaps.Rees
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ} [TopologicalSpace (Point S k)] {V : Variation S E I k}
    (m : Marking hf family V) {W : Opens S}
    (i : I) (s : W) (hs : s.val ∈ (V.ch i).base.source)

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

open TConnection ZeroHiggs
variable {t : S → ℂ} {a : Logarithms hf W} {α : LocalForms hf a} {c : BasicCocycle hf W}


open ComplexFiberBundle.Geometry.PeriodMaps
variable {a' : Logarithms hf W} {α' : LocalForms hf a'} {c' : BasicCocycle hf W}

theorem Marking.gauge_iff (ht : Parameter E W t)
    (e : TConnection.Compatible hf t a α) (e' : TConnection.Compatible hf t a' α')
    (P : Resolves hf t a α c) (Q : Resolves hf t a' α' c') :
    m.rees i s hs surj dim a c =ᶠ[𝓝 s.val] m.rees i s hs surj dim a' c' ↔
    ∃ U : Opens S, s.val ∈ U ∧ ∃ j : U ≤ W,
      GaugeRelated hf t (logRes hf j a) (formsRes hf j a α)
        (logRes hf j a') (formsRes hf j a' α') := by
  rw [← local_gauge_iff hf family surj dim ht e e' P Q s]
  let R := scalarMap E (productsOfCurve family) s.val
  let f₁ := TConnection.flatClass hf family c
  let f₂ := TConnection.flatClass hf family c'
  let b₁ := bOfCocycle hf family surj dim a
  let b₂ := bOfCocycle hf family surj dim a'
  have hline : (lineClass hf a).val s = (lineClass hf a').val s ↔ b₁.val s = b₂.val s := by
    rw [← lineClass_quotient s surj dim a, ← lineClass_quotient s surj dim a']
    exact (quotientEquiv hf family surj dim s.val).injective.eq_iff
  rw [hline]
  constructor
  · intro h
    constructor
    · apply (m.b i s.val hs).injective
      apply entries_injective
      exact h.mono fun _ hh => congrArg Prod.snd hh
    · apply R.injective
      apply (m.v i s.val hs).injective
      apply entries_injective
      filter_upwards [m.numerator_eq i s hs surj dim ht P,m.numerator_eq i s hs surj dim ht Q,h]
        with y h₁ h₂ hy
      exact h₁.symm.trans ((congrArg _ hy).trans h₂)
  · rintro ⟨hb,hf'⟩
    have hv : R (f₁.val s) = R (f₂.val s) := congrArg R hf'
    refine Eventually.of_forall fun y => ?_
    change (-((V.ch i).loc ((V.ch i).base y)).r (entries (m.v i s.val hs (R (f₁.val s))) y),
      entries (m.b i s.val hs (b₁.val s)) y) = _
    rw [hv,hb]
    rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
private theorem entries_plus {n : ℕ} {r : S} (u v : Fin n → AnalyticStalk E r) :
    ∀ᶠ y in 𝓝 r, entries (u + v) y = entries u y + entries v y := by
  have h : ∀ᶠ y in 𝓝 r, ∀ j, entries (u+v) y j = entries u y j + entries v y j := by
    apply Filter.eventually_all.mpr
    intro j
    exact Germ.coe_eq.mp ((entries_eq (u+v) j).trans
      (congrArg₂ (· + ·) (entries_eq u j) (entries_eq v j)).symm)
  exact h.mono fun _ he => funext he

/-- A change of the additive logarithm by an integral cocycle is exactly the
period translation in the Rees chart at every t. -/
theorem Marking.rees_translation (ht : Parameter E W t) (a : Logarithms hf W)
    (c : BasicCocycle hf W) (n : IntegralCocycle hf W) :
    let N := m.z i s.val hs ((integerClass hf family n).val s)
    ∀ᶠ y in 𝓝 s.val,
      signed (m.rees i s hs surj dim (logPlus hf a n) (flatPlus hf ht c n) y) =
        signed (m.rees i s hs surj dim a c y) +
          translation ((V.ch i).loc ((V.ch i).base y)) (t y) N := by
  intro N
  let d := (integerClass hf family n).val s
  let v := ((eta_iso E (productsOfCurve family)).onOpen W (TConnection.flatClass hf family c)).val s
  let b := (bOfCocycle hf family surj dim a).val s
  let τ : AnalyticStalk E s.val := ⟨↑t,ht _ s.property⟩
  let A := m.v i s.val hs
  let B := m.b i s.val hs
  let k₁ := coefficient E (productsOfCurve family) s.val d
  let k₂ := latticeProjection hf family s.val d
  have hb : (bOfCocycle hf family surj dim (logPlus hf a n)).val s = b + k₂ := by
    apply (quotientEquiv hf family surj dim s.val).injective
    rw [lineClass_quotient,map_add,lineClass_plus]
    exact congrArg₂ (· + ·) (lineClass_quotient s surj dim a).symm
      (quotient_integral hf family surj dim s.val d).symm
  have hv : ((eta_iso E (productsOfCurve family)).onOpen W
      (TConnection.flatClass hf family (flatPlus hf ht c n))).val s = v + τ • k₁ :=
    flatClass_plus hf family ht c n s
  filter_upwards [entries_plus (B b) (B k₂),m.period_eq i s.val hs d,
    entries_plus (A v) (τ • A k₁),entries_scale (A k₁) t (ht _ s.property),
    m.integral_eq i s.val hs d] with y h₁ h₂ h₃ h₄ h₅
  unfold Marking.rees Marking.pair Marking.flatCoord Marking.lineCoord
  rw [hb,hv,map_add,map_smul,map_add,h₁,h₂,h₃,h₄,h₅]
  simp only [signed,neg_neg,map_add,map_smul,translation_apply]
  rfl

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
