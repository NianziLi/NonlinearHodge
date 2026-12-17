import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonReadGauge

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

variable {P S G E ι Z κ η : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι} {H : Charts G Z η} {k : η} {adjoint : Z → Z} {K : Subgroup G}
    {L : LieCharts G} {q : FlatClass L S}

/-- A flat reading lifts to a connection in exactly the given germ class. -/
theorem ClassReading.exists_connection {u : FixedTensor ι E Z}
    (h : ClassReading A u H k adjoint K L q) :
    ∃ a : Connection L S, Quot.mk (Gauge L S) a = q ∧ ReadsFlat A u H k adjoint K a := by
  revert h
  refine Quot.inductionOn q ?_
  exact fun a ha => ⟨a, rfl, ha⟩

/-- The principal representative can be fixed in advance when lifting a reading
of the two quotient classes. -/
theorem reads.exists_connection {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {c : κ → OpenPartialHomeomorph S ℂ} (u : Subtype (stablePair A c H k M))
    (h : reads adjoint K L (Quot.mk _ u : stableClasses A c H k M) q) :
    ∃ a : Connection L S, Quot.mk (Gauge L S) a = q ∧ ReadsFlat A u.val H k adjoint K a :=
  ClassReading.exists_connection (show ClassReading A u.val H k adjoint K L q from h)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
