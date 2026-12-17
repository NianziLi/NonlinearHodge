import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionLocalGauge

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

variable {t : S → ℂ} {a a' : Logarithms hf V} {α : LocalForms hf a}
    {α' : LocalForms hf a'} {c c' : BasicCocycle hf V}

variable (family : SmoothProjectiveCurves f)
variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


include surj dim in
/-- For a chosen additive logarithm, the two cohomology coordinates
classify t-connections up to local changes of logarithmic frame. -/
theorem local_gauge_iff (ht : Parameter E V t)
    (e : Compatible hf t a α) (e' : Compatible hf t a' α')
    (P : Resolves hf t a α c) (Q : Resolves hf t a' α' c') (s : V) :
    ((lineClass hf a).val s = (lineClass hf a').val s ∧
      (flatClass hf family c).val s = (flatClass hf family c').val s) ↔
    ∃ U : Opens S, s.val ∈ U ∧ ∃ i : U ≤ V,
      GaugeRelated hf t (logRes hf i a) (formsRes hf i a α)
        (logRes hf i a') (formsRes hf i a' α') := by
  constructor
  · rintro ⟨ha,hc⟩
    exact local_gauge_unique hf family surj dim ht e P Q s ha hc
  rintro ⟨U,hu,i,A,β,h,⟨G⟩,⟨G'⟩⟩
  have ht' : Parameter E U t := fun _ h => ht _ (i h)
  obtain ⟨d,⟨R⟩⟩ := resolve hf surj dim ht' h
  have ha : Cech.cl (logRes hf i a) = Cech.cl (logRes hf i a') :=
    (gauge_logarithms hf G).trans (gauge_logarithms hf G').symm
  have hc : Cech.cl (flatRes hf i c) = Cech.cl (flatRes hf i c') :=
    (gauge_invariant hf surj dim ht' (compatible_res hf i e) G (resolves_res hf i P) R).trans
      (gauge_invariant hf surj dim ht' (compatible_res hf i e') G' (resolves_res hf i Q) R).symm
  have hl : lineClass hf (logRes hf i a) = lineClass hf (logRes hf i a') := by
    rw [lineClass,lineClass,ha]
  have hx := flatClass_eq hf family hc
  rw [lineClass_res,lineClass_res] at hl
  rw [flatClass_res,flatClass_res] at hx
  exact ⟨congrArg (fun l : oxModule D E hf U => l.val ⟨s.val,hu⟩) hl,
    congrArg (fun l : flatModule E family U => l.val ⟨s.val,hu⟩) hx⟩

/-- The equation of the Rees module characterizes exactly the pairs
realized locally by holomorphic t-connections with additive logarithms. -/
theorem local_image_iff (ht : Parameter E V t) (x : flatModule E family V)
    (b : oxModule D E hf V) (s : V) :
    (hodgeLinear D E family hf V x).val s =
      (⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • b.val s ↔
    ∃ U : Opens S, s.val ∈ U ∧ ∃ (i : U ≤ V) (c : BasicCocycle hf U)
      (a : Logarithms hf U) (α : LocalForms hf a), Compatible hf t a α ∧
      Nonempty (Resolves hf t a α c) ∧
      flatClass hf family c = cutFlat family i x ∧ lineClass hf a = cutLine hf i b := by
  constructor
  · exact local_realize hf family ht x b s
  rintro ⟨U,hu,i,c,a,α,_,⟨P⟩,hx,hb⟩
  have ht' : Parameter E U t := fun _ h => ht _ (i h)
  have k := image_flatClass hf family ht' P ⟨s.val,hu⟩
  rw [hx,hb] at k
  exact k

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
