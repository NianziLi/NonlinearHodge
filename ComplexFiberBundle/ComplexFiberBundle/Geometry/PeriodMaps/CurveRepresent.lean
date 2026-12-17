import ComplexFiberBundle.Geometry.PeriodMaps.CurveGauge
/-!
Every multiplicative degree-zero t-connection has a local coordinate in
the Rees chart. Changing logarithms of the actual transition functions
amounts exactly to the displayed period translation.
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

open ScalarHiggs

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
private theorem hol_entries {n : ℕ} {r : S} (u : Fin n → AnalyticStalk E r) :
    ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Fin n → ℂ) (entries u) y := by
  filter_upwards [Filter.eventually_all.mpr (entries_hol u)] with y hy
  exact mdifferentiableAt_pi_space.mpr fun j => (hy j).mdifferentiableAt (by simp)

theorem Marking.rees_hol (a : Logarithms hf W) (c : BasicCocycle hf W) :
    ∀ᶠ y in 𝓝 s.val, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Pair k) (m.rees i s hs surj dim a c) y := by
  let L := TConnection.flatClass hf family c
  let b := bOfCocycle hf family surj dim a
  have hL : ∀ᶠ y in 𝓝 s.val,
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.H k) (m.flatCoord i s hs L) y :=
    hol_entries _
  have hb : ∀ᶠ y in 𝓝 s.val,
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) (m.lineCoord i s hs b) y :=
    hol_entries _
  filter_upwards [(V.ch i).base.open_source.eventually_mem hs,hL,hb] with y hy hyL hyb
  let d := V.ch i
  let F := fun v : E × PeriodCharts.H k => -((d.loc v.1).r v.2)
  let z := (d.base y, m.flatCoord i s hs L y)
  have hI : DifferentiableAt ℂ (fun v : E × PeriodCharts.H k => v) z := differentiableAt_id
  have hF : DifferentiableAt ℂ F z :=
    (((d.rhol _ (d.base.map_source hy)).comp z hI.fst).clm_apply
      hI.snd).neg
  have hY := (m.baseHol i y hy).mdifferentiableAt (by simp)
  exact ((mdifferentiableAt_iff_differentiableAt.mpr hF).comp y
    (hY.prodMk_space hyL)).prodMk_space hyb

variable {a' : Logarithms hf W} {c' : BasicCocycle hf W}
    {Ω : Opens S} {ι : W ≤ Ω} {L : Line hf Ω} {β : UnitForms hf L}

theorem Marking.independent (ht : Parameter E W t)
    (e : LineConnection hf t L β) (R : RefinedLog hf ι L a) (R' : RefinedLog hf ι L a')
    (P : Resolves hf t a (refinedForms hf R β) c)
    (Q : Resolves hf t a' (refinedForms hf R' β) c') :
    ∃ N : ZVec k, ∀ᶠ y in 𝓝 s.val,
      signed (m.rees i s hs surj dim a' c' y) =
        signed (m.rees i s hs surj dim a c y) +
          translation ((V.ch i).loc ((V.ch i).base y)) (t y) N := by
  obtain ⟨n,A,δ,h,⟨G⟩,⟨H⟩⟩ := log_ambiguity hf R R' e
  obtain ⟨d,⟨T⟩⟩ := resolve hf surj dim ht h
  have e₁ := compatible_plus hf (refined_compatible hf R e) n
  have e₂ := refined_compatible hf R' e
  let P₁ := resolves_plus hf ht P n
  have ha := (gauge_logarithms hf G).trans (gauge_logarithms hf H).symm
  have hc := (gauge_invariant hf surj dim ht e₁ G P₁ T).trans
    (gauge_invariant hf surj dim ht e₂ H Q T).symm
  have hl : lineClass hf (logPlus hf a n) = lineClass hf a' := by
    rw [lineClass,lineClass,ha]
  have hx := flatClass_eq hf family hc
  have he := (m.gauge_iff i s hs surj dim ht e₁ e₂ P₁ Q).mpr
    ((local_gauge_iff hf family surj dim ht e₁ e₂ P₁ Q s).mp
      ⟨congrArg (fun z : oxModule D E hf W => z.val s) hl,
       congrArg (fun z : flatModule E family W => z.val s) hx⟩)
  refine ⟨m.z i s.val hs ((integerClass hf family n).val s),?_⟩
  filter_upwards [he,m.rees_translation i s hs surj dim ht a c n] with y hy htr
  exact (congrArg signed hy.symm).trans htr

variable [RegularSpace X]

theorem Marking.connection_chart (ht : Parameter E W t) (L : Line hf W)
    (h : DegreeZero hf L) (β : UnitForms hf L) (e : LineConnection hf t L β) :
    ∃ (U : Opens S) (hu : s.val ∈ U) (j : U ≤ W)
      (a : Logarithms hf U) (R : RefinedLog hf j L a) (c : BasicCocycle hf U),
      TConnection.Compatible hf t a (refinedForms hf R β) ∧
      Nonempty (Resolves hf t a (refinedForms hf R β) c) ∧
      ∀ᶠ y in 𝓝 s.val, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Pair k)
        (m.rees i ⟨s.val,hu⟩ hs surj dim a c) y := by
  obtain ⟨U,hu,j,a,R,hR⟩ := local_logarithms hf family L h β e s
  have hu' : Parameter E U t := fun _ hy => ht _ (j hy)
  obtain ⟨c,hc⟩ := resolve hf surj dim hu' hR
  exact ⟨U,hu,j,a,R,c,hR,hc,m.rees_hol i ⟨s.val,hu⟩ hs surj dim a c⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
