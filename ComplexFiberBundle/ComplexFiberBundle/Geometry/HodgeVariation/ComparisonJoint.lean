import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonUniversal

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace Universal

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ η Δ B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)


theorem saturated_analytic (hr' : ParamStable plots) {P : Parameter} (hP : IsOpen P.region)
    (B : GeometricChart plots) (x : B.D.Pts) {r : P.Pts → D}
    (hr : Saturated plots P r) (t : P.Pts) (ht : B.c x = r t) :
    ∃ g : Coord P.dim → Coord B.D.dim, g t.val = x.val ∧
      ContDiffAt ℝ ω g t.val ∧
      ∀ᶠ w in 𝓝 t.val, ∃ (p : P.Pts) (a : B.D.Pts),
        p.val = w ∧ a.val = g w ∧ B.c a = r p := by
  have hW := saturated_preimage_open B.open_range hr
  let W := r ⁻¹' range B.c
  let D := paramPart P W hW
  let u : D.Pts := ⟨t.val,t,⟨x,ht⟩,rfl⟩
  have hD : IsOpen D.region := hP.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  obtain ⟨a,ha,he⟩ := B.inverse_on_plot hr' hr
  obtain ⟨g,hg,eh⟩ := ha.2 u
  have h₀ : a u = x := B.inj ((he u).trans ht.symm)
  refine ⟨g,eh.self_of_nhds.trans (congrArg Subtype.val h₀),?_,?_⟩
  · obtain ⟨Z,hZ,ho,hm⟩ := _root_.mem_nhds_iff.mp hg
    have hv := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
      ho (show DifferentiableOn ℂ g Z from fun z hz => (hZ hz).differentiableWithinAt)
    exact (hv u.val hm).contDiffAt.restrict_scalars ℝ
  · have hh := hD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds eh
    filter_upwards [hh] with w hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact ⟨pin P W hW z,a z,rfl,hz.symm,he z⟩



variable (M : ComplexBase ↥N.domain) (T : ComplexBase B)

abbrev sourcePlots := Marked.totalPlots (familyAtlas N J φ α) (familyCharts N c φ α) K k M

theorem total_stable : ParamStable (Marked.totalPlots J c K k T) := by
  apply sumPlots.stable
  intro a P Q b i hb hi
  exact Descent.stable (families (ℂ × Z) (J a) c K k T) P Q
    (fun t => inclusion (ℂ × Z) (J a) c K k (b t)) i hb hi

/-- Pass the transported comparison from classifying families through
the geometric quotient. No lifting of the test chart is required. -/
theorem toJoint_analytic (hφ : ComplexBase.Hol M T φ)
    (C : GeometricChart (sourcePlots N J c K k φ α M))
    (U : GeometricChart (Marked.totalPlots J c K k T))
    (x : C.D.Pts) (u : U.D.Pts) (hu : U.c u = toJoint N J c K k φ α (C.c x)) :
    ∃ g : Coord C.D.dim → Coord U.D.dim, g x.val = u.val ∧
      ContDiffAt ℝ ω g x.val ∧
      ∀ᶠ w in 𝓝 x.val, ∃ (p : C.D.Pts) (a : U.D.Pts),
        p.val = w ∧ a.val = g w ∧ U.c a = toJoint N J c K k φ α (C.c p) := by
  have h : QuotientHol (sourcePlots N J c K k φ α M) (Marked.totalPlots J c K k T)
      (toJoint N J c K k φ α) :=
    quotientHol_of_families _ (Marked.all_types J c K k
      (Y := fun u : ↥N.domain => CurveFiber f u.val) α hφ).1
  exact saturated_analytic (total_stable J c K k T) C.openD U u
    (h.2.2 C.D C.c C.saturated) x hu

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
