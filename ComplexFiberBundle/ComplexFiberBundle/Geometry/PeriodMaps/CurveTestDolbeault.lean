import ComplexFiberBundle.Geometry.PeriodMaps.CurveTestOrbits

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
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {k : ℕ} [TopologicalSpace (Point S k)] (V : Variation S E I k)
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
variable {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X}
  (q : PullSquare f h e g)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (family' : SmoothProjectiveCurves h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)
  (hc : AnalyticCartesian F D Z f h e g)
variable {hf family V} (m : Marking hf family V)
  (t : T) (i : I) (hi : g t ∈ (V.ch i).base.source)

namespace TestFrame
variable {surj dim q hh he hg family' surj' dim' m t i hi}
  (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi)
variable {j : I} {hj : g t ∈ (V.ch j).base.source}
  (r' : TestFrame surj dim q hh he hg family' surj' dim' m t j hj)

include hc r r' in
theorem b_change (x : fiberQuotient hh family' t) :
    ∀ᶠ y in 𝓝 t,
      ((V.ch i).bb (g y)).symm (entries (r.b x) y) =
      ((V.ch j).bb (g y)).symm (entries (r'.b x) y) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  obtain ⟨L,_,hL,_,_⟩ := quotient_change hf family surj dim q hh he hg family' surj' dim' hc
  refine change_on_generators (L t) r.b r'.b (fun y => ((V.ch i).bb (g y)).symm)
    (fun y => ((V.ch j).bb (g y)).symm) ?_ x
  intro u
  have H : L t (1 ⊗ₜ[AnalyticStalk E (g t)] u) =
      Torus.pullBGerm hf family surj dim q hh he hg family' surj' dim' t u := by
    apply (quotientEquiv hh family' surj' dim' t).injective
    rw [hL,one_smul,Torus.pullBGerm,LinearEquiv.apply_symm_apply]
  rw [H,r.b_pull,r'.b_pull]
  filter_upwards [entries_pull hg t (m.b i (g t) hi u),entries_pull hg t (m.b j (g t) hj u),
    (hg t).continuousAt.eventually (m.b_change hi hj u)] with y hy hy' e
  rw [hy,hy',e]

include hc r r' in
theorem a_change (x : ↥(hodgeKernel F Z hh (productsOfCurve family') t)) :
    ∀ᶠ y in 𝓝 t,
      ((V.ch i).ff (g y)).symm (entries (r.a x) y) =
      ((V.ch j).ff (g y)).symm (entries (r'.a x) y) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  obtain ⟨_,_,_,K,_,_,_,_,_,_,_,hK,_⟩ :=
    hodgeBundleBaseChange q hf hh he hg hc surj dim family surj' dim' family'
  refine change_on_generators (K t) r.a r'.a (fun y => ((V.ch i).ff (g y)).symm)
    (fun y => ((V.ch j).ff (g y)).symm) ?_ x
  intro u
  have H : K t (1 ⊗ₜ[AnalyticStalk E (g t)] u) =
      kernelGermLinear q (productsOfCurve family) (productsOfCurve family')
        hg hf hh he t u := by
    apply Subtype.ext
    rw [hK,one_smul]
    rfl
  rw [H,r.a_pull,r'.a_pull]
  filter_upwards [entries_pull hg t (m.a i (g t) hi u),entries_pull hg t (m.a j (g t) hj u),
    (hg t).continuousAt.eventually (m.a_change hi hj u)] with y hy hy' e
  rw [hy,hy',e]

include hc in
theorem torus_change : r.torusEquiv = r'.torusEquiv := by
  apply Equiv.ext
  intro a
  refine Quotient.inductionOn a ?_
  intro x
  obtain ⟨b,hb,h⟩ := V.projectGerm_change (testMap F g t) (center F t) i j
    (testMem t i hi F) (testMem t j hj F) (testCont hg t) (testHol hg m t i hi) (r.linearB x)
  have e : b = r'.linearB x := by
    apply Subtype.ext
    rw [hb]
    apply Germ.coe_eq.mpr
    filter_upwards [(chart_tendsto F t).eventually (b_change hc r r' x)] with z hz
    have q := congrArg ((V.ch j).bb (g ((chartAt F t).symm z))) hz
    rw [ContinuousLinearEquiv.apply_symm_apply] at q
    exact q
  rw [e] at h
  exact h

end TestFrame

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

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
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {k : ℕ} [TopologicalSpace (Point S k)] (V : Variation S E I k)
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
variable {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X}
  (q : PullSquare f h e g)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (family' : SmoothProjectiveCurves h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)
  (hc : AnalyticCartesian F D Z f h e g)
variable {hf family V} (m : Marking hf family V)
  (t : T) (i : I) (hi : g t ∈ (V.ch i).base.source)

variable [RegularSpace Y]
namespace TestFrame
variable {surj dim q hh he hg family' surj' dim' m t i hi}
  (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi)

/-- The logarithm of a Picard class, projected by the analytic covering.
Any two choices give the same germ by torusMap_eq. -/
def picAtlas : PicGerm Z family' t ≃ V.OrbitGerm (testMap F g t) (center F t) :=
  (Torus.toPicGerm hh family' surj' dim' t).symm.trans r.torusEquiv

theorem picAtlas_exp (x : fiberQuotient hh family' t) :
    r.picAtlas (Exp hh family' surj' dim' t x) = project hg m t i hi (r.linearB x) := by
  rw [← Torus.toPicGerm_orbit,picAtlas,Equiv.trans_apply,Equiv.symm_apply_apply,
    torusEquiv_orbit]

/-- Read the Higgs field in the F-frame and the line bundle in the torus. -/
def dolAtlas : HiggsGerm hh family' t ≃ V.ProductGerm (testMap F g t) (center F t) :=
  (Equiv.prodCongr r.linearF.toEquiv r.picAtlas).trans
    (V.productGermEquiv (testMap F g t) (center F t) i (testMem t i hi F)).symm

theorem dolAtlas_components (u : HiggsGerm hh family' t) :
    V.productGermEquiv (testMap F g t) (center F t) i (testMem t i hi F) (r.dolAtlas u) =
      (r.linearF u.1,r.picAtlas u.2) := by
  rw [dolAtlas,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

variable {j : I} {hj : g t ∈ (V.ch j).base.source}
  (r' : TestFrame surj dim q hh he hg family' surj' dim' m t j hj)
include hc in
theorem picAtlas_change : r.picAtlas = r'.picAtlas := by
  unfold picAtlas
  rw [torus_change hc r r']

include hc in
theorem dolAtlas_change : r.dolAtlas = r'.dolAtlas := by
  apply Equiv.ext
  intro u
  apply (V.productGermEquiv (testMap F g t) (center F t) j (testMem t j hj F)).injective
  obtain ⟨h₁,h₂⟩ := V.productGermEquiv_change (testMap F g t) (center F t) i
    (testMem t i hi F) j (testMem t j hj F) (r.dolAtlas u)
  rw [r.dolAtlas_components] at h₁ h₂
  rw [r'.dolAtlas_components]
  rw [picAtlas_change hc r r'] at h₂
  refine Prod.ext (Subtype.ext ?_) h₂
  rw [h₁]
  apply Germ.coe_eq.mpr
  filter_upwards [(chart_tendsto F t).eventually (a_change hc r r' u.1)] with z hz
  have q := congrArg ((V.ch j).ff (g ((chartAt F t).symm z))) hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at q
  exact q

end TestFrame

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
