import ComplexFiberBundle.Geometry.PeriodMaps.HodgeKernelGerms

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold TensorProduct
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

variable {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T]

variable {E F D Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
variable (q : PullSquare f h e g)
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
variable (p : Products f) (r : Products h)

abbrev structurePullReg :=
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  tensor (fun t : T => AnalyticStalk E (g t)) (OReg F) (inverse g (oxReg E D hf))

abbrev kernelPullReg :=
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  tensor (fun t : T => AnalyticStalk E (g t)) (OReg F) (inverse g (kerReg E D hf p))

theorem structureChange_realizes :
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    ∀ L : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] oxGerm E D hf (g t)
         ≃ₗ[AnalyticStalk F t] oxGerm F Z hh t,
      (∀ t b x, L t (b ⊗ₜ[AnalyticStalk E (g t)] x) = b • pullStructureGerm q hf hh he hg t x) →
      Realizes (OReg F) (structurePullReg hf hg) (oxReg F Z hh) L := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  intro L hL
  apply realize (ring_O F) (module_ox F Z hh) (good_ox F Z hh)
  apply tensor_iff (fun t : T => AnalyticStalk E (g t)) (good_O F)
    ((good_ox E D hf).inverse hg.continuous) (good_ox F Z hh)
    (fun t => (L t).toAddEquiv.toIntLinearEquiv) _
    (module_ox F Z hh).zero (module_ox F Z hh).add
  intro t a v ha hv
  change oxReg F Z hh t (fun y => L y (a y ⊗ₜ[AnalyticStalk E (g y)] v y))
  simp only [hL]
  exact (module_ox F Z hh).smul t a _ ha (pullStructureGerm_regular q hg hf hh he t v hv)

include he in
theorem kernelChange_realizes :
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    ∀ L : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] ↥(hodgeKernel E D hf p (g t))
         ≃ₗ[AnalyticStalk F t] ↥(hodgeKernel F Z hh r t),
      (∀ t b x, (L t (b ⊗ₜ[AnalyticStalk E (g t)] x)).val = b • flatGerm q p r hg t x.val) →
      Realizes (OReg F) (kernelPullReg hf hg p) (kerReg F Z hh r) L := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  intro L hL
  apply realize (ring_O F) (kerReg_module F Z hh r) (kerReg_good F Z hh r)
  apply tensor_iff (fun t : T => AnalyticStalk E (g t)) (good_O F)
    ((kerReg_good E D hf p).inverse hg.continuous) (kerReg_good F Z hh r)
    (fun t => (L t).toAddEquiv.toIntLinearEquiv) _
    (kerReg_module F Z hh r).zero (kerReg_module F Z hh r).add
  intro t a v ha hv
  change kerReg F Z hh r t (fun y => L y (a y ⊗ₜ[AnalyticStalk E (g y)] v y))
  have heq : (fun y => L y (a y ⊗ₜ[AnalyticStalk E (g y)] v y)) =
      fun y => a y • kernelGermLinear q p r hg hf hh he y (v y) :=
    funext fun y => Subtype.ext (hL y _ _)
  rw [heq]
  exact (kerReg_module F Z hh r).smul t a _ ha (kernelGerm_regular q p r hg hf hh he t v hv)

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (sf : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (df : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (pf : SmoothProjectiveCurves f)

include sf df in
/-- Choose lifts of the finite holomorphic frame to split the stalk map. -/
theorem hodgeStalk_split (s : S) :
    ∃ l : oxGerm E D hf s →ₗ[AnalyticStalk E s] holomorphic E (productsOfCurve pf) s,
      Function.RightInverse l (analyticToOxLinear E D hf (productsOfCurve pf) s) := by
  obtain ⟨surj,W,n,a,hs,hb,_⟩ := locally_split_direct_image hf pf sf df s
  let z := fun i : Fin n => codeGerm hf hs (imageCode hf (a i))
  let c := analyticToOxLinear E D hf (productsOfCurve pf) s
  choose u hu using fun i => surj (z i)
  let b := LinearEquiv.ofBijective (germFrame hf hs (fun i => imageCode hf (a i))) (hb s hs)
  let l := combineSection (R := AnalyticStalk E s) u
  refine ⟨l.comp b.symm.toLinearMap,fun y => ?_⟩
  change c (∑ i, b.symm y i • u i) = y
  rw [map_sum]
  simp only [map_smul]
  have hu' (i : Fin n) : c (u i) = z i := hu i
  simp only [hu']
  exact b.apply_symm_apply y

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
