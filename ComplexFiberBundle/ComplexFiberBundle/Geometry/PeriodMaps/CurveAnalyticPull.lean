import ComplexFiberBundle.Geometry.PeriodMaps.CurveSourceAtlas
import ComplexFiberBundle.Geometry.PeriodMaps.CurveTestDolbeault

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

namespace SourceAtlas
variable [RegularSpace X] {hf family V surj dim} {m : Marking hf family V}
    {s : S} {i j : I} {hi : s ∈ (V.ch i).base.source} {hj : s ∈ (V.ch j).base.source}
    (p : SourceAtlas surj dim m s i hi) (p' : SourceAtlas surj dim m s j hj)

/-- The source isomorphisms themselves are intrinsic to the marked family. -/
theorem pic_change : p.pic = p'.pic := by
  apply Equiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (period_exact hf family surj dim s).2.2 y
  rw [p.pic_exp,p'.pic_exp]
  obtain ⟨b,hb,h⟩ := V.projectGerm_change (testMap E id s) (center E s) i j
    (srcMem s i hi) (srcMem s j hj) (testCont (g := id) (E := E) (F := E) contMDiff_id s)
    (testHol (g := id) (F := E) contMDiff_id m s i hi) (srcB m s i hi x)
  have e : b = srcB m s j hj x := by
    apply Subtype.ext
    rw [hb]
    apply Germ.coe_eq.mpr
    filter_upwards [(chart_tendsto E s).eventually (m.b_change hi hj x)] with z hz
    have q := congrArg ((V.ch j).bb ((chartAt E s).symm z)) hz
    rw [ContinuousLinearEquiv.apply_symm_apply] at q
    exact q
  rw [e] at h
  exact h

theorem dol_change : p.dol = p'.dol := by
  apply Equiv.ext
  intro y
  apply (V.productGermEquiv (testMap E id s) (center E s) j (srcMem s j hj)).injective
  obtain ⟨h₁,h₂⟩ := V.productGermEquiv_change (testMap E id s) (center E s) i
    (srcMem s i hi) j (srcMem s j hj) (p.dol y)
  rw [p.dol_pair] at h₁ h₂
  rw [p'.dol_pair]
  rw [p.pic_change p'] at h₂
  refine Prod.ext (Subtype.ext ?_) h₂
  rw [h₁]
  apply Germ.coe_eq.mpr
  filter_upwards [(chart_tendsto E s).eventually (m.a_change hi hj y.1)] with z hz
  have q := congrArg ((V.ch j).ff ((chartAt E s).symm z)) hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at q
  exact q

end SourceAtlas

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

variable [RegularSpace X] [RegularSpace Y]
open ScalarHiggs

def pullHiggsGerm (u : HiggsGerm hf family (g t)) : HiggsGerm hh family' t :=
  (kernelGermLinear q (productsOfCurve family) (productsOfCurve family') hg hf hh he t u.1,
    pullPicGerm D family Z family' q he t u.2)

omit [T2Space X] [T2Space Y] in
theorem pullHiggsGerm_value (W : Opens S) (a : HiggsSections hf family surj dim W)
    (ht : g t ∈ W) :
    higgsValue hh family' surj' dim'
      (pullHiggs hf family surj dim q hh he hg family' surj' dim' W a) ⟨t,ht⟩ =
    pullHiggsGerm q hh he hg family' t (higgsValue hf family surj dim a ⟨g t,ht⟩) := by
  unfold higgsValue
  rw [decompose_pull]
  exact Prod.ext (pullPeriods_apply hf family surj dim q hh he hg family' surj' dim' W
    (decompose hf family surj dim W a).1 ⟨t,ht⟩) rfl

abbrev orbitPull :=
  V.pullOrbit (testMap E id (g t)) (center E (g t)) (testMap F g t) (center F t)
    (baseMap E F g t) (baseMap_center E F g t) (baseMap_hol hg t) (baseMap_comm hg t)

abbrev productPull :=
  V.pullProduct (testMap E id (g t)) (center E (g t)) (testMap F g t) (center F t)
    (baseMap E F g t) (baseMap_center E F g t) (baseMap_hol hg t) (baseMap_comm hg t)

namespace TestFrame

variable {surj dim q hh he hg family' surj' dim' m t i hi}
  (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi)
  (p : SourceAtlas surj dim m (g t) i hi)

theorem pic_pull (a : PicGerm D family (g t)) :
    r.picAtlas (pullPicGerm D family Z family' q he t a) =
      orbitPull (V := V) hg t (p.pic a) := by
  obtain ⟨x,rfl⟩ := (period_exact hf family surj dim (g t)).2.2 a
  rw [← Torus.pullBGerm_exp hf family surj dim q hh he hg family' surj' dim' t x,
    picAtlas_exp,p.pic_exp]
  unfold orbitPull srcProject project
  have e : r.linearB (Torus.pullBGerm hf family surj dim q hh he hg family' surj' dim' t x) =
      chartVector F t (fun j => pullStalk E F g hg t (m.b i (g t) hi x j)) := by
    change chartVector F t (r.b _) = _
    rw [r.b_pull]
  rw [e,← vector_change hg t]
  exact (V.projectGerm_pull (testMap E id (g t)) (center E (g t))
    (testMap F g t) (center F t) (baseMap E F g t) (baseMap_center E F g t)
    (baseMap_hol hg t) (baseMap_comm hg t) i (srcMem (g t) i hi) (testMem t i hi F)
    (testCont (g := id) (E := E) (F := E) contMDiff_id (g t))
    (testHol (g := id) (F := E) contMDiff_id m (g t) i hi)
    (srcB m (g t) i hi x)).symm

theorem dol_pull (u : HiggsGerm hf family (g t)) :
    r.dolAtlas (pullHiggsGerm q hh he hg family' t u) =
      productPull (V := V) hg t (p.dol u) := by
  apply (V.productGermEquiv (testMap F g t) (center F t) i (testMem t i hi F)).injective
  rw [dolAtlas_components,productPull,V.productGermEquiv_pull _ _ _ _ _ _ _ _ _
    (srcMem (g t) i hi) (testMem t i hi F),p.dol_pair]
  refine Prod.ext ?_ (r.pic_pull p u.2)
  change chartVector F t (r.a (kernelGermLinear _ _ _ _ _ _ _ _ _)) = _
  rw [r.a_pull,srcF,vector_change]

end TestFrame

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
