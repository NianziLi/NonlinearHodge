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

section Change
variable {S E T F : Type} [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S] [TopologicalSpace T]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
    {g : T → S} (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : T)

abbrev baseMap (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T] (g : T → S) (t : T) :=
  (chartAt E (g t)) ∘ testMap F g t

omit [IsManifold 𝓘(ℂ,E) 1 S] [IsManifold 𝓘(ℂ,F) 1 T] in
theorem baseMap_center (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T] (g : T → S) (t : T) :
    baseMap E F g t (center F t) = center E (g t) :=
  congrArg (chartAt E (g t)) (testMap_center F g t)

include hg in
theorem baseMap_hol : ∀ᶠ u in 𝓝 (center F t), DifferentiableAt ℂ (baseMap E F g t) u := by
  let c := chartAt F t
  let d := chartAt E (g t)
  have h : ∀ᶠ y in 𝓝 t, g y ∈ d.source :=
    (hg t).continuousAt.eventually_mem (d.open_source.mem_nhds (mem_chart_source E (g t)))
  filter_upwards [(chart_tendsto F t).eventually h,
      c.open_target.eventually_mem (c.map_source (mem_chart_source F t))] with u hu hu'
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((mdifferentiable_chart (I := 𝓘(ℂ,E)) (g t)).mdifferentiableAt hu).comp u
      (((hg (c.symm u)).mdifferentiableAt (by simp)).comp u
        ((mdifferentiable_chart (I := 𝓘(ℂ,F)) t).mdifferentiableAt_symm hu')))

omit [IsManifold 𝓘(ℂ,E) 1 S] [IsManifold 𝓘(ℂ,F) 1 T] in
include hg in
theorem baseMap_comm : ∀ᶠ u in 𝓝 (center F t),
    testMap F g t u = testMap E id (g t) (baseMap E F g t u) := by
  let d := chartAt E (g t)
  have h : ∀ᶠ y in 𝓝 t, g y ∈ d.source :=
    (hg t).continuousAt.eventually_mem (d.open_source.mem_nhds (mem_chart_source E (g t)))
  exact ((chart_tendsto F t).eventually h).mono fun _ hu => (d.left_inv hu).symm

theorem vector_change {k : ℕ} (x : Fin k → AnalyticStalk E (g t)) :
    Variation.pullVector (center E (g t)) (center F t) (baseMap E F g t)
      (baseMap_center E F g t) (baseMap_hol hg t) (chartVector E (g t) x) =
      chartVector F t (fun j => pullStalk E F g hg t (x j)) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [baseMap_comm hg t,
    (chart_tendsto F t).eventually (entries_pull hg t x)] with u hu h
  exact (congrArg (entries x) hu.symm).trans h.symm
end Change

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


theorem matchSurjections {A B C : Type} {p : A → B} {q : A → C}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : B ≃ C, ∀ x, e (p x) = q x := by
  let j : B → C := fun b => q (Function.surjInv hp b)
  have hj (x : A) : j (p x) = q x := (he _ x).mp (Function.surjInv_eq hp _)
  have hb : Function.Bijective j := by
    constructor
    · intro u v
      obtain ⟨x,rfl⟩ := hp u
      obtain ⟨y,rfl⟩ := hp v
      rw [hj,hj]
      exact (he x y).mpr
    · intro z
      obtain ⟨x,rfl⟩ := hq z
      exact ⟨p x,hj x⟩
  exact ⟨Equiv.ofBijective j hb,hj⟩

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {k : ℕ} [TopologicalSpace (Point S k)] (V : Variation S E I k)
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable {hf family V} (m : Marking hf family V)
    (s : S) (i : I) (hi : s ∈ (V.ch i).base.source)

abbrev srcMem : testMap E id s (center E s) ∈ (V.ch i).base.source :=
  testMem (g := id) s i hi E

def srcB (x : fiberQuotient hf family s) :=
  chartVector E s (m.b i s hi x)

def srcF (u : ↥(hodgeKernel E D hf (productsOfCurve family) s)) :=
  chartVector E s (m.a i s hi u)

def srcProject (x : fiberQuotient hf family s) :=
  project (g := id) (F := E) contMDiff_id m s i hi (srcB m s i hi x)

variable [RegularSpace X]
structure SourceAtlas where
  pic : PicGerm D family s ≃ V.OrbitGerm (testMap E id s) (center E s)
  dol : HiggsGerm hf family s ≃ V.ProductGerm (testMap E id s) (center E s)
  pic_exp : ∀ x, pic (Exp hf family surj dim s x) = srcProject m s i hi x
  dol_pair : ∀ u, V.productGermEquiv (testMap E id s) (center E s) i (srcMem s i hi) (dol u) =
    (srcF m s i hi u.1,pic u.2)

theorem sourceAtlas_exists : Nonempty (SourceAtlas surj dim m s i hi) := by
  let B := (m.b i s hi).toAddEquiv.trans (chartEquiv E s k)
  let A := (m.a i s hi).toAddEquiv.trans (chartEquiv E s k)
  have hq : Function.Surjective (srcProject m s i hi) :=
    (V.projectGerm_surjective (testMap E id s) (center E s) i (srcMem s i hi)
      (testCont (g := id) (E := E) (F := E) contMDiff_id s)
      (testHol (g := id) (F := E) contMDiff_id m s i hi)).comp B.surjective
  have hp (n : lattice (productsOfCurve family) s) :
      (B (latticeProjection hf family s n)).val = Germ.ofFun
        (fun u => ((V.ch i).loc ((V.ch i).base (testMap E id s u))).p
          (integerIn k (m.z i s hi n))) :=
    Germ.coe_eq.mpr ((chart_tendsto E s).eventually (m.period_eq i s hi n))
  have he (x y : fiberQuotient hf family s) :
      Exp hf family surj dim s x = Exp hf family surj dim s y ↔
      srcProject m s i hi x = srcProject m s i hi y := by
    rw [← Torus.toPicGerm_orbit,← Torus.toPicGerm_orbit,
      Equiv.apply_eq_iff_eq,Torus.orbit_eq]
    unfold srcProject project
    rw [Variation.projectGerm_eq_iff]
    constructor
    · rintro ⟨n,rfl⟩
      refine ⟨m.z i s hi n,?_⟩
      rw [← hp n]
      change (B (x + _)).val - (B x).val = _
      rw [map_add]
      exact add_sub_cancel_left (B x).val _
    · rintro ⟨u,hu⟩
      obtain ⟨n,rfl⟩ := (m.z i s hi).surjective u
      have e : B (y - x) = B (latticeProjection hf family s n) := by
        rw [map_sub]
        exact Subtype.ext (hu.trans (hp n).symm)
      exact ⟨n,by rw [add_comm]; exact sub_eq_iff_eq_add.mp (B.injective e)⟩
  obtain ⟨p,hp⟩ := matchSurjections (period_exact hf family surj dim s).2.2 hq he
  refine ⟨⟨p,(Equiv.prodCongr A.toEquiv p).trans
    (V.productGermEquiv (testMap E id s) (center E s) i (srcMem s i hi)).symm,hp,?_⟩⟩
  intro u
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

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

namespace SourceAtlas
variable [RegularSpace X] {hf family V surj dim} {m : Marking hf family V}
  {s : S} {i : I} {hi : s ∈ (V.ch i).base.source}
  (p : SourceAtlas surj dim m s i hi)
  (u : ↥(hodgeKernel E D hf (productsOfCurve family) s))
  (x : fiberQuotient hf family s)

/-- Evaluating a moduli germ in the product atlas uses the actual F and B
coordinates, with the latter taken before the exponential. -/
theorem dol_value :
    (p.dol (u,Exp hf family surj dim s x)).val.value =
      V.fromCoordinate i (entries (m.a i s hi u) s)
        (orbitMap V.fiber ((V.ch i).coord.symm
          ((V.ch i).base s,entries (m.b i s hi x) s))) := by
  let g := testMap E id s
  let t := center E s
  let y := (u,Exp hf family surj dim s x)
  have e := congrArg (V.productGermEquiv g t i (srcMem s i hi)).symm (p.dol_pair y)
  rw [Equiv.symm_apply_apply] at e
  change (p.dol y).val.value = _
  rw [e,V.productGermEquiv_symm]
  change (Germ.map₂ (V.fromCoordinate i) (srcF m s i hi u).val
    (p.pic (Exp hf family surj dim s x)).val).value = _
  rw [p.pic_exp]
  let f := fun z => V.fromCoordinate i (entries (m.a i s hi u) ((chartAt E s).symm z))
    (orbitMap V.fiber ((V.ch i).coord.symm
      ((V.ch i).base ((chartAt E s).symm z),entries (m.b i s hi x) ((chartAt E s).symm z))))
  change (Germ.ofFun (l := 𝓝 t) f).value = _
  rw [Germ.value_ofFun]
  unfold f t center
  rw [(chartAt E s).left_inv (mem_chart_source E s)]

theorem dol_sheet :
    ∃ ℓ : V.Sheet, ℓ.id = i ∧
      (p.dol (u,Exp hf family surj dim s x)).val.value ∈ (V.productAtlas.chart ℓ).source ∧
      V.productAtlas.chart ℓ (p.dol (u,Exp hf family surj dim s x)).val.value =
        (((V.ch i).base s,entries (m.b i s hi x) s),entries (m.a i s hi u) s) := by
  let b := ((V.ch i).base s,entries (m.b i s hi x) s)
  have h : b ∈ (V.ch i).coord.target :=
    ((V.ch i).target_iff _).mpr ((V.ch i).base.map_source hi)
  obtain ⟨e,he,hm,eq,_⟩ := V.chart_at_lift i ((V.ch i).coord.symm b)
    ((V.ch i).coord.map_target h)
  rw [p.dol_value u x]
  refine ⟨⟨i,e,he⟩,rfl,hm,Prod.ext (eq.trans ((V.ch i).coord.right_inv h)) ?_⟩
  exact V.fCoordinate_from i _ _

end SourceAtlas

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
