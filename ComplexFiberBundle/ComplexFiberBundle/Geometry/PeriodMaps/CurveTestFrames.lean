import ComplexFiberBundle.Geometry.PeriodMaps.CurveHodgeMarking
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodAnalyticTestGerms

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

section ScalarExtension
variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]
    {n : ℕ}

def mapVec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ) :
    (Fin n → A) →ₛₗ[algebraMap A B] (Fin n → B) where
  toFun x j := algebraMap A B (x j)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

theorem sum_basisVec (A : Type) [CommRing A] (n : ℕ) (x : Fin n → A) :
    ∑ i, x i • (Pi.basisFun A (Fin n) i) = x := by
  funext j
  simp [Pi.basisFun_apply,Pi.single_apply,smul_eq_mul]

theorem bij_basisVec (A : Type) [CommRing A] (n : ℕ) :
    Function.Bijective (fun x : Fin n → A => ∑ i, x i • (Pi.basisFun A (Fin n) i)) := by
  rw [show (fun x : Fin n → A => ∑ i, x i • (Pi.basisFun A (Fin n) i)) = id from
    funext (sum_basisVec A n)]
  exact Function.bijective_id

theorem bij_mapVec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ) :
    Function.Bijective (fun x : Fin n → B =>
      ∑ i, x i • mapVec A B n (Pi.basisFun A (Fin n) i)) := by
  have h (i : Fin n) : mapVec A B n (Pi.basisFun A (Fin n) i) = Pi.basisFun B (Fin n) i := by
    funext j
    by_cases h : j = i <;> simp [mapVec,Pi.basisFun_apply,h]
  simp only [h]
  exact bij_basisVec B n

/-- Change of scalars of a free coordinate frame with its coordinate formula. -/
def scalarFrame (B : Type) [CommRing B] [Algebra A B]
    (e : M ≃ₗ[A] (Fin n → A)) : B ⊗[A] M ≃ₗ[B] (Fin n → B) :=
  (e.baseChange A B _ _).trans (frameBaseChange (mapVec A B n)
    (Pi.basisFun A (Fin n)) (bij_basisVec A n) (bij_mapVec A B n))

theorem scalarFrame_one (e : M ≃ₗ[A] (Fin n → A)) (x : M) :
    scalarFrame B e (1 ⊗ₜ[A] x) = mapVec A B n (e x) := by
  change frameBaseChange _ _ _ _ ((1 : B) ⊗ₜ[A] e x) = _
  rw [frameBaseChange_tmul,one_smul]
end ScalarExtension

section ChartGerms
variable {T F : Type} [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [ChartedSpace F T] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) 1 T] {k : ℕ}

/-- Use a chart on an arbitrary test manifold. The maps in a chart only
have to be holomorphic near its center, including for non-entire tests. -/
abbrev center (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F T] (t : T) := chartAt F t t

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) 1 T] in
theorem chart_tendsto (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F T] (t : T) : Tendsto (chartAt F t).symm (𝓝 (center F t)) (𝓝 t) := by
  let c := chartAt F t
  have hm : t ∈ c.source := mem_chart_source F t
  simpa only [c.left_inv hm] using (c.continuousAt_symm (c.map_source hm)).tendsto

omit [FiniteDimensional ℂ F] in
theorem in_chart {t : T} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : T → E}
    (hv : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ v z) :
    ∀ᶠ u in 𝓝 (center F t), DifferentiableAt ℂ (v ∘ (chartAt F t).symm) u := by
  let c := chartAt F t
  filter_upwards [(chart_tendsto F t).eventually hv,
    c.open_target.eventually_mem (c.map_source (mem_chart_source F t))] with u hu hu'
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((hu.mdifferentiableAt (by simp)).comp u
      ((mdifferentiable_chart (I := 𝓘(ℂ,F)) t).mdifferentiableAt_symm hu'))

omit [FiniteDimensional ℂ F] in
def chartVector (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T] (t : T) :
    (Fin k → AnalyticStalk F t) →+ ↥(vectorGerms (center F t) (PeriodCharts.D k)) where
  toFun x := ⟨Germ.ofFun (entries x ∘ (chartAt F t).symm),
    entries x ∘ (chartAt F t).symm, rfl, by
      have h := Filter.eventually_all.mpr (fun j => in_chart (entries_hol x j))
      exact h.mono fun _ hu => differentiableAt_pi.mpr hu⟩
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    have h : ∀ᶠ z in 𝓝 t, ∀ j, entries (0 : Fin k → AnalyticStalk F t) z j = 0 :=
      Filter.eventually_all.mpr (fun j => Germ.coe_eq.mp (entries_eq _ j))
    exact ((chart_tendsto F t).eventually h).mono fun _ hu => funext hu
  map_add' x y := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    have h : ∀ᶠ z in 𝓝 t, ∀ j, entries (x+y) z j = entries x z j + entries y z j := by
      apply Filter.eventually_all.mpr
      intro j
      apply Germ.coe_eq.mp
      exact (entries_eq (x+y) j).trans (congrArg₂ (· + ·) (entries_eq x j) (entries_eq y j)).symm
    exact ((chart_tendsto F t).eventually h).mono fun _ hu => funext hu

theorem chartVector_bijective (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F T] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) 1 T] (t : T) (k : ℕ) :
    Function.Bijective (chartVector (k := k) F t) := by
  let c := chartAt F t
  have hm : t ∈ c.source := mem_chart_source F t
  constructor
  · intro x y h
    have e : ∀ᶠ z in 𝓝 (center F t), entries x (c.symm z) = entries y (c.symm z) :=
      Germ.coe_eq.mp (congrArg Subtype.val h)
    funext j
    apply Subtype.ext
    rw [← entries_eq, ← entries_eq]
    apply Germ.coe_eq.mpr
    filter_upwards [(c.continuousAt hm).eventually e,c.open_source.eventually_mem hm] with u hu hs
    rw [c.left_inv hs] at hu
    exact congrFun hu j
  · intro a
    obtain ⟨v,ev,hv⟩ := a.property
    have h (j : Fin k) : analyticGerms F t (Germ.ofFun (fun y => v (c y) j)) := by
      apply RelativeCurve.germ_of_mdiff
      filter_upwards [(c.continuousAt hm).eventually hv,c.open_source.eventually_mem hm] with y hy hs
      exact (mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_pi.mp hy j)).comp y
        ((mdifferentiable_chart (I := 𝓘(ℂ,F)) t).mdifferentiableAt hs)
    let x := fun j => (⟨_,h j⟩ : AnalyticStalk F t)
    have e : ∀ᶠ y in 𝓝 t, ∀ j, entries x y j = v (c y) j :=
      Filter.eventually_all.mpr fun j => Germ.coe_eq.mp (entries_eq x j)
    refine ⟨x,Subtype.ext ?_⟩
    rw [← ev]
    apply Germ.coe_eq.mpr
    filter_upwards [(chart_tendsto F t).eventually e,
      c.open_target.eventually_mem (c.map_source hm)] with z hz hz'
    rw [c.right_inv hz'] at hz
    exact funext hz

def chartEquiv (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F T] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) 1 T] (t : T) (k : ℕ) :
    (Fin k → AnalyticStalk F t) ≃+ ↥(vectorGerms (center F t) (PeriodCharts.D k)) :=
  AddEquiv.ofBijective (chartVector F t) (chartVector_bijective F t k)
end ChartGerms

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

abbrev testMap (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    (g : T → S) (t : T) := g ∘ (chartAt F t).symm

omit [TopologicalSpace S] in
theorem testMap_center (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    (g : T → S) (t : T) : testMap F g t (center F t) = g t :=
  congrArg g ((chartAt F t).left_inv (mem_chart_source F t))

omit [ChartedSpace E S] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
include hi in
theorem testMem (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T] :
    testMap F g t (center F t) ∈ (V.ch i).base.source := by
  rw [testMap_center]
  exact hi

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) 1 T] in
include hg in
theorem testCont : ContinuousAt (testMap F g t) (center F t) :=
  hg.continuous.continuousAt.comp
    ((chartAt F t).continuousAt_symm ((chartAt F t).map_source (mem_chart_source F t)))

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] [FiniteDimensional ℂ F] in
include m hi hg in
theorem testHol :
    ∀ᶠ u in 𝓝 (center F t), DifferentiableAt ℂ
      (fun y => (V.ch i).base (testMap F g t y)) u := by
  apply in_chart (v := (V.ch i).base ∘ g)
  filter_upwards [hg.continuous.continuousAt.eventually_mem
    ((V.ch i).base.open_source.mem_nhds hi)] with u hu
  exact (m.baseHol i (g u) hu).comp u (hg u)

def project := V.projectGerm (testMap F g t) (center F t) i (testMem t i hi F)
    (testCont hg t) (testHol hg m t i hi)

/-- Coordinates on the pulled-back Hodge filtration and quotient, in the
given marking. The period formula uses a single integral vector on a
neighborhood. All three maps are required to act on actual pulled classes. -/
structure TestFrame where
  z : lattice (productsOfCurve family') t ≃ₗ[ℤ] ZVec k
  a : ↥(hodgeKernel F Z hh (productsOfCurve family') t)
    ≃ₗ[AnalyticStalk F t] (Fin k → AnalyticStalk F t)
  b : fiberQuotient hh family' t ≃ₗ[AnalyticStalk F t] (Fin k → AnalyticStalk F t)
  z_pull : ∀ n, z (latticeGerm q (productsOfCurve family) (productsOfCurve family') t n) =
    m.z i (g t) hi n
  a_pull : ∀ x, a (kernelGermLinear q (productsOfCurve family) (productsOfCurve family')
    hg hf hh he t x) = fun j => pullStalk E F g hg t (m.a i (g t) hi x j)
  b_pull : ∀ x, b (Torus.pullBGerm hf family surj dim q hh he hg family' surj' dim' t x) =
    fun j => pullStalk E F g hg t (m.b i (g t) hi x j)

variable (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi)
include hc in
theorem testFrame_exists : Nonempty (TestFrame surj dim q hh he hg family' surj' dim' m t i hi) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  obtain ⟨A,_,_,K,_,_,_,_,hA,_,_,hK,_⟩ :=
    hodgeBundleBaseChange q hf hh he hg hc surj dim family surj' dim' family'
  obtain ⟨L,_,hL,_,_⟩ := quotient_change hf family surj dim q hh he hg family' surj' dim' hc
  refine ⟨⟨(A t).symm.trans (m.z i (g t) hi),
    (K t).symm.trans (scalarFrame (AnalyticStalk F t) (m.a i (g t) hi)),
    (L t).symm.trans (scalarFrame (AnalyticStalk F t) (m.b i (g t) hi)),?_,?_,?_⟩⟩
  · intro n
    rw [← hA, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  · intro x
    have H : K t (1 ⊗ₜ[AnalyticStalk E (g t)] x) =
        kernelGermLinear q (productsOfCurve family) (productsOfCurve family')
          hg hf hh he t x := by
      apply Subtype.ext
      rw [hK,one_smul]
      rfl
    rw [← H,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,scalarFrame_one]
    rfl
  · intro x
    have H : L t (1 ⊗ₜ[AnalyticStalk E (g t)] x) =
        Torus.pullBGerm hf family surj dim q hh he hg family' surj' dim' t x := by
      apply (quotientEquiv hh family' surj' dim' t).injective
      rw [hL,one_smul,Torus.pullBGerm,LinearEquiv.apply_symm_apply]
    rw [← H,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,scalarFrame_one]
    rfl

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
