import ComplexFiberBundle.Geometry.PeriodMaps.CurveTestFrames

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


section GermLinear
variable {T F : Type} [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [ChartedSpace F T] {t : T} {k : ℕ}
theorem entries_add (x y : Fin k → AnalyticStalk F t) :
    ∀ᶠ u in 𝓝 t, entries (x+y) u = entries x u + entries y u := by
  have h : ∀ᶠ u in 𝓝 t, ∀ j, entries (x+y) u j = entries x u j + entries y u j := by
    apply Filter.eventually_all.mpr
    intro j
    apply Germ.coe_eq.mp
    exact (entries_eq (x+y) j).trans (congrArg₂ (· + ·) (entries_eq x j) (entries_eq y j)).symm
  exact h.mono fun _ hu => funext hu

theorem entries_smul (b : AnalyticStalk F t) (x : Fin k → AnalyticStalk F t) :
    ∀ᶠ u in 𝓝 t, entries (b • x) u = Classical.choose b.property u • entries x u := by
  have h : ∀ᶠ u in 𝓝 t, ∀ j, entries (b • x) u j =
      Classical.choose b.property u * entries x u j := by
    apply Filter.eventually_all.mpr
    intro j
    apply Germ.coe_eq.mp
    exact (entries_eq (b • x) j).trans (congrArg₂ (· * ·)
      (Classical.choose_spec b.property).1 (entries_eq x j)).symm
  exact h.mono fun _ hu => funext hu

/-- A germwise frame-change identity can be checked on tensor generators.
The changes may depend on the moving point. -/
theorem change_on_generators {A M N : Type} [CommRing A] [Algebra A (AnalyticStalk F t)]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module (AnalyticStalk F t) N]
    (L : AnalyticStalk F t ⊗[A] M ≃ₗ[AnalyticStalk F t] N)
    (p q : N ≃ₗ[AnalyticStalk F t] (Fin k → AnalyticStalk F t))
    (e d : T → (PeriodCharts.D k ≃L[ℂ] PeriodCharts.D k))
    (h : ∀ x : M, ∀ᶠ u in 𝓝 t,
      e u (entries (p (L (1 ⊗ₜ[A] x))) u) = d u (entries (q (L (1 ⊗ₜ[A] x))) u)) (x : N) :
    ∀ᶠ u in 𝓝 t, e u (entries (p x) u) = d u (entries (q x) u) := by
  obtain ⟨y,rfl⟩ := L.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul b y =>
    have eq : b ⊗ₜ[A] y = b • ((1 : AnalyticStalk F t) ⊗ₜ[A] y) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [eq,map_smul,map_smul,map_smul]
    filter_upwards [entries_smul b (p (L (1 ⊗ₜ[A] y))),
      entries_smul b (q (L (1 ⊗ₜ[A] y))),h y] with u hu hv he
    rw [hu,hv,map_smul,map_smul,he]
  | add y z hy hz =>
    rw [map_add,map_add,map_add]
    filter_upwards [entries_add (p (L y)) (p (L z)),entries_add (q (L y)) (q (L z)),hy,hz]
      with u hu hv he hd
    rw [hu,hv,map_add,map_add,he,hd]
end GermLinear

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {k : ℕ} [TopologicalSpace (Point S k)] (V : Variation S E I k)

variable {hf family V} (m : Marking hf family V)
variable {s : S} {i j : I} (hi : s ∈ (V.ch i).base.source) (hj : s ∈ (V.ch j).base.source)
include m hi hj in
theorem Marking.v_change (x : holomorphic E (productsOfCurve family) s) :
    ∀ᶠ y in 𝓝 s,
      ((V.ch i).flat y).symm (entries (m.v i s hi x) y) =
      ((V.ch j).flat y).symm (entries (m.v j s hj x) y) := by
  refine change_on_generators (k := k+k) (scalarMap E (productsOfCurve family) s)
    (m.v i s hi) (m.v j s hj) (fun y => ((V.ch i).flat y).symm)
      (fun y => ((V.ch j).flat y).symm) ?_ x
  intro n
  rw [scalarMap_tmul,one_smul]
  filter_upwards [m.integral_eq i s hi n,m.integral_eq j s hj n,V.flatChange i j s hi hj]
    with y ha hb h
  rw [ha,hb]
  apply ((V.ch j).flat y).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have eq := DFunLike.congr_fun h (integerIn k (m.z i s hi n))
  change (V.ch j).flat y (((V.ch i).flat y).symm (integerIn k (m.z i s hi n))) =
    (V.ch j).flat s (((V.ch i).flat s).symm (integerIn k (m.z i s hi n))) at eq
  rw [eq,m.z_change i j s hi hj n,ContinuousLinearEquiv.apply_symm_apply]

include m hi hj in
theorem Marking.b_change (x : fiberQuotient hf family s) :
    ∀ᶠ y in 𝓝 s,
      ((V.ch i).bb y).symm (entries (m.b i s hi x) y) =
      ((V.ch j).bb y).symm (entries (m.b j s hj x) y) := by
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  filter_upwards [m.v_change hi hj u,m.p_eq i s hi u,m.p_eq j s hj u,
    (V.ch i).base.open_source.eventually_mem hi,(V.ch j).base.open_source.eventually_mem hj]
      with y h h₁ h₂ hy hy'
  let v := ((V.ch i).flat y).symm (entries (m.v i s hi u) y)
  have ei : (V.ch i).flat y v = entries (m.v i s hi u) y :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have ej : (V.ch j).flat y v = entries (m.v j s hj u) y := by
    unfold v
    rw [h,ContinuousLinearEquiv.apply_symm_apply]
  rw [h₁,h₂,← ei,← ej,(V.ch i).pchange y hy v,(V.ch j).pchange y hy' v,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

include m hi hj in
theorem Marking.a_change (x : ↥(hodgeKernel E D hf (productsOfCurve family) s)) :
    ∀ᶠ y in 𝓝 s,
      ((V.ch i).ff y).symm (entries (m.a i s hi x) y) =
      ((V.ch j).ff y).symm (entries (m.a j s hj x) y) := by
  filter_upwards [m.v_change hi hj x.val,m.j_eq i s hi x,m.j_eq j s hj x,
    (V.ch i).base.open_source.eventually_mem hi,(V.ch j).base.open_source.eventually_mem hj]
      with y h h₁ h₂ hy hy'
  have eq (r : I) (hr : y ∈ (V.ch r).base.source) (w : PeriodCharts.D k) :
      ((V.ch r).flat y).symm (((V.ch r).loc ((V.ch r).base y)).j w) =
        (V.fiber y).j (((V.ch r).ff y).symm w) := by
    apply ((V.ch r).flat y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,← (V.ch r).jchange y hr,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [h₁,h₂,eq i hy,eq j hy'] at h
  exact (show Function.LeftInverse (V.fiber y).r (V.fiber y).j from
    (V.fiber y).rj).injective h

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

omit [TopologicalSpace (Point S k)] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) 1 S] [IsManifold 𝓘(ℂ,F) 1 T] in
theorem entries_pull (x : Fin k → AnalyticStalk E (g t)) :
    ∀ᶠ y in 𝓝 t, entries (fun j => pullStalk E F g hg t (x j)) y = entries x (g y) := by
  have H (j : Fin k) : ∀ᶠ y in 𝓝 t,
      entries (fun j => pullStalk E F g hg t (x j)) y j = entries x (g y) j := by
    apply Germ.coe_eq.mp
    rw [entries_eq]
    have h := congrArg (fun z : Germ (𝓝 (g t)) ℂ =>
      z.compTendsto g (hg t).continuousAt.tendsto) (entries_eq x j)
    exact h.symm
  exact (Filter.eventually_all.mpr H).mono fun _ hu => funext hu

variable (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi)
theorem pull_period (n : lattice (productsOfCurve family) (g t)) :
    Torus.pullBGerm hf family surj dim q hh he hg family' surj' dim' t
      (latticeProjection hf family (g t) n) =
      latticeProjection hh family' t (latticeGerm q (productsOfCurve family)
        (productsOfCurve family') t n) := by
  apply (quotientEquiv hh family' surj' dim' t).injective
  rw [Torus.pullBGerm,LinearEquiv.apply_symm_apply,quotient_integral,quotient_integral]
  exact integralGerm_commutes q _ _ hg hf hh he t n

namespace TestFrame

variable {surj dim q hh he hg family' surj' dim' m t i hi}

def linearB (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi) :
    fiberQuotient hh family' t ≃+ ↥(vectorGerms (center F t) (PeriodCharts.D k)) :=
  r.b.toAddEquiv.trans (chartEquiv F t k)

def linearF (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi) :
    ↥(hodgeKernel F Z hh (productsOfCurve family') t) ≃+
      ↥(vectorGerms (center F t) (PeriodCharts.D k)) :=
  r.a.toAddEquiv.trans (chartEquiv F t k)

variable (r : TestFrame surj dim q hh he hg family' surj' dim' m t i hi)
theorem period_coordinates (n : lattice (productsOfCurve family') t) :
    (r.linearB (latticeProjection hh family' t n)).val =
      Germ.ofFun (fun u => ((V.ch i).loc ((V.ch i).base (testMap F g t u))).p
        (integerIn k (r.z n))) := by
  obtain ⟨n₀,e⟩ := (m.z i (g t) hi).surjective (r.z n)
  have H : latticeGerm q (productsOfCurve family) (productsOfCurve family') t n₀ = n :=
    r.z.injective ((r.z_pull n₀).trans e)
  rw [← H,← pull_period (hf := hf) (family := family) surj dim q hh he hg family' surj' dim' t n₀,r.z_pull]
  change Germ.ofFun (l := 𝓝 (center F t)) (entries (r.b _) ∘ (chartAt F t).symm) = _
  rw [r.b_pull]
  apply Germ.coe_eq.mpr
  have h₁ := entries_pull hg t (m.b i (g t) hi (latticeProjection hf family (g t) n₀))
  have h₂ := (hg t).continuousAt.eventually (m.period_eq i (g t) hi n₀)
  exact ((chart_tendsto F t).eventually (h₁.and h₂)).mono fun _ h => h.1.trans h.2

def torusMap (x : fiberQuotient hh family' t) :=
  project hg m t i hi (r.linearB x)

theorem torusMap_eq (x y : fiberQuotient hh family' t) :
    r.torusMap x = r.torusMap y ↔ ∃ n, y = x + latticeProjection hh family' t n := by
  unfold torusMap project
  rw [Variation.projectGerm_eq_iff]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨n,rfl⟩ := r.z.surjective u
    refine ⟨n,?_⟩
    have e : r.linearB (y - x) = r.linearB (latticeProjection hh family' t n) := by
      rw [map_sub]
      exact Subtype.ext (hu.trans (r.period_coordinates n).symm)
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (r.linearB.injective e)
  · rintro ⟨n,rfl⟩
    refine ⟨r.z n,?_⟩
    rw [← r.period_coordinates n,map_add]
    change ((r.linearB x).val + (r.linearB _).val) - (r.linearB x).val = _
    exact add_sub_cancel_left _ _

def torusEquiv : Torus.AGerm hh family' surj' dim' t ≃
    V.OrbitGerm (testMap F g t) (center F t) := by
  let L : Torus.AGerm hh family' surj' dim' t → V.OrbitGerm (testMap F g t) (center F t) :=
    Quotient.lift r.torusMap (by
      intro x y h
      exact (r.torusMap_eq x y).mpr ((Torus.orbit_eq hh family' surj' dim' t x y).mp
        (Quotient.sound h)))
  refine Equiv.ofBijective L ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact (Torus.orbit_eq hh family' surj' dim' t x y).mpr ((r.torusMap_eq x y).mp h)
  · intro z
    obtain ⟨v,hv⟩ := V.projectGerm_surjective (testMap F g t) (center F t) i
      (testMem t i hi F) (testCont hg t) (testHol hg m t i hi) z
    obtain ⟨x,rfl⟩ := r.linearB.surjective v
    exact ⟨Torus.orbit hh family' surj' dim' t x,hv⟩

theorem torusEquiv_orbit (x : fiberQuotient hh family' t) :
    r.torusEquiv (Torus.orbit hh family' surj' dim' t x) =
      project hg m t i hi (r.linearB x) := rfl

end TestFrame

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
