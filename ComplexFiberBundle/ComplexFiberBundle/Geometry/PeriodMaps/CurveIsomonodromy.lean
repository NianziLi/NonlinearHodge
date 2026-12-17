import ComplexFiberBundle.Geometry.PeriodMaps.CurveReesCharts
import ComplexFiberBundle.Geometry.PeriodMaps.NonzeroPeriods

/-! The horizontal equation can be tested by differentiating the normalized
Čech class along an arbitrary holomorphic test through the given base point. -/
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

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {g : G → S} {y : G}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem entries_diff_along {r : S} {n : ℕ} (u : Fin n → AnalyticStalk E r)
    (hg : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,E) g y) (h : g y = r) :
    DifferentiableAt ℂ (entries u ∘ g) y := by
  apply differentiableAt_pi.mpr
  intro j
  have he : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (fun x => entries u x j) (g y) := by
    rw [h]
    exact (entries_hol u j).self_of_nhds
  exact mdifferentiableAt_iff_differentiableAt.mp ((he.mdifferentiableAt (by simp)).comp y hg)

theorem Marking.isomonodromy {r : ℂ} (hr : r ≠ 0)
    (P : Resolves hf (fun _ => r) a α c)
    (hg : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,E) g y) (h : g y = s.val) (ξ : G) (Y : Pair k) :
    let X := (V.ch i).base ∘ g
    let Z := m.rees i s hs surj dim a c ∘ g
    let v := fun x => r⁻¹ • m.flatCoord i s hs (TConnection.flatClass hf family c) (g x)
    fderiv ℂ v y (r • ξ) + decode ((V.ch i).loc (X y)) r (signed Y) = 0 ↔
      Y + r • fderiv ℂ Z y ξ = matrix (V.ch i) (X y) (Z y) (fderiv ℂ X y ξ) r := by
  intro X' Z v
  have hm : g y ∈ (V.ch i).base.source := h.symm ▸ hs
  have hx : X' y ∈ (V.ch i).base.target := (V.ch i).base.map_source hm
  have hX : DifferentiableAt ℂ X' y :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((m.baseHol i (g y) hm).mdifferentiableAt (by simp)).comp y hg)
  have hL : DifferentiableAt ℂ
      (m.flatCoord i s hs (TConnection.flatClass hf family c) ∘ g) y :=
    entries_diff_along _ hg h
  have hb : DifferentiableAt ℂ
      (m.lineCoord i s hs (bOfCocycle hf family surj dim a) ∘ g) y :=
    entries_diff_along _ hg h
  have hZ : DifferentiableAt ℂ Z y :=
    ((((V.ch i).rhol _ hx).comp y hX).clm_apply hL).neg.prodMk hb
  apply Rees.isomonodromy _ hx hX hZ hr
  have hl : Tendsto g (𝓝 y) (𝓝 s.val) := h ▸ hg.continuousAt.tendsto
  filter_upwards [hl (m.punctured i s hs surj dim (parameter_const E W r) P)]
    with u hu using (hu hr).symm

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-! The marked vector of a Čech class determines its actual singular period
by linear extension of the integral lattice comparison. -/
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

open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod

variable (r : S) (hr : r ∈ (V.ch i).base.source)

def Marking.column (j : Fin (k+k)) : lattice (productsOfCurve family) r :=
  (m.z i r hr).symm (intAxis k j)

theorem Marking.axis (j l : Fin (k+k)) :
    m.v i r hr (coefficient E (productsOfCurve family) r (m.column i r hr j)) l =
      if j = l then 1 else 0 := by
  apply Subtype.ext
  rw [← entries_eq]
  have h := m.integral_eq i r hr (m.column i r hr j)
  have hcol : m.z i r hr (m.column i r hr j) = intAxis k j :=
    (m.z i r hr).apply_symm_apply _
  split <;> rename_i e
  · apply Germ.coe_eq.mpr
    filter_upwards [h] with y hy
    rw [hy,hcol]
    change ((intAxis k j l : ℤ) : ℝ) = (1 : ℂ)
    simp [intAxis,e]
  · apply Germ.coe_eq.mpr
    filter_upwards [h] with y hy
    rw [hy,hcol]
    change ((intAxis k j l : ℤ) : ℝ) = (0 : ℂ)
    simp [intAxis,e]

theorem Marking.expand (v : holomorphic E (productsOfCurve family) r) :
    (∑ j : Fin (k+k), (m.v i r hr v j) •
      coefficient E (productsOfCurve family) r (m.column i r hr j)) = v := by
  apply (m.v i r hr).injective
  rw [map_sum]
  funext l
  rw [Finset.sum_apply,Finset.sum_eq_single l]
  · rw [map_smul,Pi.smul_apply,m.axis,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro j _ hj
    rw [map_smul,Pi.smul_apply,m.axis,ite_eq_right hj,smul_zero]
  · simp

def Marking.singular : PeriodCharts.H k →ₗ[ℂ] Periods (CurveFiber f r) where
  toFun z := ∑ j : Fin (k+k), z j • integral
    (evaluateStalk (productsOfCurve family) r (m.column i r hr j))
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,smul_smul]

theorem Marking.singular_value (v : holomorphic E (productsOfCurve family) r) :
    m.singular i r hr (entries (m.v i r hr v) r) =
      complexEval _ (specialization E (productsOfCurve family) r v) := by
  let p := productsOfCurve family
  have h := congrArg (fun w => complexEval _ (specialization E p r w)) (m.expand i r hr v)
  rw [← h,map_sum,map_sum]
  change (∑ j : Fin (k+k), entries (m.v i r hr v) r j • integral
    (evaluateStalk (productsOfCurve family) r (m.column i r hr j))) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ,map_smul,specialize_integral]
  rw [analyticValue_rep (entries_eq (m.v i r hr v) j).symm]

theorem Marking.singular_integral (n : lattice (productsOfCurve family) r) :
    m.singular i r hr (integerIn k (m.z i r hr n)) =
      integral (evaluateStalk (productsOfCurve family) r n) := by
  rw [← (m.integral_eq i r hr n).self_of_nhds,m.singular_value,specialize_integral]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-! Logarithmic de Rham comparison without replacing monodromy by a
coordinate definition. The flat line is the one obtained in the actual
horizontal frames of the t-connection. -/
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

open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod

theorem Marking.deRham (ht : Parameter E W t) (hn : ∀ y ∈ W, t y ≠ 0)
    (P : Resolves hf t a α c) (B : FlatPeriods.HolomorphicComparison f) :
    Nonempty (Gauge hf t a α (asLog hf (basicDivide hf ht hn c))
      (zeroForms hf (asLog hf (basicDivide hf ht hn c)))) ∧
      ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
        FiberTransitions hf t c s L ∧
        FlatPeriods.flatClass L = B.C.atlas B.localContractions s.val
          (FlatPeriods.reduce (m.singular i s.val hs
            (decode ((V.ch i).loc ((V.ch i).base s.val)) (t s.val)
              (signed (m.rees i s hs surj dim a c s.val))))) := by
  obtain ⟨hg,L,hL,e⟩ := punctured_periods hf family ht hn P B s
  refine ⟨hg,L,hL,?_⟩
  have hx := (m.punctured i s hs surj dim ht P).self_of_nhds (hn _ s.property)
  rw [hx,map_smul,Marking.flatCoord,m.singular_value]
  exact e

/-- Here the comparison on the de Rham side is constructed from the
curve family itself. Connected fibers of genus at least two are exactly
the locus in `RankOneFlatPeriodQuotient`. -/
theorem Marking.deRham_from_curve (g : ℕ) (hg : 2 ≤ g)
    (genus : ∀ s : S, HasGenus (CurveFiber f s) g)
    (ht : Parameter E W t) (hn : ∀ y ∈ W, t y ≠ 0) (P : Resolves hf t a α c) :
    ∃ (B : FlatPeriods.HolomorphicComparison.{0,0,0} f)
        (L : FlatPeriods.AbsoluteLine (CurveFiber f s.val)),
      FiberTransitions hf t c s L ∧
      FlatPeriods.flatClass L = B.C.atlas B.localContractions s.val
        (FlatPeriods.reduce (m.singular i s.val hs
          (decode ((V.ch i).loc ((V.ch i).base s.val)) (t s.val)
            (signed (m.rees i s hs surj dim a c s.val))))) := by
  obtain ⟨B⟩ := FlatPeriods.rankOneFlatPeriodQuotient.{0,0,0} f family g hg genus
  exact ⟨B,(m.deRham i s hs surj dim ht hn P B).2⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-!
A punctured chart value has a genuine logarithmic t-connection representative.
The singular comparison and the infinitesimal isomonodromy equation hold
for that same representative, along every holomorphic parameter test.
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

open ComplexFiberBundle.Geometry.PeriodMaps


/- In a flat integral marking the coefficient vector, chosen at one germ,
is a representative of the coordinates at every nearby point. -/
omit [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem Marking.flat_near (L : flatModule E family W) :
    ∀ᶠ y in 𝓝 s.val, ∀ hy : y ∈ W, ∀ h : y ∈ (V.ch i).base.source,
      m.flatCoord i s hs L y = m.flatCoord i ⟨y,hy⟩ h L y := by
  let v := (eta_iso E (productsOfCurve family)).onOpen W L
  obtain ⟨x,hx,he⟩ := v.property s
  obtain ⟨z,hz,he'⟩ := (m.v_reg i s.val hs x).mp hx
  have e₀ : v.val s = x s.val := he.self_of_nhds s.property
  have H : ∀ᶠ y in 𝓝 s.val, ∀ j, entries (fun l => z l s.val) y j =
      entries (fun l => z l y) y j := by
    apply Filter.eventually_all.mpr
    intro j
    obtain ⟨u,hu⟩ := hz j
    have h₀ : (z j s.val).val = ↑u := hu.self_of_nhds
    filter_upwards [Germ.coe_eq.mp ((entries_eq (fun l => z l s.val) j).trans h₀),hu]
      with y hy hu'
    have h₁ : (z j y).val = ↑u := hu'
    exact hy.trans (Germ.coe_eq.mp ((entries_eq (fun l => z l y) j).trans h₁)).self_of_nhds.symm
  filter_upwards [he,he',H] with y hy₁ hy₂ hy₃
  intro hy h
  change entries (m.v i s.val hs (v.val s)) y =
    entries (m.v i y h (v.val ⟨y,hy⟩)) y
  rw [e₀,hy₁ hy,funext (he'.self_of_nhds hs),funext (hy₂ h)]
  exact funext hy₃

/- The very vector of functions differentiated in the horizontal equation
exponentiates to actual holonomy on a neighborhood of the fiber. This does
not require a genus bound or a prior identification of de Rham moduli. -/
omit [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem Marking.holonomy_near (r : ℂ) (c : BasicCocycle hf W) :
    ∀ᶠ y in 𝓝 s.val, ∃ (hy : y ∈ W) (h : y ∈ (V.ch i).base.source)
      (L : FlatPeriods.AbsoluteLine (CurveFiber f y)),
      FiberTransitions hf (fun _ => r) c ⟨y,hy⟩ L ∧
      FlatPeriods.monodromy (FlatPeriods.line (FlatPeriods.transport L)) =
        FlatPeriods.exponential (m.singular i y h
          (r⁻¹ • m.flatCoord i s hs (TConnection.flatClass hf family c) y)) := by
  filter_upwards [W.isOpen.eventually_mem s.property,(V.ch i).base.open_source.eventually_mem hs,
    m.flat_near i s hs (TConnection.flatClass hf family c)] with y hy h he
  obtain ⟨L,hL,hM⟩ := horizontal_restriction hf family (fun _ => r) c ⟨y,hy⟩
  refine ⟨hy,h,L,hL,?_⟩
  rw [he hy h,map_smul,Marking.flatCoord,m.singular_value,fiberCode_specialization hf family c ⟨y,hy⟩]
  exact hM

def Marking.Tests (r : ℂ) (q : Pair k) : Prop :=
  ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W) (a : Logarithms hf U)
    (α : LocalForms hf a) (c : BasicCocycle hf U),
    Compatible hf (fun _ => r) a α ∧ Nonempty (Resolves hf (fun _ => r) a α c) ∧
    let x : U := ⟨s.val,hu⟩
    (m.rees i x hs surj dim a c =ᶠ[𝓝 s.val] fun _ => q) ∧
    (∀ᶠ y in 𝓝 s.val, ∃ (hy : y ∈ U) (h : y ∈ (V.ch i).base.source)
        (L : FlatPeriods.AbsoluteLine (CurveFiber f y)),
        FiberTransitions hf (fun _ => r) c ⟨y,hy⟩ L ∧
        FlatPeriods.monodromy (FlatPeriods.line (FlatPeriods.transport L)) =
          FlatPeriods.exponential (m.singular i y h
            (r⁻¹ • m.flatCoord i x hs (TConnection.flatClass hf family c) y)) ∧
        r⁻¹ • m.flatCoord i x hs (TConnection.flatClass hf family c) y =
          decode ((V.ch i).loc ((V.ch i).base y)) r (signed q)) ∧
    (∀ B : FlatPeriods.HolomorphicComparison.{0,0,0} f,
      ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
        FiberTransitions hf (fun _ => r) c x L ∧
        FlatPeriods.flatClass L = B.C.atlas B.localContractions s.val
          (FlatPeriods.reduce (m.singular i s.val hs
            (decode ((V.ch i).loc ((V.ch i).base s.val)) r (signed q))))) ∧
    (∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G]
      (g : G → S) (y : G), MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,E) g y → g y = s.val →
      ∀ (ξ : G) (Y : Pair k),
      let X' := (V.ch i).base ∘ g
      let v := fun u => r⁻¹ • m.flatCoord i x hs (TConnection.flatClass hf family c) (g u)
      fderiv ℂ v y (r • ξ) + decode ((V.ch i).loc (X' y)) r (signed Y) = 0 ↔
        Y = Rees.matrix (V.ch i) (X' y) q (fderiv ℂ X' y ξ) r)

theorem Marking.tests (r : ℂ) (hr : r ≠ 0) (q : Pair k) :
    m.Tests i s hs surj dim r q := by
  obtain ⟨U,hu,j,a,α,c,hα,⟨P⟩,e⟩ := m.constant_chart i s hs surj dim r q
  let x : U := ⟨s.val,hu⟩
  refine ⟨U,hu,j,a,α,c,hα,⟨P⟩,e,?_,?_,?_⟩
  · filter_upwards [m.holonomy_near i x hs r c,
      m.punctured i x hs surj dim (parameter_const E U r) P,e] with y h₁ h₂ h₃
    obtain ⟨hy,h,L,hL,hM⟩ := h₁
    refine ⟨hy,h,L,hL,hM,?_⟩
    rw [← h₃]
    exact (h₂ hr).symm
  · intro B
    obtain ⟨L,hL,h⟩ := (m.deRham i x hs surj dim (parameter_const E U r)
      (fun _ _ => hr) P B).2
    refine ⟨L,hL,?_⟩
    have e₁ : m.rees i x hs surj dim a c x.val = q := e.self_of_nhds
    rw [e₁] at h
    exact h
  · intro G _ _ g y hg h ξ Y X' v
    have h₁ := m.isomonodromy i x hs surj dim hr P hg h ξ Y
    let Z := m.rees i x hs surj dim a c ∘ g
    have eq : Z =ᶠ[𝓝 y] fun _ => q := by
      have lim : Tendsto g (𝓝 y) (𝓝 s.val) := h ▸ hg.continuousAt.tendsto
      exact lim.eventually e
    change fderiv ℂ v y (r • ξ) + decode ((V.ch i).loc (X' y)) r (signed Y) = 0 ↔
      Y + r • fderiv ℂ Z y ξ = Rees.matrix (V.ch i) (X' y) (Z y) (fderiv ℂ X' y ξ) r at h₁
    rw [eq.fderiv_eq,fderiv_const_apply,zero_apply,smul_zero,add_zero,eq.self_of_nhds] at h₁
    exact h₁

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

open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
open ComplexFiberBundle.Geometry.PeriodMaps
open ScalarHiggs ZeroHiggs
variable [RegularSpace X]

/-- A coordinate of an actual Higgs section, with the corresponding
horizontal equation on the punctured Hodge moduli and its unique residue.
The map p.dol is the analytic comparison obtained from the Picard sheaf. -/
def Marking.AtClass (p : SourceAtlas surj dim m s.val i hs)
    (z : HiggsSections hf family surj dim W) : Prop :=
  let point := (p.dol (higgsValue hf family surj dim z s)).val.value
  ∃ l : Sheet V, l.id = i ∧ point ∈ (V.productAtlas.chart l).source ∧
    let w := V.productAtlas.chart l point
    let q := (w.2,w.1.2)
    w.1.1 = (V.ch i).base s.val ∧
    (∀ t : ℂ, t ≠ 0 → m.Tests i s hs surj dim t q) ∧
    (∀ (ξ : E), ∃! Y : ℂ → Pair k, (∀ t, DifferentiableAt ℂ Y t) ∧
      (∀ t : ℂ, t ≠ 0 → Horizontal (V.ch l.id) (fun _ => q) w.1.1 ξ t (Y t)) ∧
      vertical E (Y 0) = productKS V l w ξ ∧
      fderiv ℂ (fun r => V.cotangentAtlas.chart l
          (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart l.id).symm r)))))
        w (vertical E (Y 0)) = cotangentKS V l w ξ)

theorem Marking.atClass (p : SourceAtlas surj dim m s.val i hs)
    (z : HiggsSections hf family surj dim W) : m.AtClass i s hs surj dim p z := by
  let u := higgsValue hf family surj dim z s
  obtain ⟨x,hx⟩ := (period_exact hf family surj dim s.val).2.2 u.2
  have h : (u.1,Exp hf family surj dim s.val x) = u := Prod.ext rfl hx
  obtain ⟨l,hl,hp,he⟩ := p.dol_sheet u.1 x
  rw [h] at hp he
  refine ⟨l,hl,hp,?_,?_,?_⟩
  · exact congrArg (fun v => v.1.1) he
  · intro t ht
    exact m.tests i s hs surj dim t ht _
  · intro ξ
    let w := V.productAtlas.chart l (p.dol u).val.value
    let q : Pair k := (w.2,w.1.2)
    have hw : inProduct w.1.1 q ∈ (V.productAtlas.chart l).target :=
      (V.productAtlas.chart l).map_source hp
    have hm : w.1.1 ∈ (V.ch l.id).base.target :=
      ((V.ch l.id).target_iff w.1).mp (l.chart.1 hw)
    let Z := fun _ : E => q
    let Y := horizontalLift (V.ch l.id) Z w.1.1 ξ
    have hZ : DifferentiableAt ℂ Z w.1.1 := differentiableAt_const _
    have hY (t : ℂ) : DifferentiableAt ℂ Y t := lift_hol _ _ _ _ t
    have H (t : ℂ) (ht : t ≠ 0) : Horizontal (V.ch l.id) Z w.1.1 ξ t (Y t) :=
      (horizontal_iff _ hm hZ ξ ht _).mpr rfl
    exact ⟨Y,⟨hY,H,residual_comparison V l hZ hw ξ Y (hY 0).continuousAt H⟩,
      fun Y' hY' => unique_lift _ hm hZ ξ Y' (hY'.1 0).continuousAt hY'.2.1⟩

/-- The analytic atlas is produced from the marking, and works for every
Higgs section on the open set under consideration. -/
theorem Marking.nonabelianResidual :
    ∃ p : SourceAtlas surj dim m s.val i hs,
      ∀ z : HiggsSections hf family surj dim W, m.AtClass i s hs surj dim p z := by
  obtain ⟨p⟩ := sourceAtlas_exists surj dim m s.val i hs
  exact ⟨p,m.atClass i s hs surj dim p⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
