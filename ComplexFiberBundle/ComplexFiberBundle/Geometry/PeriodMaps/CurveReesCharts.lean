import ComplexFiberBundle.Geometry.PeriodMaps.PeriodVerticalHiggs
import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionClassification

/-! Analytic stalks of the relative flat and line classes in one marking. -/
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

theorem entries_neg {n : ℕ} {r : S} (v : Fin n → AnalyticStalk E r) :
    ∀ᶠ y in 𝓝 r, entries (-v) y = - entries v y := by
  have h : ∀ᶠ y in 𝓝 r, ∀ j, entries (-v) y j = - entries v y j := by
    apply Filter.eventually_all.mpr
    intro j
    apply Germ.coe_eq.mp
    exact (entries_eq (-v) j).trans (congrArg Neg.neg (entries_eq v j)).symm
  exact h.mono fun _ hh => funext hh

theorem entries_scale {n : ℕ} {r : S} (v : Fin n → AnalyticStalk E r)
    (t : S → ℂ) (ht : analyticGerms E r ↑t) :
    ∀ᶠ y in 𝓝 r, entries ((⟨↑t,ht⟩ : AnalyticStalk E r) • v) y = t y • entries v y := by
  have h : ∀ᶠ y in 𝓝 r, ∀ j, entries ((⟨↑t,ht⟩ : AnalyticStalk E r) • v) y j =
      t y * entries v y j := by
    apply Filter.eventually_all.mpr
    intro j
    apply Germ.coe_eq.mp
    exact (entries_eq _ j).trans
      (congrArg (fun u : Germ (𝓝 r) ℂ => (Germ.ofFun t) * u) (entries_eq v j)).symm
  exact h.mono fun _ hh => funext hh

def Marking.flatCoord (L : flatModule E family W) (y : S) : PeriodCharts.H k :=
  entries (m.v i s.val hs (((eta_iso E (productsOfCurve family)).onOpen W L).val s)) y

def Marking.lineCoord (b : BSections hf family W) (y : S) : PeriodCharts.D k :=
  entries (m.b i s.val hs (b.val s)) y

def Marking.formCoord (u : periodModule hf family W) (y : S) : PeriodCharts.D k :=
  entries (m.a i s.val hs (u.val s)) y

def Marking.pair (L : flatModule E family W) (b : BSections hf family W) (y : S) : Pair k :=
  (-((V.ch i).loc ((V.ch i).base y)).r (m.flatCoord i s hs L y), m.lineCoord i s hs b y)

theorem Marking.negative_period (u : periodModule hf family W) :
    ∀ᶠ y in 𝓝 s.val, m.flatCoord i s hs (-(inclusion hf family W u)) y =
      -((V.ch i).loc ((V.ch i).base y)).j (m.formCoord i s hs u y) := by
  let e := (eta_iso E (productsOfCurve family)).onOpen W
  have he : e (-(inclusion hf family W u)) = -(forgetKernel hf family W u) := by
    exact (map_neg e (inclusion hf family W u)).trans
      (congrArg Neg.neg (e.apply_symm_apply (forgetKernel hf family W u)))
  have hv : m.v i s.val hs ((e (-(inclusion hf family W u))).val s) =
      -(m.v i s.val hs (u.val s).val) := by
    rw [he]
    exact map_neg _ _
  filter_upwards [entries_neg (m.v i s.val hs (u.val s).val),
    m.j_eq i s.val hs (u.val s)] with y h₁ h₂
  change entries (m.v i s.val hs ((e (-(inclusion hf family W u))).val s)) y = _
  rw [hv,h₁,h₂]
  <;> rfl

theorem Marking.pair_zero (u : periodModule hf family W) (b : BSections hf family W) :
    ∀ᶠ y in 𝓝 s.val, m.pair i s hs (-inclusion hf family W u) b y =
      (m.formCoord i s hs u y,m.lineCoord i s hs b y) := by
  filter_upwards [m.negative_period i s hs u] with y h
  rw [Marking.pair,h,map_neg,neg_neg,HodgeFiber.rj]

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


theorem Marking.incidence (L : flatModule E family W) (b : BSections hf family W)
    (t : S → ℂ) (ht : analyticGerms E s.val ↑t)
    (h : (hodgeLinear D E family hf W L).val s =
      (⟨↑t,ht⟩ : AnalyticStalk E s.val) • quotientEquiv hf family surj dim s.val (b.val s)) :
    ∀ᶠ y in 𝓝 s.val,
      ((V.ch i).loc ((V.ch i).base y)).p (m.flatCoord i s hs L y) =
        t y • m.lineCoord i s hs b y := by
  let v := ((eta_iso E (productsOfCurve family)).onOpen W L).val s
  let τ : AnalyticStalk E s.val := ⟨↑t,ht⟩
  have he : (Submodule.Quotient.mk v : fiberQuotient hf family s.val) = τ • b.val s := by
    apply (quotientEquiv hf family surj dim s.val).injective
    rw [map_smul,quotientEquiv_mk]
    exact h
  filter_upwards [m.p_eq i s.val hs v,entries_scale (m.b i s.val hs (b.val s)) t ht]
    with y h₁ h₂
  rw [he,map_smul] at h₁
  exact h₁.symm.trans h₂

theorem Marking.incidence_chart (L : flatModule E family W) (b : BSections hf family W)
    (t : S → ℂ) (ht : analyticGerms E s.val ↑t)
    (h : (hodgeLinear D E family hf W L).val s =
      (⟨↑t,ht⟩ : AnalyticStalk E s.val) • quotientEquiv hf family surj dim s.val (b.val s)) :
    ∀ᶠ y in 𝓝 s.val,
      numerator ((V.ch i).loc ((V.ch i).base y)) (t y) (m.pair i s hs L b y) =
        m.flatCoord i s hs L y := by
  filter_upwards [m.incidence i s hs surj dim L b t ht h] with y hy
  have eq := ((V.ch i).loc ((V.ch i).base y)).decompose (m.flatCoord i s hs L y)
  rw [hy,map_smul] at eq
  simp only [Marking.pair,numerator,map_neg,neg_neg]
  exact eq.symm

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-! Rees coordinates of actual holomorphic rank-one t-connections.
The numerator is the Čech class of t aᵢⱼ − hⱼ + hᵢ and the second component
is obtained by the relative Hodge projection from the line logarithm. -/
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


theorem lineClass_quotient (a : Logarithms hf W) :
    quotientEquiv hf family surj dim s.val ((bOfCocycle hf family surj dim a).val s) =
      (lineClass hf a).val s := by
  let e := (quotient_realizes hf family surj dim).sections W
  have h : e (bOfCocycle hf family surj dim a) = lineClass hf a := by
    apply (oxSections E D hf W).injective
    apply (abSectionsEquiv hf.continuous (oxCoeff D X) W).symm.injective
    change BEquiv hf family surj dim W (bOfCocycle hf family surj dim a) = _
    rw [bOfCocycle,Equiv.apply_symm_apply,lineClass,Equiv.apply_symm_apply]
  exact congrArg (fun l => l.val s) h

def Marking.rees (a : Logarithms hf W) (c : BasicCocycle hf W) (y : S) : Pair k :=
  m.pair i s hs (TConnection.flatClass hf family c) (bOfCocycle hf family surj dim a) y

theorem Marking.numerator_eq (ht : Parameter E W t) (P : Resolves hf t a α c) :
    ∀ᶠ y in 𝓝 s.val,
      numerator ((V.ch i).loc ((V.ch i).base y)) (t y) (m.rees i s hs surj dim a c y) =
        m.flatCoord i s hs (TConnection.flatClass hf family c) y := by
  apply m.incidence_chart i s hs surj dim _ _ t (ht _ s.property)
  rw [lineClass_quotient]
  exact image_flatClass hf family ht P s

theorem Marking.punctured (ht : Parameter E W t) (P : Resolves hf t a α c) :
    ∀ᶠ y in 𝓝 s.val, t y ≠ 0 →
      decode ((V.ch i).loc ((V.ch i).base y)) (t y) (signed (m.rees i s hs surj dim a c y)) =
        (t y)⁻¹ • m.flatCoord i s hs (TConnection.flatClass hf family c) y := by
  filter_upwards [m.numerator_eq i s hs surj dim ht P] with y hy
  intro h
  rw [← numerator_decode _ h,hy]

theorem Marking.central (P : Resolves hf 0 a α c) (w : Omega D E f (preOpen hf.continuous W))
    (hw : ∀ i : a.I, Omega.res (V := preOpen hf.continuous W ⊓ a.patch i) inf_le_left w = α i) :
    ∀ᶠ y in 𝓝 s.val, m.rees i s hs surj dim a c y =
      (m.formCoord i s hs (periodsEquiv hf family surj dim W w) y,
       m.lineCoord i s hs (bOfCocycle hf family surj dim a) y) := by
  unfold Marking.rees
  rw [zero_flatClass hf family surj dim P w hw]
  exact m.pair_zero i s hs _ _

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
/-!
The residue at a Higgs class of the actual curve. We choose a local logarithm
using the relative exponential sequence and construct the Rees lift at zero
from the actual relative form in each line frame.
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

open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
open ScalarHiggs
open ComplexFiberBundle.Geometry.PeriodMaps

theorem sheet_exists (V : Variation S E I k) (i : I) (x : E)
    (hx : x ∈ (V.ch i).base.target) (z : Pair k) :
    ∃ l : Sheet V, l.id = i ∧ inProduct x z ∈ (V.productAtlas.chart l).target := by
  let c := V.ch i
  have h : (x,z.2) ∈ c.coord.target := (c.target_iff _).mpr hx
  obtain ⟨e,he,h₁,h₂,_⟩ := V.chart_at_lift i _ (c.coord.map_target h)
  refine ⟨⟨i,e,he⟩,rfl,?_⟩
  change (x,z.2) ∈ e.target
  rw [c.coord.right_inv h] at h₂
  rw [← h₂]
  exact e.map_source h₁

/-- The value at zero is forced by horizontal lifts on the punctured
parameter line, and its cotangent pushforward is the descended Higgs field. -/
def ResidueAt (V : Variation S E I k) (i : I) (x : E) (q : Pair k) : Prop :=
  ∃ l : Sheet V, l.id = i ∧ inProduct x q ∈ (V.productAtlas.chart l).target ∧
    ∀ ξ : E, ∃! Y : ℂ → Pair k,
      (∀ t, DifferentiableAt ℂ Y t) ∧
      (∀ t : ℂ, t ≠ 0 → Horizontal (V.ch i) (fun _ => q) x ξ t (Y t)) ∧
      vertical E (Y 0) = productKS V l (inProduct x q) ξ ∧
      fderiv ℂ (fun w => V.cotangentAtlas.chart l
          (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart l.id).symm w)))))
        (inProduct x q) (vertical E (Y 0)) =
          cotangentKS V l (inProduct x q) ξ

theorem residueAt (V : Variation S E I k) (i : I) (x : E)
    (hx : x ∈ (V.ch i).base.target) (q : Pair k) : ResidueAt V i x q := by
  obtain ⟨l,hl,h⟩ := sheet_exists V i x hx q
  subst i
  refine ⟨l,rfl,h,fun ξ => ?_⟩
  let z := fun _ : E => q
  have hz : DifferentiableAt ℂ z x := differentiableAt_const _
  let Y := horizontalLift (V.ch l.id) z x ξ
  have hY (t : ℂ) : DifferentiableAt ℂ Y t := lift_hol _ _ _ _ t
  have he (t : ℂ) (ht : t ≠ 0) : Horizontal (V.ch l.id) z x ξ t (Y t) :=
    (horizontal_iff _ hx hz ξ ht _).mpr rfl
  exact ⟨Y,⟨hY,he,residual_comparison V l hz h ξ Y (hY 0).continuousAt he⟩,
    fun Z hZ => unique_lift _ hx hz ξ Z (hZ.1 0).continuousAt hZ.2.1⟩

variable [RegularSpace X]

/-- The comparison is on every actual relative Higgs section, with no
hypothesis that its line bundle has one global logarithm. -/
theorem Marking.residual_section (z : HiggsSections hf family surj dim W) :
    ∃ (U : Opens S) (hu : s.val ∈ U) (j : U ≤ W) (a : Logarithms hf U)
      (α : LocalForms hf a) (c : BasicCocycle hf U)
      (w : Omega D E f (preOpen hf.continuous U)),
      Compatible hf 0 a α ∧ Nonempty (Resolves hf 0 a α c) ∧
      (∀ l : a.I, Omega.res (V := preOpen hf.continuous U ⊓ a.patch l)
        inf_le_left w = α l) ∧
      ofCocycle hf family surj dim a w = restrictHiggs hf family surj dim j z ∧
      let r := (⟨s.val,hu⟩ : U)
      let F := periodsEquiv hf family surj dim U w
      let b := bOfCocycle hf family surj dim a
      (∀ᶠ y in 𝓝 s.val, m.rees i r hs surj dim a c y =
        (m.formCoord i r hs F y, m.lineCoord i r hs b y)) ∧
      ResidueAt V i ((V.ch i).base s.val) (m.rees i r hs surj dim a c s.val) := by
  obtain ⟨U,hu,j,a,w,hz⟩ := local_cocycle hf family surj dim z s
  let α : LocalForms hf a := fun l => Omega.res inf_le_left w
  have hw : ∀ l : a.I, Omega.res (V := preOpen hf.continuous U ⊓ a.patch l)
      inf_le_left w = α l := fun _ => rfl
  have hc : Compatible hf 0 a α :=
    (compatible_zero hf).mpr ((glue_unique hf a α).mpr ⟨w,hw,by
      intro w' hw'
      apply Omega.ext
      intro x d y hy hd
      obtain ⟨l,hl⟩ := a.cover y hy
      have eq := congrArg (fun v => v.coeff x d y) ((hw' l).trans (hw l).symm)
      have hm : y ∈ preOpen hf.continuous U ⊓ a.patch l := ⟨hy,hl⟩
      simpa only [Omega.res,ite_eq_left hm] using eq⟩)
  obtain ⟨c,⟨P⟩⟩ := resolve hf surj dim (parameter_const E U 0) hc
  refine ⟨U,hu,j,a,α,c,w,hc,⟨P⟩,hw,hz,?_,?_⟩
  · exact m.central i ⟨s.val,hu⟩ hs surj dim P w hw
  · exact residueAt V i _ ((V.ch i).base.map_source hs) _

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-!
A converse at the level of actual analytic germs. Both the flat numerator
and the logarithmic line class are prescribed, also along the zero divisor.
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


def germFrameVec {n : ℕ} {r : S} (z : S → Fin n → ℂ)
    (h : ∀ j, analyticGerms E r ↑(fun x => z x j)) : Fin n → AnalyticStalk E r :=
  fun j => ⟨↑(fun x => z x j),h j⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem entries_frame {n : ℕ} {r : S} (z : S → Fin n → ℂ)
    (h : ∀ j, analyticGerms E r ↑(fun x => z x j)) :
    entries (germFrameVec z h) =ᶠ[𝓝 r] z := by
  have e : ∀ᶠ y in 𝓝 r, ∀ j, entries (germFrameVec z h) y j = z y j :=
    Filter.eventually_all.mpr (fun j => Germ.coe_eq.mp (entries_eq _ j))
  exact e.mono fun _ he => funext he

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem entries_injective {n : ℕ} {r : S} {u v : Fin n → AnalyticStalk E r}
    (he : entries u =ᶠ[𝓝 r] entries v) : u = v := by
  funext j
  apply Subtype.ext
  rw [← entries_eq u j,← entries_eq v j]
  apply Germ.coe_eq.mpr
  exact he.mono fun _ h => congrFun h j

/-- The two given *stalks* have actual representatives on a common
saturated neighborhood of the fiber. -/
theorem local_flat_and_line (ht : Parameter E W t)
    (v : holomorphic E (productsOfCurve family) s.val)
    (b : fiberQuotient hf family s.val)
    (he : (Submodule.Quotient.mk v : fiberQuotient hf family s.val) =
      (⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • b) :
    ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
      (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U),
      Compatible hf t a α ∧ Nonempty (Resolves hf t a α c) ∧
      (((eta_iso E (productsOfCurve family)).onOpen U
        (TConnection.flatClass hf family c)).val ⟨s.val,hu⟩ = v) ∧
      (bOfCocycle hf family surj dim a).val ⟨s.val,hu⟩ = b := by
  let R := eta_iso E (productsOfCurve family)
  let Q := quotient_realizes hf family surj dim
  obtain ⟨x,hx,ex⟩ := R.targetGood.full s.val v
  obtain ⟨y,hy,ey⟩ := Q.sourceGood.full s.val b
  obtain ⟨U,hu,ho,hs⟩ := mem_nhds_iff.mp
    ((W.isOpen.eventually_mem s.property).and ((R.targetGood.nearby hx).and (Q.sourceGood.nearby hy)))
  let B : Opens S := ⟨U,ho⟩
  have hB : B ≤ W := fun _ h => (hu h).1
  let r : B := ⟨s.val,hs⟩
  let C : hSection E family B := ⟨fun z => x z.val,
    fun z => ⟨x,(hu z.property).2.1,Eventually.of_forall fun _ _ => rfl⟩⟩
  let L : BSections hf family B := ⟨fun z => y z.val,
    fun z => ⟨y,(hu z.property).2.2,Eventually.of_forall fun _ _ => rfl⟩⟩
  let u : flatModule E family B := (R.onOpen B).symm C
  let l : oxModule D E hf B := Q.sections B L
  have eC : (R.onOpen B u).val r = v := by
    rw [show R.onOpen B u = C from (R.onOpen B).apply_symm_apply C]
    exact ex
  have eL : l.val r = quotientEquiv hf family surj dim s.val b :=
    congrArg (quotientEquiv hf family surj dim s.val) ey
  have ht' : Parameter E B t := fun _ h => ht _ (hB h)
  have e : (hodgeLinear D E family hf B u).val r =
      (⟨↑t,ht' _ r.property⟩ : AnalyticStalk E r.val) • l.val r := by
    change quotientEquiv hf family surj dim s.val (Submodule.Quotient.mk (R.onOpen B u |>.val r)) = _
    rw [eC,he,map_smul,eL]
  obtain ⟨A,ha,j,c,a,α,hα,P,hc,hl⟩ := local_realize hf family ht' u l r e
  refine ⟨A,ha,j.trans hB,a,α,c,hα,P,?_,?_⟩
  · rw [hc]
    exact eC
  · apply (quotientEquiv hf family surj dim s.val).injective
    refine (lineClass_quotient (⟨s.val,ha⟩ : A) surj dim a).trans ?_
    rw [hl]
    exact eL

/-- Surjectivity of the Rees coordinates on analytic germs. No choice of
connection with the desired class is made in the hypotheses. -/
theorem Marking.realize (ht : Parameter E W t) (z : S → Pair k)
    (hv : ∀ j, analyticGerms E s.val ↑(fun y =>
      numerator ((V.ch i).loc ((V.ch i).base y)) (t y) (z y) j))
    (hb : ∀ j, analyticGerms E s.val ↑(fun y => (z y).2 j)) :
    ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
      (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U),
      Compatible hf t a α ∧ Nonempty (Resolves hf t a α c) ∧
      m.rees i ⟨s.val,hu⟩ hs surj dim a c =ᶠ[𝓝 s.val] z := by
  let v₀ := fun y => numerator ((V.ch i).loc ((V.ch i).base y)) (t y) (z y)
  let b₀ := fun y => (z y).2
  let v := (m.v i s.val hs).symm (germFrameVec v₀ hv)
  let b := (m.b i s.val hs).symm (germFrameVec b₀ hb)
  let τ : AnalyticStalk E s.val := ⟨↑t,ht _ s.property⟩
  have h₁ : entries (m.v i s.val hs v) =ᶠ[𝓝 s.val] v₀ := by
    rw [show m.v i s.val hs v = _ from (m.v i s.val hs).apply_symm_apply _]
    exact entries_frame _ _
  have h₂ : entries (m.b i s.val hs b) =ᶠ[𝓝 s.val] b₀ := by
    rw [show m.b i s.val hs b = _ from (m.b i s.val hs).apply_symm_apply _]
    exact entries_frame _ _
  have hp : (Submodule.Quotient.mk v : fiberQuotient hf family s.val) = τ • b := by
    apply (m.b i s.val hs).injective
    rw [map_smul]
    apply entries_injective
    filter_upwards [m.p_eq i s.val hs v,entries_scale (m.b i s.val hs b) t (ht _ s.property),h₁,h₂]
      with y hy he hy₁ hy₂
    rw [hy,he,hy₁,hy₂]
    exact numerator_p _ _ _
  obtain ⟨U,hu,j,a,α,c,hα,P,hc,ha⟩ := local_flat_and_line s surj dim ht v b hp
  refine ⟨U,hu,j,a,α,c,hα,P,?_⟩
  filter_upwards [h₁,h₂] with y hy₁ hy₂
  unfold Marking.rees Marking.pair Marking.flatCoord Marking.lineCoord
  rw [hc,ha,hy₁,hy₂]
  change (-((V.ch i).loc ((V.ch i).base y)).r (numerator _ _ _),(z y).2) = z y
  rw [numerator_r,neg_neg]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-! Holomorphic Rees chart germs, including the zero fiber, are realized
by actual t-connections. Even constant chart germs suffice to test the
matrix of a connection at every point. -/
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

open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

include m hs in
theorem Marking.numerator_hol (ht : Parameter E W t)
    (z : S → Pair k) (hz : ∀ᶠ y in 𝓝 s.val, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Pair k) z y)
    (j : Fin (k+k)) :
    analyticGerms E s.val ↑(fun y =>
      numerator ((V.ch i).loc ((V.ch i).base y)) (t y) (z y) j) := by
  let c := V.ch i
  apply germ_of_mdiff
  filter_upwards [c.base.open_source.eventually_mem hs,hz,
    (analyticGerms_iff E s.val t).mp (ht _ s.property)] with y hy hyz hyt
  let F := fun v : E × ℂ × Pair k => numerator (c.loc v.1) v.2.1 v.2.2
  let x := (c.base y,t y,z y)
  have h₀ := c.base.map_source hy
  have h : DifferentiableAt ℂ (fun u : E × ℂ × Pair k => u) x := differentiableAt_id
  have hF : DifferentiableAt ℂ F x :=
    ((((c.jhol _ h₀).comp x h.fst).clm_apply h.snd.snd.fst).neg).add
      (h.snd.fst.smul (((c.thol _ h₀).comp x h.fst).clm_apply h.snd.snd.snd))
  have hG := (m.baseHol i y hy).mdifferentiableAt (by simp)
  have hR := (hyt.mdifferentiableAt (by simp)).prodMk_space hyz
  have e := (differentiableAt_pi.mp hF j)
  exact (mdifferentiableAt_iff_differentiableAt.mpr e).comp y (hG.prodMk_space hR)

theorem Marking.chart_germ (ht : Parameter E W t) (z : S → Pair k)
    (hz : ∀ᶠ y in 𝓝 s.val, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Pair k) z y) :
    ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
      (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U),
      Compatible hf t a α ∧ Nonempty (Resolves hf t a α c) ∧
      m.rees i ⟨s.val,hu⟩ hs surj dim a c =ᶠ[𝓝 s.val] z := by
  apply m.realize i s hs surj dim ht z (m.numerator_hol i s hs ht z hz)
  intro j
  apply germ_of_mdiff
  filter_upwards [hz] with y hy
  have h : DifferentiableAt ℂ (fun u : Pair k => u) (z y) := differentiableAt_id
  exact (mdifferentiableAt_iff_differentiableAt.mpr
    (differentiableAt_pi.mp h.snd j)).comp y hy

theorem Marking.constant_chart (r : ℂ) (q : Pair k) :
    ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
      (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U),
      Compatible hf (fun _ => r) a α ∧ Nonempty (Resolves hf (fun _ => r) a α c) ∧
      m.rees i ⟨s.val,hu⟩ hs surj dim a c =ᶠ[𝓝 s.val] fun _ => q := by
  exact m.chart_germ i s hs surj dim (parameter_const E W r) (fun _ => q)
    (Eventually.of_forall fun _ => mdifferentiableAt_const)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
