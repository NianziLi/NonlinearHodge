import ComplexFiberBundle.Geometry.PeriodMaps.CurveTorusSections
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodCotangentTotalSpace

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

section Coordinates
variable {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E S] {s : S} {n : ℕ}

/-- A representative of a vector of scalar germs. -/
def entries (u : Fin n → AnalyticStalk E s) (y : S) (j : Fin n) : ℂ :=
  Classical.choose (u j).property y

theorem entries_eq (u : Fin n → AnalyticStalk E s) (j : Fin n) :
    Germ.ofFun (l := 𝓝 s) (fun y => entries u y j) = (u j).val :=
  (Classical.choose_spec (u j).property).1

theorem entries_hol (u : Fin n → AnalyticStalk E s) (j : Fin n) :
    ∀ᶠ y in 𝓝 s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (fun x => entries u x j) y :=
  (Classical.choose_spec (u j).property).2

/-- The trivialization and its inverse preserve holomorphic sections on their
chart. This condition concerns vector bundles before taking any period quotient. -/
def IsFrame {M : S → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (AnalyticStalk E t) (M t)]
    (P : Reg M) (U : Set S)
    (e : ∀ s, s ∈ U → M s ≃ₗ[AnalyticStalk E s] (Fin n → AnalyticStalk E s)) : Prop :=
  ∀ s, s ∈ U → ∀ x : ∀ t, M t, P s x ↔
    ∃ y : Fin n → ∀ t, AnalyticStalk E t,
      (∀ j, OReg E s (y j)) ∧ ∀ᶠ t in 𝓝 s, ∀ ht : t ∈ U, ∀ j, e t ht (x t) j = y j t

end Coordinates

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {k : ℕ} [TopologicalSpace (Point S k)] (V : Variation S E I k)

/-- To specify that the given polarized variation is the one on R¹f_*ℤ,
choose its ordinary flat integral and adapted holomorphic frames on that
very sheaf, on the subbundle of periods of relative one-forms and on the
quotient. The comparison with the chart matrices is made as an equality
of germs. Neither line bundles nor maps into the period torus occur here. -/
structure Marking where
  baseHol : ∀ i s, s ∈ (V.ch i).base.source →
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (V.ch i).base s
  z : ∀ i s, s ∈ (V.ch i).base.source → lattice (productsOfCurve family) s ≃ₗ[ℤ] ZVec k
  v : ∀ i s, s ∈ (V.ch i).base.source → holomorphic E (productsOfCurve family) s
    ≃ₗ[AnalyticStalk E s] (Fin (k+k) → AnalyticStalk E s)
  a : ∀ i s, s ∈ (V.ch i).base.source → ↥(hodgeKernel E D hf (productsOfCurve family) s)
    ≃ₗ[AnalyticStalk E s] (Fin k → AnalyticStalk E s)
  b : ∀ i s, s ∈ (V.ch i).base.source → fiberQuotient hf family s
    ≃ₗ[AnalyticStalk E s] (Fin k → AnalyticStalk E s)
  z_reg : ∀ i s (hs : s ∈ (V.ch i).base.source) x, ZReg (productsOfCurve family) s x ↔
    ∀ᶠ y in 𝓝 s, ∀ hy : y ∈ (V.ch i).base.source, z i y hy (x y) = z i s hs (x s)
  z_change : ∀ i j s hi hj x,
    ((V.ch i).flat s).symm (integerIn k (z i s hi x)) =
    ((V.ch j).flat s).symm (integerIn k (z j s hj x))
  v_reg : ∀ i, IsFrame (HReg E (productsOfCurve family)) (V.ch i).base.source (v i)
  a_reg : ∀ i, IsFrame (kerReg E D hf (productsOfCurve family)) (V.ch i).base.source (a i)
  b_reg : ∀ i, IsFrame (quotientReg hf family) (V.ch i).base.source (b i)
  integral_eq : ∀ i s hs m, ∀ᶠ y in 𝓝 s,
    entries (v i s hs (coefficient E (productsOfCurve family) s m)) y =
      integerIn k (z i s hs m)
  j_eq : ∀ i s hs (x : ↥(hodgeKernel E D hf (productsOfCurve family) s)), ∀ᶠ y in 𝓝 s,
    entries (v i s hs x.val) y =
      ((V.ch i).loc ((V.ch i).base y)).j (entries (a i s hs x) y)
  p_eq : ∀ i s hs x, ∀ᶠ y in 𝓝 s,
    entries (b i s hs (Submodule.Quotient.mk x)) y =
      ((V.ch i).loc ((V.ch i).base y)).p (entries (v i s hs x) y)

variable {hf family V} (m : Marking hf family V)
theorem Marking.period_eq (i : I) (s : S) (hs : s ∈ (V.ch i).base.source)
    (x : lattice (productsOfCurve family) s) :
    ∀ᶠ y in 𝓝 s, entries (m.b i s hs (latticeProjection hf family s x)) y =
      ((V.ch i).loc ((V.ch i).base y)).p (integerIn k (m.z i s hs x)) := by
  filter_upwards [m.p_eq i s hs (coefficient E (productsOfCurve family) s x),
    m.integral_eq i s hs x] with y h₁ h₂
  exact h₁.trans (congrArg _ h₂)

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

open ScalarHiggs

variable [RegularSpace X]

/-- Coordinates of the germ of a section in the actual degree-zero
relative Higgs sheaf. Equality and local realizability are proved below. -/
abbrev HiggsGerm (s : S) :=
  ↥(hodgeKernel E D hf (productsOfCurve family) s) × PicGerm D family s

def higgsValue {W : Opens S} (u : HiggsSections hf family surj dim W) (s : W) :
    HiggsGerm hf family s.val :=
  let p := decompose hf family surj dim W u
  (p.1.val s,Torus.picValue (D := D) family p.2 s)

theorem higgsValue_dol (W : Opens S) (a : Torus.ProductSections hf family surj dim W) (s : W) :
    higgsValue hf family surj dim (Torus.dolIso hf family surj dim W a) s =
      (a.1.val s, Torus.toPicGerm hf family surj dim s.val (a.2.val s)) := by
  unfold higgsValue
  rw [Torus.dolIso_apply]
  rfl

/-- Every allowed pair is represented on a neighborhood by a genuine
relative Higgs section. The Picard logarithm is chosen locally. -/
theorem higgsValue_full (s : S) (u : HiggsGerm hf family s) :
    ∃ (W : Opens S) (hs : s ∈ W) (a : HiggsSections hf family surj dim W),
      higgsValue hf family surj dim a ⟨s,hs⟩ = u := by
  obtain ⟨x,hx⟩ := (period_exact hf family surj dim s).2.2 u.2
  have goodA := kerReg_good E D hf (productsOfCurve family)
  have goodB := (quotient_realizes hf family surj dim).sourceGood
  obtain ⟨a,ha,ea⟩ := goodA.full s u.1
  obtain ⟨b,hb,eb⟩ := goodB.full s x
  obtain ⟨U,hu,ho,hs⟩ := mem_nhds_iff.mp ((goodA.nearby ha).and (goodB.nearby hb))
  let W : Opens S := ⟨U,ho⟩
  let A : periodModule hf family W := ⟨fun y => a y.val,
    fun y => ⟨a,(hu y.property).1,Eventually.of_forall fun _ _ => rfl⟩⟩
  let B : BSections hf family W := ⟨fun y => b y.val,
    fun y => ⟨b,(hu y.property).2,Eventually.of_forall fun _ _ => rfl⟩⟩
  refine ⟨W,hs,Torus.dolIso hf family surj dim W
     (A,Torus.orbitSection hf family surj dim W B),?_⟩
  rw [higgsValue_dol]
  change (a s, Exp hf family surj dim s (b s)) = u
  rw [ea,eb,hx]

omit [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
theorem picValue_near {U W : Opens S} (a : PicSections D family U)
    (b : PicSections D family W) (s : S) (hu : s ∈ U) (hw : s ∈ W)
    (he : Torus.picValue (D := D) family a ⟨s,hu⟩ =
      Torus.picValue (D := D) family b ⟨s,hw⟩) :
    ∀ᶠ t in 𝓝 s, ∀ (i : t ∈ U) (j : t ∈ W),
      a.val.val ⟨t,i⟩ = b.val.val ⟨t,j⟩ := by
  obtain ⟨A,ha,u,eu⟩ := a.val.property ⟨s,hu⟩
  obtain ⟨B,hb,v,ev⟩ := b.val.property ⟨s,hw⟩
  have e : abGerm.ofOpen (hf := family.continuous) u ha = abGerm.ofOpen v hb :=
    (eu ⟨s,hu⟩ ha).symm.trans ((congrArg Subtype.val he).trans (ev ⟨s,hw⟩ hb))
  obtain ⟨L,hl,i,j,h⟩ := (openGerms_equal family.continuous u v ha hb).mp e
  filter_upwards [L.isOpen.eventually_mem hl] with t ht
  intro h₁ h₂
  rw [eu _ (i ht),ev _ (j ht),← abGerm.ofOpen_res i ht u,← abGerm.ofOpen_res j ht v,h]

omit [T2Space X] in
/-- The pair records germ equality on a common base neighborhood. -/
theorem higgsValue_eq {U W : Opens S} (u : HiggsSections hf family surj dim U)
    (v : HiggsSections hf family surj dim W) (s : S) (hu : s ∈ U) (hw : s ∈ W) :
    higgsValue hf family surj dim u ⟨s,hu⟩ = higgsValue hf family surj dim v ⟨s,hw⟩ ↔
    ∃ (A : Opens S) (_ : s ∈ A) (i : A ≤ U) (j : A ≤ W),
      restrictHiggs hf family surj dim i u = restrictHiggs hf family surj dim j v := by
  constructor
  · intro e
    let a := decompose hf family surj dim U u
    let b := decompose hf family surj dim W v
    have ef := congrArg Prod.fst e
    have eb := congrArg Prod.snd e
    have h₁ := periods_near hf family a.1 b.1 hu hw ef
    have h₂ := picValue_near (D := D) family a.2 b.2 s hu hw eb
    obtain ⟨L,hl,ho,hs⟩ := mem_nhds_iff.mp
      (((U.isOpen.eventually_mem hu).and (W.isOpen.eventually_mem hw)).and (h₁.and h₂))
    let A : Opens S := ⟨L,ho⟩
    refine ⟨A,hs,fun _ h => (hl h).1.1,fun _ h => (hl h).1.2,?_⟩
    apply (decompose hf family surj dim A).injective
    rw [decompose_res,decompose_res]
    exact Prod.ext (Subtype.ext (funext fun t => (hl t.property).2.1 _ _))
      (Subtype.ext (Subtype.ext (funext fun t => (hl t.property).2.2 _ _)))
  · rintro ⟨A,ha,i,j,e⟩
    exact congrArg (fun x : HiggsSections hf family surj dim A =>
      higgsValue hf family surj dim x ⟨s,ha⟩) e

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
