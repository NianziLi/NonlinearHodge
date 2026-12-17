import ComplexFiberBundle.Geometry.PeriodMaps.HiggsPulledHodge

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
open Flat RelativeDifferential
namespace ScalarHiggs

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


/-- Intrinsic section description. The map from the Hodge subbundle
to the direct image of Hom is tested in all adapted charts and all
line frames, with its module structure over the full section ring.
The line is arbitrary here, without a degree restriction. -/
def Intrinsic : Prop :=
  (∀ s, LocallyFree hf family s) ∧
  ∀ (V : Opens S) (L : Line hf V),
    (∀ w : Field E f L, Integrable w) ∧
    (∀ u i x (c : RelativeCurve.Projection D E f x) z, z ∈ L.patch i → ∀ t,
      (fields hf family surj dim L u).coeff i x c z t =
        ((periodsEquiv hf family surj dim V).symm u).coeff x c z * t) ∧
    (∀ (A B : ↥((ring_O E).sectionRing V))
      (u v : periodModule hf family V) (i : L.I) (x : X)
      (c : RelativeCurve.Projection D E f x) (z : X) (hz : f z ∈ V),
      z ∈ L.patch i → z ∈ c.c.source → ∀ t : ℂ,
      (fields hf family surj dim L (linComb A B u v)).coeff i x c z t =
        analyticValue E (f z) (A.val ⟨f z,hz⟩) * (fields hf family surj dim L u).coeff i x c z t +
        analyticValue E (f z) (B.val ⟨f z,hz⟩) * (fields hf family surj dim L v).coeff i x c z t) ∧
    (∀ (U : Opens S) (j : U ≤ V) u,
      resField (pre_le hf.continuous j) L (fields hf family surj dim L u) =
        fields hf family surj dim (Cech.shrink (pre_le hf.continuous j) L)
          (resPeriods hf family j u)) ∧
    (∀ (N : Line hf V) (b : FrameIso L N) u,
      Carries b (fields hf family surj dim L u) (fields hf family surj dim N u)) ∧
    ∀ (N : Line hf V) u, twist N (fields hf family surj dim L u) =
      fields hf family surj dim (tensor L N) u

theorem intrinsic : Intrinsic hf family surj dim :=
  ⟨locally_free hf family surj dim,fun _ L =>
    ⟨integrable,fun u _ _ c _ hi t => fields_coeff hf family surj dim L u c hi t,
      fields_linear hf family surj dim L,fun _ j => fields_res hf family surj dim j L,
      fun _ b => fields_iso hf family surj dim b,fields_twist hf family surj dim L⟩⟩

/-- Canonical parametrization over the actual relative Picard sheaf.
This includes classes with no single global line representative. -/
def Descent : Prop :=
  (∀ (V : Opens S) (b : RelativePicardClasses D family E hf V),
    ∃! A : {u : HiggsSections hf family surj dim V // forget hf family surj dim u = b} ≃
        ↥(periodModule hf family V),
      ∀ u, A u = fieldPart hf family surj dim u.val) ∧
  (∀ (V U : Opens S) (j : U ≤ V) (u : HiggsSections hf family surj dim V),
    decomposeRelative hf family surj dim U (restrictHiggs hf family surj dim j u) =
      (resPeriods hf family j (fieldPart hf family surj dim u),
        goodBaseRes hf.continuous (unitCoeff_pull E D hf) (degreeZeroAt D hf.continuous)
          j (forget hf family surj dim u))) ∧
  (∀ (V U : Opens S) (s : S) (L : Line hf U) (M : Line hf V)
      (w : Field E f L) (v : Field E f M) (_ : DegreeZero hf L) (hu : s ∈ U) (hv : s ∈ V),
    atPoint hf family surj dim L w ⟨s,hu⟩ = atPoint hf family surj dim M v ⟨s,hv⟩ ↔
      ∃ W : Opens S, s ∈ W ∧ ∃ (i : W ≤ U) (j : W ≤ V),
        Related hf _ _ (resField (pre_le hf.continuous i) L w)
          (resField (pre_le hf.continuous j) M v)) ∧
  ∀ {ι : Type} (V : Opens S) (A : ι → Opens S) (hA : ∀ i, A i ≤ V)
    (_ : ∀ x ∈ V, ∃ i, x ∈ A i) (u : ∀ i, HiggsSections hf family surj dim (A i))
    (_ : ∀ i j x (hi : x ∈ A i) (hj : x ∈ A j), (u i).val ⟨x,hi⟩ = (u j).val ⟨x,hj⟩),
    ∃! a : HiggsSections hf family surj dim V, ∀ i, restrictHiggs hf family surj dim
      (hA i) a = u i

omit [T2Space X] in
theorem descent : Descent hf family surj dim :=
  ⟨fun _ b => ⟨lifts hf family surj dim b,fun _ => rfl,fun _ h => Equiv.ext h⟩,
    fun _ _ _ _ => rfl,fun _ _ _ => geometric_germ hf family surj dim,
    fun {_} => glueSections hf family surj dim⟩

/-- A square may be presented using any total space satisfying the
analytic cartesian property. The map on local representatives pulls
back the very transition functions of the line and takes the vertical
differential of the pulled-back local primitives. -/
def Natural : Prop :=
  ∀ {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
    [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
    {h : Y → T} {g : T → S} {e : Y → X}
    (q : PullSquare f h e g)
    (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
    (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
    (_hc : AnalyticCartesian F D Z f h e g)
    (family' : SmoothProjectiveCurves h)
    (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
    (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F),
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace D X
    letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace Z Y
    PullDescription hf family surj dim q hh he hg family' surj' dim' ∧
    (∀ (V : Opens S) (L : Line hf V) (u : periodModule hf family V),
      pullField hf surj dim q hh he hg L (fields hf family surj dim L u) =
        fields hh family' surj' dim' (pulled hf q hh he L)
          (pullPeriods hf family surj dim q hh he hg family' surj' dim' V u)) ∧
    (∀ (V : Opens S) (L : Line hf V) (hL : DegreeZero hf L) (w : Field E f L),
      pullHiggs hf family surj dim q hh he hg family' surj' dim' V
        (represented hf family surj dim L hL w) =
      represented hh family' surj' dim' _ (pulled_degree hf family q hh he family' L hL)
        (pullField hf surj dim q hh he hg L w)) ∧
    ∀ (V : Opens S) (x : HiggsSections hf family surj dim V),
      decompose hh family' surj' dim' _
        (pullHiggs hf family surj dim q hh he hg family' surj' dim' V x) =
      (pullPeriods hf family surj dim q hh he hg family' surj' dim' V
        (decompose hf family surj dim V x).1,
       pullPicSections D family Z family' q he V (decompose hf family surj dim V x).2)

theorem natural : Natural hf family surj dim := by
  intro T Y Z F _ _ _ _ _ _ _ _ _ _ _ _ _ h g e q hh he hg hc family' surj' dim'
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace D X
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace Z Y
  exact ⟨pull_description hf family surj dim q hh he hg family' surj' dim' hc,
    fun _ => fields_pull hf family surj dim q hh he hg family' surj' dim',
    fun _ => pull_represented hf family surj dim q hh he hg family' surj' dim',
    decompose_pull hf family surj dim q hh he hg family' surj' dim'⟩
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

/-- Scalar fields in families. On the changed family this gives the
locally free Hom sheaf and the parametrization of lifts over the actual
relative Picard sheaf. The comparison with the pullback of F uses its
tensor sheaf. Naturality is quantified once again on the changed family
to include every further analytic change of base. -/
theorem scalarHiggsFieldsInFamilies (hc : AnalyticCartesian F D Z f h e g) :
    Intrinsic hh family' surj' dim' ∧
    PullDescription hf family surj dim q hh he hg family' surj' dim' ∧
    Descent hh family' surj' dim' ∧
    Natural hf family surj dim ∧ Natural hh family' surj' dim' :=
  ⟨intrinsic hh family' surj' dim',
    pull_description hf family surj dim q hh he hg family' surj' dim' hc,
    descent hh family' surj' dim',
    natural hf family surj dim,natural hh family' surj' dim'⟩

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
