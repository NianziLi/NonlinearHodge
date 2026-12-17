import ComplexFiberBundle.Geometry.PeriodMaps.HodgeQuotientPullback
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeUnitExactness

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
open Flat
namespace Picard

open MovingData
section WithRegular
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]
variable {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space Y] [RegularSpace Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X}
  (q : PullSquare f h e g)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (family' : SmoothProjectiveCurves h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)


/-- The integral period projection into V/F, as an additive homomorphism. -/
def period (s : S) : lattice (productsOfCurve family) s →+ fiberQuotient hf family s :=
  (quotientEquiv hf family surj dim s).symm.toLinearMap.toAddMonoidHom.comp
    (intOxHom E D hf (productsOfCurve family) s)

omit [RegularSpace X] in
theorem period_apply (s : S) (x : lattice (productsOfCurve family) s) :
    period hf family surj dim s x = latticeProjection hf family s x := by
  apply (quotientEquiv hf family surj dim s).injective
  change quotientEquiv hf family surj dim s
    ((quotientEquiv hf family surj dim s).symm _) = _
  rw [LinearEquiv.apply_symm_apply,quotient_integral]
  rfl

/-- The exponential on the quotient of holomorphic sections by periods
of holomorphic differentials. -/
def Exp (s : S) : fiberQuotient hf family s →+ PicGerm D family s :=
  (exponential D E family hf s).comp
    (quotientEquiv hf family surj dim s).toLinearMap.toAddMonoidHom

theorem period_exact (s : S) :
    Function.Injective (period hf family surj dim s) ∧
    Function.Exact (period hf family surj dim s) (Exp hf family surj dim s) ∧
    Function.Surjective (Exp hf family surj dim s) := by
  let Q := quotientEquiv hf family surj dim s
  obtain ⟨hi,he,hs⟩ := exact_on_stalks D E family hf surj s
  refine ⟨Q.symm.injective.comp hi,?_,hs.comp Q.surjective⟩
  intro x
  change exponential D E family hf s (Q x) = 0 ↔ ∃ n, Q.symm
    (intOxHom E D hf (productsOfCurve family) s n) = x
  rw [he]
  exact exists_congr fun _ => Q.symm_apply_eq.symm

theorem transported_exact {A B C A' B' : Type} [Zero C]
    (I : A ≃ A') (L : B ≃ B') {a : A → B} {b : B → C} {p : A' → B'} {q : B' → C}
    (ha : ∀ x, L (a x) = p (I x)) (hb : ∀ y, b y = q (L y))
    (he : Function.Injective p ∧ Function.Exact p q ∧ Function.Surjective q) :
    Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b := by
  refine ⟨fun x y e => I.injective (he.1 ((ha x).symm.trans
    ((congrArg L e).trans (ha y)))),?_,?_⟩
  · intro y
    rw [hb,he.2.1]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := I.surjective z
      exact ⟨x,L.injective ((ha x).trans hz)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨I x,(ha x).symm⟩
  · intro c
    obtain ⟨z,hz⟩ := he.2.2 c
    obtain ⟨y,rfl⟩ := L.surjective z
    exact ⟨y,(hb y).trans hz⟩

abbrev BSections (V : Opens S) := Sections (quotientReg hf family) V

def BEquiv (V : Opens S) :
    BSections hf family V ≃ abSections family.continuous (oxCoeff D X) V :=
  ((quotient_realizes hf family surj dim).sections V).trans
    ((oxSections E D hf V).trans (abSectionsEquiv family.continuous (oxCoeff D X) V).symm)

def expSections (V : Opens S) (u : BSections hf family V) : PicSections D family V :=
  expPicSections D family V (BEquiv hf family surj dim V u)

theorem expSections_apply (V : Opens S) (u : BSections hf family V) (s : V) :
    (expSections hf family surj dim V u).val.val s =
      (Exp hf family surj dim s.val (u.val s)).val := rfl

theorem expSections_res {U V : Opens S} (i : U ≤ V) (u : BSections hf family V) :
    abSectionsWithRes family.continuous (degreeZeroGroup D family) i
      (expSections hf family surj dim V u) =
      expSections hf family surj dim U (restrict i u) := rfl

omit [RegularSpace X] in
def integralEquiv (V : Opens S) :
    Sections (ZReg (productsOfCurve family)) V ≃
      abSections family.continuous (integralCoeff f) V :=
  (imageSections (productsOfCurve family) integerGerms_local integerCoordinates V).trans
    (abSectionsEquiv family.continuous (integralCoeff f) V).symm

def projectSections (V : Opens S) (u : Sections (ZReg (productsOfCurve family)) V) :
    BSections hf family V :=
  (BEquiv hf family surj dim V).symm
    (mapAbSections (integerToOx D family.continuous) family.continuous V (integralEquiv family V u))

omit [RegularSpace X] in
theorem projectSections_apply (V : Opens S) (u : Sections (ZReg (productsOfCurve family)) V)
    (s : V) :
    (projectSections hf family surj dim V u).val s =
      latticeProjection hf family s.val (u.val s) :=
  period_apply hf family surj dim s.val (u.val s)

theorem project_kernel (V : Opens S) :
    Function.Exact (projectSections hf family surj dim V) (expSections hf family surj dim V) := by
  intro a
  change expPicSections D family V (BEquiv hf family surj dim V a) = 0 ↔ _
  rw [expPicSections_exact D family E hf surj V]
  let I := integralEquiv family V
  let B := BEquiv hf family surj dim V
  let m := mapAbSections (integerToOx D family.continuous) family.continuous V
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨I.symm n,?_⟩
    change B.symm (m (I (I.symm n))) = a
    rw [I.apply_symm_apply]
    exact B.symm_apply_eq.mpr hn
  · rintro ⟨n,rfl⟩
    exact ⟨I n,(B.apply_symm_apply (m (I n))).symm⟩

theorem exp_sections_local (V : Opens S) (a : PicSections D family V) (s : V) :
    ∃ (U : Opens S) (_ : s.val ∈ U) (i : U ≤ V)
      (u : BSections hf family U),
      expSections hf family surj dim U u =
        abSectionsWithRes family.continuous (degreeZeroGroup D family) i a := by
  obtain ⟨U,hs,i,u,h⟩ := expPicSections_local D family V a s
  refine ⟨U,hs,i,(BEquiv hf family surj dim U).symm u,?_⟩
  rw [expSections,Equiv.apply_symm_apply]
  exact h

/-- Realize both pullback sheaves on the given fiber product. The first
arrow in the pulled sequence is literally the tensor 1 ⊗ p of a lattice
element. The second arrow acts on the actual structure-sheaf cohomology
of the changed total space. -/
def Change : Prop :=
  let p := productsOfCurve family
  let r := productsOfCurve family'
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  ∃ (I : ∀ t, lattice p (g t) ≃ₗ[ℤ] lattice r t)
      (L : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] fiberQuotient hf family (g t)
        ≃ₗ[AnalyticStalk F t] fiberQuotient hh family' t),
    Realizes integerReg (inverse g (ZReg p)) (ZReg r) I ∧
    Realizes (OReg F) (quotientPullReg hf family hg) (quotientReg hh family') L ∧
    (∀ t x, I t x = latticeGerm q p r t x) ∧
    (∀ t b x, quotientEquiv hh family' surj' dim' t (L t (b ⊗ₜ[AnalyticStalk E (g t)] x)) =
        b • pullStructureGerm q hf hh he hg t (quotientEquiv hf family surj dim (g t) x)) ∧
    (∀ t x, L t ((1 : AnalyticStalk F t) ⊗ₜ[AnalyticStalk E (g t)]
        latticeProjection hf family (g t) x) = latticeProjection hh family' t (I t x)) ∧
    (∀ t x, pullPicGerm D family Z family' q he t (Exp hf family surj dim (g t) x) =
      Exp hh family' surj' dim' t (L t ((1 : AnalyticStalk F t) ⊗ₜ[AnalyticStalk E (g t)] x))) ∧
    ∀ t,
      let a := AddMonoidHom.mk'
        (fun x => (1 : AnalyticStalk F t) ⊗ₜ[AnalyticStalk E (g t)] period hf family surj dim (g t) x)
        (fun x y => by rw [map_add,TensorProduct.tmul_add])
      let b := (Exp hh family' surj' dim' t).comp (L t).toLinearMap.toAddMonoidHom
      Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b

theorem change_exact (hc : AnalyticCartesian F D Z f h e g) :
    Change hf family surj dim q hh he hg family' surj' dim' := by
  let p := productsOfCurve family
  let r := productsOfCurve family'
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  obtain ⟨i,hi⟩ := analyticCartesian_homeomorphism q hf hh he hc surj dim surj' dim' family'
  let I := integralChange q p r i hi
  obtain ⟨L,hL,heL,_,hP⟩ :=
    quotient_change hf family surj dim q hh he hg family' surj' dim' hc
  have hp (t : T) (x : lattice p (g t)) :
      L t ((1 : AnalyticStalk F t) ⊗ₜ[AnalyticStalk E (g t)] latticeProjection hf family (g t) x) =
        latticeProjection hh family' t (I t x) := by
    rw [hP,one_smul,show I t x = _ from integralChange_apply q p r i hi t x]
  refine ⟨I,L,integralChange_realizes q p r i hi,hL,integralChange_apply q p r i hi,
    heL,hp,?_,?_⟩
  · intro t x
    change _ = exponential Z F family' hh t (quotientEquiv hh family' surj' dim' t (L t _))
    rw [heL,one_smul]
    exact expPicGerm_pull D family Z family' q he t
      (oxAbEquiv E D hf (g t) (quotientEquiv hf family surj dim (g t) x))
  · intro t
    apply transported_exact (I t).toEquiv (L t).toEquiv
      (p := period hh family' surj' dim' t) (q := Exp hh family' surj' dim' t)
    · intro x
      change L t ((1 : AnalyticStalk F t) ⊗ₜ[AnalyticStalk E (g t)]
        period hf family surj dim (g t) x) = period hh family' surj' dim' t (I t x)
      rw [period_apply,period_apply,hp]
    · exact fun _ => rfl
    · exact period_exact hh family' surj' dim' t

/-- On sections, pullback of B is computed by the given map on the total
space, through the comparison with the structure-sheaf direct image. -/
def pullB (V : Opens S) (u : BSections hf family V) :
    BSections hh family' (along g q.hg V) :=
  (BEquiv hh family' surj' dim' _).symm
    (pullAbSections q (PullSquare.ox D Z he) V (BEquiv hf family surj dim V u))

theorem expSections_pull (V : Opens S) (u : BSections hf family V) :
    pullPicSections D family Z family' q he V (expSections hf family surj dim V u) =
    expSections hh family' surj' dim' _
      (pullB hf family surj dim q hh he family' surj' dim' V u) := by
  rw [expSections,expSections,pullB,Equiv.apply_symm_apply]
  exact expPicSections_pull D family Z family' q he V _


def pullZ (V : Opens S) (x : Sections (ZReg (productsOfCurve family)) V) :
    Sections (ZReg (productsOfCurve family')) (along g q.hg V) :=
  (imageSections (productsOfCurve family') integerGerms_local integerCoordinates _).symm
    (liftSections q.hf integerCoordinates integerCoordinates (AddMonoidHom.id ℤ)
      q.hh q.he q.hg q.comm (pullsIntegerGerms g q.hg) V
      (imageSections (productsOfCurve family) integerGerms_local integerCoordinates V x))

omit [RegularSpace X] [RegularSpace Y] in
include hg in
theorem projectSections_pull (V : Opens S)
    (x : Sections (ZReg (productsOfCurve family)) V) :
    pullB hf family surj dim q hh he family' surj' dim' V
      (projectSections hf family surj dim V x) =
      projectSections hh family' surj' dim' _ (pullZ family q family' V x) := by
  apply (BEquiv hh family' surj' dim' _).injective
  rw [pullB,projectSections,projectSections,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply Subtype.ext
  funext t
  let y := pullZ family q family' V x
  have hy : y.val t = latticeGerm q (productsOfCurve family) (productsOfCurve family') t.val
      (x.val ⟨g t.val,t.property⟩) := rfl
  change pullStructureGerm q hf hh he hg t.val
      (mapIntToOx E D hf (productsOfCurve family) (g t.val) (x.val ⟨g t.val,t.property⟩)) =
    mapIntToOx F Z hh (productsOfCurve family') t.val (y.val t)
  rw [hy,integralGerm_commutes q _ _ hg hf hh he]

/-- Exactness of the sequence on a family, together with the comparison
of its last term to the sheafification of the classes modulo base bundles. -/
def Exact : Prop :=
  (∀ s, Function.Injective (period hf family surj dim s) ∧
    Function.Exact (period hf family surj dim s) (Exp hf family surj dim s) ∧
    Function.Surjective (Exp hf family surj dim s)) ∧
  (∀ V, Function.Exact (projectSections hf family surj dim V)
    (expSections hf family surj dim V)) ∧
  (∀ V (a : PicSections D family V) (s : V),
    ∃ (U : Opens S) (_ : s.val ∈ U) (i : U ≤ V)
      (u : BSections hf family U),
      expSections hf family surj dim U u =
        abSectionsWithRes family.continuous (degreeZeroGroup D family) i a) ∧
  (∀ s x, period hf family surj dim s x = latticeProjection hf family s x) ∧
  ∀ V, Nonempty (RelativePicardClasses D family E hf V ≃ PicSections D family V)

theorem intrinsic : Exact hf family surj dim :=
  ⟨period_exact hf family surj dim,project_kernel hf family surj dim,
    exp_sections_local hf family surj dim,period_apply hf family surj dim,
    fun V => ⟨picardEquiv D family E hf V⟩⟩

end WithRegular

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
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


/-- The relative Picard exponential sequence for an analytic base change.
The square is an arbitrary Cartesian presentation of the changed smooth
projective curve family. The two maps on the original family also commute
with pullback on every open, so this applies again to any further change. -/
theorem relativePicardExponentialSequence (hc : AnalyticCartesian F D Z f h e g) :
    let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace D X
    let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace Z Y
    Exact hf family surj dim ∧
    Exact hh family' surj' dim' ∧
    Change hf family surj dim q hh he hg family' surj' dim' ∧
    (∀ V (u : BSections hf family V),
      pullPicSections D family Z family' q he V (expSections hf family surj dim V u) =
      expSections hh family' surj' dim' _
        (pullB hf family surj dim q hh he family' surj' dim' V u)) ∧
    (∀ V (x : Sections (ZReg (productsOfCurve family)) V),
      pullB hf family surj dim q hh he family' surj' dim' V
        (projectSections hf family surj dim V x) =
        projectSections hh family' surj' dim' _ (pullZ family q family' V x)) := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace D X
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace Z Y
  exact ⟨intrinsic hf family surj dim,intrinsic hh family' surj' dim',
    change_exact hf family surj dim q hh he hg family' surj' dim' hc,
    expSections_pull hf family surj dim q hh he family' surj' dim',
    projectSections_pull hf family surj dim q hh he hg family' surj' dim'⟩

end Picard
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
