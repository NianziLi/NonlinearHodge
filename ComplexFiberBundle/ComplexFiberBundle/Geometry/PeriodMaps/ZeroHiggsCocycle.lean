import ComplexFiberBundle.Geometry.PeriodMaps.HiggsPulledHodge
import ComplexFiberBundle.Geometry.PeriodMaps.RelativePicardExponentialSequence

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

open scoped TensorProduct
open LocalSheaf
open Flat RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve
open ScalarHiggs Picard
namespace ZeroHiggs

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X] {U V W : Opens S}

/-- Coordinates at zero, on arbitrary opens of the base. The second
coordinate is a section of V/F, before taking its integral quotient. -/
def onSections (V : Opens S) (u : periodModule hf family V) (b : BSections hf family V) :
    HiggsSections hf family surj dim V :=
  (decompose hf family surj dim V).symm (u,expSections hf family surj dim V b)

theorem onSections_res (i : U ≤ V) (u : periodModule hf family V) (b : BSections hf family V) :
    restrictHiggs hf family surj dim i (onSections hf family surj dim V u b) =
      onSections hf family surj dim U (resPeriods hf family i u) (restrict i b) := by
  apply (decompose hf family surj dim U).injective
  rw [onSections,onSections,decompose_res,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

/-- The exponential identifies two sections precisely when their
difference is the projection of a single integral section over the open. -/
theorem exp_eq_iff (b b' : BSections hf family V) :
    expSections hf family surj dim V b = expSections hf family surj dim V b' ↔
      ∃ n : Sections (ZReg (productsOfCurve family)) V,
        ∀ s : V, b.val s - b'.val s = latticeProjection hf family s.val (n.val s) := by
  let Q := BEquiv hf family surj dim V
  let c := Q.symm (Q b - Q b')
  have h (s : V) : c.val s = b.val s - b'.val s := by
    apply (quotientEquiv hf family surj dim s.val).injective
    apply (oxAbEquiv E D hf s.val).injective
    rw [map_sub,map_sub]
    exact congrArg (fun x : abSections family.continuous (oxCoeff D X) V => x.val s)
      (Q.apply_symm_apply (Q b - Q b'))
  have he : expSections hf family surj dim V c =
      expSections hf family surj dim V b - expSections hf family surj dim V b' := by
    change expPicSections D family V (Q (Q.symm (Q b - Q b'))) = _
    rw [Equiv.apply_symm_apply,map_sub]
    rfl
  rw [← sub_eq_zero,← he,project_kernel hf family surj dim V]
  apply exists_congr
  intro n
  constructor
  · intro hn s
    rw [← h,← hn,projectSections_apply]
  · intro hn
    apply Subtype.ext
    funext s
    rw [projectSections_apply,h,hn]

theorem onSections_eq_iff (u u' : periodModule hf family V) (b b' : BSections hf family V) :
    onSections hf family surj dim V u b = onSections hf family surj dim V u' b' ↔
      u = u' ∧ ∃ n : Sections (ZReg (productsOfCurve family)) V,
        ∀ s : V, b.val s - b'.val s = latticeProjection hf family s.val (n.val s) := by
  unfold onSections
  rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq,exp_eq_iff]

theorem local_sections (z : HiggsSections hf family surj dim V) (s : V) :
    ∃ (U : Opens S) (_ : s.val ∈ U) (i : U ≤ V) (u : periodModule hf family U)
      (b : BSections hf family U),
      onSections hf family surj dim U u b = restrictHiggs hf family surj dim i z := by
  let y := decompose hf family surj dim V z
  obtain ⟨U,hu,i,b,hb⟩ := exp_sections_local hf family surj dim V y.2 s
  refine ⟨U,hu,i,resPeriods hf family i y.1,b,?_⟩
  apply (decompose hf family surj dim U).injective
  rw [onSections,Equiv.apply_symm_apply,decompose_res,hb]

/-- Actual additive transition functions on the total space. -/
abbrev Logarithms (V : Opens S) := Cech.Cocycle (oxCoeff D X) (preOpen hf.continuous V)

def bOfCocycle (a : Logarithms hf V) : BSections hf family V :=
  (BEquiv hf family surj dim V).symm
    ((abSectionsEquiv hf.continuous (oxCoeff D X) V).symm
      (continuousEta hf.continuous _ V
        (GeometricLeray.comparison (oxCompare D) (Cech.cl a))))

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [RegularSpace X]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem exp_degree (a : Logarithms hf V) : DegreeZero hf (expTransitions D a) := by
  intro s hs
  change degreeZeroAt D hf.continuous s
    (openGerm hf.continuous _ V (lineClasses D _ (Cech.cl (expTransitions D a))) hs)
  rw [← expTransitions_class,← MapsCoeff.mapGerm_open]
  exact expGerm_degreeZero D hf.continuous _ _

/-- At parameter zero the class has line transitions exp(2πi aᵢⱼ)
and in every frame the Higgs homomorphism is the identity tensored
with the same relative form. -/
def ofCocycle (a : Logarithms hf V) (w : Omega D E f (preOpen hf.continuous V)) :
    HiggsSections hf family surj dim V :=
  represented hf family surj dim (expTransitions D a) (exp_degree hf a)
    (idTensor (expTransitions D a) w)

theorem ofCocycle_eq (a : Logarithms hf V) (w : Omega D E f (preOpen hf.continuous V)) :
    ofCocycle hf family surj dim a w =
      onSections hf family surj dim V (periodsEquiv hf family surj dim V w)
        (bOfCocycle hf family surj dim a) := by
  apply (decompose hf family surj dim V).injective
  rw [onSections,Equiv.apply_symm_apply]
  apply Prod.ext
  · change periodsEquiv hf family surj dim V
        (scalar E f _ ((scalar E f (expTransitions D a)).symm w)) = _
    rw [Equiv.apply_symm_apply]
  · change _ = expSections hf family surj dim V (bOfCocycle hf family surj dim a)
    rw [expSections,bOfCocycle,Equiv.apply_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    funext t
    change toAbGerm (openGerm hf.continuous _ V
        (lineClasses D _ (Cech.cl (expTransitions D a))) t.property) =
      toAbGerm ((expCoeff D X).mapGerm hf.continuous t.val
        (openGerm hf.continuous _ V
          (GeometricLeray.comparison (oxCompare D) (Cech.cl a)) t.property))
    rw [MapsCoeff.mapGerm_open,expTransitions_class]

theorem ofCocycle_eq_iff (a a' : Logarithms hf V)
    (w w' : Omega D E f (preOpen hf.continuous V)) :
    ofCocycle hf family surj dim a w = ofCocycle hf family surj dim a' w' ↔
      w = w' ∧ ∃ n : Sections (ZReg (productsOfCurve family)) V, ∀ s : V,
        (bOfCocycle hf family surj dim a).val s - (bOfCocycle hf family surj dim a').val s =
          latticeProjection hf family s.val (n.val s) := by
  rw [ofCocycle_eq,ofCocycle_eq,onSections_eq_iff,Equiv.apply_eq_iff_eq]

omit [RegularSpace X] in
theorem b_locally (b : BSections hf family V) (s : V) :
    ∃ (U : Opens S) (_ : s.val ∈ U) (i : U ≤ V) (a : Logarithms hf U),
      bOfCocycle hf family surj dim a = restrict i b := by
  let Q := BEquiv hf family surj dim V
  let R := abSectionsEquiv hf.continuous (oxCoeff D X) V
  obtain ⟨U,hu,i,c,he⟩ := locally_continuousEta hf.continuous V (R (Q b)) s
  obtain ⟨u,rfl⟩ := (allCovers (oxCompare D)).surjective c
  revert he
  refine Quot.inductionOn u ?_
  intro a ha
  refine ⟨U,hu,i,a,?_⟩
  apply (BEquiv hf family surj dim U).injective
  rw [bOfCocycle,Equiv.apply_symm_apply]
  apply (abSectionsEquiv hf.continuous (oxCoeff D X) U).injective
  rw [Equiv.apply_symm_apply]
  exact ha.symm

/-- Every relative Higgs class has a local logarithm and a relative
form. No global lifting of the underlying Picard class is assumed. -/
theorem local_cocycle (z : HiggsSections hf family surj dim V) (s : V) :
    ∃ (U : Opens S) (_ : s.val ∈ U) (i : U ≤ V) (a : Logarithms hf U)
      (w : Omega D E f (preOpen hf.continuous U)),
      ofCocycle hf family surj dim a w = restrictHiggs hf family surj dim i z := by
  obtain ⟨W,hw,i,u,b,h⟩ := local_sections hf family surj dim z s
  obtain ⟨U,hu,j,a,ha⟩ := b_locally hf family surj dim b ⟨s.val,hw⟩
  let w := (periodsEquiv hf family surj dim U).symm (resPeriods hf family j u)
  refine ⟨U,hu,j.trans i,a,w,?_⟩
  unfold w
  rw [ofCocycle_eq,Equiv.apply_symm_apply,ha,← onSections_res,h]
  rfl

/-- Local one-forms on the line frames of a logarithmic cocycle. -/
abbrev LocalForms (a : Logarithms hf V) :=
  (i : a.I) → Omega D E f (preOpen hf.continuous V ⊓ a.patch i)

/-- The overlap condition at t = 0 in every relative coordinate. -/
def Agree (a : Logarithms hf V) (α : LocalForms hf a) : Prop :=
  ∀ i j x (c : Projection D E f x) z, z ∈ preOpen hf.continuous V →
    z ∈ a.patch i → z ∈ a.patch j → z ∈ c.c.source →
    (α i).coeff x c z = (α j).coeff x c z

/-- Assemble the special fiber from its local matrices before passing
to the scalar description. -/
def fromCharts (a : Logarithms hf V) (α : LocalForms hf a) (h : Agree hf a α) :
    Field E f (expTransitions D a) where
  coeff i x c z := (α i).coeff x c z • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  support i x c z hn := by
    rw [(α i).support _ _ _ (fun m => hn ⟨m.1.1,m.1.2,m.2⟩),zero_smul]
  hol i x c z hz hi hc := by
    simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,mul_one]
    exact (α i).hol x c z ⟨hz,hi⟩ hc
  change i j x c y d z hz hi hj hc hd s := by
    simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul]
    rw [h i j x c z hz hi hj hc,(α j).change x c y d z ⟨hz,hj⟩ hc hd]
    ring

omit [T2Space X] [RegularSpace X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem fromCharts_apply (a : Logarithms hf V) (α : LocalForms hf a) (h : Agree hf a α)
    (i : a.I) (x : X) (c : Projection D E f x) (z : X) (s : ℂ) :
    (fromCharts hf a α h).coeff i x c z s = (α i).coeff x c z * s := rfl

omit [T2Space X] [RegularSpace X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem fromCharts_res (a : Logarithms hf V) (α : LocalForms hf a) (h : Agree hf a α)
    (i : a.I) : Omega.res (V := preOpen hf.continuous V ⊓ a.patch i) inf_le_left
      (scalar E f _ (fromCharts hf a α h)) = α i := by
  classical
  apply Omega.ext
  intro x c z hz hc
  have he := scalar_apply (fromCharts hf a α h) c hz.1
    (show z ∈ (expTransitions D a).patch i from hz.2) hc 1
  rw [fromCharts_apply,mul_one,mul_one] at he
  simp only [Omega.res,ite_eq_left hz,he]

omit [T2Space X] [RegularSpace X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem glue_unique (a : Logarithms hf V) (α : LocalForms hf a) :
    Agree hf a α ↔ ∃! w : Omega D E f (preOpen hf.continuous V),
      ∀ i : a.I, Omega.res (V := preOpen hf.continuous V ⊓ a.patch i) inf_le_left w = α i := by
  classical
  have he (w : Omega D E f (preOpen hf.continuous V))
      (hw : ∀ i : a.I, Omega.res (V := preOpen hf.continuous V ⊓ a.patch i) inf_le_left w = α i)
      (i : a.I) (x : X) (c : Projection D E f x) (z : X)
      (hz : z ∈ preOpen hf.continuous V) (hi : z ∈ a.patch i) :
      (α i).coeff x c z = w.coeff x c z := by
    have hm : z ∈ preOpen hf.continuous V ⊓ a.patch i := ⟨hz,hi⟩
    rw [← hw i]
    simp only [Omega.res,ite_eq_left hm]
  constructor
  · intro h
    let t := scalar E f _ (fromCharts hf a α h)
    have ht := fromCharts_res hf a α h
    refine ⟨t,ht,?_⟩
    intro w hw
    apply Omega.ext
    intro x c z hz _
    obtain ⟨i,hi⟩ := a.cover z hz
    exact (he w hw i x c z hz hi).symm.trans (he t ht i x c z hz hi)
  · rintro ⟨w,hw,_⟩ i j x c z hz hi hj _
    exact (he w hw i x c z hz hi).trans (he w hw j x c z hz hj).symm

omit [T2Space X] [RegularSpace X] in
theorem represented_charts (a : Logarithms hf V) (α : LocalForms hf a) (h : Agree hf a α)
    (w : Omega D E f (preOpen hf.continuous V))
    (hw : ∀ i : a.I, Omega.res (V := preOpen hf.continuous V ⊓ a.patch i)
      inf_le_left w = α i) :
    represented hf family surj dim _ (exp_degree hf a) (fromCharts hf a α h) =
      ofCocycle hf family surj dim a w := by
  have e := ((glue_unique hf a α).mp h).unique (fromCharts_res hf a α h) hw
  have h' : fromCharts hf a α h = idTensor (expTransitions D a) w :=
    (scalar E f _).eq_symm_apply.mpr e
  rw [h']
  rfl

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

variable [RegularSpace Y]

theorem onSections_pull (V : Opens S) (u : periodModule hf family V)
    (b : BSections hf family V) :
    pullHiggs hf family surj dim q hh he hg family' surj' dim' V
      (onSections hf family surj dim V u b) =
      onSections hh family' surj' dim' (along g q.hg V)
        (pullPeriods hf family surj dim q hh he hg family' surj' dim' V u)
        (pullB hf family surj dim q hh he family' surj' dim' V b) := by
  apply (decompose hh family' surj' dim' _).injective
  rw [decompose_pull,onSections,onSections,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact Prod.ext rfl (Picard.expSections_pull hf family surj dim q hh he family' surj' dim' V b)

end ZeroHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
