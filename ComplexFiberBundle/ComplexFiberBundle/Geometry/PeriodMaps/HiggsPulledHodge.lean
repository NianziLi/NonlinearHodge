import ComplexFiberBundle.Geometry.PeriodMaps.ScalarHiggsFrames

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


variable [RegularSpace X]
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

def pullHiggs (V : Opens S) (x : HiggsSections hf family surj dim V) :
    HiggsSections hh family' surj' dim' (along g q.hg V) :=
  (decompose hh family' surj' dim' _).symm
    (pullPeriods hf family surj dim q hh he hg family' surj' dim' V
      (decompose hf family surj dim V x).1,
     pullPicSections D family Z family' q he V
      (decompose hf family surj dim V x).2)

omit [T2Space X] [T2Space Y] in
theorem decompose_pull (V : Opens S) (x : HiggsSections hf family surj dim V) :
    decompose hh family' surj' dim' _
      (pullHiggs hf family surj dim q hh he hg family' surj' dim' V x) =
    (pullPeriods hf family surj dim q hh he hg family' surj' dim' V
      (decompose hf family surj dim V x).1,
     pullPicSections D family Z family' q he V (decompose hf family surj dim V x).2) :=
  Equiv.apply_symm_apply _ _

variable {V : Opens S}

abbrev pulled (L : Line hf V) : Line hh (along g q.hg V) :=
  pullLine he (W := preOpen q.hh (along g q.hg V)) (fun _ h => q.over h) L

omit [T2Space X] [T2Space Y] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ Z] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,D) 1 X]
    [IsManifold 𝓘(ℂ,E) 1 S] [IsManifold 𝓘(ℂ,Z) 1 Y] [IsManifold 𝓘(ℂ,F) 1 T] in
include family family' in
theorem pulled_degree (L : Line hf V) (hL : DegreeZero hf L) :
    DegreeZero hh (pulled hf q hh he L) := by
  intro t ht
  change degreeZeroAt Z q.hh t
    (openGerm q.hh _ (along g q.hg V) (lineClasses Z _ (Cech.cl (pulled hf q hh he L))) ht)
  unfold pulled
  rw [pullLine_square]
  exact picPull_closed D family Z family' q he t
    (a := toAbGerm (openGerm q.hf _ V (lineClasses D _ (Cech.cl L)) ht)) (hL (g t) ht)

/-- Pull the underlying transition functions back and pull the relative
one-form back by composing local primitives with the given map. -/
def pullField (L : Line hf V) (w : Field E f L) : Field F h (pulled hf q hh he L) :=
  (scalar F h _).symm (omegaPull D E hf Z F q hg he hh surj dim V (scalar E f L w))

omit [T2Space X] [T2Space Y] in
theorem pull_represented (L : Line hf V) (hL : DegreeZero hf L) (w : Field E f L) :
    pullHiggs hf family surj dim q hh he hg family' surj' dim' V
      (represented hf family surj dim L hL w) =
      represented hh family' surj' dim' _ (pulled_degree hf family q hh he family' L hL)
        (pullField hf surj dim q hh he hg L w) := by
  apply (decompose hh family' surj' dim' _).injective
  rw [decompose_pull]
  apply Prod.ext
  · change pullPeriods hf family surj dim q hh he hg family' surj' dim' V
        (periodsEquiv hf family surj dim V (scalar E f L w)) =
      periodsEquiv hh family' surj' dim' _
        (scalar F h _ (pullField hf surj dim q hh he hg L w))
    rw [pullPeriods_form,pullField,Equiv.apply_symm_apply]
  · apply Subtype.ext
    apply Subtype.ext
    funext t
    change toAbGerm (openGerm q.hh _ (along g q.hg V)
      (q.pullOne (unitCoeff_pull D Z he) V (lineClasses D _ (Cech.cl L))) t.property) =
      toAbGerm (openGerm q.hh _ (along g q.hg V)
        (lineClasses Z _ (Cech.cl (pulled hf q hh he L))) t.property)
    rw [pulled,pullLine_square]

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end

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


variable {U V : Opens S} {s : S}

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem underlying_res (i : U ≤ V) (L : Line hf V) :
    underlying hf (Cech.shrink (pre_le hf.continuous i) L) =
      baseQuotientRes hf.continuous (unitCoeff_pull E D hf) i (underlying hf L) :=
  congrArg (classModuloBase hf.continuous (unitCoeff_pull E D hf) U)
    (lineClasses_res D (pre_le hf.continuous i) (Cech.cl L)).symm

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem degree_res (i : U ≤ V) {L : Line hf V} (hL : DegreeZero hf L) :
    DegreeZero hf (Cech.shrink (pre_le hf.continuous i) L) := by
  unfold DegreeZero
  rw [underlying_res]
  exact goodBaseClass_res hf.continuous (unitCoeff_pull E D hf)
    (degreeZeroAt D hf.continuous) i hL

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem periods_near (a : periodModule hf family U) (b : periodModule hf family V)
    (hu : s ∈ U) (hv : s ∈ V) (he : a.val ⟨s,hu⟩ = b.val ⟨s,hv⟩) :
    ∀ᶠ t in 𝓝 s, ∀ (i : t ∈ U) (j : t ∈ V), a.val ⟨t,i⟩ = b.val ⟨t,j⟩ := by
  obtain ⟨u,hu',eu⟩ := a.property ⟨s,hu⟩
  obtain ⟨v,hv',ev⟩ := b.property ⟨s,hv⟩
  have h := (kerReg_good E D hf (productsOfCurve family)).separated hu' hv'
    ((eu.self_of_nhds hu).symm.trans (he.trans (ev.self_of_nhds hv)))
  filter_upwards [h,eu,ev] with t ht h₁ h₂ using fun i j =>
    (h₁ i).trans (ht.trans (h₂ j).symm)

omit [T2Space X] in
theorem germ_res (i : U ≤ V) (L : Line hf V) (w : Field E f L) (hu : s ∈ U) :
    atPoint hf family surj dim L w ⟨s,i hu⟩ =
      atPoint hf family surj dim (Cech.shrink (pre_le hf.continuous i) L)
        (resField (pre_le hf.continuous i) L w) ⟨s,hu⟩ := by
  apply Prod.ext
  · simp only [atPoint,scalar_res,← periodsEquiv_res hf family surj dim i]
    rfl
  · simp only [atPoint,underlying_res hf i]
    exact Quot.sound ⟨i,rfl⟩

omit [T2Space X] in
theorem represented_res (i : U ≤ V) (L : Line hf V) (hL : DegreeZero hf L)
    (w : Field E f L) :
    restrictHiggs hf family surj dim i (represented hf family surj dim L hL w) =
      represented hf family surj dim _ (degree_res hf i hL)
        (resField (pre_le hf.continuous i) L w) :=
  Subtype.ext (funext fun t => germ_res hf family surj dim i L w t.property)

omit [T2Space X] in
/-- Equality in the stalk means actual agreement after restricting
to a common base neighborhood and allowing a line bundle from that
base. In particular germ equality imposes equality of the relative
forms on an open neighborhood, not only on the single fiber. -/
theorem germ_eq_iff (L : Line hf U) (M : Line hf V) (w : Field E f L) (v : Field E f M)
    (hL : DegreeZero hf L) (hu : s ∈ U) (hv : s ∈ V) :
    atPoint hf family surj dim L w ⟨s,hu⟩ = atPoint hf family surj dim M v ⟨s,hv⟩ ↔
      ∃ W : Opens S, s ∈ W ∧ ∃ (i : W ≤ U) (j : W ≤ V),
        BaseTwist hf.continuous (unitCoeff_pull E D hf) W
          (resH (pre_le hf.continuous i) (lineClasses D _ (Cech.cl L)))
          (resH (pre_le hf.continuous j) (lineClasses D _ (Cech.cl M))) ∧
        Omega.res (pre_le hf.continuous i) (scalar E f L w) =
          Omega.res (pre_le hf.continuous j) (scalar E f M v) := by
  let r := unitCoeff_pull E D hf
  let P := degreeZeroAt D hf.continuous
  let a := periodsEquiv hf family surj dim U (scalar E f L w)
  let b := periodsEquiv hf family surj dim V (scalar E f M v)
  constructor
  · intro e
    have h₁ := periods_near hf family a b hu hv (congrArg Prod.fst e)
    obtain ⟨W,hw,i,j,_,h₂⟩ := (goodBaseClass_germ_eq hf.continuous r P
      (a := underlying hf L) (b := underlying hf M) hL hu hv).mp (congrArg Prod.snd e)
    obtain ⟨N,hn,ho,hs⟩ := mem_nhds_iff.mp ((W.isOpen.eventually_mem hw).and h₁)
    let B : Opens S := ⟨N,ho⟩
    have k : B ≤ W := fun _ hx => (hn hx).1
    refine ⟨B,hs,k.trans i,k.trans j,?_,?_⟩
    · apply (classModuloBase_eq hf.continuous r B _ _).mp
      exact ((baseQuotientRes_comp hf.continuous r k i _).symm.trans
        (congrArg (baseQuotientRes hf.continuous r k) h₂)).trans
        (baseQuotientRes_comp hf.continuous r k j _)
    · apply (periodsEquiv hf family surj dim B).injective
      rw [← periodsEquiv_res hf family surj dim (k.trans i),← periodsEquiv_res hf family surj dim (k.trans j)]
      exact Subtype.ext (funext fun t => (hn t.property).2 _ _)
  · rintro ⟨W,hw,i,j,ht,hm⟩
    apply Prod.ext
    · have h := congrArg (periodsEquiv hf family surj dim W) hm
      rw [← periodsEquiv_res hf family surj dim i,← periodsEquiv_res hf family surj dim j] at h
      exact congrArg (fun z : ↥(periodModule hf family W) => z.val ⟨s,hw⟩) h
    · exact (goodBaseClass_germ_eq hf.continuous r P (a := underlying hf L)
        (b := underlying hf M) hL hu hv).mpr
        ⟨W,hw,i,j,goodBaseClass_res hf.continuous r P i hL,
          (classModuloBase_eq hf.continuous r W _ _).mpr ht⟩

omit [T2Space X] in
/-- Gluing works even when the local Picard representatives cannot be
realized by a single line bundle on the total space. -/
theorem glueSections {ι : Type*} (V : Opens S) (A : ι → Opens S)
    (hA : ∀ i, A i ≤ V) (cover : ∀ x ∈ V, ∃ i, x ∈ A i)
    (u : ∀ i, HiggsSections hf family surj dim (A i))
    (compat : ∀ i j x (hi : x ∈ A i) (hj : x ∈ A j), (u i).val ⟨x,hi⟩ = (u j).val ⟨x,hj⟩) :
    ∃! a : HiggsSections hf family surj dim V, ∀ i, restrictHiggs hf family surj dim
      (hA i) a = u i := by
  choose k hk using fun t : ↥V => cover t.val t.property
  let b := fun t : ↥V => (u (k t)).val ⟨t.val,hk t⟩
  have hb (t : ↥V) (i : ι) (hi : t.val ∈ A i) :
      b t = (u i).val ⟨t.val,hi⟩ := compat _ _ _ _ _
  have rep : ∀ s : ↥V, ∃ (W : Opens S) (_ : s.val ∈ W) (L : Line hf W) (_ : DegreeZero hf L)
      (w : Field E f L), ∀ (t : ↥V) (ht : t.val ∈ W),
        b t = atPoint hf family surj dim L w ⟨t.val,ht⟩ := by
    intro s
    obtain ⟨U,hu,L,hL,w,e⟩ := (u (k s)).property ⟨s.val,hk s⟩
    let W := U ⊓ A (k s)
    have i : W ≤ U := inf_le_left
    refine ⟨W,⟨hu,hk s⟩,_,degree_res hf i hL,resField (pre_le hf.continuous i) L w,?_⟩
    intro t ht
    exact (hb t _ ht.2).trans ((e ⟨t.val,ht.2⟩ ht.1).trans (germ_res hf family surj dim i L w ht))
  refine ⟨⟨b,rep⟩,fun i => Subtype.ext (funext fun t => hb _ i t.property),?_⟩
  intro a ha
  apply Subtype.ext
  funext t
  exact congrArg (fun z : HiggsSections hf family surj dim (A (k t)) =>
    z.val ⟨t.val,hk t⟩) (ha (k t))

abbrev baseLine (V : Opens S) (B : Cech.Cocycle (unitCoeff E S) V) : Line hf V :=
  pullLine hf (W := preOpen hf.continuous V) (fun _ h => h) B

/-- The geometric equivalence relation on local Higgs representatives:
tensor one representative by the pullback of a base line bundle and
intertwine the two fields by an actual holomorphic line isomorphism. -/
def Related (L M : Line hf V) (w : Field E f L) (v : Field E f M) : Prop :=
  ∃ B : Cech.Cocycle (unitCoeff E S) V, ∃ a : FrameIso (tensor L (baseLine hf V B)) M,
    Carries a (twist (baseLine hf V B) w) v

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem related_iff (L M : Line hf V) (w : Field E f L) (v : Field E f M) :
    Related hf L M w v ↔ BaseTwist hf.continuous (unitCoeff_pull E D hf) V
      (lineClasses D _ (Cech.cl L)) (lineClasses D _ (Cech.cl M)) ∧
      scalar E f L w = scalar E f M v := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨h₁,h₂⟩ := (isom_iff (twist (baseLine hf V B) w) v).mp h
    rw [scalar_twist] at h₂
    refine ⟨⟨lineClasses E V (Cech.cl B),?_⟩,h₂⟩
    rw [← pullLine_base hf,← lineClasses_tensor]
    exact congrArg (lineClasses D _) h₁
  · rintro ⟨⟨b,h⟩,e⟩
    obtain ⟨c,rfl⟩ := (lineClasses E V).surjective b
    revert h
    refine Quot.inductionOn c ?_
    intro B h
    refine ⟨B,(isom_iff _ v).mpr ⟨?_,?_⟩⟩
    · apply (lineClasses D _).injective
      rw [lineClasses_tensor,baseLine,pullLine_base]
      exact h
    · rw [scalar_twist]
      exact e

omit [T2Space X] in
theorem geometric_germ (L : Line hf U) (M : Line hf V) (w : Field E f L) (v : Field E f M)
    (hL : DegreeZero hf L) (hu : s ∈ U) (hv : s ∈ V) :
    atPoint hf family surj dim L w ⟨s,hu⟩ = atPoint hf family surj dim M v ⟨s,hv⟩ ↔
      ∃ W : Opens S, s ∈ W ∧ ∃ (i : W ≤ U) (j : W ≤ V),
        Related hf _ _ (resField (pre_le hf.continuous i) L w)
          (resField (pre_le hf.continuous j) M v) := by
  rw [germ_eq_iff hf family surj dim L M w v hL hu hv]
  simp only [related_iff,scalar_res,lineClasses_res]
  rfl

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end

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


variable {U V : Opens S}

/-- The map on sections of the first Hodge subbundle is the identity
endomorphism of the line tensored with the relative differential. -/
def fields (L : Line hf V) : ↥(periodModule hf family V) ≃ Field E f L :=
  (periodsEquiv hf family surj dim V).symm.trans (scalar E f L).symm

omit [T2Space X] in
theorem fields_coeff (L : Line hf V) (u : periodModule hf family V)
    {i : L.I} {x z : X} (a : RelativeCurve.Projection D E f x) (hi : z ∈ L.patch i) (t : ℂ) :
    (fields hf family surj dim L u).coeff i x a z t =
      ((periodsEquiv hf family surj dim V).symm u).coeff x a z * t :=
  idTensor_on L _ a hi t

omit [T2Space X] in
theorem fields_res (j : U ≤ V) (L : Line hf V) (u : periodModule hf family V) :
    resField (pre_le hf.continuous j) L (fields hf family surj dim L u) =
      fields hf family surj dim (Cech.shrink (pre_le hf.continuous j) L)
        (resPeriods hf family j u) := by
  obtain ⟨w,rfl⟩ := (periodsEquiv hf family surj dim V).surjective u
  simp only [resField,fields,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply,
    periodsEquiv_res hf family surj dim j]

omit [T2Space X] in
theorem fields_iso {L N : Line hf V} (b : FrameIso L N) (u : periodModule hf family V) :
    Carries b (fields hf family surj dim L u) (fields hf family surj dim N u) := by
  rw [carries_iff]
  simp only [fields,Equiv.trans_apply,Equiv.apply_symm_apply]

omit [T2Space X] in
theorem fields_twist (L N : Line hf V) (u : periodModule hf family V) :
    twist N (fields hf family surj dim L u) =
      fields hf family surj dim (tensor L N) u := by
  apply (scalar E f _).injective
  rw [scalar_twist]
  simp only [fields,Equiv.trans_apply,Equiv.apply_symm_apply]

omit [T2Space X] in
/-- Linearity over the entire holomorphic section ring, computed on
all the local matrices of the bundle morphism. -/
theorem fields_linear (L : Line hf V) (A B : ↥((ring_O E).sectionRing V))
    (u v : periodModule hf family V) (i : L.I) (x : X) (c : RelativeCurve.Projection D E f x)
    (z : X) (hz : f z ∈ V) (hi : z ∈ L.patch i) (hc : z ∈ c.c.source) (t : ℂ) :
    (fields hf family surj dim L (linComb A B u v)).coeff i x c z t =
      analyticValue E (f z) (A.val ⟨f z,hz⟩) * (fields hf family surj dim L u).coeff i x c z t +
      analyticValue E (f z) (B.val ⟨f z,hz⟩) * (fields hf family surj dim L v).coeff i x c z t := by
  obtain ⟨p,rfl⟩ := (periodsEquiv hf family surj dim V).surjective u
  obtain ⟨r,rfl⟩ := (periodsEquiv hf family surj dim V).surjective v
  rw [fields_coeff hf family surj dim L _ c hi,fields_coeff hf family surj dim L _ c hi,
    fields_coeff hf family surj dim L _ c hi,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    periodsEquiv_coeff hf family surj dim V A B p r x c z hz hc]
  ring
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

omit [T2Space X] [T2Space Y] in
theorem fields_pull (L : Line hf V) (u : periodModule hf family V) :
    pullField hf surj dim q hh he hg L (fields hf family surj dim L u) =
      fields hh family' surj' dim' (pulled hf q hh he L)
        (pullPeriods hf family surj dim q hh he hg family' surj' dim' V u) := by
  obtain ⟨w,rfl⟩ := (periodsEquiv hf family surj dim V).surjective u
  simp only [pullField,fields,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply,
    pullPeriods_form]

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end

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


variable {V : Opens S}

/-- Equipping the Hom sheaf with the module operations on its actual
local matrices is justified by `fields_linear`. -/
def fieldsLinear (L : Line hf V) :
    let e := (fields hf family surj dim L).symm
    letI := e.addCommGroup
    letI := AddEquiv.module (↥((ring_O E).sectionRing V)) e.addEquiv
    periodModule hf family V ≃ₗ[(ring_O E).sectionRing V] Field E f L :=
  let e := (fields hf family surj dim L).symm
  letI := e.addCommGroup
  letI := AddEquiv.module (↥((ring_O E).sectionRing V)) e.addEquiv
  (AddEquiv.linearEquiv (↥((ring_O E).sectionRing V)) e.addEquiv).symm

/-- A common finite locally free presentation natural on every subopen. -/
def LocallyFree (s : S) : Prop :=
  ∃ (V : Opens S) (n : ℕ), s ∈ V ∧
    ∃ B : ∀ U : Opens S, U ≤ V →
        periodModule hf family U ≃ₗ[(ring_O E).sectionRing U]
          (Fin n → ↥((ring_O E).sectionRing U)),
      ∀ (W U : Opens S) (j : W ≤ U) (i : U ≤ V)
        (x : periodModule hf family U) (k : Fin n),
        B W (j.trans i) (resPeriods hf family j x) k =
          resScalar E j (B U i x k)

include surj dim in
theorem locally_free (s : S) : LocallyFree hf family s :=
  local_period_frames hf family surj dim s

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

/-- The actual scalar extension of the Hodge kernel, computed on
stalks, is compatible with local sections. Every linear identification
on the open sets below is induced by the same pullback on stalks. -/
def PullDescription : Prop :=
  let p := productsOfCurve family
  let r := productsOfCurve family'
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  ∃ (K : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] ↥(hodgeKernel E D hf p (g t))
       ≃ₗ[AnalyticStalk F t] ↥(hodgeKernel F Z hh r t))
    (hk : Realizes (OReg F) (kernelPullReg hf hg p) (kerReg F Z hh r) K),
    (∀ t b x, (K t (b ⊗ₜ[AnalyticStalk E (g t)] x)).val =
        b • flatGerm q p r hg t x.val) ∧
    (∀ (W : Opens T) (L : Line hh W),
      ∃! A : ↥(hk.source.sectionModule (ring_O F) W) ≃ Field F h L,
        ∀ x, A x = fields hh family' surj' dim' L (hk.onOpen W x)) ∧
    (∀ (W : Opens T) (b : RelativePicardClasses Z family' F hh W),
      ∃! A : {u : HiggsSections hh family' surj' dim' W //
            forget hh family' surj' dim' u = b} ≃ ↥(hk.source.sectionModule (ring_O F) W),
        ∀ u, hk.onOpen W (A u) = fieldPart hh family' surj' dim' u.val) ∧
    ∀ (V : Opens S) (x : periodModule hf family V) (t : ↥(along g q.hg V)),
      K t.val ((1 : AnalyticStalk F t.val) ⊗ₜ[AnalyticStalk E (g t.val)] x.val
          ⟨g t.val,t.property⟩) =
        (pullPeriods hf family surj dim q hh he hg family' surj' dim' V x).val t

include surj dim he in
theorem pull_description (hc : AnalyticCartesian F D Z f h e g) :
    PullDescription hf family surj dim q hh he hg family' surj' dim' := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  obtain ⟨_,_,_,K,_,_,_,hk,_,_,_,hK,_⟩ :=
    hodgeBundleBaseChange q hf hh he hg hc surj dim family surj' dim' family'
  refine ⟨K,hk,hK,?_,?_,?_⟩
  · intro W L
    exact ⟨((hk.onOpen W).toEquiv.trans (fields hh family' surj' dim' L)),
      fun _ => rfl,fun _ h => Equiv.ext h⟩
  · intro W b
    refine ⟨(lifts hh family' surj' dim' b).trans (hk.onOpen W).symm.toEquiv,
      fun u => (hk.onOpen W).apply_symm_apply _,fun A h => Equiv.ext fun u => ?_⟩
    apply (hk.onOpen W).injective
    exact (h u).trans ((hk.onOpen W).apply_symm_apply _).symm
  · intro V x t
    apply Subtype.ext
    rw [hK,one_smul,pullPeriods_apply]
    rfl

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
