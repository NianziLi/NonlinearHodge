import ComplexFiberBundle.Geometry.PeriodMaps.RelativeLogExtension
import ComplexFiberBundle.Geometry.PeriodMaps.AbelianDirectImageGerm
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeLatticeInjective

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
  {X : Type} [TopologicalSpace X] [ChartedSpace D X]
  {S : Type} [TopologicalSpace S] {f : X → S} {U : Opens X}


theorem oxCompare : CompareGerms (oxCoeff D X) (oxCoeff D X) :=
  fun _ _ _ hu e => ox_germ_congr D hu.self_of_nhds e.symm

theorem unitCompare : CompareGerms (unitCoeff D X) (unitCoeff D X) := by
  intro x u v hu e
  rw [unitCoeff_iff]
  apply ox_germ_congr D ((unitCoeff_iff D x u).mp hu.self_of_nhds)
  exact e.symm.mono fun _ h => congrArg uval h

/-- All-cover Čech classification of line bundle transition functions,
up to refinement and holomorphic unit changes of frame. -/
def lineClasses (U : Opens X) :
    Cech.H1 (unitCoeff D X) U ≃ HOne (unitCoeff D X) U :=
  allCovers (unitCompare D)

theorem lineClasses_res {V : Opens X} (i : U ≤ V) (a : Cech.H1 (unitCoeff D X) V) :
    resH i (lineClasses D V a) = lineClasses D U (Cech.restrict i a) :=
  comparison_res _ i a

def expTransitions (a : Cech.Cocycle (oxCoeff D X) U) :
    Cech.Cocycle (unitCoeff D X) U where
  I := a.I
  patch := a.patch
  cover := a.cover
  val i j := expFun (a.val i j)
  reg i j x hx hi hj := expCoeff D X x _ (a.reg i j x hx hi hj)
  cycle i j k x hx hi hj hk := by
    have h := congrArg expUnit (a.cycle i j k x hx hi hj hk)
    rw [map_add] at h
    exact h

theorem expTransitions_class (a : Cech.Cocycle (oxCoeff D X) U) :
    (expCoeff D X).mapHOne U (comparison (oxCompare D) (Cech.cl a)) =
      lineClasses D U (Cech.cl (expTransitions D a)) := by
  let e := expTransitions D a
  let t : e.I → X → UnitValue := fun i => expFun (freeLift a i)
  have hs : Splits e t := by
    intro i j x hx hi hj
    change expUnit (freeLift a j x) - expUnit (freeLift a i x) = expUnit (a.val i j x)
    rw [← map_sub,freeLift_diff a i j x hx hi hj]
  change _ = comparison (unitCompare D) (Cech.cl e)
  rw [comparison_rep _ e t hs, comparison_rep _ a (freeLift a) (freeLift_diff a)]
  apply Quot.sound
  refine ⟨0,fun x hx => ?_⟩
  change selected e t x - expFun (selected a (freeLift a) x) - 0 ∈ unitCoeff D X x
  rw [selected_on e t x hx,selected_on a (freeLift a) x hx]
  have he : t (pick e x hx) = expFun (freeLift a (pick a x hx)) := rfl
  rw [he,sub_self,sub_zero]
  exact (unitCoeff D X x).zero_mem

variable [RegularSpace X] (family : SmoothProjectiveCurves f)

/-- The actual group of germs of degree-zero line bundles. Membership is
the fiberwise integral Chern-class predicate. -/
def degreeZeroGroup (s : S) : AddSubgroup (abGerm family.continuous (unitCoeff D X) s) where
  carrier := {a | degreeZeroAt D family.continuous s a.val}
  zero_mem' := by
    have h := expGerm_degreeZero D family.continuous s
      (0 : abGerm family.continuous (oxCoeff D X) s).val
    change degreeZeroAt D family.continuous s
      (mapAbGerm (expCoeff D X) family.continuous s 0).val at h
    rw [map_zero] at h
    exact h
  add_mem' := by
    intro a b ha hb
    let m := mapAbGerm (expCoeff D X) family.continuous s
    obtain ⟨u,hu⟩ := (expGerm_range D family s a.val).mp ha
    obtain ⟨v,hv⟩ := (expGerm_range D family s b.val).mp hb
    change m (toAbGerm u) = a at hu
    change m (toAbGerm v) = b at hv
    change degreeZeroAt D family.continuous s (a+b).val
    rw [← hu,← hv,← map_add]
    exact expGerm_degreeZero D family.continuous s (toAbGerm u + toAbGerm v).val
  neg_mem' := by
    intro a ha
    let m := mapAbGerm (expCoeff D X) family.continuous s
    obtain ⟨u,hu⟩ := (expGerm_range D family s a.val).mp ha
    change m (toAbGerm u) = a at hu
    change degreeZeroAt D family.continuous s (-a).val
    rw [← hu,← map_neg]
    exact expGerm_degreeZero D family.continuous s (-toAbGerm u).val

abbrev PicGerm (s : S) := ↥(degreeZeroGroup D family s)

def expPicGerm (s : S) :
    abGerm family.continuous (oxCoeff D X) s →+ PicGerm D family s :=
  (mapAbGerm (expCoeff D X) family.continuous s).codRestrict (degreeZeroGroup D family s)
    (fun a => expGerm_degreeZero D family.continuous s a.val)

theorem expPicGerm_surjective (s : S) : Function.Surjective (expPicGerm D family s) := by
  intro a
  obtain ⟨u,hu⟩ := (expGerm_range D family s a.val.val).mp a.property
  exact ⟨toAbGerm u,Subtype.ext hu⟩

abbrev integralCoeff (f : X → S) := invCoeff f integerGerms integerCoordinates

def integralProjection (s : S) :
    abGerm family.continuous (integralCoeff f) s →+
      abGerm family.continuous (oxCoeff D X) s :=
  mapAbGerm (integerToOx D family.continuous) family.continuous s

theorem expPicGerm_exact (s : S) :
    Function.Exact (integralProjection D family s) (expPicGerm D family s) := by
  intro a
  rw [Subtype.ext_iff]
  exact expGerm_kernel D family.continuous s a.val

abbrev PicSections (V : Opens S) :=
  ↥(abSectionsWith family.continuous (unitCoeff D X) (degreeZeroGroup D family) V)

def expPicSections (V : Opens S) :
    abSections family.continuous (oxCoeff D X) V →+ PicSections D family V :=
  (mapAbSections (expCoeff D X) family.continuous V).codRestrict _
    (fun a t => expGerm_degreeZero D family.continuous t.val (a.val t).val)

theorem expPicSections_apply (V : Opens S)
    (u : abSections family.continuous (oxCoeff D X) V) (s : V) :
    (expPicSections D family V u).val.val s = (expPicGerm D family s.val (u.val s)).val := rfl

theorem expPicSections_res {U V : Opens S} (i : U ≤ V)
    (u : abSections family.continuous (oxCoeff D X) V) :
    abSectionsWithRes family.continuous (degreeZeroGroup D family) i (expPicSections D family V u) =
      expPicSections D family U (abSectionsRes family.continuous _ i u) := rfl

section Quotient
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)

/-- The relative presheaf quotient comes first, followed by sheafification.
The condition on each local representative is tested on every fiber over
its domain, not only on the central fiber. -/
abbrev RelativePicardClasses (V : Opens S) :=
  goodBaseQuotientSections family.continuous (unitCoeff_pull E D hf)
    (degreeZeroAt D family.continuous) V

def picardEquiv (V : Opens S) :
    RelativePicardClasses D family E hf V ≃ PicSections D family V :=
  abGoodBaseSectionsEquiv family.continuous (unitCoeff_pull E D hf)
    (degreeZeroGroup D family) V

theorem picardEquiv_res {U V : Opens S} (i : U ≤ V)
    (a : RelativePicardClasses D family E hf V) :
    picardEquiv D family E hf U
      (goodBaseRes family.continuous (unitCoeff_pull E D hf)
        (degreeZeroAt D family.continuous) i a) =
    abSectionsWithRes family.continuous (degreeZeroGroup D family) i
      (picardEquiv D family E hf V a) := rfl

theorem picardEquiv_eta (V : Opens S) (a : HOne (unitCoeff D X) (preOpen family.continuous V))
    (ha : GoodBaseClass family.continuous (unitCoeff_pull E D hf)
      (degreeZeroAt D family.continuous) V
      (classModuloBase family.continuous (unitCoeff_pull E D hf) V a)) :
    (picardEquiv D family E hf V (goodBaseEta family.continuous (unitCoeff_pull E D hf)
      (degreeZeroAt D family.continuous) V
      (classModuloBase family.continuous (unitCoeff_pull E D hf) V a) ha)).val =
        (abSectionsEquiv family.continuous (unitCoeff D X) V).symm
          (continuousEta family.continuous _ V a) := rfl
end Quotient

section Pull
variable {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T] [RegularSpace Y]
    {h : Y → T} {e : Y → X} {g : T → S}
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    (other : SmoothProjectiveCurves h)
    (q : PullSquare f h e g) (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)

omit [RegularSpace X] [RegularSpace Y] in
theorem expPullGerm (t : T) (a : abGerm q.hf (oxCoeff D X) (g t)) :
    pullAbGerm q (unitCoeff_pull D Z he) t (mapAbGerm (expCoeff D X) q.hf _ a) =
      mapAbGerm (expCoeff Z Y) q.hh t (pullAbGerm q (PullSquare.ox D Z he) t a) :=
  q.mapGerm_pull (PullSquare.ox D Z he) (unitCoeff_pull D Z he)
    (expCoeff D X) (expCoeff Z Y) (fun _ => rfl) t a.val

theorem picPull_closed (t : T) {a : abGerm q.hf (unitCoeff D X) (g t)}
    (ha : a ∈ degreeZeroGroup D family (g t)) :
    pullAbGerm q (unitCoeff_pull D Z he) t a ∈ degreeZeroGroup Z other t := by
  obtain ⟨u,hu⟩ := (expGerm_range D family _ a.val).mp ha
  change mapAbGerm (expCoeff D X) q.hf _ (toAbGerm u) = a at hu
  rw [← hu,expPullGerm D Z q he]
  exact expGerm_degreeZero Z q.hh _ _

def pullPicGerm (t : T) : PicGerm D family (g t) →+ PicGerm Z other t :=
  ((pullAbGerm q (unitCoeff_pull D Z he) t).comp (degreeZeroGroup D family (g t)).subtype)
    |>.codRestrict (degreeZeroGroup Z other t)
      (fun a => picPull_closed D family Z other q he t a.property)

def pullPicSections (V : Opens S) :
    PicSections D family V →+ PicSections Z other (along g q.hg V) :=
  ((pullAbSections q (unitCoeff_pull D Z he) V).comp
    (abSectionsWith q.hf _ (degreeZeroGroup D family) V).subtype)
    |>.codRestrict (abSectionsWith q.hh _ (degreeZeroGroup Z other) _)
      (fun a t => picPull_closed D family Z other q he t.val (a.property ⟨g t.val,t.property⟩))

theorem expPicGerm_pull (t : T) (a : abGerm q.hf (oxCoeff D X) (g t)) :
    pullPicGerm D family Z other q he t (expPicGerm D family (g t) a) =
      expPicGerm Z other t (pullAbGerm q (PullSquare.ox D Z he) t a) :=
  Subtype.ext (expPullGerm D Z q he t a)

theorem expPicSections_pull (V : Opens S) (a : abSections q.hf (oxCoeff D X) V) :
    pullPicSections D family Z other q he V (expPicSections D family V a) =
      expPicSections Z other _ (pullAbSections q (PullSquare.ox D Z he) V a) :=
  Subtype.ext (Subtype.ext (funext fun t => expPullGerm D Z q he t.val (a.val ⟨g t.val,t.property⟩)))

omit [RegularSpace X] [RegularSpace Y] in
theorem integralProjection_pull (t : T) (a : abGerm q.hf (integralCoeff f) (g t)) :
    pullAbGerm q (PullSquare.ox D Z he) t (integralProjection D family _ a) =
      integralProjection Z other t
        (pullAbGerm q (q.inv integerCoordinates integerCoordinates (pullsIntegerGerms g q.hg)) t a) :=
  q.mapGerm_pull (q.inv integerCoordinates integerCoordinates (pullsIntegerGerms g q.hg))
    (PullSquare.ox D Z he) (integerToOx D q.hf)
    (integerToOx Z q.hh) (fun _ => rfl) t a.val

end Pull

section SectionExactness

/-- Stalk surjectivity is realized by a lift on a smaller open through
every indicated base point. No acyclicity of the original open is assumed. -/
theorem expPicSections_local (V : Opens S) (a : PicSections D family V) (s : V) :
    ∃ (U : Opens S) (_ : s.val ∈ U) (i : U ≤ V)
      (u : abSections family.continuous (oxCoeff D X) U),
      expPicSections D family U u =
        abSectionsWithRes family.continuous (degreeZeroGroup D family) i a := by
  let m := expCoeff D X
  let hf := family.continuous
  obtain ⟨W,hw,b,hb⟩ := a.val.property s
  obtain ⟨z,hz⟩ := expPicGerm_surjective D family s.val ⟨a.val.val s,a.property s⟩
  obtain ⟨T,ht,c,rfl⟩ := abGerm.exists_open z
  have he : openGerm hf (unitCoeff D X) T (m.mapHOne _ c) ht =
      openGerm hf (unitCoeff D X) W b hw :=
    (congrArg Subtype.val hz).trans (hb s hw)
  obtain ⟨U,hu,i,j,hij⟩ := (openGerms_equal hf _ _ _ _).mp he
  let L := U ⊓ V
  have hL : s.val ∈ L := ⟨hu,s.property⟩
  have k : L ≤ U := inf_le_left
  have l : L ≤ V := inf_le_right
  let u := (abSectionsEquiv hf (oxCoeff D X) L).symm
      (continuousEta hf _ L (resH (pre_le hf (k.trans i)) c))
  refine ⟨L,hL,l,u,Subtype.ext (Subtype.ext (funext fun t => ?_))⟩
  change abGerm.ofOpen (m.mapHOne _ (resH (pre_le hf (k.trans i)) c)) t.property =
    a.val.val ⟨t.val,l t.property⟩
  rw [hb ⟨t.val,l t.property⟩ (j (k t.property)),← MapsCoeff.mapHOne_res]
  have eq := congrArg (resH (pre_le hf k)) hij
  rw [resComp,resComp] at eq
  rw [eq,abGerm.ofOpen_res (k.trans j)]

variable (E : Type) [FiniteDimensional ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X] [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))

include hf surj in
theorem expPicSections_exact (V : Opens S) :
    Function.Exact (mapAbSections (integerToOx D family.continuous) family.continuous V)
      (expPicSections D family V) := by
  intro u
  constructor
  · intro he
    have h (s : V) : ∃ a, integralProjection D family s.val a = u.val s := by
      apply (expPicGerm_exact D family s.val (u.val s)).mp
      exact Subtype.ext (congrArg (fun x : PicSections D family V => x.val.val s) he)
    choose n hn using h
    have reg (s : V) : ∃ (W : Opens S) (_ : s.val ∈ W)
        (a : HOne (integralCoeff f) (preOpen family.continuous W)),
        ∀ (t : V) (ht : t.val ∈ W), n t = abGerm.ofOpen a ht := by
      obtain ⟨W,hw,b,hb⟩ := u.property s
      obtain ⟨T,ht,c,hc⟩ := abGerm.exists_open (n s)
      let m := integerToOx D family.continuous
      have e : openGerm family.continuous (oxCoeff D X) T (m.mapHOne _ c) ht =
          openGerm family.continuous (oxCoeff D X) W b hw :=
        ((congrArg (integralProjection D family s.val) hc.symm).trans (hn s)).trans (hb s hw)
      obtain ⟨U,hu,i,j,hij⟩ := (openGerms_equal family.continuous _ _ _ _).mp e
      refine ⟨U,hu,resH (pre_le family.continuous i) c,fun t htu => ?_⟩
      apply integerToOx_injective D E family hf surj t.val
      change integralProjection D family t.val (n t) =
        abGerm.ofOpen (m.mapHOne _ (resH (pre_le family.continuous i) c)) htu
      rw [hn,hb t (j htu),← MapsCoeff.mapHOne_res,hij,abGerm.ofOpen_res]
    exact ⟨⟨n,reg⟩,Subtype.ext (funext hn)⟩
  · rintro ⟨v,rfl⟩
    refine Subtype.ext (Subtype.ext (funext fun s => ?_))
    exact expGerm_integer D family.continuous s.val (v.val s).val

end SectionExactness

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
