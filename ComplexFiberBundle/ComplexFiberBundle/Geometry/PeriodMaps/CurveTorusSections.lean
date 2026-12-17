import ComplexFiberBundle.Geometry.PeriodMaps.RelativePicardExponentialSequence
import ComplexFiberBundle.Geometry.PeriodMaps.ScalarHiggsFieldsInFamilies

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
open Flat
open Picard
namespace Torus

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



section Abstract
variable {L B P : Type} [AddCommGroup L] [AddCommGroup B] [AddCommGroup P]
  (p : L →+ B) (a : B →+ P)

/-- At a stalk, two germs of sections of B represent the same orbit
precisely when they differ by a germ of the integral local system. -/
def periodRel : Setoid B where
  r x y := ∃ m, y = x + p m
  iseqv := by
    refine ⟨fun x => ⟨0,by simp⟩,?_,?_⟩
    · rintro x y ⟨m,rfl⟩
      exact ⟨-m,by simp⟩
    · rintro x y z ⟨m,rfl⟩ ⟨n,rfl⟩
      exact ⟨m+n,by simp [add_assoc]⟩

theorem period_iff (ha : Function.Exact p a) (x y : B) :
    a x = a y ↔ ∃ m, y = x + p m := by
  rw [eq_comm,← sub_eq_zero,← map_sub,ha]
  exact exists_congr fun m => by rw [eq_sub_iff_add_eq,add_comm,eq_comm]

def periodIso (ha : Function.Exact p a) (hs : Function.Surjective a) :
    Quotient (periodRel p) ≃ P :=
  Equiv.ofBijective (Quotient.lift a (fun x y h => (period_iff p a ha x y).mpr h)) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      exact fun h => Quotient.sound ((period_iff p a ha x y).mp h)
    · intro b
      obtain ⟨x,rfl⟩ := hs b
      exact ⟨Quotient.mk _ x,rfl⟩)

end Abstract

abbrev AGerm (s : S) := Quotient (periodRel (period hf family surj dim s))

def orbit (s : S) (x : fiberQuotient hf family s) : AGerm hf family surj dim s :=
  Quotient.mk _ x

omit [RegularSpace X] in
theorem orbit_eq (s : S) (x y : fiberQuotient hf family s) :
    orbit hf family surj dim s x = orbit hf family surj dim s y ↔
      ∃ m, y = x + latticeProjection hf family s m := by
  simp only [← period_apply hf family surj dim]
  exact ⟨Quotient.exact,fun h => Quotient.sound h⟩

def toPicGerm (s : S) : AGerm hf family surj dim s ≃ PicGerm D family s :=
  periodIso _ _ (period_exact hf family surj dim s).2.1 (period_exact hf family surj dim s).2.2

theorem toPicGerm_orbit (s : S) (x : fiberQuotient hf family s) :
    toPicGerm hf family surj dim s (orbit hf family surj dim s x) =
      Exp hf family surj dim s x := rfl

/-- The analytic quotient sheaf. No global holomorphic lift on the
given open set is required, and no Picard data enter its definition. -/
def ASections (V : Opens S) :=
  {a : ∀ t : V, AGerm hf family surj dim t.val //
    ∀ s : V, ∃ (U : Opens S) (_ : s.val ∈ U) (u : BSections hf family U),
      ∀ (t : V) (ht : t.val ∈ U), a t = orbit hf family surj dim t.val (u.val ⟨t.val,ht⟩)}

def orbitSection (V : Opens S) (u : BSections hf family V) :
    ASections hf family surj dim V :=
  ⟨fun s => orbit hf family surj dim s.val (u.val s),fun s => ⟨V,s.property,u,fun _ _ => rfl⟩⟩

def restrictA {U V : Opens S} (i : U ≤ V) (a : ASections hf family surj dim V) :
    ASections hf family surj dim U := by
  refine ⟨fun s => a.val ⟨s.val,i s.property⟩,fun s => ?_⟩
  obtain ⟨W,hs,u,h⟩ := a.property ⟨s.val,i s.property⟩
  exact ⟨W,hs,u,fun t ht => h ⟨t.val,i t.property⟩ ht⟩

def picValue {V : Opens S} (b : PicSections D family V) (s : V) :
    PicGerm D family s.val := ⟨b.val.val s,b.property s⟩

def toPic (V : Opens S) (a : ASections hf family surj dim V) : PicSections D family V := by
  let b := fun s : V => toPicGerm hf family surj dim s.val (a.val s)
  refine ⟨⟨fun s => (b s).val,?_⟩,fun s => (b s).property⟩
  intro s
  obtain ⟨U,hs,u,hu⟩ := a.property s
  obtain ⟨W,hw,l,hl⟩ := (expSections hf family surj dim U u).val.property ⟨s.val,hs⟩
  have i : U ⊓ W ≤ W := inf_le_right
  refine ⟨U ⊓ W,⟨hs,hw⟩,resH (pre_le family.continuous i) l,fun t ht => ?_⟩
  change (toPicGerm hf family surj dim t.val (a.val t)).val = _
  rw [hu t ht.1,abGerm.ofOpen_res i]
  rw [toPicGerm_orbit]
  exact (expSections_apply hf family surj dim U u ⟨t.val,ht.1⟩).symm.trans
    (hl ⟨t.val,ht.1⟩ ht.2)

def ofPic (V : Opens S) (b : PicSections D family V) : ASections hf family surj dim V := by
  refine ⟨fun t => (toPicGerm hf family surj dim t.val).symm (picValue (D := D) family b t),
    fun s => ?_⟩
  obtain ⟨U,hs,i,u,hu⟩ := exp_sections_local hf family surj dim V b s
  refine ⟨U,hs,u,fun t ht => ?_⟩
  apply (toPicGerm hf family surj dim t.val).symm_apply_eq.mpr
  exact (congrArg (fun c => picValue (D := D) family c ⟨t.val,ht⟩) hu).symm

def picIso (V : Opens S) : ASections hf family surj dim V ≃ PicSections D family V where
  toFun := toPic hf family surj dim V
  invFun := ofPic hf family surj dim V
  left_inv a := Subtype.ext (funext fun t =>
    (toPicGerm hf family surj dim t.val).symm_apply_apply (a.val t))
  right_inv b := Subtype.ext (Subtype.ext (funext fun t =>
    congrArg Subtype.val ((toPicGerm hf family surj dim t.val).apply_symm_apply
      (picValue (D := D) family b t))))

theorem picIso_orbit (V : Opens S) (u : BSections hf family V) :
    picIso hf family surj dim V (orbitSection hf family surj dim V u) =
      expSections hf family surj dim V u := rfl

theorem picIso_restrict {U V : Opens S} (i : U ≤ V) (a : ASections hf family surj dim V) :
    picIso hf family surj dim U (restrictA hf family surj dim i a) =
      abSectionsWithRes family.continuous (degreeZeroGroup D family) i
        (picIso hf family surj dim V a) := rfl

end WithRegular
end Torus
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

open scoped TensorProduct
open LocalSheaf
open Flat
open Picard
namespace Torus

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



/-- Pullback of B germs, written using the actual pullback on structure
sheaf cohomology. -/
def pullBGerm (t : T) (b : fiberQuotient hf family (g t)) : fiberQuotient hh family' t :=
  (quotientEquiv hh family' surj' dim' t).symm
    (pullStructureGerm q hf hh he hg t (quotientEquiv hf family surj dim (g t) b))

theorem pullBGerm_exp (t : T) (b : fiberQuotient hf family (g t)) :
    Exp hh family' surj' dim' t
        (pullBGerm hf family surj dim q hh he hg family' surj' dim' t b) =
      pullPicGerm D family Z family' q he t (Exp hf family surj dim (g t) b) := by
  change exponential Z F family' hh t
    (quotientEquiv hh family' surj' dim' t (pullBGerm hf family surj dim q hh he hg family' surj' dim' t b)) = _
  rw [pullBGerm,LinearEquiv.apply_symm_apply]
  exact (expPicGerm_pull D family Z family' q he t
    (oxAbEquiv E D hf (g t) (quotientEquiv hf family surj dim (g t) b))).symm

/-- The pullback is induced on the quotient by pullback of B,
without choosing global lifts. -/
def pullAGerm (t : T) : AGerm hf family surj dim (g t) → AGerm hh family' surj' dim' t :=
  Quotient.lift (fun b => orbit hh family' surj' dim' t
    (pullBGerm hf family surj dim q hh he hg family' surj' dim' t b)) (by
    intro x y h
    apply (toPicGerm hh family' surj' dim' t).injective
    rw [toPicGerm_orbit,toPicGerm_orbit,pullBGerm_exp,pullBGerm_exp]
    exact congrArg (pullPicGerm D family Z family' q he t)
      ((period_iff _ _ (period_exact hf family surj dim (g t)).2.1 x y).mpr h))

theorem pullAGerm_exp (t : T) (a : AGerm hf family surj dim (g t)) :
    toPicGerm hh family' surj' dim' t
      (pullAGerm hf family surj dim q hh he hg family' surj' dim' t a) =
    pullPicGerm D family Z family' q he t (toPicGerm hf family surj dim (g t) a) := by
  induction a using Quotient.inductionOn with | _ x =>
  exact pullBGerm_exp hf family surj dim q hh he hg family' surj' dim' t x

def pullA (V : Opens S) (a : ASections hf family surj dim V) :
    ASections hh family' surj' dim' (along g q.hg V) := by
  refine ⟨fun t => pullAGerm hf family surj dim q hh he hg family' surj' dim'
    t.val (a.val ⟨g t.val,t.property⟩),fun t => ?_⟩
  obtain ⟨U,ht,u,hu⟩ := a.property ⟨g t.val,t.property⟩
  refine ⟨along g q.hg U,ht,pullB hf family surj dim q hh he family' surj' dim' U u,
    fun v hv => ?_⟩
  exact congrArg (pullAGerm hf family surj dim q hh he hg family' surj' dim' v.val)
    (hu ⟨g v.val,v.property⟩ hv)

theorem pullA_orbit (V : Opens S) (u : BSections hf family V) :
    pullA hf family surj dim q hh he hg family' surj' dim' V
      (orbitSection hf family surj dim V u) =
    orbitSection hh family' surj' dim' _
      (pullB hf family surj dim q hh he family' surj' dim' V u) := rfl

theorem picIso_pull (V : Opens S) (a : ASections hf family surj dim V) :
    picIso hh family' surj' dim' _
      (pullA hf family surj dim q hh he hg family' surj' dim' V a) =
    pullPicSections D family Z family' q he V (picIso hf family surj dim V a) :=
  Subtype.ext (Subtype.ext (funext fun t => congrArg Subtype.val
    (pullAGerm_exp hf family surj dim q hh he hg family' surj' dim' t.val
      (a.val ⟨g t.val,t.property⟩))))

open ScalarHiggs RelativeDifferential

/-- F ×ₛ A on an analytic test family, as a sheaf of holomorphic
sections, with both factors computed on the test family. -/
abbrev ProductSections (V : Opens S) :=
  ↥(periodModule hf family V) × ASections hf family surj dim V

def dolIso (V : Opens S) : ProductSections hf family surj dim V ≃
    HiggsSections hf family surj dim V :=
  (Equiv.prodCongr (Equiv.refl _) (picIso hf family surj dim V)).trans
    (decompose hf family surj dim V).symm

theorem dolIso_apply (V : Opens S) (a : ProductSections hf family surj dim V) :
    decompose hf family surj dim V (dolIso hf family surj dim V a) =
      (a.1,picIso hf family surj dim V a.2) :=
  Equiv.apply_symm_apply _ _

theorem dolIso_restrict {U V : Opens S} (i : U ≤ V) (a : ProductSections hf family surj dim V) :
    dolIso hf family surj dim U (resPeriods hf family i a.1,restrictA hf family surj dim i a.2) =
      restrictHiggs hf family surj dim i (dolIso hf family surj dim V a) := by
  apply (decompose hf family surj dim U).injective
  rw [dolIso_apply,decompose_res,dolIso_apply,picIso_restrict]

theorem dolIso_pull (V : Opens S) (a : ProductSections hf family surj dim V) :
    dolIso hh family' surj' dim' _
      (pullPeriods hf family surj dim q hh he hg family' surj' dim' V a.1,
       pullA hf family surj dim q hh he hg family' surj' dim' V a.2) =
    pullHiggs hf family surj dim q hh he hg family' surj' dim' V
      (dolIso hf family surj dim V a) := by
  apply (decompose hh family' surj' dim' _).injective
  rw [dolIso_apply,decompose_pull,dolIso_apply,picIso_pull]

end WithRegular
end Torus
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
