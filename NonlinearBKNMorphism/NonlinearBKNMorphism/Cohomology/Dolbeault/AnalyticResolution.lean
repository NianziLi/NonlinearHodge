import NonlinearBKNMorphism.Cohomology.Dolbeault.SignedDolbeaultClass
import NonlinearBKNMorphism.Cohomology.Sheaves.TangentSheafExactness

/-! # The short Dolbeault resolution on the same sheaves of forms
Smoothness is local in degrees zero and one. Closedness of a one-form is
then proved to be local by restriction of the given degree-one differential.
Local solvability in degree one and the kernel criterion in degree zero yield
short exactness of the constructed sheaf sequence.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace
namespace NonlinearHodge.PaperGeometry.AnalyticResolution

open CoverDolbeault TangentSheaves DolbeaultExtension

universe u
variable {X : TopCat.{u}}
variable {F G H : X → Type u} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]

/-- Open-set locality of the regular sections. -/
def Local (P : Forms F) : Prop :=
  ∀ {U : Opens X} (s : Raw F U),
    (∀ x : U, ∃ (V : Opens X) (_ : x.val ∈ V) (h : V ≤ U),
      restrictFn h s ∈ P.regular V) → s ∈ P.regular U

def regularSheaf (P : Forms F) (loc : Local P) : RegularSections F where
  pred {U} s := s ∈ P.regular U
  res i s h := P.restrict_mem (leOfHom i) s h
  locality s hs := loc s fun x => by
    obtain ⟨V, hx, i, h⟩ := hs x
    exact ⟨V, hx, leOfHom i, h⟩
  zero_mem U := (P.regular U).zero_mem
  add_mem := (P.regular _).add_mem
  neg_mem := (P.regular _).neg_mem

variable {P : Forms F} {Q : Forms G} {T : Forms H} (D : DolbeaultData P Q T)

def closedSections (U : Opens X) : Submodule ℂ (Raw G U) :=
  (LinearMap.ker (D.d1 U)).map (Q.regular U).subtype

theorem mem_closedSections {U : Opens X} {s : Raw G U} :
    s ∈ closedSections D U ↔ ∃ h : s ∈ Q.regular U, D.d1 U ⟨s,h⟩ = 0 := by
  constructor
  · rintro ⟨⟨t, ht⟩, h, rfl⟩
    exact ⟨ht, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨s, h⟩, h', rfl⟩

def closedForms : Forms G where
  regular := closedSections D
  restrict_mem {U V} h s hs := by
    obtain ⟨hm, hc⟩ := (mem_closedSections D).1 hs
    apply (mem_closedSections D).2
    refine ⟨Q.restrict_mem h _ hm, ?_⟩
    change D.d1 U (restrict Q h ⟨s, hm⟩) = 0
    rw [← D.restrict_d1, hc, map_zero]

theorem closed_local (loc : Local Q) : Local (closedForms D) := by
  intro U s hs
  have hq : s ∈ Q.regular U := by
    apply loc
    intro x
    obtain ⟨V, hx, h, hc⟩ := hs x
    exact ⟨V, hx, h, ((mem_closedSections D).1 hc).choose⟩
  apply (mem_closedSections D).2
  refine ⟨hq, Subtype.ext (funext fun x => ?_)⟩
  obtain ⟨V, hx, h, hc⟩ := hs x
  obtain ⟨hr, hzero⟩ := (mem_closedSections D).1 hc
  have eq := D.restrict_d1 h (⟨s, hq⟩ : Section Q U)
  rw [show D.d1 V (restrict Q h ⟨s,hq⟩) = 0 from hzero] at eq
  exact congrArg (fun t : Section T V => t.val ⟨x.val,hx⟩) eq

def sheafDbar (locP : Local P) (locQ : Local Q) :
    (regularSheaf P locP).sheaf ⟶ (regularSheaf (closedForms D) (closed_local D locQ)).sheaf where
  hom := {
    app := fun U => AddCommGrpCat.ofHom {
      toFun := fun s => ⟨(D.d0 U.unop ⟨s.val,s.property⟩).val, (mem_closedSections D).2
        ⟨(D.d0 U.unop ⟨s.val,s.property⟩).property, D.square_zero U.unop _⟩⟩
      map_zero' := Subtype.ext (congrArg (fun z : Section Q U.unop => z.val) ((D.d0 U.unop).map_zero))
      map_add' s t := Subtype.ext (congrArg (fun z : Section Q U.unop => z.val)
        ((D.d0 U.unop).map_add (⟨s.val,s.property⟩ : Section P _) ⟨t.val,t.property⟩)) }
    naturality := by
      intro U V i
      apply AddCommGrpCat.ext
      intro s
      apply Subtype.ext
      exact congrArg (fun z : Section Q V.unop => z.val) (D.restrict_d0 (leOfHom i.unop) ⟨s.val,s.property⟩).symm }

variable {E B W : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  {p : (x : X) → E x →ₗ[ℂ] B x} {seq : HolomorphicSequence p}
  {P₀ : Forms (Coeff p)} {Q₁ : Forms (Form p W)}

/-- Regularity and holomorphicity data needed to construct the resolution.
The two differential identities on sections are supplied by `D` itself. -/
structure Inputs (D : DolbeaultData P₀ Q₁ T) (seq : HolomorphicSequence p) : Prop where
  localSmooth : Local P₀
  localOne : Local Q₁
  holSmooth : ∀ {U : Opens X} (s : Raw (Coeff p) U), seq.coefficient.pred s → s ∈ P₀.regular U
  dbarHol : ∀ {U : Opens X} (s : Section P₀ U), seq.coefficient.pred s.val → D.d0 U s = 0

namespace Inputs

variable {data : DolbeaultData P₀ Q₁ T} (I : Inputs data seq)

def resolution : Resolution seq W where
  smooth := regularSheaf P₀ I.localSmooth
  closed := regularSheaf (closedForms data) (closed_local data I.localOne)
  holSmooth := I.holSmooth
  dbar := sheafDbar data I.localSmooth I.localOne
  dbar_hol := by
    ext U a
    apply Subtype.ext
    exact congrArg (fun z : Section Q₁ U.unop => z.val) (I.dbarHol ⟨a.val,I.holSmooth a.val a.property⟩ a.property)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The maps to the analytic resolution on global sections keep pointwise values. -/
def sectionMaps : SignedDolbeaultClass.SectionMaps data I.resolution.shortComplex where
  smooth t := ⟨t.val, t.property⟩
  closed := {
    toFun := fun r => ⟨r.val.val, (mem_closedSections data).2 ⟨r.val.property,r.property⟩⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  dbar_compat _ := rfl

theorem closed_apply (r : GlobalDolbeault.Closed data) (x : (⊤ : Opens X)) :
    (I.sectionMaps.closed r).val x = r.val.val x := rfl

/-- The kernel test for smooth degree-zero sections and the local
Dolbeault–Poincaré lemma for closed degree-one forms suffice for exactness. -/
theorem shortExact [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    (kernelHol : ∀ (U : Opens X) (s : Section P₀ U), data.d0 U s = 0 →
      seq.coefficient.pred s.val)
    (localPrimitives : ∀ (U : Opens X) (r : Section Q₁ U), data.d1 U r = 0 →
      ∀ x : U, ∃ (V : Opens X) (_ : x.val ∈ V) (h : V ≤ U) (t : Section P₀ V),
        data.d0 V t = restrict Q₁ h r) :
    I.resolution.shortComplex.ShortExact := by
  apply TangentSheafExactness.shortExact_of_local_lifts
  · intro U a b hab
    exact Subtype.ext (congrArg (fun z : I.resolution.smooth.sections U => z.val) hab)
  · intro U b hb
    have h : data.d0 U ⟨b.val,b.property⟩ = 0 :=
      Subtype.ext (congrArg (fun z : I.resolution.closed.sections U => z.val) hb)
    exact ⟨⟨b.val,kernelHol U ⟨b.val,b.property⟩ h⟩, rfl⟩
  · intro U t x hx
    obtain ⟨hr, hclosed⟩ := (mem_closedSections data).1 t.property
    obtain ⟨V, hxV, h, s, hs⟩ := localPrimitives U ⟨t.val,hr⟩ hclosed ⟨x,hx⟩
    exact ⟨V, homOfLE h, ⟨⟨s.val,s.property⟩, Subtype.ext (congrArg (fun z : Section Q₁ V => z.val) hs)⟩, hxV⟩

open SheafComparison SignedDolbeaultClass CategoryTheory.Abelian

universe v
/-- Closed global forms and global sections of the kernel sheaf have the same values. -/
theorem sectionMaps_closed_surjective :
    Function.Surjective I.sectionMaps.closed := by
  intro s
  obtain ⟨hs, hclosed⟩ := (mem_closedSections data).1 s.property
  exact ⟨⟨⟨s.val,hs⟩,hclosed⟩, rfl⟩

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [HasExt.{v} (AbSheaf.{u,u} X)]

/-- Two global closed forms with the same boundary class differ by the
Dolbeault derivative of a single global section. This uses no acyclicity. -/
theorem realization_injective (hS : I.resolution.shortComplex.ShortExact) :
    Function.Injective (SignedDolbeaultClass.realization.{u,v} data hS I.sectionMaps) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro c d h
  change boundaryHom.{u,v} hS (-(I.sectionMaps.closed c)) =
    boundaryHom hS (-(I.sectionMaps.closed d)) at h
  simp only [map_neg, neg_inj] at h
  have zero : boundaryHom.{u,v} hS (I.sectionMaps.closed d - I.sectionMaps.closed c) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨t, ht⟩ := (boundary_eq_zero_iff_lift_section hS _).1 zero
  apply Quotient.sound
  refine ⟨⟨t.val,t.property⟩, Subtype.ext ?_⟩
  exact congrArg (fun z : I.resolution.closed.sections ⊤ => z.val) ht

/-- If the first sheaf cohomology of smooth sections vanishes, exactness of
the genuine Ext sequence gives a closed representative of every sheaf class.
For smooth bundles on paracompact manifolds this extra hypothesis follows
from acyclicity of their fine sheaves. -/
theorem realization_surjective (hS : I.resolution.shortComplex.ShortExact)
    (acyclic : Subsingleton (Sheaf.H.{v} I.resolution.smooth.sheaf 1)) :
    Function.Surjective (SignedDolbeaultClass.realization.{u,v} data hS I.sectionMaps) := by
  intro y
  let S := I.resolution.shortComplex
  change Ext.{v} (IntegerSheaf X) S.X₁ 1 at y
  have killed : y.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := acyclic.elim _ _
  obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₁ (IntegerSheaf X) hS y killed (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective e
  let z := sectionEquiv S.X₃ g
  obtain ⟨r, hr⟩ := I.sectionMaps_closed_surjective (-z)
  refine ⟨GlobalDolbeault.classOf data r, ?_⟩
  rw [realization_classOf, hr, neg_neg]
  change (Ext.mk₀ ((sectionEquiv S.X₃).symm (sectionEquiv S.X₃ g))).comp _ _ = y
  simpa only [Equiv.symm_apply_apply] using he

theorem realization_bijective (hS : I.resolution.shortComplex.ShortExact)
    (acyclic : Subsingleton (Sheaf.H.{v} I.resolution.smooth.sheaf 1)) :
    Function.Bijective (SignedDolbeaultClass.realization.{u,v} data hS I.sectionMaps) :=
  ⟨I.realization_injective hS, I.realization_surjective hS acyclic⟩

end Inputs

end NonlinearHodge.PaperGeometry.AnalyticResolution
