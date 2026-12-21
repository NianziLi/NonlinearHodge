import NonlinearBKNMorphism.Cohomology.Dolbeault.AnalyticResolution

/-! # The local image of the Dolbeault differential -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace
namespace NonlinearHodge.PaperGeometry.AnalyticResolution

open CoverDolbeault TangentSheaves DolbeaultExtension

universe u
variable {X : TopCat.{u}}
variable {F G H : X → Type u} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
variable {P : Forms F} {Q : Forms G} {T : Forms H} (D : DolbeaultData P Q T)

/-- Germwise image of the degree-zero differential, phrased in pointwise
values so it makes sense before checking regularity of the form. -/
def LocallyExact (U : Opens X) (s : Raw G U) : Prop :=
  ∀ x : U, ∃ (V : Opens X) (_ : x.val ∈ V) (j : V ≤ U) (t : Section P V),
    (D.d0 V t).val = restrictFn j s

theorem LocallyExact.restrict {U V : Opens X} {s : Raw G U}
    (h : LocallyExact D U s) (j : V ≤ U) : LocallyExact D V (restrictFn j s) := by
  intro x
  obtain ⟨W, hx, i, t, ht⟩ := h ⟨x.val, j x.property⟩
  let L := V ⊓ W
  let a : L ≤ V := inf_le_left
  let b : L ≤ W := inf_le_right
  refine ⟨L, ⟨x.property, hx⟩, a, CoverDolbeault.restrict P b t, ?_⟩
  rw [← D.restrict_d0]
  exact congrArg (restrictFn b) ht

theorem locallyExact_d0 (U : Opens X) (t : Section P U) :
    LocallyExact D U (D.d0 U t).val :=
  fun x => ⟨U, x.property, le_rfl, t, rfl⟩

theorem locallyExact_neg {U : Opens X} {s : Raw G U}
    (h : LocallyExact D U s) : LocallyExact D U (-s) := by
  intro x
  obtain ⟨V, hx, j, t, ht⟩ := h x
  refine ⟨V, hx, j, -t, ?_⟩
  rw [map_neg]
  exact congrArg Neg.neg ht

theorem locallyExact_add {U : Opens X} {s r : Raw G U}
    (hs : LocallyExact D U s) (hr : LocallyExact D U r) : LocallyExact D U (s + r) := by
  intro x
  obtain ⟨V, hxV, j, t, ht⟩ := hs x
  obtain ⟨W, hxW, k, w, hw⟩ := hr x
  let L := V ⊓ W
  let a : L ≤ V := inf_le_left
  let b : L ≤ W := inf_le_right
  refine ⟨L, ⟨hxV, hxW⟩, a.trans j, restrict P a t + restrict P b w, ?_⟩
  rw [map_add, ← D.restrict_d0, ← D.restrict_d0]
  exact congrArg₂ HAdd.hAdd (congrArg (restrictFn a) ht) (congrArg (restrictFn b) hw)

/-- The image sheaf is defined by local lifts of the actual differential. -/
def imageSheaf : RegularSections G where
  pred {U} := LocallyExact D U
  res i _s h := h.restrict D (leOfHom i)
  locality s hs := by
    intro x
    obtain ⟨V, hx, i, h⟩ := hs x
    obtain ⟨W, hxW, j, t, ht⟩ := h ⟨x.val, hx⟩
    exact ⟨W, hxW, j.trans (leOfHom i), t, ht⟩
  zero_mem U := by simpa using locallyExact_d0 D U 0
  add_mem := locallyExact_add D
  neg_mem := locallyExact_neg D

def imageDbar (loc : Local P) : (regularSheaf P loc).sheaf ⟶ (imageSheaf D).sheaf where
  hom := {
    app := fun U => AddCommGrpCat.ofHom {
      toFun := fun s => ⟨(D.d0 U.unop ⟨s.val,s.property⟩).val,
        locallyExact_d0 D U.unop ⟨s.val,s.property⟩⟩
      map_zero' := Subtype.ext (congrArg (fun z : Section Q U.unop => z.val) ((D.d0 U.unop).map_zero))
      map_add' s t := Subtype.ext (congrArg (fun z : Section Q U.unop => z.val)
        ((D.d0 U.unop).map_add (⟨s.val,s.property⟩ : Section P _) ⟨t.val,t.property⟩)) }
    naturality := by
      intro U V i
      apply AddCommGrpCat.ext
      intro s
      apply Subtype.ext
      exact congrArg (fun z : Section Q V.unop => z.val)
        (D.restrict_d0 (leOfHom i.unop) ⟨s.val,s.property⟩).symm }

variable {E B W : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  {p : (x : X) → E x →ₗ[ℂ] B x} {seq : HolomorphicSequence p}
  {P₀ : Forms (Coeff p)} {Q₁ : Forms (Form p W)}
  {data : DolbeaultData P₀ Q₁ T}

namespace Inputs

variable (I : Inputs data seq)

def imageResolution : Resolution seq W where
  smooth := regularSheaf P₀ I.localSmooth
  closed := imageSheaf data
  holSmooth := I.holSmooth
  dbar := imageDbar data I.localSmooth
  dbar_hol := by
    ext U a
    apply Subtype.ext
    exact congrArg (fun z : Section Q₁ U.unop => z.val)
      (I.dbarHol ⟨a.val, I.holSmooth a.val a.property⟩ a.property)

theorem imageShortExact [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    (kernelHol : ∀ (U : Opens X) (s : Section P₀ U), data.d0 U s = 0 →
      seq.coefficient.pred s.val) : I.imageResolution.shortComplex.ShortExact := by
  apply TangentSheafExactness.shortExact_of_local_lifts
  · intro U a b hab
    exact Subtype.ext (congrArg (fun z : I.imageResolution.smooth.sections U => z.val) hab)
  · intro U b hb
    have h : data.d0 U ⟨b.val,b.property⟩ = 0 :=
      Subtype.ext (congrArg (fun z : I.imageResolution.closed.sections U => z.val) hb)
    exact ⟨⟨b.val,kernelHol U ⟨b.val,b.property⟩ h⟩, rfl⟩
  · intro U t x hx
    obtain ⟨V, hxV, h, s, hs⟩ := t.property ⟨x, hx⟩
    exact ⟨V, homOfLE h, ⟨⟨s.val,s.property⟩, Subtype.ext hs⟩, hxV⟩

open SheafComparison SignedDolbeaultClass

/-- An image-sheaf section is closed because it is locally a derivative. -/
def asClosed (r : I.imageResolution.closed.sections ⊤) : GlobalDolbeault.Closed data := by
  have h : r.val ∈ closedSections data ⊤ := by
    apply closed_local data I.localOne
    intro x
    obtain ⟨V, hx, j, t, ht⟩ := r.property x
    refine ⟨V, hx, j, (mem_closedSections data).2 ?_⟩
    rw [← ht]
    exact ⟨(data.d0 V t).property, data.square_zero V t⟩
  let witness := (mem_closedSections data).1 h
  exact ⟨⟨r.val, witness.choose⟩, witness.choose_spec⟩

theorem asClosed_val (r : I.imageResolution.closed.sections ⊤) :
    (I.asClosed r).val.val = r.val := by
  rfl

universe e
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [HasExt.{e} (AbSheaf.{u,u} X)]

/-- Equality of the connecting classes of two locally exact forms is
precisely equality in the already defined global Dolbeault quotient. -/
theorem imageBoundary_eq_iff (hS : I.imageResolution.shortComplex.ShortExact)
    (r s : I.imageResolution.closed.sections ⊤) :
    boundaryOfSection.{u,u,e} hS (-r) = boundaryOfSection hS (-s) ↔
      GlobalDolbeault.classOf data (I.asClosed r) = GlobalDolbeault.classOf data (I.asClosed s) := by
  let b := boundaryHom.{u,e} hS
  change b (-r) = b (-s) ↔ _
  erw [map_neg, map_neg, neg_inj, eq_comm (a := b r) (b := b s), ← sub_eq_zero, ← map_sub]
  change boundaryOfSection hS (s - r) = 0 ↔ _
  erw [boundary_eq_zero_iff_lift_section, GlobalDolbeault.class_eq_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨t.val, t.property⟩, Subtype.ext ?_⟩
    exact congrArg (fun a : I.imageResolution.closed.sections ⊤ => a.val) ht
  · rintro ⟨t, ht⟩
    refine ⟨⟨t.val, t.property⟩, Subtype.ext ?_⟩
    exact congrArg (fun a : Section Q₁ ⊤ => a.val) ht

/-- The signed comparison on the subset of Dolbeault classes with locally
exact representatives. -/
def imageClass (hS : I.imageResolution.shortComplex.ShortExact) :
    Set.range (fun r => GlobalDolbeault.classOf data (I.asClosed r)) →
      Sheaf.H.{e} seq.coefficient.sheaf 1 :=
  fun c => boundaryOfSection.{u,u,e} hS (-c.property.choose)

@[simp] theorem imageClass_classOf (hS : I.imageResolution.shortComplex.ShortExact)
    (r : I.imageResolution.closed.sections ⊤) :
    I.imageClass hS ⟨GlobalDolbeault.classOf data (I.asClosed r), r, rfl⟩ =
      boundaryOfSection.{u,u,e} hS (-r) := by
  let witness : ∃ s : I.imageResolution.closed.sections ⊤,
      GlobalDolbeault.classOf data (I.asClosed s) = GlobalDolbeault.classOf data (I.asClosed r) :=
    ⟨r, rfl⟩
  change boundaryOfSection hS (-witness.choose) = boundaryOfSection hS (-r)
  exact (I.imageBoundary_eq_iff hS _ _).2 witness.choose_spec

end Inputs
end NonlinearHodge.PaperGeometry.AnalyticResolution
