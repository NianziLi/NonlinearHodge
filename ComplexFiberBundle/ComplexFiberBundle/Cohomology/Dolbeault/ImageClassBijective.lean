import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultImage

/-! # The degree-one comparison on classes with locally exact representatives -/

noncomputable section

open CategoryTheory TopologicalSpace
namespace NonlinearHodge.PaperGeometry.AnalyticResolution.Inputs

open CoverDolbeault TangentSheaves DolbeaultExtension SheafComparison CategoryTheory.Abelian

universe u e
variable {X : TopCat.{u}} {E B W H : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    {p : (x : X) → E x →ₗ[ℂ] B x} {seq : HolomorphicSequence p}
    {P₀ : Forms (Coeff p)} {Q₁ : Forms (Form p W)} {T : Forms H}
    {data : DolbeaultData P₀ Q₁ T} (I : Inputs data seq)
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [HasExt.{e} (AbSheaf.{u,u} X)]

/-- Two locally exact classes agree in global Dolbeault cohomology whenever
their images agree in sheaf cohomology. -/
theorem imageClass_injective (hS : I.imageResolution.shortComplex.ShortExact) :
    Function.Injective (imageClass.{u,e} I hS) := by
  rintro ⟨_, r, rfl⟩ ⟨_, s, rfl⟩ h
  rw [I.imageClass_classOf hS, I.imageClass_classOf hS] at h
  exact Subtype.ext ((I.imageBoundary_eq_iff hS r s).1 h)

/-- If the smooth sheaf has vanishing first cohomology, every class in
sheaf cohomology is the signed boundary of a locally exact global form. -/
theorem imageClass_surjective (hS : I.imageResolution.shortComplex.ShortExact)
    (acyclic : Subsingleton (Sheaf.H.{e} I.imageResolution.smooth.sheaf 1)) :
    Function.Surjective (imageClass.{u,e} I hS) := by
  intro y
  let S := I.imageResolution.shortComplex
  change Ext.{e} (IntegerSheaf X) S.X₁ 1 at y
  have killed : y.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := acyclic.elim _ _
  obtain ⟨e', he⟩ := Ext.covariant_sequence_exact₁ (IntegerSheaf X) hS y killed (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective e'
  let z := sectionEquiv S.X₃ g
  refine ⟨⟨GlobalDolbeault.classOf data (I.asClosed (-z)), -z, rfl⟩, ?_⟩
  erw [I.imageClass_classOf hS (-z), neg_neg]
  change (Ext.mk₀ ((sectionEquiv S.X₃).symm (sectionEquiv S.X₃ g))).comp _ _ = y
  simpa only [Equiv.symm_apply_apply] using he

theorem imageClass_bijective (hS : I.imageResolution.shortComplex.ShortExact)
    (acyclic : Subsingleton (Sheaf.H.{e} I.imageResolution.smooth.sheaf 1)) :
    Function.Bijective (imageClass.{u,e} I hS) :=
  ⟨I.imageClass_injective hS, I.imageClass_surjective hS acyclic⟩

end NonlinearHodge.PaperGeometry.AnalyticResolution.Inputs
