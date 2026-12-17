import ComplexFiberBundle.Cohomology.Sheaves.SheafComparison
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# A degree-one vanishing criterion for an abelian sheaf

An embedding into an injective sheaf reduces the first sheaf cohomology group
to the problem of lifting global sections through its cokernel.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace NonlinearHodge.PaperGeometry.SheafH1Vanishing

open SheafComparison

universe u w v

variable {X : Type u} [TopologicalSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [HasExt.{v} (AbSheaf.{u,w} X)]

/-- For a short exact sequence with injective middle sheaf, vanishing of actual
sheaf cohomology in degree one is equivalent to lifting all global sections of
the quotient. -/
theorem subsingleton_iff_surjective {S : ShortComplex (AbSheaf.{u,w} X)}
    (hS : S.ShortExact) [Injective S.X₂] :
    Subsingleton (Sheaf.H.{v} S.X₁ 1) ↔
      Function.Surjective (S.g.hom.app (op ⊤)) := by
  constructor
  · intro h s
    exact (boundary_eq_zero_iff_lift_section hS s).1 (h.elim _ _)
  · intro lift
    suffices vanish : ∀ y : Sheaf.H.{v} S.X₁ 1, y = 0 from
      ⟨fun x y => (vanish x).trans (vanish y).symm⟩
    intro y
    change Ext.{v} (IntegerSheaf X) S.X₁ 1 at y
    have killed : y.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₁ (IntegerSheaf X) hS y killed (zero_add 1)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective e
    have zero := (boundary_eq_zero_iff_lift_section hS (sectionEquiv S.X₃ g)).2 (lift _)
    rw [← he]
    simpa only [boundaryOfSection, Equiv.symm_apply_apply] using zero

/-- The canonical short exact sequence from an injective presentation of a sheaf. -/
abbrev injectiveSequence (F : AbSheaf.{u,w} X) [EnoughInjectives (AbSheaf.{u,w} X)] :
    ShortComplex (AbSheaf.{u,w} X) :=
  ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))

omit [HasExt.{v} (AbSheaf.{u,w} X)] in
theorem injectiveSequence_shortExact (F : AbSheaf.{u,w} X)
    [EnoughInjectives (AbSheaf.{u,w} X)] : (injectiveSequence F).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)) }

/-- A single lifting problem characterizes vanishing once the sheaf category
has enough injectives. -/
theorem subsingleton_iff_injective_cokernel_surjective (F : AbSheaf.{u,w} X)
    [EnoughInjectives (AbSheaf.{u,w} X)] :
    Subsingleton (Sheaf.H.{v} F 1) ↔
      Function.Surjective ((cokernel.π (Injective.ι F)).hom.app (op ⊤)) :=
  subsingleton_iff_surjective (injectiveSequence_shortExact F)

/-- All extensions of the constant integer sheaf by the indicated sheaf have
a section of their quotient map. -/
def IntegerExtensionsSplit (F : AbSheaf.{u,w} X) : Prop :=
  ∀ (M : AbSheaf.{u,w} X) (i : F ⟶ M) (q : M ⟶ IntegerSheaf.{u,w} X)
    (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact →
      ∃ s : IntegerSheaf.{u,w} X ⟶ M, s ≫ q = 𝟙 _

omit [HasExt.{v} (AbSheaf.{u,w} X)] in
/-- Pulling back along a global section of the quotient produces an extension
of the integer sheaf with the original kernel. A splitting of this extension
is a lift of the given global section. -/
theorem surjective_of_integerExtensionsSplit {S : ShortComplex (AbSheaf.{u,w} X)}
    (hS : S.ShortExact) (splits : IntegerExtensionsSplit S.X₁) :
    Function.Surjective (S.g.hom.app (op ⊤)) := by
  haveI := hS.mono_f
  haveI := hS.epi_g
  intro z
  let t := (sectionEquiv S.X₃).symm z
  let i : S.X₁ ⟶ pullback S.g t :=
    pullback.lift S.f 0 (by simp)
  let q := pullback.snd S.g t
  have w : i ≫ q = 0 := by simp [i, q]
  haveI : Mono i := mono_of_mono_fac (show i ≫ pullback.fst S.g t = S.f by simp [i])
  have hT : (ShortComplex.mk i q w).ShortExact := by
    refine { exact := ShortComplex.exact_of_f_is_kernel _ ?_,
             mono_f := ‹Mono i›, epi_g := (inferInstance : Epi (pullback.snd S.g t)) }
    apply KernelFork.IsLimit.ofι' i w
    intro A k hk
    have hk' : (k ≫ pullback.fst S.g t) ≫ S.g = 0 := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (k ≫ q) ≫ t = 0
      rw [hk, zero_comp]
    refine ⟨hS.exact.lift _ hk', pullback.hom_ext ?_ ?_⟩
    · simp [i]
    · simpa [i, q] using hk.symm
  obtain ⟨s, hs⟩ := splits _ i q w hT
  have lift : (s ≫ pullback.fst S.g t) ≫ S.g = t := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (s ≫ q) ≫ t = t
    rw [hs, Category.id_comp]
  refine ⟨sectionEquiv S.X₂ (s ≫ pullback.fst S.g t), ?_⟩
  rw [← sectionEquiv_naturality, lift]
  exact (sectionEquiv S.X₃).apply_symm_apply z

/-- With enough injectives, vanishing of the derived sheaf cohomology group
is equivalent to the splitting of every extension of the constant integers.
The reverse implication uses the injective embedding and its pullbacks. -/
theorem subsingleton_iff_integerExtensionsSplit (F : AbSheaf.{u,w} X)
    [EnoughInjectives (AbSheaf.{u,w} X)] :
    Subsingleton (Sheaf.H.{v} F 1) ↔ IntegerExtensionsSplit F := by
  constructor
  · intro h M i q w hS
    let s := sectionEquiv (IntegerSheaf.{u,w} X) (𝟙 _)
    obtain ⟨l, hl⟩ := (boundary_eq_zero_iff_lift hS s).1 (h.elim _ _)
    exact ⟨l, by simpa [s] using hl⟩
  · intro splits
    exact (subsingleton_iff_injective_cokernel_surjective F).2
      (surjective_of_integerExtensionsSplit (injectiveSequence_shortExact F) splits)

end NonlinearHodge.PaperGeometry.SheafH1Vanishing
