import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Sites.Abelian
import NonlinearBKNMorphism.Cohomology.Sheaves.TangentSheaves
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Short exactness from kernels on sections and local lifting

For abelian sheaves a kernel is computed on each open set. A lift through
the last map need only exist on a neighborhood of each point. This criterion
applies to the Hom sequence of a locally holomorphically split tangent sequence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace NonlinearHodge.PaperGeometry.TangentSheafExactness

universe u

variable {X : TopCat.{u}}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-- The pointwise section kernels identify the first sheaf map with the
categorical kernel. The last map is epic by local lifting of sections. -/
theorem shortExact_of_local_lifts (S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hinj : ∀ U : Opens X, Function.Injective (S.f.hom.app (op U)))
    (hker : ∀ (U : Opens X) (b : S.X₂.obj.obj (op U)), S.g.hom.app (op U) b = 0 →
      ∃ a, S.f.hom.app (op U) a = b)
    (hlift : ∀ (U : Opens X) (t : S.X₃.obj.obj (op U)) (x : X), x ∈ U →
      ∃ (V : Opens X) (i : V ⟶ U), (∃ s, S.g.hom.app (op V) s = S.X₃.obj.map i.op t) ∧ x ∈ V) :
    S.ShortExact := by
  let forgetSheaf := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let P := S.map forgetSheaf
  have kernelOnPresheaves : IsLimit (KernelFork.ofι P.f P.zero) := by
    apply evaluationJointlyReflectsLimits
    intro U
    let ev := (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U
    let A := P.map ev
    haveI : Mono A.f := (AddCommGrpCat.mono_iff_injective _).2 (hinj U.unop)
    have hex : A.Exact := A.ab_exact_iff.2 (hker U.unop)
    exact (isLimitMapConeForkEquiv' ev P.zero).symm hex.fIsKernel
  have kernelOnSheaves : IsLimit (KernelFork.ofι S.f S.zero) := by
    apply isLimitOfReflects forgetSheaf
    exact (isLimitMapConeForkEquiv' forgetSheaf S.zero).symm kernelOnPresheaves
  haveI : CategoryTheory.Sheaf.IsLocallySurjective S.g :=
    ⟨fun {U} t x hx => hlift U t x hx⟩
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel kernelOnSheaves)
    (mono_of_isLimit_fork kernelOnSheaves) inferInstance

end NonlinearHodge.PaperGeometry.TangentSheafExactness

namespace NonlinearHodge.PaperGeometry.TangentSheaves.HolomorphicSequence

universe u

variable {X : TopCat.{u}} {E B : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  {p : (x : X) → E x →ₗ[ℂ] B x} (D : HolomorphicSequence p)

/-- Standard local splittings give local holomorphic lifts of every section. -/
theorem local_lift_of_splittings {ι : Type*} (U : ι → Opens X)
    (covers : ∀ x : X, ∃ i, x ∈ U i)
    (σ : (i : ι) → D.ambient.sections (U i))
    (right_inverse : ∀ i (x : U i), (p x).comp ((σ i).val x) = LinearMap.id)
    (regular_comp : ∀ (V : Opens X) (a : D.ambient.sections V) (b : D.base.sections V),
      D.ambient.pred (fun x => (a.val x).comp (b.val x)))
    (W : Opens X) (t : D.base.sections W) (x : X) (hx : x ∈ W) :
    ∃ (V : Opens X) (i : V ⟶ W), (∃ s : D.ambient.sections V,
      D.projection.hom.app (Opposite.op V) s = D.base.presheaf.map i.op t) ∧ x ∈ V := by
  obtain ⟨j, hj⟩ := covers x
  let V := U j ⊓ W
  let i : V ⟶ W := homOfLE inf_le_right
  let k : V ⟶ U j := homOfLE inf_le_left
  let a : D.ambient.sections V := D.ambient.presheaf.map k.op (σ j)
  let b : D.base.sections V := D.base.presheaf.map i.op t
  let lift : D.ambient.sections V := ⟨fun y => (a.val y).comp (b.val y), regular_comp V a b⟩
  refine ⟨V, i, ⟨lift, ?_⟩, ⟨hj, hx⟩⟩
  apply Subtype.ext
  funext y
  change (p y).comp (((σ j).val (k y)).comp (b.val y)) = b.val y
  rw [← LinearMap.comp_assoc]
  exact (congrArg (fun f => f.comp (b.val y)) (right_inverse j (k y))).trans
    (LinearMap.id_comp _)

variable  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-- A holomorphic splitting on each member of an open cover supplies the
local lift of any holomorphic endomorphism by precomposition. The kernel
part follows directly from the definition of vertical regular sections. -/
theorem shortExact_of_splittings {ι : Type*} (U : ι → Opens X)
    (covers : ∀ x : X, ∃ i, x ∈ U i)
    (σ : (i : ι) → D.ambient.sections (U i))
    (right_inverse : ∀ i (x : U i), (p x).comp ((σ i).val x) = LinearMap.id)
    (regular_comp : ∀ (V : Opens X) (a : D.ambient.sections V) (b : D.base.sections V),
      D.ambient.pred (fun x => (a.val x).comp (b.val x))) :
    D.shortComplex.ShortExact := by
  apply TangentSheafExactness.shortExact_of_local_lifts D.shortComplex
    D.inclusion_injective D.exact_on_sections
  exact D.local_lift_of_splittings U covers σ right_inverse regular_comp

end NonlinearHodge.PaperGeometry.TangentSheaves.HolomorphicSequence
