import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Module.Pi

noncomputable section
open Filter Topology TopologicalSpace
open scoped TensorProduct

namespace ComplexFiberBundle.Geometry.PeriodMaps.LocalSheaf

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {E F : S → Type*}

/-- Germwise criterion for an assignment of stalk values to be a section
near a point. Only values in some neighbourhood are relevant. -/
abbrev Reg (E : S → Type*) := S → (∀ y, E y) → Prop

/-- A presentation by stalks: every value lifts, and two lifts of the
same value agree as germs. -/
structure Good (P : Reg E) : Prop where
  congr : ∀ {x u v}, (∀ᶠ y in 𝓝 x, u y = v y) → P x u → P x v
  nearby : ∀ {x u}, P x u → ∀ᶠ y in 𝓝 x, P y u
  full : ∀ x (e : E x), ∃ u, P x u ∧ u x = e
  separated : ∀ {x u v}, P x u → P x v → u x = v x → ∀ᶠ y in 𝓝 x, u y = v y

variable {P : Reg E} {Q : Reg F}

/-- Inverse image is locally obtained by pulling back a section. -/
def inverse (g : T → S) (P : Reg E) : Reg (fun t => E (g t)) :=
  fun t v => ∃ u, P (g t) u ∧ ∀ᶠ z in 𝓝 t, u (g z) = v z

theorem Good.inverse {g : T → S} (hP : Good P) (hg : Continuous g) :
    Good (LocalSheaf.inverse g P) where
  congr := by
    rintro t v w h ⟨u,hu,he⟩
    refine ⟨u,hu,?_⟩
    filter_upwards [he,h] with z hz heq using hz.trans heq
  nearby := by
    rintro t v ⟨u,hu,he⟩
    filter_upwards [hg.continuousAt.eventually (hP.nearby hu), eventually_eventually_nhds.mpr he]
      with z hz hloc using ⟨u,hz,hloc⟩
  full := by
    intro t a
    obtain ⟨u,hu,he⟩ := hP.full (g t) a
    exact ⟨fun z => u (g z),⟨u,hu,Eventually.of_forall fun _ => rfl⟩,he⟩
  separated := by
    rintro t u v ⟨u',hu,eu⟩ ⟨v',hv,ev⟩ h
    have e := hP.separated hu hv (eu.self_of_nhds.trans (h.trans ev.self_of_nhds.symm))
    filter_upwards [hg.continuousAt.eventually e,eu,ev] with z hz hu' hv'
    exact hu'.symm.trans (hz.trans hv')

/-- Transfer a presentation along pointwise bijections preserving and
reflecting the germwise section criterion. -/
theorem good_of_equiv (hQ : Good Q) (e : ∀ x, E x ≃ F x)
    (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y))) : Good P where
  congr := by
    intro x u v h hu
    apply (he x v).mpr
    refine hQ.congr ?_ ((he x u).mp hu)
    filter_upwards [h] with y hy using congrArg (e y) hy
  nearby := by
    intro x u hu
    exact (hQ.nearby ((he x u).mp hu)).mono fun y hy => (he y u).mpr hy
  full := by
    intro x a
    obtain ⟨v,hv,h⟩ := hQ.full x (e x a)
    refine ⟨fun y => (e y).symm (v y), (he x _).mpr ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hv
    · simp only [h,Equiv.symm_apply_apply]
  separated := by
    intro x u v hu hv h
    have h' := hQ.separated ((he x u).mp hu) ((he x v).mp hv) (congrArg (e x) h)
    exact h'.mono fun y hy => (e y).injective hy

section Tensor

variable {A : S → Type*} (R : S → Type*) [∀ x, CommRing (R x)] [∀ x, CommRing (A x)]
  [∀ x, Algebra (R x) (A x)] [∀ x, AddCommGroup (E x)] [∀ x, Module (R x) (E x)]

/-- The tensor sheaf is locally a finite sum of products of sections.
The number and factors of the summands can vary from patch to patch. -/
def tensor (PA : Reg A) (PE : Reg E) : Reg (fun x => A x ⊗[R x] E x) :=
  fun x u => ∃ n : ℕ, ∃ a : Fin n → ∀ y, A y, ∃ b : Fin n → ∀ y, E y,
    (∀ i, PA x (a i)) ∧ (∀ i, PE x (b i)) ∧
      ∀ᶠ y in 𝓝 x, (∑ i, a i y ⊗ₜ[R y] b i y) = u y

variable {PA : Reg A} {PE : Reg E}

/-- Every stalk tensor is the value of a finite sum of products of sections. -/
theorem tensor_full (hA : Good PA) (hE : Good PE) (x : S) (z : A x ⊗[R x] E x) :
    ∃ u, tensor R PA PE x u ∧ u x = z := by
  classical
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset z
  let f := (Fintype.equivFin ↥s).symm
  choose a ha ea using fun i => hA.full x (f i).val.1
  choose b hb eb using fun i => hE.full x (f i).val.2
  refine ⟨fun y => ∑ i, a i y ⊗ₜ[R y] b i y,
    ⟨_,a,b,ha,hb,Eventually.of_forall fun _ => rfl⟩, ?_⟩
  simp only [ea,eb]
  exact (f.sum_comp (fun p => p.val.1 ⊗ₜ[R x] p.val.2)).trans
    ((Finset.sum_coe_sort s (fun p => p.1 ⊗ₜ[R x] p.2)).trans hs.symm)

variable [∀ x, AddCommGroup (F x)] {PF : Reg F}

omit [TopologicalSpace S] in
private theorem regular_sum {ι : Type*} (x : S) (s : Finset ι) (f : ι → ∀ y, F y)
    (h : ∀ i, PF x (f i)) (h0 : ∀ x, PF x (fun _ => 0))
    (hadd : ∀ x u v, PF x u → PF x v → PF x (fun y => u y + v y)) :
    PF x (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h0 x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hadd x _ _ (h i) ih

/-- A stalkwise equivalence taking local pure tensors to sections
identifies the tensor sheaf with the target. The reverse implication
comes from finite decompositions in the stalk and equality of germs. -/
theorem tensor_iff (hA : Good PA) (hE : Good PE) (hF : Good PF)
    (e : ∀ x, A x ⊗[R x] E x ≃ₗ[ℤ] F x)
    (hp : ∀ x a u, PA x a → PE x u → PF x (fun y => e y (a y ⊗ₜ[R y] u y)))
    (h0 : ∀ x, PF x (fun _ => 0))
    (hadd : ∀ x u v, PF x u → PF x v → PF x (fun y => u y + v y)) :
    ∀ x u, tensor R PA PE x u ↔ PF x (fun y => e y (u y)) := by
  intro x
  have forward : ∀ u, tensor R PA PE x u → PF x (fun y => e y (u y)) := by
    rintro u ⟨n,a,b,ha,hb,he⟩
    have hsum := regular_sum (PF := PF) x Finset.univ
      (fun i y => e y (a i y ⊗ₜ[R y] b i y))
      (fun i => hp x _ _ (ha i) (hb i)) h0 hadd
    refine hF.congr ?_ hsum
    filter_upwards [he] with y hy
    rw [← hy,map_sum]
  intro u
  refine ⟨forward u, ?_⟩
  intro hu
  obtain ⟨v,hv,ev⟩ := tensor_full R hA hE x (u x)
  have he := hF.separated (forward v hv) hu (congrArg (e x) ev)
  obtain ⟨n,a,b,ha,hb,hv⟩ := hv
  refine ⟨n,a,b,ha,hb,?_⟩
  filter_upwards [hv,he] with y hy heq
  exact hy.trans ((e y).injective heq)

theorem good_tensor (hA : Good PA) (hE : Good PE) (hF : Good PF)
    (e : ∀ x, A x ⊗[R x] E x ≃ₗ[ℤ] F x)
    (hp : ∀ x a u, PA x a → PE x u → PF x (fun y => e y (a y ⊗ₜ[R y] u y)))
    (h0 : ∀ x, PF x (fun _ => 0))
    (hadd : ∀ x u v, PF x u → PF x v → PF x (fun y => u y + v y)) :
    Good (tensor R PA PE) :=
  good_of_equiv hF (fun x => (e x).toEquiv) (tensor_iff R hA hE hF e hp h0 hadd)

end Tensor

/-- A section is locally represented by an assignment satisfying the
germ predicate. No single extension beyond the open set is required. -/
def Sections (P : Reg E) (U : Opens S) :=
  {u : ∀ x : ↥U, E x.val // ∀ x : ↥U, ∃ v, P x.val v ∧
    ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, u ⟨y,hy⟩ = v y}

variable {U V W : Opens S}

/-- Ordinary restriction of a section. -/
def restrict (h : V ≤ U) (s : Sections P U) : Sections P V := by
  refine ⟨fun x => s.val ⟨x.val,h x.property⟩, ?_⟩
  intro x
  obtain ⟨v,hv,he⟩ := s.property ⟨x.val,h x.property⟩
  refine ⟨v,hv,?_⟩
  filter_upwards [he] with y hy using fun h' => hy (h h')

theorem restrict_id (s : Sections P U) : restrict le_rfl s = s := rfl

theorem restrict_comp (h : V ≤ U) (k : W ≤ V) (s : Sections P U) :
    restrict k (restrict h s) = restrict (k.trans h) s := rfl

/-- Unique gluing over an arbitrary open cover, with agreement on
intersections expressed by pointwise equality. -/
theorem glue (P : Reg E) {ι : Type*} (U : Opens S) (V : ι → Opens S)
    (hcov : iSup V = U) (s : ∀ i, Sections P (V i))
    (hcompat : ∀ i j (x : S) (hi : x ∈ V i) (hj : x ∈ V j),
      (s i).val ⟨x,hi⟩ = (s j).val ⟨x,hj⟩) :
    ∃! u : Sections P U, ∀ i, restrict ((le_iSup V i).trans hcov.le) u = s i := by
  classical
  have h : ∀ x : ↥U, ∃ i, x.val ∈ V i := fun x =>
    Opens.mem_iSup.mp (show x.val ∈ iSup V by rw [hcov]; exact x.property)
  choose j hj using h
  let u : ∀ x : ↥U, E x.val := fun x => (s (j x)).val ⟨x.val,hj x⟩
  have he (x : ↥U) (i : ι) (hi : x.val ∈ V i) : u x = (s i).val ⟨x.val,hi⟩ :=
    hcompat (j x) i x.val (hj x) hi
  have hloc (x : ↥U) : ∃ v, P x.val v ∧
      ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, u ⟨y,hy⟩ = v y := by
    obtain ⟨v,hv,hv'⟩ := (s (j x)).property ⟨x.val,hj x⟩
    refine ⟨v,hv,?_⟩
    filter_upwards [hv',(V (j x)).isOpen.mem_nhds (hj x)] with y hy hi
    exact fun hU => (he ⟨y,hU⟩ (j x) hi).trans (hy hi)
  refine ⟨⟨u,hloc⟩,?_,?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact he ⟨x.val,((le_iSup V i).trans hcov.le) x.property⟩ i x.property
  · intro v hv
    apply Subtype.ext
    funext x
    exact congrArg (fun w : Sections P (V (j x)) => w.val ⟨x.val,hj x⟩) (hv (j x))

/-- An isomorphism on stalks preserving the local section criteria
induces an equivalence on every open set. -/
def sectionsEquiv (e : ∀ x, E x ≃ F x)
    (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y)))
    (U : Opens S) : Sections P U ≃ Sections Q U where
  toFun u := by
    refine ⟨fun x => e x.val (u.val x),?_⟩
    intro x
    obtain ⟨v,hv,h⟩ := u.property x
    refine ⟨_,(he x.val v).mp hv,?_⟩
    filter_upwards [h] with y hy using fun hU => congrArg (e y) (hy hU)
  invFun u := by
    refine ⟨fun x => (e x.val).symm (u.val x),?_⟩
    intro x
    obtain ⟨v,hv,h⟩ := u.property x
    refine ⟨fun y => (e y).symm (v y),(he _ _).mpr ?_,?_⟩
    · simpa only [Equiv.apply_symm_apply] using hv
    · filter_upwards [h] with y hy using fun hU => congrArg (e y).symm (hy hU)
  left_inv u := Subtype.ext (funext fun x => (e x.val).symm_apply_apply (u.val x))
  right_inv u := Subtype.ext (funext fun x => (e x.val).apply_symm_apply (u.val x))

theorem sectionsEquiv_restrict (e : ∀ x, E x ≃ F x)
    (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y)))
    (h : V ≤ U) (s : Sections P U) :
    restrict h (sectionsEquiv e he U s) = sectionsEquiv e he V (restrict h s) := rfl

/-- A representative of a germ has an actual section on an open
neighbourhood of the indicated point. -/
structure Around (P : Reg E) (x : S) where
  dom : Opens S
  mem : x ∈ dom
  sec : Sections P dom

variable {x : S}

def Around.value (u : Around P x) : E x := u.sec.val ⟨x,u.mem⟩

/-- Germ equality is equality after shrinking to a common neighbourhood. -/
def germRelation (P : Reg E) (x : S) : Setoid (Around P x) where
  r u v := ∀ᶠ y in 𝓝 x, ∀ (hu : y ∈ u.dom) (hv : y ∈ v.dom),
    u.sec.val ⟨y,hu⟩ = v.sec.val ⟨y,hv⟩
  iseqv := by
    constructor
    · intro u
      exact Eventually.of_forall fun _ _ _ => rfl
    · intro u v h
      filter_upwards [h] with y hy using fun hv hu => (hy hu hv).symm
    · intro u v w h k
      filter_upwards [h,k,v.dom.isOpen.mem_nhds v.mem] with y hy ky hv
      exact fun hu hw => (hy hu hv).trans (ky hv hw)

abbrev Stalk (P : Reg E) (x : S) := Quotient (germRelation P x)

def valueAt (P : Reg E) (x : S) : Stalk P x → E x :=
  Quotient.lift Around.value fun u v h => h.self_of_nhds u.mem v.mem

/-- A value in the given fibre determines the germ of any representing
section. A representative exists by local persistence. -/
theorem Good.bijective_valueAt (hP : Good P) (x : S) :
    Function.Bijective (valueAt P x) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v he
    apply Quotient.sound
    obtain ⟨f,hf,ef⟩ := u.sec.property ⟨x,u.mem⟩
    obtain ⟨g,hg,eg⟩ := v.sec.property ⟨x,v.mem⟩
    have hv : f x = g x :=
      (ef.self_of_nhds u.mem).symm.trans (he.trans (eg.self_of_nhds v.mem))
    have h := hP.separated hf hg hv
    filter_upwards [h,ef,eg] with y hy hf' hg'
    exact fun hu hv => (hf' hu).trans (hy.trans (hg' hv).symm)
  · intro a
    obtain ⟨u,hu,he⟩ := hP.full x a
    obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (hP.nearby hu)
    let U : Opens S := ⟨V,ho⟩
    let s : Sections P U :=
      ⟨fun y => u y.val, fun y => ⟨u,hV y.property,Eventually.of_forall fun _ _ => rfl⟩⟩
    exact ⟨Quotient.mk (germRelation P x) ⟨U,hx,s⟩,he⟩

def Good.stalkEquiv (hP : Good P) (x : S) : Stalk P x ≃ E x :=
  Equiv.ofBijective _ (hP.bijective_valueAt x)

theorem Good.stalkEquiv_apply (hP : Good P) (x : S) (u : Around P x) :
    hP.stalkEquiv x (Quotient.mk (germRelation P x) u) = u.sec.val ⟨x,u.mem⟩ := rfl

/-- The equivalences on open sets induce the prescribed maps on stalks. -/
def mapStalk (e : ∀ x, E x ≃ F x)
    (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y))) (x : S) : Stalk P x → Stalk Q x :=
  Quotient.map (fun u : Around P x =>
    (⟨u.dom,u.mem,sectionsEquiv e he u.dom u.sec⟩ : Around Q x)) (by
      intro u v h
      filter_upwards [h] with y hy using fun hu hv => congrArg (e y) (hy hu hv))

theorem mapStalk_value (e : ∀ x, E x ≃ F x)
    (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y))) (x : S) (s : Stalk P x) :
    valueAt Q x (mapStalk e he x s) = e x (valueAt P x s) := by
  exact Quotient.inductionOn s (fun _ => rfl)

end ComplexFiberBundle.Geometry.PeriodMaps.LocalSheaf
end

noncomputable section
open Filter Topology TopologicalSpace
namespace ComplexFiberBundle.Geometry.PeriodMaps.LocalSheaf

variable {S : Type*} [TopologicalSpace S] {R E F : S → Type*}
    [∀ x, CommRing (R x)] [∀ x, AddCommGroup (E x)] [∀ x, Module (R x) (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module (R x) (F x)]

/-- Closure of the germ criterion under the pointwise ring operations. -/
structure RingReg (PR : Reg R) : Prop where
  zero : ∀ x, PR x (fun _ => 0)
  one : ∀ x, PR x (fun _ => 1)
  add : ∀ x u v, PR x u → PR x v → PR x (fun y => u y + v y)
  neg : ∀ x u, PR x u → PR x (fun y => -u y)
  mul : ∀ x u v, PR x u → PR x v → PR x (fun y => u y * v y)

/-- Closure under addition, additive inverses and regular scalar multiplication. -/
structure ModuleReg (PR : Reg R) (P : Reg E) : Prop where
  zero : ∀ x, P x (fun _ => 0)
  add : ∀ x u v, P x u → P x v → P x (fun y => u y + v y)
  neg : ∀ x u, P x u → P x (fun y => -u y)
  smul : ∀ x a v, PR x a → P x v → P x (fun y => a y • v y)

variable {PR : Reg R} {P : Reg E} {Q : Reg F}

private def localSection {G : S → Type*} (L : Reg G) (U : Opens S) :
    Set (∀ x : ↥U, G x.val) :=
  {u | ∀ x : ↥U, ∃ v, L x.val v ∧
    ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, u ⟨y,hy⟩ = v y}

/-- The ring of sections on an open set inside the pointwise product of stalk rings. -/
def RingReg.sectionRing (hR : RingReg PR) (U : Opens S) :
    Subring (∀ x : ↥U, R x.val) where
  carrier := localSection PR U
  zero_mem' := fun x => ⟨_,hR.zero x.val,Eventually.of_forall fun _ _ => rfl⟩
  one_mem' := fun x => ⟨_,hR.one x.val,Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨u,hu,h⟩ := ha x
    obtain ⟨v,hv,k⟩ := hb x
    refine ⟨_,hR.add x.val u v hu hv,?_⟩
    filter_upwards [h,k] with y hy ky using fun i => congrArg₂ (· + ·) (hy i) (ky i)
  neg_mem' := by
    intro a ha x
    obtain ⟨u,hu,h⟩ := ha x
    refine ⟨_,hR.neg x.val u hu,?_⟩
    filter_upwards [h] with y hy using fun i => congrArg Neg.neg (hy i)
  mul_mem' := by
    intro a b ha hb x
    obtain ⟨u,hu,h⟩ := ha x
    obtain ⟨v,hv,k⟩ := hb x
    refine ⟨_,hR.mul x.val u v hu hv,?_⟩
    filter_upwards [h,k] with y hy ky using fun i => congrArg₂ (· * ·) (hy i) (ky i)

/-- Sections of a module over the ring of regular scalar sections. -/
def ModuleReg.sectionModule (hP : ModuleReg PR P) (hR : RingReg PR) (U : Opens S) :
    Submodule (hR.sectionRing U) (∀ x : ↥U, E x.val) where
  carrier := localSection P U
  zero_mem' := fun x => ⟨_,hP.zero x.val,Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨u,hu,h⟩ := ha x
    obtain ⟨v,hv,k⟩ := hb x
    refine ⟨_,hP.add x.val u v hu hv,?_⟩
    filter_upwards [h,k] with y hy ky using fun i => congrArg₂ (· + ·) (hy i) (ky i)
  smul_mem' := by
    intro a b hb x
    obtain ⟨u,hu,h⟩ := a.property x
    obtain ⟨v,hv,k⟩ := hb x
    refine ⟨_,hP.smul x.val u v hu hv,?_⟩
    filter_upwards [h,k] with y hy ky using fun i => congrArg₂ (· • ·) (hy i) (ky i)

/-- Pointwise linear isomorphisms compatible with the local predicates
give a linear isomorphism over the ring of sections on every open set. -/
def sectionsLinearEquiv (hR : RingReg PR) (hP : ModuleReg PR P) (hQ : ModuleReg PR Q)
    (e : ∀ x, E x ≃ₗ[R x] F x) (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y)))
    (U : Opens S) : hP.sectionModule hR U ≃ₗ[hR.sectionRing U] hQ.sectionModule hR U where
  toEquiv := sectionsEquiv (fun x => (e x).toEquiv) he U
  map_add' a b := Subtype.ext (funext fun x => (e x.val).map_add (a.val x) (b.val x))
  map_smul' r a := Subtype.ext (funext fun x => (e x.val).map_smul (r.val x) (a.val x))

theorem sectionsLinearEquiv_toEquiv (hR : RingReg PR) (hP : ModuleReg PR P) (hQ : ModuleReg PR Q)
    (e : ∀ x, E x ≃ₗ[R x] F x) (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y)))
    (U : Opens S) :
    (sectionsLinearEquiv hR hP hQ e he U).toEquiv =
      sectionsEquiv (fun x => (e x).toEquiv) he U := rfl

theorem sectionsLinearEquiv_restrict (hR : RingReg PR) (hP : ModuleReg PR P)
    (hQ : ModuleReg PR Q) (e : ∀ x, E x ≃ₗ[R x] F x)
    (he : ∀ x u, P x u ↔ Q x (fun y => e y (u y)))
    {U V : Opens S} (h : V ≤ U) (a : hP.sectionModule hR U) :
    restrict (P := Q) h (sectionsLinearEquiv hR hP hQ e he U a) =
      sectionsLinearEquiv hR hP hQ e he V (restrict (P := P) h a) := rfl

end ComplexFiberBundle.Geometry.PeriodMaps.LocalSheaf
end
