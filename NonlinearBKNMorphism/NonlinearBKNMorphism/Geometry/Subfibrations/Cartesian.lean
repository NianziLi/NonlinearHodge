module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Constructions

/-!
# Cartesian pullbacks and the relative normal space

Li–Sheng §5.1–2. The topological pullback has the subspace topology.
The tangent calculations are linear over the reals, or over the complexes
for the complexified tangent spaces. They do not assume that dπ is onto.
-/

@[expose] public section
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

section Topological
variable {M X S : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace S]
    (p : M → S) (f : X → S)

/-- The Cartesian pullback of `f` by `p`. -/
abbrev Cartesian := {z : M × X // p z.1 = f z.2}

def over : Cartesian p f → M := fun z => z.val.1

def forget : Cartesian p f → X := fun z => z.val.2

omit [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace S] in
theorem forget_surjective (hp : Function.Surjective p) : Function.Surjective (forget p f) := by
  intro x
  obtain ⟨y,hy⟩ := hp (f x)
  exact ⟨⟨(y,x),hy⟩,rfl⟩

omit [TopologicalSpace S] in
theorem continuous_forget : Continuous (forget p f) :=
  continuous_subtype_val.snd

omit [TopologicalSpace S] in
theorem continuous_over : Continuous (over p f) :=
  continuous_subtype_val.fst

/-- The map on each fiber is a homeomorphism even over branch points. -/
def fiberHomeomorph (y : M) : {z : Cartesian p f // over p f z = y} ≃ₜ
    {x : X // f x = p y} where
  toFun z := ⟨forget p f z.val, z.val.property.symm.trans (congrArg p z.property)⟩
  invFun x := ⟨⟨(y,x.val),x.property.symm⟩,rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := ((continuous_forget p f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The canonical graph section over the domain of `u`. -/
def liftSection (u : M → X) : M → Cartesian (f ∘ u) f := fun y => ⟨(y,u y),rfl⟩

omit [TopologicalSpace S] in
theorem continuous_liftSection {u : M → X} (hu : Continuous u) :
    Continuous (liftSection f u) :=
  (continuous_id.prodMk hu).subtype_mk _

omit [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace S] in
theorem liftSection_projections (u : M → X) :
    over (f ∘ u) f ∘ liftSection f u = id ∧ forget (f ∘ u) f ∘ liftSection f u = u :=
  ⟨rfl,rfl⟩

end Topological

section Linear
variable {𝕜 A B C : Type*} [Field 𝕜]
  [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C]
  (P : A →ₗ[𝕜] C) (F : B →ₗ[𝕜] C)

/-- Transversality to the diagonal, including at ramification points. -/
theorem transverseDiagonal (hf : Function.Surjective F) (x y : C) :
    ∃ (u : A) (v : B) (c : C), (P u, F v) + (c,c) = (x,y) := by
  obtain ⟨v,hv⟩ := hf (y-x)
  exact ⟨0,v,x, by ext <;> simp [hv]⟩

/-- The kernel defining the tangent space in the Cartesian square. -/
def tangentPullback : Submodule 𝕜 (A × B) :=
  LinearMap.ker (P.comp (LinearMap.fst 𝕜 A B) - F.comp (LinearMap.snd 𝕜 A B))

@[simp] theorem tangentPullback_iff (z : A × B) :
    z ∈ tangentPullback P F ↔ P z.1 = F z.2 := by
  simp [tangentPullback, sub_eq_zero]

def baseProjection : tangentPullback P F →ₗ[𝕜] A :=
  (LinearMap.fst 𝕜 A B).comp (tangentPullback P F).subtype

def totalProjection : tangentPullback P F →ₗ[𝕜] B :=
  (LinearMap.snd 𝕜 A B).comp (tangentPullback P F).subtype

theorem constraint (z : tangentPullback P F) :
    P (baseProjection P F z) = F (totalProjection P F z) :=
  (tangentPullback_iff P F _).1 z.property

/-- The product complex structure restricts to the pullback. -/
theorem tangentPullback_stable (I : A →ₗ[𝕜] A) (J : B →ₗ[𝕜] B) (K : C →ₗ[𝕜] C)
    (hp : ∀ v, P (I v) = K (P v)) (hf : ∀ w, F (J w) = K (F w))
    (z : tangentPullback P F) : (I z.val.1, J z.val.2) ∈ tangentPullback P F := by
  rw [tangentPullback_iff, hp, hf, (tangentPullback_iff P F _).1 z.property]

theorem submersive (hf : Function.Surjective F) : Function.Surjective (baseProjection P F) := by
  intro u
  obtain ⟨v,hv⟩ := hf (P u)
  exact ⟨⟨(u,v), (tangentPullback_iff P F _).2 hv.symm⟩,rfl⟩

/-- On the vertical kernel the second projection is a linear isomorphism.
This is the pointwise map in equation `eq:vert_iso_subfib`. -/
def verticalIso : (baseProjection P F).ker ≃ₗ[𝕜] F.ker where
  toFun z := ⟨totalProjection P F z.val, by
    rw [LinearMap.mem_ker, ← constraint, LinearMap.mem_ker.mp z.property, map_zero]⟩
  invFun v := ⟨⟨(0, v.val), (tangentPullback_iff P F _).2
    ((map_zero P).trans (LinearMap.mem_ker.mp v.property).symm)⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (LinearMap.mem_ker.mp z.property).symm rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tangentPullback_rank [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B]
    (hf : Function.Surjective F) :
    Module.finrank 𝕜 (tangentPullback P F) =
      Module.finrank 𝕜 A + Module.finrank 𝕜 F.ker := by
  have h := (baseProjection P F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (submersive P F hf), finrank_top,
      (verticalIso P F).finrank_eq] at h
  exact h.symm

/-- Restricted to anti-holomorphic tangent spaces, this identifies
the quotient by the anti-vertical directions with the base. -/
def quotientIso (hf : Function.Surjective F) :
    (tangentPullback P F ⧸ (baseProjection P F).ker) ≃ₗ[𝕜] A :=
  LinearMap.quotKerEquivOfSurjective _ (submersive P F hf)

theorem class_independent (z w : tangentPullback P F)
    (h : baseProjection P F z = baseProjection P F w) :
    (baseProjection P F).ker.mkQ z = (baseProjection P F).ker.mkQ w := by
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])

/-- Pullback of the horizontal lift of a connection. -/
def pullLift (H : C →ₗ[𝕜] B) (hs : ∀ c, F (H c) = c) :
    A →ₗ[𝕜] tangentPullback P F :=
  (LinearMap.id.prod (H.comp P)).codRestrict _
    fun u => (tangentPullback_iff P F _).2 (hs (P u)).symm

theorem pullLift_unique (H : C →ₗ[𝕜] B) (hs : ∀ c, F (H c) = c)
    (v : A) (z : tangentPullback P F) :
    z = pullLift P F H hs v ↔ baseProjection P F z = v ∧ totalProjection P F z ∈ H.range := by
  constructor
  · rintro rfl
    exact ⟨rfl, P v, rfl⟩
  · rintro ⟨hz,c,hc⟩
    have he : P v = c := by rw [← hz, constraint, ← hc, hs]
    exact Subtype.ext (Prod.ext hz (show totalProjection P F z = H (P v) by rw [he,hc]))

/-- The horizontal part of the pulled back form, `eq:pull_horizontal`. -/
theorem horizontal_pullback (H : C →ₗ[𝕜] B) (hs : ∀ c, F (H c) = c)
    (Ω : B →ₗ[𝕜] B →ₗ[𝕜] 𝕜) (v w : A) :
    Ω (totalProjection P F (pullLift P F H hs v)) (totalProjection P F (pullLift P F H hs w)) =
      Ω (H (P v)) (H (P w)) := rfl

/-- Relative tangent of a sub-fibration. The argument `d` is the restriction
of the differential to the source vertical space. The zero-dimensional case
uses the zero domain even at ramified points. -/
abbrev relativeTangent (d : A →ₗ[𝕜] B) : Submodule 𝕜 B := d.range

abbrev relativeNormal (d : A →ₗ[𝕜] B) := B ⧸ relativeTangent d

theorem tangent_normal_rank [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B]
    {d : A →ₗ[𝕜] B} (hd : Function.Injective d) :
    Module.finrank 𝕜 (relativeTangent d) = Module.finrank 𝕜 A ∧
    Module.finrank 𝕜 (relativeNormal d) = Module.finrank 𝕜 B - Module.finrank 𝕜 A := by
  have h : Module.finrank 𝕜 (relativeTangent d) = _ := LinearMap.finrank_range_of_inj hd
  have he := (relativeTangent d).finrank_quotient_add_finrank
  rw [h] at he
  exact ⟨h,Nat.eq_sub_of_add_eq he⟩

theorem normal_zero_iff (d : A →ₗ[𝕜] B) (v : B) :
    (relativeTangent d).mkQ v = 0 ↔ ∃ z : A, d z = v :=
  Submodule.Quotient.mk_eq_zero _

/-- Transport of a section derivative under the canonical vertical isomorphism. -/
theorem transportDerivative (d : A →ₗ[𝕜] B) (hd : ∀ v, F (d v) = P v)
    (H : C →ₗ[𝕜] B) (hs : ∀ c, F (H c) = c) (v : A) :
    let z : tangentPullback P F := ⟨(v, d v), (tangentPullback_iff P F _).2 (hd v).symm⟩
    let δ : (baseProjection P F).ker :=
      ⟨z - pullLift P F H hs v, LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_self v)⟩
    (verticalIso P F δ).val = d v - H (P v) := rfl

end Linear

end NonlinearBKNMorphism.Subfibrations
