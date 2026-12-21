import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi

/-!
# Projecting a fiberwise comoment domain

Read a field on the target using any set-theoretic section. It belongs
to the inverse image domain only when all choices give the same tangent
values on the whole fiber. Smoothness of the projected field then follows
from local smooth sections, with no global smooth section required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Products

open NonlinearBKNMorphism.Coupling.Global
open FiberComoment
open Filter
open scoped Manifold ContDiff Topology

universe u v w z

variable {B V W : Type u} {X : Type v} {Z : Type z} {S : Type w}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace Z] [ChartedSpace (B × W) Z]
  [TopologicalSpace S] [ChartedSpace B S]

local notation "E" => B × V
local notation "F" => B × W
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)

/-- A smooth surjection of total spaces over the identity. -/
structure FieldProjection (B V W : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type v} {Z : Type z} {S : Type w}
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace Z] [ChartedSpace (B × W) Z] (f : X → S) (g : Z → S) where
  π : X → Z
  over_base : ∀ x, g (π x) = f x
  smooth : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B × W) ∞ π
  onto : Function.Surjective π

namespace FieldProjection

variable {f : X → S} {g : Z → S} (d : FieldProjection B V W f g)
  (m : FiberComoment B W g)

def pick (z : Z) := Function.surjInv d.onto z

omit [TopologicalSpace S] [ChartedSpace B S] in
theorem pick_eq (z : Z) : d.π (d.pick z) = z :=
  Function.rightInverse_surjInv d.onto z

omit [TopologicalSpace S] [ChartedSpace B S] in
theorem pick_base (z : Z) : f (d.pick z) = g z :=
  (d.over_base _).symm.trans (congrArg g (d.pick_eq z))

def read (A : (x : X) → TangentSpace IX x) (z : Z) : TangentSpace IZ z :=
  D E F d.π (d.pick z) (A (d.pick z))

def onFiber (s : S) : ({x : X // f x = s} → E) →ₗ[ℝ] ({z : Z // g z = s} → F) where
  toFun A z := D E F d.π (d.pick z.val)
    (A ⟨d.pick z.val,(d.pick_base z.val).trans z.property⟩)
  map_add' _ _ := by ext1; exact map_add _ _ _
  map_smul' r A := by
    funext z
    exact map_smul (D E F d.π (d.pick z.val)) r (A ⟨d.pick z.val,(d.pick_base z.val).trans z.property⟩)

/-- Only fields that project to a *single* field on the other fiber. -/
def space (s : S) : Submodule ℝ ({x : X // f x = s} → E) where
  carrier := {A | d.onFiber s A ∈ m.space s ∧
    ∀ x : {x : X // f x = s}, D E F d.π x.val (A x) = d.onFiber s A ⟨d.π x.val,(d.over_base _).trans x.property⟩}
  zero_mem' := by
    refine ⟨by rw [map_zero]; exact (m.space s).zero_mem,?_⟩
    intro x
    rw [map_zero,Pi.zero_apply,map_zero]
    rfl
  add_mem' := by
    intro A C ha hc
    refine ⟨by rw [map_add]; exact (m.space s).add_mem ha.1 hc.1,?_⟩
    intro x
    rw [map_add,Pi.add_apply,Pi.add_apply,map_add,ha.2 x,hc.2 x]
  smul_mem' := by
    intro r A ha
    refine ⟨by rw [map_smul]; exact (m.space s).smul_mem r ha.1,?_⟩
    intro x
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,map_smul,ha.2 x]

variable {s : S}

theorem projects {A : (x : X) → TangentSpace IX x}
    (x : X) (h : along f A (f x) ∈ d.space m (f x)) :
    D E F d.π x (A x) = d.read A (d.π x) :=
  h.2 ⟨x,rfl⟩

theorem read_mem {A : (x : X) → TangentSpace IX x}
    (h : along f A s ∈ d.space m s) :
    along g (d.read A) s ∈ m.space s := h.1

omit [TopologicalSpace S] [ChartedSpace B S] in
theorem read_eq {A : (x : X) → TangentSpace IX x} {C : (z : Z) → TangentSpace IZ z} (h : ∀ x : X, f x = s → D E F d.π x (A x) = (show F from C (d.π x)))
    (z : Z) (hz : g z = s) : (d.read A z : F) = C z := by
  refine (h _ ((d.pick_base z).trans hz)).trans ?_
  exact congrArg (fun y => (show F from C y)) (d.pick_eq z)

theorem mem_of_related {A : (x : X) → TangentSpace IX x} {C : (z : Z) → TangentSpace IZ z}
    (h : ∀ x : X, f x = s → D E F d.π x (A x) = (show F from C (d.π x)))
    (hc : along g C s ∈ m.space s) : along f A s ∈ d.space m s := by
  have e : d.onFiber s (along f A s) = along g C s :=
    funext fun z => d.read_eq h z.val z.property
  refine ⟨e.symm ▸ hc,?_⟩
  intro x
  rw [e]
  exact h x.val x.property

def scalar (z : Z) (s : S) (h : g z = s) : d.space m s →ₗ[ℝ] ℝ := by
  subst s
  exact (m.μ z).comp ((d.onFiber _).domRestrict (d.space m _ ) |>.codRestrict (m.space _)
    (fun a => a.property.1))

theorem scalar_value {A : (x : X) → TangentSpace IX x}
    (z : Z) (h : g z = s) (ha : along f A s ∈ d.space m s) :
    d.scalar m z s h ⟨_,ha⟩ = m.value (d.read A) z := by
  subst s
  exact (m.value_eq _ (d.read_mem m ha)).symm

theorem scalar_related {A : (x : X) → TangentSpace IX x} {C : (z : Z) → TangentSpace IZ z}
    (x : X)
    (h : ∀ y, f y = f x → D E F d.π y (A y) = C (d.π y))
    (ha : along f A (f x) ∈ d.space m (f x)) :
    d.scalar m (d.π x) (f x) (d.over_base x) ⟨_,ha⟩ = m.value C (d.π x) := by
  rw [d.scalar_value]
  have eq : along g (d.read A) (g (d.π x)) = along g C (g (d.π x)) :=
    funext fun z => d.read_eq h z.val (z.property.trans (d.over_base x))
  have ha' : along g (d.read A) (g (d.π x)) ∈ m.space (g (d.π x)) := by
    rw [d.over_base]
    exact d.read_mem m ha
  have hc : along g C (g (d.π x)) ∈ m.space (g (d.π x)) := eq ▸ ha'
  rw [m.value_eq _ ha',m.value_eq _ hc]
  exact congrArg (m.μ _) (Subtype.ext eq)

variable [IsManifold 𝓘(ℝ,B × V) ∞ X] [IsManifold 𝓘(ℝ,B × W) ∞ Z]

/-- Descent of the smoothness condition for an admissible family. -/
theorem admissible {A : (x : X) → TangentSpace IX x} {r : S}
    (sec : LocalSections E F d.π) (hg : Continuous g)
    (ha : ∀ x, f x ∈ (chartAt B r).source →
      ContMDiffAt IX ((IX).prod IX) ∞ (fun y => (⟨y,A y⟩ : TangentBundle IX X)) x ∧
      along f A (f x) ∈ d.space m (f x)) :
    m.Admissible (d.read A) r := by
  intro z hz
  obtain ⟨σ,O,ho,hzO,hs,he⟩ := sec z
  have hd : ∀ u ∈ O, f (σ u) = g u :=
    fun u hu => (d.over_base _).symm.trans (congrArg g (he hu))
  obtain ⟨h₁,h₂⟩ := ha (σ z) ((hd z hzO).symm ▸ hz)
  constructor
  · have a := (d.smooth.contMDiff_tangentMap (m := ∞) (by simp) _).comp _ h₁
    apply (a.comp _ (hs.contMDiffAt (ho.mem_nhds hzO))).congr_of_eventuallyEq
    filter_upwards [ho.eventually_mem hzO,(hg.continuousAt.eventually
      ((chartAt B r).open_source.eventually_mem hz))] with u hu h
    have e : d.π (σ u) = u := he hu
    refine (congrArg (fun w => (⟨w,d.read A w⟩ : TangentBundle IZ Z)) e.symm).trans ?_
    exact congrArg (fun v : F => (⟨d.π (σ u),v⟩ : TangentBundle IZ Z))
      (d.projects m (σ u) (ha _ ((hd u hu).symm ▸ h)).2).symm
  · rw [hd z hzO] at h₂
    exact d.read_mem m h₂

end FieldProjection

end NonlinearBKNMorphism.Products