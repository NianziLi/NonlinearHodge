import ComplexFiberBundle.Geometry.PeriodMaps.DegreeOneHodgeComparison
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod
namespace Cohomology

variable {n : ℕ}

variable {Y : Type} [TopologicalSpace Y]

class Scalable (K : Cech.Coeff Y ℂ) : Prop where
  stable : ∀ x a v, v ∈ K x → (a : ℂ) • v ∈ K x

instance scalable_complex : Scalable (complexCoeff Y) where
  stable x a u := by
    rintro ⟨b,hb⟩
    exact ⟨a * b,hb.mono fun _ h => congrArg (a * ·) h⟩

instance scalable_ox [ChartedSpace (Coord n) Y] : Scalable (oxCoeff (Coord n) Y) where
  stable x a u hu := by
    change ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ,ℂ) ⊤ _ y at hu ⊢
    filter_upwards [hu] with y hy
    exact contMDiffAt_const.mul hy

variable (K : Cech.Coeff Y ℂ) [Scalable K]

def representatives : Submodule ℂ (Y → Y → ℂ) where
  carrier := {r | ∀ x : Y, ∃ b : Y → ℂ, ∀ᶠ y in 𝓝 x, r y - b ∈ K y}
  zero_mem' := fun x => ⟨0,Eventually.of_forall fun y => by
    change (0 : Y → ℂ) - 0 ∈ K y
    rw [sub_self]
    exact (K y).zero_mem⟩
  add_mem' := by
    intro u v hu hv x
    obtain ⟨a,ha⟩ := hu x
    obtain ⟨b,hb⟩ := hv x
    refine ⟨a+b,?_⟩
    filter_upwards [ha,hb] with y hy hz
    change u y + v y - (a+b) ∈ K y
    rw [add_sub_add_comm]
    exact (K y).add_mem hy hz
  smul_mem' := by
    intro c u hu x
    obtain ⟨a,ha⟩ := hu x
    refine ⟨c • a,?_⟩
    filter_upwards [ha] with y hy
    change c • u y - c • a ∈ K y
    rw [← smul_sub]
    exact Scalable.stable _ _ _ hy

def exacts : Submodule ℂ (representatives K) where
  carrier := {r | ∃ b : Y → ℂ, ∀ y, r.val y - b ∈ K y}
  zero_mem' := ⟨0,fun y => by
    change (0 : Y → ℂ) - 0 ∈ K y
    rw [sub_self]
    exact (K y).zero_mem⟩
  add_mem' := by
    rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,fun y => ?_⟩
    change u.val y + v.val y - (a+b) ∈ K y
    rw [add_sub_add_comm]
    exact (K y).add_mem (ha y) (hb y)
  smul_mem' := by
    rintro c u ⟨a,ha⟩
    refine ⟨c • a,fun y => ?_⟩
    change c • u.val y - c • a ∈ K y
    rw [← smul_sub]
    exact Scalable.stable _ _ _ (ha y)

def cochain (p : Code K ⊤) : representatives K := ⟨p.rep,fun x => p.lift x trivial⟩

def classes : HOne K ⊤ → (↥(representatives K) ⧸ exacts K) := by
  refine Quot.lift (fun p => Submodule.Quotient.mk (cochain K p)) ?_
  intro p q h
  symm
  apply (Submodule.Quotient.eq (exacts K)).mpr
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun y => hb y trivial⟩

theorem classes_bijective : Function.Bijective (classes K) := by
  constructor
  · intro u v
    refine Quot.inductionOn u ?_
    intro p
    refine Quot.inductionOn v ?_
    intro q h
    have h' : cochain K q - cochain K p ∈ exacts K :=
      (Submodule.Quotient.eq (exacts K)).mp h.symm
    obtain ⟨b,hb⟩ := h'
    exact (eq_classes p q).mpr ⟨b,fun y _ => hb y⟩
  · intro t
    refine Submodule.Quotient.induction_on (exacts K) t ?_
    intro u
    exact ⟨clQ ⟨u.val,fun x _ => u.property x⟩,rfl⟩

/-- The actual first cohomology of K with its complex vector-space structure. -/
def H := HOne K ⊤

def equiv : H K ≃ (↥(representatives K) ⧸ exacts K) :=
  Equiv.ofBijective _ (classes_bijective K)

instance : AddCommGroup (H K) := (equiv K).addCommGroup
instance : Module ℂ (H K) := AddEquiv.module _ (equiv K).addEquiv

def linear : H K ≃ₗ[ℂ] (↥(representatives K) ⧸ exacts K) :=
  AddEquiv.linearEquiv _ (equiv K).addEquiv

def cls (p : Code K ⊤) : H K := clQ p

theorem linear_cls (p : Code K ⊤) :
    linear K (cls K p) = Submodule.Quotient.mk (cochain K p) := rfl

def sumCode (p q : Code K ⊤) : Code K ⊤ :=
  ⟨p.rep + q.rep,fun x _ => (cochain K p + cochain K q).property x⟩

def scaleCode (a : ℂ) (p : Code K ⊤) : Code K ⊤ :=
  ⟨a • p.rep,fun x _ => (a • cochain K p).property x⟩

theorem cls_add (p q : Code K ⊤) :
    cls K (sumCode K p q) = cls K p + cls K q := by
  apply (linear K).injective
  rw [map_add,linear_cls,linear_cls,linear_cls]
  rfl

theorem cls_smul (a : ℂ) (p : Code K ⊤) :
    cls K (scaleCode K a p) = a • cls K p := by
  apply (linear K).injective
  rw [map_smul,linear_cls,linear_cls]
  rfl

theorem cls_zero : cls K (unrestricted K ⊤ 0) = 0 := by
  apply (linear K).injective
  rw [map_zero,linear_cls]
  rfl

omit [Scalable K] in
theorem cls_induction {P : H K → Prop} (u : H K) (hp : ∀ p, P (cls K p)) : P u :=
  Quot.inductionOn u hp

omit [Scalable K] in
theorem exists_code (u : H K) : ∃ p, cls K p = u := Quot.inductionOn u (fun p => ⟨p,rfl⟩)

omit [Scalable K] in
theorem cls_ext {p q : Code K ⊤} (h : ∀ x y, p.rep x y = q.rep x y) :
    cls K p = cls K q := by
  have e : p.rep = q.rep := funext fun x => funext (h x)
  cases p; cases q; cases e; rfl

variable [ChartedSpace (Coord n) Y]

abbrev TopOne (Y : Type) [TopologicalSpace Y] := H (complexCoeff Y)
abbrev HolOne (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] :=
  H (oxCoeff (Coord n) Y)

def projection (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y] :
    TopOne Y →ₗ[ℂ] HolOne n Y where
  toFun := (complexToOx n Y).mapHOne ⊤
  map_add' u v := by
    obtain ⟨p,rfl⟩ := exists_code _ u
    obtain ⟨q,rfl⟩ := exists_code _ v
    rw [← cls_add]
    exact cls_add _ ((complexToOx n Y).mapCode p) ((complexToOx n Y).mapCode q)
  map_smul' a u := by
    obtain ⟨p,rfl⟩ := exists_code _ u
    rw [← cls_smul]
    exact cls_smul _ a ((complexToOx n Y).mapCode p)

def conjugation (Y : Type) [TopologicalSpace Y] :
    TopOne Y ≃ₛₗ[starRingEnd ℂ] TopOne Y := by
  let k := conjugate Y
  let g : TopOne Y → TopOne Y := k.mapHOne ⊤
  have inv : Function.Involutive g := by
    intro u
    obtain ⟨p,rfl⟩ := exists_code _ u
    apply cls_ext (complexCoeff Y) (p := k.mapCode (k.mapCode p)) (q := p)
    intro x y
    exact star_star _
  refine { toFun := g, invFun := g, left_inv := inv, right_inv := inv, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    obtain ⟨p,rfl⟩ := exists_code _ u
    obtain ⟨q,rfl⟩ := exists_code _ v
    rw [← cls_add]
    change cls _ (k.mapCode (sumCode _ p q)) = cls _ (k.mapCode p) + cls _ (k.mapCode q)
    rw [← cls_add]
    apply cls_ext
    exact fun x y => map_add (starRingEnd ℂ) (p.rep x y) (q.rep x y)
  · intro a u
    obtain ⟨p,rfl⟩ := exists_code _ u
    rw [← cls_smul]
    change cls _ (k.mapCode (scaleCode _ a p)) = _ • cls _ (k.mapCode p)
    rw [← cls_smul]
    apply cls_ext
    exact fun x y => map_mul (starRingEnd ℂ) a (p.rep x y)

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [T2Space Y]

theorem conjugate_kernel_bijective {om : Forms n Y} (ho : Kahler om) :
    Function.Bijective (fun x : LinearMap.ker (projection n Y) =>
      projection n Y (conjugation Y x.val)) := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply (comparison_bijective ho).injective
    exact Prod.ext ((LinearMap.mem_ker.mp x.property).trans
      (LinearMap.mem_ker.mp y.property).symm) he
  · intro t
    obtain ⟨x,hx⟩ := (comparison_bijective ho).surjective ((0 : HolOne n Y),t)
    exact ⟨⟨x,LinearMap.mem_ker.mpr (congrArg Prod.fst hx)⟩,congrArg Prod.snd hx⟩

def conjugateKernel {om : Forms n Y} (ho : Kahler om) :
    LinearMap.ker (projection n Y) ≃ₛₗ[starRingEnd ℂ] HolOne n Y :=
  LinearEquiv.ofBijective ((projection n Y).comp
    ((conjugation Y).toLinearMap.comp (LinearMap.ker (projection n Y)).subtype))
    (conjugate_kernel_bijective ho)

section Topological
variable {S : Type} [TopologicalSpace S]

def pullCode (g : S → Y) (hg : Continuous g) (p : Code (complexCoeff Y) ⊤) :
    Code (complexCoeff S) ⊤ where
  rep x y := p.rep (g x) (g y)
  lift x _ := by
    obtain ⟨u,hu⟩ := p.lift (g x) trivial
    refine ⟨u ∘ g,?_⟩
    filter_upwards [hg.continuousAt.eventually hu] with y hy
    obtain ⟨a,ha⟩ := hy
    exact ⟨a,hg.continuousAt.eventually ha⟩

def pull (g : S → Y) (hg : Continuous g) : TopOne Y →ₗ[ℂ] TopOne S := by
  let α : TopOne Y → TopOne S := Quot.lift (fun p => cls _ (pullCode g hg p)) (by
    intro p q h
    obtain ⟨v,hv⟩ := h
    refine (eq_classes _ _).mpr ⟨v ∘ g,fun x _ => ?_⟩
    obtain ⟨a,ha⟩ := hv (g x) trivial
    exact ⟨a,hg.continuousAt.eventually ha⟩)
  refine { toFun := α, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    obtain ⟨p,rfl⟩ := exists_code _ u
    obtain ⟨q,rfl⟩ := exists_code _ v
    rw [← cls_add]
    exact cls_add _ (pullCode g hg p) (pullCode g hg q)
  · intro a u
    obtain ⟨p,rfl⟩ := exists_code _ u
    rw [← cls_smul]
    exact cls_smul _ a (pullCode g hg p)

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem pull_inverse (g : S ≃ₜ Y) (u : TopOne Y) :
    pull g.symm g.symm.continuous (pull g g.continuous u) = u := by
  obtain ⟨p,rfl⟩ := exists_code _ u
  change cls _ (pullCode g.symm g.symm.continuous (pullCode g g.continuous p)) = _
  apply cls_ext
  intro x y
  simp [pullCode]

def transport (g : S ≃ₜ Y) : TopOne Y ≃ₗ[ℂ] TopOne S where
  toLinearMap := pull g g.continuous
  invFun := pull g.symm g.symm.continuous
  left_inv := pull_inverse g
  right_inv := pull_inverse g.symm
end Topological

def conjugateBasis (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] :
    X ≃ₛₗ[starRingEnd ℂ] X := by
  let e := (Module.finBasis ℂ X).equivFun
  let c : (Fin (Module.finrank ℂ X) → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin (Module.finrank ℂ X) → ℂ) :=
    { toFun := fun x i => star (x i)
      invFun := fun x i => star (x i)
      left_inv := fun x => funext fun i => star_star _
      right_inv := fun x => funext fun i => star_star _
      map_add' := fun x y => funext fun i => map_add (starRingEnd ℂ) (x i) (y i)
      map_smul' := fun a y => funext fun i => map_mul (starRingEnd ℂ) a (y i) }
  exact (e.trans c).trans e.symm

def doubled {om : Forms n Y} (ho : Kahler om) [FiniteDimensional ℂ (HolOne n Y)] :
    TopOne Y ≃ₗ[ℂ] HolOne n Y × HolOne n Y := by
  let c := conjugateBasis (HolOne n Y)
  let b : TopOne Y →ₗ[ℂ] HolOne n Y := c.toLinearMap.comp
    ((projection n Y).comp (conjugation Y).toLinearMap)
  apply LinearEquiv.ofBijective ((projection n Y).prod b)
  let e : HolOne n Y × HolOne n Y ≃ HolOne n Y × HolOne n Y :=
    Equiv.prodCongr (Equiv.refl _) c.toEquiv
  exact e.bijective.comp (comparison_bijective ho)

theorem rank_twice {om : Forms n Y} (ho : Kahler om) [FiniteDimensional ℂ (HolOne n Y)] :
    Module.finrank ℂ (TopOne Y) = 2 * Module.finrank ℂ (HolOne n Y) := by
  rw [(doubled ho).finrank_eq,Module.finrank_prod,two_mul]

end Cohomology

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
