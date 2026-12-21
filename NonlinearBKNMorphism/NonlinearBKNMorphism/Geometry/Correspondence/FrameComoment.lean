import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi
import NonlinearBKNMorphism.Geometry.Coupling.NormalizedMoment

/-!
# Fiberwise comoment in compact reduction frames

The subspace of fields on a fiber is the image of the infinitesimal
action, read in any frame. The normalized moment annihilates its
kernel, so it gives a linear map on that image. The transformation
law of the fundamental fields follows by differentiation of moment
equivariance and nondegeneracy of the invariant form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open scoped Manifold ContDiff Topology
open Global HamiltonianAction

universe u v w z t
variable {K L Y E : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [MulAction K Y]

set_option maxHeartbeats 600000

theorem HamiltonianAction.push_fundamental (M : HamiltonianAction K L Y E)
    (act : ∀ k : K, MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y : Y => k • y))
    (preserves : ∀ (k : K) (y : Y) (u v : E),
      M.form (k • y) (D E E (fun z => k • z) y u) (D E E (fun z => k • z) y v) = M.form y u v)
    (nondeg : ∀ y : Y, ∀ u : E, (∀ v, M.form y u v = 0) → u = 0)
    (k : K) (y : Y) (a : L) :
    D E E (fun z => k • z) y (fundamental K L E y a) =
      fundamental K L E (k • y) (adjoint L k a) := by
  let g : Y → Y := fun z => k • z
  let f : Y → Y := fun z => k⁻¹ • z
  let m : Y → ℝ := fun z => M.μ z (adjoint L k a)
  have hm : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) m :=
    (M.smooth.clm_apply contMDiff_const).mdifferentiable (by simp)
  have h := mfderiv_comp y (hm (g y))
    (show MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) g y from act k y)
  rw [show m ∘ g = fun z => M.μ z a from funext fun z => M.equivariant k z a] at h
  have hr : Function.Surjective (D E E g y) := by
    let z := k • y
    have hz : f z = y := inv_smul_smul k y
    have hd := mfderiv_comp z
      (show MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) g (f z) from act k _)
      (show MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) f z from act k⁻¹ _)
    rw [show g ∘ f = id from funext fun w => smul_inv_smul k w,mfderiv_id] at hd
    intro v
    refine ⟨D E E f z v,?_⟩
    have e : D E E g (f z) (D E E f z v) = v := DFunLike.congr_fun hd.symm v
    rwa [hz] at e
  apply sub_eq_zero.mp
  apply nondeg
  intro v
  obtain ⟨w,rfl⟩ := hr v
  have h₁ : D E ℝ (fun z => M.μ z a) y w = D E ℝ m (k • y) (D E E g y w) :=
    DFunLike.congr_fun h w
  have e := (M.moment y a w).symm.trans
    (h₁.trans (M.moment (k • y) (adjoint L k a) (D E E g y w)))
  unfold g
  rw [map_sub,LinearMap.sub_apply,preserves,sub_eq_zero]
  exact neg_injective e

variable {B V : Type u} {X : Type v} {S : Type w}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S}

/-- A fiber identification together with its vertical differential. -/
structure FiberFrameAt (B V : Type u) (Y E : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type v} {S : Type w} [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] (f : X → S) (s : S) where
  eval : Y ≃ {x : X // f x = s}
  push : Y → E →ₗ[ℝ] B × V
  injective : ∀ y, Function.Injective (push y)
  vertical : ∀ y v, D (B × V) B f (eval y).val (push y v) = 0

namespace FiberFrameAt

variable {s : S} (e : FiberFrameAt B V Y E f s)
  (M : HamiltonianAction K L Y E)

/-- The Lie algebra need not act effectively. -/
def field : L →ₗ[ℝ] ({x : X // f x = s} → B × V) where
  toFun a x := e.push (e.eval.symm x) (fundamental K L E (e.eval.symm x) a)
  map_add' a b := by
    funext x
    simp only [map_add,Pi.add_apply]
  map_smul' r a := by
    funext x
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem field_eval (a : L) (y : Y) :
    e.field (K := K) a (e.eval y) = e.push y (fundamental K L E y a) := by
  change e.push _ (fundamental K L E (e.eval.symm (e.eval y)) a) = _
  rw [Equiv.symm_apply_apply]

theorem vertical_field (a : L) (x : {x : X // f x = s}) :
    D (B × V) B f x.val (e.field (K := K) a x) = 0 := by
  obtain ⟨y,rfl⟩ := e.eval.surjective x
  rw [field_eval]
  exact e.vertical _ _

private theorem onto : Function.Surjective (e.field (K := K) (L := L)).rangeRestrict := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [ContinuousSMul K Y] [FiniteDimensional ℝ L] [IsManifold 𝓘(ℝ,E) 1 Y]
  (o : Y)

private theorem kills (x : {x : X // f x = s}) :
    LinearMap.ker (e.field (K := K) (L := L)).rangeRestrict ≤
      LinearMap.ker ((M.normalized o).μ (e.eval.symm x)).toLinearMap := by
  intro a ha
  have he : e.field (K := K) a = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  apply M.annihilates
  apply LinearMap.mem_ker.mpr
  funext y
  apply e.injective y
  change e.push y (fundamental K L E y a) = e.push y 0
  rw [← e.field_eval,he,map_zero]
  rfl

def potential (x : {x : X // f x = s}) :
    LinearMap.range (e.field (K := K) (L := L)) →ₗ[ℝ] ℝ :=
  LinearMap.liftOfSurjective (e.onto (K := K) (L := L))
    ⟨((M.normalized o).μ (e.eval.symm x)).toLinearMap,e.kills M o x⟩

theorem potential_apply (x : {x : X // f x = s}) (a : L) :
    e.potential M o x ((e.field (K := K)).rangeRestrict a) =
      (M.normalized o).μ (e.eval.symm x) a := by
  exact LinearMap.congr_fun
    (congrArg Subtype.val ((LinearMap.liftOfSurjective
      (e.onto (K := K) (L := L))).symm_apply_apply
      ⟨((M.normalized o).μ (e.eval.symm x)).toLinearMap,e.kills M o x⟩)) a

end FiberFrameAt

variable (M : HamiltonianAction K L Y E) (o : Y)
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [ContinuousSMul K Y] [FiniteDimensional ℝ L] [IsManifold 𝓘(ℝ,E) 1 Y]

/-- Read the normalized moment on the subspace of actual fields. -/
def frameComoment (e : ∀ s, FiberFrameAt B V Y E f s) : FiberComoment B V f where
  space s := LinearMap.range ((e s).field (K := K) (L := L))
  vertical s := by
    rintro _ ⟨a,rfl⟩
    exact (e s).vertical_field (K := K) a
  μ x := (e (f x)).potential M o ⟨x,rfl⟩

namespace FiberFrameAt

variable {s : S} (u w : FiberFrameAt B V Y E f s)

def Change (K : Type*) [Group K] [MulAction K Y] : Prop :=
  ∃ k : K, (∀ y, w.eval y = u.eval (k • y)) ∧
    ∀ y v, w.push y v = u.push (k • y) (D E E (fun t : Y => k • t) y v)

variable {M o} {u w}
    (act : ∀ k : K, MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y : Y => k • y))
    (preserves : ∀ (k : K) (y : Y) (v w : E),
      M.form (k • y) (D E E (fun z => k • z) y v) (D E E (fun z => k • z) y w) = M.form y v w)
    (nondeg : ∀ y : Y, ∀ v : E, (∀ w, M.form y v w = 0) → v = 0)

include act preserves nondeg

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [ContinuousSMul K Y] [FiniteDimensional ℝ L] [IsManifold 𝓘(ℝ,E) 1 Y] in
theorem change_field (h : u.Change w K) (a : L) :
    ∃ k : K, (∀ y, w.eval y = u.eval (k • y)) ∧
      w.field (K := K) a = u.field (K := K) (adjoint L k a) := by
  obtain ⟨k,he,hd⟩ := h
  refine ⟨k,he,?_⟩
  funext x
  obtain ⟨y,rfl⟩ := w.eval.surjective x
  rw [field_eval,he,field_eval,hd,M.push_fundamental act preserves nondeg]

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [ContinuousSMul K Y] [FiniteDimensional ℝ L] [IsManifold 𝓘(ℝ,E) 1 Y] in
theorem change_range (h : u.Change w K) :
    LinearMap.range (w.field (K := K) (L := L)) ≤
      LinearMap.range (u.field (K := K) (L := L)) := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨k,_,he⟩ := change_field act preserves nondeg h a
  exact ⟨_,he.symm⟩

variable {e : ∀ s, FiberFrameAt B V Y E f s}
    {Z : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}

theorem mem_iff (o : Y) (h : (e s).Change w K) (h' : w.Change (e s) K) :
    FiberComoment.along f Z s ∈ (frameComoment M o e).space s ↔
      ∃ a : L, ∀ y, (Z (w.eval y).val : B × V) = w.push y (fundamental K L E y a) := by
  constructor
  · intro hm
    obtain ⟨a,ha⟩ := change_range act preserves nondeg h' hm
    refine ⟨a,fun y => ?_⟩
    exact (congrFun ha.symm (w.eval y)).trans (w.field_eval (K := K) a y)
  · rintro ⟨a,ha⟩
    apply change_range act preserves nondeg h
    refine ⟨a,?_⟩
    funext x
    obtain ⟨y,rfl⟩ := w.eval.surjective x
    exact (w.field_eval (K := K) a y).trans (ha y).symm

theorem value_eq (o : Y) (h : (e s).Change w K) {a : L}
    (ha : ∀ y, (Z (w.eval y).val : B × V) = w.push y (fundamental K L E y a)) (y : Y) :
    (frameComoment M o e).value Z (w.eval y).val = (M.normalized o).μ y a := by
  obtain ⟨k,he,hf⟩ := change_field act preserves nondeg h a
  let x := (w.eval y).val
  have hx : f x = s := (w.eval y).property
  have eq : FiberComoment.along f Z s = (e s).field (K := K) (adjoint L k a) := by
    rw [← hf]
    funext z
    obtain ⟨t,rfl⟩ := w.eval.surjective z
    exact (ha t).trans (w.field_eval (K := K) a t).symm
  have hm : FiberComoment.along f Z (f x) ∈ (frameComoment M o e).space (f x) := by
    rw [hx,eq]
    exact ⟨_,rfl⟩
  have ev : (e (f x)).eval.symm ⟨x,rfl⟩ = k • y := by
    apply (e (f x)).eval.symm_apply_eq.mpr
    apply Subtype.ext
    change x = ((e (f x)).eval (k • y)).val
    rw [hx]
    exact congrArg Subtype.val (he y)
  have hv : (⟨_,hm⟩ : (frameComoment M o e).space (f x)) =
      ((e (f x)).field (K := K)).rangeRestrict (adjoint L k a) := by
    apply Subtype.ext
    change FiberComoment.along f Z (f x) = (e (f x)).field _ (K := K)
    rwa [hx]
  rw [FiberComoment.value_eq _ _ hm,hv]
  exact ((e (f x)).potential_apply M o ⟨x,rfl⟩ (adjoint L k a)).trans
    ((congrArg (fun t => (M.normalized o).μ t (adjoint L k a)) ev).trans
      ((M.normalized o).equivariant k y a))

end FiberFrameAt

end NonlinearBKNMorphism.Coupling.Associated
