import NonlinearBKNMorphism.Geometry.Graphs.Morphism

/-!
# Local triviality of the fiber product

We construct actual homeomorphisms on the inverse images of base opens,
using the subspace topology of the Cartesian pullback. The two factors
may be presented by unrelated trivializations. We restrict to their
common domain.
-/
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Products
noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]

abbrev FiberProduct (P : ComplexFiberBundleOver B V X S Y)
    (Q : ComplexFiberBundleOver B W Z S U) := {p : X × Z // P.f p.1 = Q.f p.2}

variable (P : ComplexFiberBundleOver B V X S Y) (Q : ComplexFiberBundleOver B W Z S U)

def projection (p : FiberProduct P Q) := P.f p.val.1

theorem projection_continuous : Continuous (projection P Q) :=
  P.smooth.continuous.comp continuous_subtype_val.fst

theorem projection_surjective : Function.Surjective (projection P Q) := by
  intro s
  obtain ⟨x,hx⟩ := P.surjective s
  obtain ⟨y,hy⟩ := Q.surjective s
  exact ⟨⟨(x,y),hx.trans hy.symm⟩,hx⟩

theorem product_locally_trivial (s : S) :
    ∃ A : Set S, s ∈ A ∧ IsOpen A ∧
      ∃ t : {p : FiberProduct P Q // projection P Q p ∈ A} ≃ₜ (A × Y × U),
        ∀ p, (t p).1.val = projection P Q p.val := by
  obtain ⟨A,e,ha,he⟩ := P.locallyTrivial s
  obtain ⟨C,g,hc,hg⟩ := Q.locallyTrivial s
  refine ⟨A ∩ C, ⟨ha,hc⟩, he.open_base.inter hg.open_base, ?_⟩
  let D := {p : FiberProduct P Q // projection P Q p ∈ A ∩ C}
  let R := (↥(A ∩ C) × Y × U)
  let p₁ : D → X := fun p => p.val.val.1
  let p₂ : D → Z := fun p => p.val.val.2
  let q₁ : R → S × Y := fun r => (r.1.val,r.2.1)
  let q₂ : R → S × U := fun r => (r.1.val,r.2.2)
  have he₁ (p : D) : p₁ p ∈ e.source := by
    rw [he.source_eq]
    exact p.property.1
  have hg₂ (p : D) : p₂ p ∈ g.source := by
    rw [hg.source_eq]
    change Q.f p.val.val.2 ∈ C
    rw [← p.val.property]
    exact p.property.2
  have he' (r : R) : q₁ r ∈ e.target := by
    rw [he.target_eq]
    exact ⟨r.1.property.1,trivial⟩
  have hg' (r : R) : q₂ r ∈ g.target := by
    rw [hg.target_eq]
    exact ⟨r.1.property.2,trivial⟩
  have we (r : R) : P.f (e.symm (q₁ r)) = r.1.val :=
    (he.over_base _ (e.map_target (he' r))).symm.trans (congrArg Prod.fst (e.right_inv (he' r)))
  have wg (r : R) : Q.f (g.symm (q₂ r)) = r.1.val :=
    (hg.over_base _ (g.map_target (hg' r))).symm.trans (congrArg Prod.fst (g.right_inv (hg' r)))
  let fromProd : D → R := fun p =>
    (⟨projection P Q p.val,p.property⟩,(e (p₁ p)).2,(g (p₂ p)).2)
  let toProd : R → D := fun r =>
    ⟨⟨(e.symm (q₁ r),g.symm (q₂ r)),(we r).trans (wg r).symm⟩,
      by
        change P.f (e.symm (q₁ r)) ∈ A ∩ C
        rw [we]
        exact r.1.property⟩
  have l (p : D) : toProd (fromProd p) = p := by
    have u : q₁ (fromProd p) = e (p₁ p) := Prod.ext (he.over_base _ (he₁ p)).symm rfl
    have v : q₂ (fromProd p) = g (p₂ p) :=
      Prod.ext (p.val.property.trans (hg.over_base _ (hg₂ p)).symm) rfl
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((congrArg e.symm u).trans (e.left_inv (he₁ p)))
      ((congrArg g.symm v).trans (g.left_inv (hg₂ p)))
  have r (a : R) : fromProd (toProd a) = a := by
    refine Prod.ext (Subtype.ext (we a)) (Prod.ext ?_ ?_)
    · change (e (e.symm (q₁ a))).2 = _
      rw [e.right_inv (he' a)]
    · change (g (g.symm (q₂ a))).2 = _
      rw [g.right_inv (hg' a)]
  have hp₁ : Continuous p₁ := (continuous_subtype_val.comp continuous_subtype_val).fst
  have hp₂ : Continuous p₂ := (continuous_subtype_val.comp continuous_subtype_val).snd
  have hq₁ : Continuous q₁ :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst
  have hq₂ : Continuous q₂ :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd
  have u : Continuous fromProd := ((P.smooth.continuous.comp hp₁).subtype_mk _).prodMk
    ((e.continuousOn.comp_continuous hp₁ he₁).snd.prodMk
      (g.continuousOn.comp_continuous hp₂ hg₂).snd)
  have v : Continuous toProd :=
    (((e.continuousOn_symm.comp_continuous hq₁ he').prodMk
      (g.continuousOn_symm.comp_continuous hq₂ hg')).subtype_mk _).subtype_mk _
  exact ⟨⟨⟨fromProd,toProd,l,r⟩,u,v⟩,fun _ => rfl⟩

end
end NonlinearBKNMorphism.Products
