import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import ComplexFiberBundle.Geometry.WeilCriterion.WeilConnectionForms
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Holomorphic dependence of a finite-dimensional family of vector fields

In a product chart for an associated bundle, a horizontal coefficient is a
family of vector fields on the fiber. Pointwise holomorphic dependence on
the base suffices for holomorphicity in the finite-dimensional space of
fiberwise holomorphic vector fields. -/

noncomputable section
namespace NonlinearHodge.PaperGeometry.Weil

variable {B W Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {U : Set B} (family : B → W)

/-- Separating linear observations detect holomorphicity of finite-dimensional
families, on any subset on which the observations are differentiable. -/
theorem differentiableOn_of_separating_tests (test : Y → Module.Dual ℂ W)
    (separate : ∀ w, (∀ y, test y w = 0) → w = 0)
    (regular : ∀ y, DifferentiableOn ℂ (fun b => test y (family b)) U) :
    DifferentiableOn ℂ family U := by
  let H : Submodule ℂ (Module.Dual ℂ W) := {
    carrier := {f | DifferentiableOn ℂ (fun b => f (family b)) U}
    zero_mem' := differentiableOn_const 0
    add_mem' := fun hf hg => hf.add hg
    smul_mem' := fun c f hf => hf.const_smul c }
  have ann : H.dualCoannihilator = ⊥ := by
    refine H.dualCoannihilator.eq_bot_iff.mpr ?_
    intro w hw
    exact separate w (fun y => (Submodule.mem_dualCoannihilator w).mp hw (test y) (regular y))
  have top : H = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := H), ann, Submodule.dualAnnihilator_bot]
  let basis := Module.finBasis ℂ W
  have coords : DifferentiableOn ℂ (fun b => basis.equivFunL (family b)) U := by
    intro b hb
    apply differentiableWithinAt_pi.mpr
    intro i
    have hmem : basis.coord i ∈ H := by rw [top]; exact Submodule.mem_top
    exact hmem b hb
  intro b hb
  have h := basis.equivFunL.symm.toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt b
    (coords b hb)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

/-- Fiber evaluations of a finite-dimensional space of sections separate
its elements. Each evaluation may take values in a different tangent space. -/
theorem differentiableOn_of_fiber_evaluations {T : Y → Type*}
    [∀ y, NormedAddCommGroup (T y)] [∀ y, NormedSpace ℂ (T y)] [∀ y, FiniteDimensional ℂ (T y)]
    (ev : (y : Y) → W →ₗ[ℂ] T y) (separate : ∀ w, (∀ y, ev y w = 0) → w = 0)
    (regular : ∀ y, DifferentiableOn ℂ (fun b => ev y (family b)) U) :
    DifferentiableOn ℂ family U := by
  apply differentiableOn_of_separating_tests family
    (fun a : (y : Y) × Module.Dual ℂ (T y) => a.2.comp (ev a.1))
  · intro w hw
    exact separate w fun y => (Module.forall_dual_apply_eq_zero_iff ℂ (ev y w)).mp fun φ =>
      hw ⟨y, φ⟩
  · intro ⟨y, φ⟩ b hb
    exact φ.toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt b (regular y b hb)


section Manifold

open scoped Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace B S]

/-- On an arbitrary complex base, holomorphicity on an open set can be
tested by a separating family of linear observations. -/
theorem mdifferentiableOn_of_separating_tests (f : S → W) (O : TopologicalSpace.Opens S)
    (test : Y → Module.Dual ℂ W) (separate : ∀ w, (∀ y, test y w = 0) → w = 0)
    (regular : ∀ y, MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,ℂ) (fun x => test y (f x)) O) :
    MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,W) f O := by
  let H : Submodule ℂ (Module.Dual ℂ W) := {
    carrier := {φ | ∀ x ∈ O, MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,ℂ) (fun b => φ (f b)) x}
    zero_mem' := fun _ _ => mdifferentiableAt_const
    add_mem' := fun ha hb x hx => (ha x hx).add (hb x hx)
    smul_mem' := fun c φ hφ x hx => mdifferentiableAt_const.smul (hφ x hx) }
  have ann : H.dualCoannihilator = ⊥ := by
    refine H.dualCoannihilator.eq_bot_iff.mpr ?_
    intro w hw
    apply separate
    intro y
    apply (Submodule.mem_dualCoannihilator w).mp hw (test y)
    exact fun x hx => (regular y x hx).mdifferentiableAt (O.isOpen.mem_nhds hx)
  have htop : H = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := H), ann, Submodule.dualAnnihilator_bot]
  let basis := Module.finBasis ℂ W
  classical
  intro x hx
  have sumHol (t : Finset (Fin (Module.finrank ℂ W))) :
      MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,W) (fun b => ∑ i ∈ t, basis.coord i (f b) • basis i) x := by
    induction t using Finset.induction_on with
    | empty => simpa using (mdifferentiableAt_const (c := (0 : W)) (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,W)) (x := x))
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      have hm : basis.coord i ∈ H := by rw [htop]; exact Submodule.mem_top
      exact ((hm x hx).smul mdifferentiableAt_const).add ih
  have hsum (b : S) : (∑ i, basis.coord i (f b) • basis i) = f b := basis.sum_repr (f b)
  simpa only [hsum] using (sumHol Finset.univ).mdifferentiableWithinAt (s := (O : Set S))

/-- Construct the associated connection coefficients on a holomorphic bundle chart atlas
from the actual vector-field evaluations on a complex base. Holomorphicity of the coefficient
with values in the full space of fiber fields follows from finite rank. -/
def ConnectionForms.ofFiberEvaluations {G ι : Type*} [Group G]
    [Module (MonoidAlgebra ℂ G) W] [FiniteDimensional ℂ B]
    {T : Y → Type*} [∀ y, NormedAddCommGroup (T y)]
    [∀ y, NormedSpace ℂ (T y)] [∀ y, FiniteDimensional ℂ (T y)]
    (ev : (y : Y) → W →ₗ[ℂ] T y) (separate : ∀ w, (∀ y, ev y w = 0) → w = 0)
    (opens : ι → TopologicalSpace.Opens S) (g : ι → ι → S → G)
    (baseChange : ι → ι → S → B →L[ℂ] B) (shift : ι → ι → S → B → W)
    (a : ι → S → B →L[ℂ] W)
    (holEval : ∀ i v y, MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,T y) (fun b => ev y (a i b v)) (opens i))
    (changeLaw : ∀ i j b, b ∈ opens i → b ∈ opens j → ∀ v,
      a j b (baseChange i j b v) = MonoidAlgebra.of ℂ G (g i j b) • a i b v + shift i j b v) :
    ConnectionForms opens g baseChange shift where
  coeff := a
  overlap := changeLaw
  hol i := by
    let test (p : B × Y) : (B →L[ℂ] W) →ₗ[ℂ] T p.2 := {
      toFun := fun l => ev p.2 (l p.1)
      map_add' := fun _ _ => (ev p.2).map_add _ _
      map_smul' := fun c _ => (ev p.2).map_smul c _ }
    apply mdifferentiableOn_of_separating_tests (a i) (opens i)
      (fun t : (p : B × Y) × Module.Dual ℂ (T p.2) => t.2.comp (test t.1))
    · intro l hl
      ext v
      apply separate
      intro y
      exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => hl ⟨(v,y), φ⟩
    · intro ⟨⟨v,y⟩, φ⟩ b hb
      exact φ.toContinuousLinearMap.differentiable.comp_mdifferentiableWithinAt (holEval i v y b hb)

end Manifold
end NonlinearHodge.PaperGeometry.Weil
