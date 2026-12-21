import NonlinearBKNMorphism.Examples.Subfibrations.BaseDisk
import NonlinearBKNMorphism.Geometry.Correspondence.BundleMetrics

/-!
# Complex vertical frames in product charts

The inverse of the product chart derivative, restricted to the vertical
space, is complex linear. This gives the complex frame in the definition
of a geometric Hamiltonian chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Coupling Coupling.LocalField Sections Graphs Graphs.Hamiltonian Bochner TopologicalSpace
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Manifold ContDiff

variable {S Y : Type*} {E : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] [Nonempty Y]
    [T2Space S] [SecondCountableTopology S] [T2Space Y] [SecondCountableTopology Y]

attribute [local instance] curveCharts curveProductManifold productFiberReal productFiniteReal
  productBaseSmooth

local notation "P" => productBundle S Y E
local notation "R" => productConnection S Y E
local notation "A₀" => ℂ × E


open ComplexFiberBundle.Geometry.DolbeaultOperators

/-- At the center of a chart, the base coordinate of the real
vertical representative vanishes. Its second coordinate defines the
complex frame. -/
theorem chart_frame (x : S × Y) (A B : A₀ →L[ℝ] A₀)
    (hA : ∀ v, A (B v) = v) (hB : ∀ v, B (A v) = v)
    (hfst : ∀ v, (A v).1 = v.1)
    (hI : ∀ v : E, A (0,Complex.I • v) = Complex.I • A (0,v)) :
    ∃ e : (P).T10 x ≃ₗ[ℂ] E, ∀ v, B (realVertical P x v).val = (0,e v) := by
  let k := verticalSpace ℂ E (P).f x
  let L : k →ₗ[ℝ] E := ((ContinuousLinearMap.snd ℝ ℂ E).comp B).toLinearMap.comp k.subtype
  have read (v : k) : B v.val = (0,L v) := by
    refine Prod.ext ?_ rfl
    erw [← hfst, hA v.val]
    have hv := congrArg (@Prod.fst ℂ E) (product_vertical x v)
    exact hv
  have rotate (v : k) : L ((P).J x v) = Complex.I • L v := by
    have a : A (0,L v) = v.val := by erw [← read, hA v.val]
    have b : A (0,Complex.I • L v) = ((P).J x v).val := by
      rw [hI,a]
      rfl
    exact congrArg Prod.snd ((congrArg B b).symm.trans (hB _))
  let m : (P).T10 x →ₗ[ℂ] E := {
    toFun := fun v => L (realVertical P x v)
    map_add' := by
      intro v w
      rw [← map_add]
      apply congrArg L
      apply Subtype.ext
      exact vr_add _ _
    map_smul' := by
      intro c a
      have eq : realVertical P x (c • a) = c.re • realVertical P x a +
          c.im • (P).J x (realVertical P x a) := by
        rw [← realVertical_I]
        apply Subtype.ext
        change vr (c • a.val) = c.re • vr a.val + c.im • vr (Complex.I • a.val)
        rw [vr_smul, vr_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul,
          zero_sub, smul_neg, sub_eq_add_neg]
      rw [eq, map_add, map_smul, map_smul, rotate, RingHom.id_apply,
        ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im] }
  have bij : Function.Bijective m := by
    constructor
    · intro a b h
      have hr : realVertical P x a = realVertical P x b := by
        apply Subtype.ext
        apply (show Function.Injective B from Function.LeftInverse.injective hA)
        rw [read,read]
        exact Prod.ext rfl h
      rw [realVertical_eq, realVertical_eq] at hr
      exact (Bochner.graph10_representative x a).symm.trans
        ((congrArg (graph10 P x) hr).trans (Bochner.graph10_representative x b))
    · intro y
      have vert : A (0,y) ∈ k := by
        have hd : Global.D (ℂ × E) ℂ Prod.fst x = ContinuousLinearMap.fst ℝ ℂ E := by
          unfold Global.D
          rw [modelWithCornersSelf_prod]
          exact mfderiv_fst
        change Global.D (ℂ × E) ℂ Prod.fst x (A (0,y)) = 0
        rw [hd]
        exact hfst (0,y)
      let t : k := ⟨A (0,y),vert⟩
      refine ⟨graph10 P x t, ?_⟩
      change L (realVertical P x (graph10 P x t)) = y
      rw [realVertical_eq, Bochner.realRepresentative_graph10]
      exact congrArg Prod.snd (hB (0,y))
  exact ⟨LinearEquiv.ofBijective m bij, fun v => read (realVertical P x v)⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
