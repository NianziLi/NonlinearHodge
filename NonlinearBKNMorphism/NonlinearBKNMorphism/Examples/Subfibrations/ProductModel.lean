import NonlinearBKNMorphism.Geometry.Correspondence.VerticalHamiltonian
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric
import NonlinearBKNMorphism.Examples.Subfibrations.CurveExample

/-!
# The fiberwise metric and smooth zero field for Example 5.28

The given Kähler form on the target produces a metric in Definition 4.2
on the product bundle. Its horizontal distribution preserves this metric.
The smooth field and its conjugate vanish, so the shifted connection used
by a general multisection has the same lifts as the product connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Coupling Sections Graphs Graphs.Hamiltonian Bochner
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Manifold ContDiff

variable {M S Y : Type*} {E : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] [Nonempty Y]
    [T2Space S] [SecondCountableTopology S] [T2Space Y] [SecondCountableTopology Y]

attribute [local instance] curveCharts curveProductManifold productFiberReal productFiniteReal
local instance productBaseSmooth : IsManifold 𝓘(ℝ,ℂ) ∞ S := realBaseSmooth ℂ S

local notation "P" => productBundle S Y E
local notation "R" => productConnection S Y E

variable {ΩY : Subfibrations.TwoForm E Y}
    (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hc : Subfibrations.ClosedTwo ΩY)

theorem product_vertical (x : S × Y) (v : verticalSpace ℂ E (P).f x) :
    (v.val : ℂ × E) = (0,v.val.2) := by
  have h : Global.D (ℂ × E) ℂ Prod.fst x = ContinuousLinearMap.fst ℝ ℂ E := by
    unfold Global.D
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  exact Prod.ext ((DFunLike.congr_fun h v.val).symm.trans v.property) rfl

variable (S) in
/-- The Kähler metric restricted from the pullback of the target form. -/
def productFiberMetric : FiberwiseKahlerMetric P := by
  obtain ⟨hs,hd,ht,hp⟩ := product_geometry S hY hc
  refine Subfibrations.RestrictedMetric.fiberMetric P (productForm S ΩY) hs hd ?_ ?_
  · intro x v w
    exact ht x v.val w.val
  · intro x v hv
    let a : ℂ × E := v.val
    have hn : a.2 ≠ 0 := by
      intro e
      apply hv
      exact Subtype.ext ((product_vertical x v).trans (Prod.ext rfl e))
    change 0 < Global.val (productForm S ΩY) x ![a,Complex.I • a]
    have he : a = (0,a.2) := product_vertical x v
    rw [he,show Complex.I • ((0 : ℂ),a.2) = (0,Complex.I • a.2) from
      Prod.ext (smul_zero _) rfl]
    exact hp x a.2 hn

variable (S) in
theorem product_induces :
    Induces (productFiberMetric S hY hc) R (fun x => bilinear (Global.val (productForm S ΩY) x)) where
  alternating _ := bilinear_isAlt (E := ℂ × E) _
  restricts _ _ _ := rfl
  orthogonal x a b := product_horizontal ΩY x a b.val

variable (S) in
theorem product_preserves :
    PreservesFiberForm (productFiberMetric S hY hc) R :=
  Subfibrations.RestrictedMetric.preserves_of_closed P (productForm S ΩY)
    (product_geometry S hY hc).1 (product_geometry S hY hc).2.1 (product_induces S hY hc)

variable (S) in
theorem product_relativeLaw :
    RelativeLaw (productFiberMetric S hY hc) (trivialComoment S Y E) :=
  (relativeLaw_iff (product_induces S hY hc)).mpr (trivial_hamiltonian _)

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E]
    [Nonempty Y] [T2Space S] [SecondCountableTopology S] [T2Space Y]
    [SecondCountableTopology Y] in
private theorem product_zero_smooth (x : S × Y) :
    SmoothComplexAt ℂ E (fun _ : S × Y => 0) x := by
  let _ : ChartedSpace (ℂ × E) (ℂ × E) := chartedSpaceSelf _
  constructor <;> change ContMDiffAt 𝓘(ℝ,ℂ × E) 𝓘(ℝ,ℂ × E) ∞
    (fun y : S × Y => chartD ℂ E x y 0) x <;> simp only [map_zero] <;> exact contMDiffAt_const

variable (S Y E) in
def productAlmostHiggs : AlmostHiggsField P where
  field _ := 0
  smooth _ x _ := product_zero_smooth x

variable (S Y E) in
theorem productConjugateSmooth : SmoothConjugateField P 0 :=
  fun _ x _ => product_zero_smooth x

variable (S Y E) in
theorem product_realHiggs :
    realHiggs P (productAlmostHiggs S Y E) = productHiggs S Y E := rfl

variable (S Y E) in
theorem product_shifted :
    shiftedHorizontal P R (productAlmostHiggs S Y E) 0 (productConjugateSmooth S Y E) =
      realHorizontal P R := by
  have he : (totalConnection P R (productAlmostHiggs S Y E) 0
      (productConjugateSmooth S Y E)).lift = (R).lift := by
    funext x
    apply LinearMap.ext
    intro a
    change (R).lift x a + (0 + 0) = (R).lift x a
    rw [add_zero,add_zero]
  unfold shiftedHorizontal realHorizontal
  congr

variable [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M] {π : M → S} {u : M → Y}
    {Ω : Subfibrations.TwoForm ℂ M}

/-- The flat and Higgs tests use the actual shifted horizontal
distribution and the real part of the smooth field. -/
theorem product_model528 (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hΩ : Subfibrations.Hermitian (baseComplex ℂ M) Ω)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u) :
    let g := productFiberMetric S hY hc
    let θ := productAlmostHiggs S Y E
    let H := shiftedHorizontal P R θ 0 (productConjugateSmooth S Y E)
    let L := graphLift hπ hu
    let d := L.exteriorDegree (productForm S ΩY) 0 Ω hΩ
    let hg := L.IsHiggs (realHiggs P θ)
    let hf := L.IsFlat H
    Induces g R (fun x => bilinear (Global.val (productForm S ΩY) x)) ∧
    PreservesFiberForm g R ∧
    d = curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ u ΩY) ∧
    (hg ↔ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u) ∧
    (hf ↔ ∀ x y, u x = u y) ∧
    (hf ↔ hg ∧ d = 0) := by
  obtain ⟨_,_,_,_,hi,hg,hf,_,heq⟩ := lift_example528 hY hπ hΩ hu
  dsimp only
  rw [product_realHiggs, product_shifted]
  exact ⟨product_induces S hY hc,product_preserves S hY hc,hi,hg,hf,heq⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
