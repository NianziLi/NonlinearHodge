import NonlinearBKNMorphism.Geometry.Products.ProductRelativePair
import NonlinearBKNMorphism.Geometry.Products.Split
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianCoefficients
import NonlinearBKNMorphism.Geometry.Correspondence.NaturalTensors

/-!
# Tensor equations in the charts of a fiber product

Decomposition of the two real lifts gives block formulas for the four
coefficients. These formulas hold throughout the chart, so they also
compute the curvature and pseudocurvature, including the mixed derivatives.
-/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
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
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

attribute [local instance] productComplexBaseSmooth
attribute [local instance low] chartsProdFiber smoothProdFiber

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance productTensorChartRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000

open SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q
local notation "L" => productConnection P Q H G

open Set TopologicalSpace Coupling.LocalField
open Graphs.Hamiltonian.GeometricData (lifts)
open Coupling.Global (baseAxis)

namespace ProductFamily
universe j k

variable {H G} (t : FiberProduct P Q) {O : Opens (B × V)} {N : Opens (B × W)}
  {ι : Type j} {κ : Type k}
  (c : AdaptedCoordinates (P := P) H t.val.1 O ι)
  (d : AdaptedCoordinates (P := Q) G t.val.2 N κ)


open NonlinearBKNMorphism.Linearization NzLean.DifferentialGeometry.Lemma232
open private HolomorphicAxes.curvature_germ HolomorphicAxes.partial_derivatives
  from NonlinearBKNMorphism.Geometry.Correspondence.NaturalTensors

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
  (hs : SmoothConjugateField P φ) (hr : SmoothConjugateField Q ψ)

local notation "K₁" => totalConnection P H θ φ hs
local notation "F" => totalConnection Q G η ψ hr
local notation "D" => productConnection P Q K₁ F
local notation "Ψ" => productConjugate P Q H G θ η φ ψ hs hr
local notation "Θ" => productHiggs P Q θ η
local notation "C" => adapted P Q t c d

theorem horizontal_pair (A : RealConnection B V P.f) (M : RealConnection B W Q.f)
    (i : ι × κ) {x : E} (hx : x ∈ region O N) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (C).fiberComponent (lifts (P := T) (productConnection P Q A M) ((T).f t)) i x b =
      (c.fiberComponent (lifts (P := P) A (P.f t.val.1)) i.1 (first x) b,
       d.fiberComponent (lifts (P := Q) M (Q.f t.val.2)) i.2 (second x) b) :=
  push_lifts P Q t c d A M i hx b

theorem generator_pair (i : ι × κ) {x : E} (hx : x ∈ region O N) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (C).generatorPart Θ Ψ i x b =
      (c.generatorPart θ φ i.1 (first x) b,d.generatorPart η ψ i.2 (second x) b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := (C).relative_generator_formula (K := D) (θ := Θ) (θbar := Ψ)
    (by rw [← product_totalConnection P Q H G θ η φ ψ hs hr]; exact fun _ _ => rfl) i x hx b
  have ha := c.relative_generator_formula (K := K₁) (θ := θ) (θbar := φ)
    (fun _ _ => rfl) i.1 (first x) hx.1 b
  have hb := d.relative_generator_formula (K := F) (θ := η) (θbar := ψ)
    (fun _ _ => rfl) i.2 (second x) hx.2 b
  rw [h,ha,hb]
  unfold AdaptedCoordinates.horizontalPart
  rw [horizontal_pair P Q t c d H G i hx,horizontal_pair P Q t c d K₁ F i hx]
  rfl

/-- All four type coefficients and their two sums in one paired chart. -/
theorem coefficients_pair (i : ι × κ) {x : E} (hx : x ∈ region O N) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    let A := (C).coefficients Θ Ψ i
    let M := (c.coefficients θ φ i.1).prod (d.coefficients η ψ i.2)
    (∀ p, A.total p x b = M.total p x b) ∧ A.dbar x b = M.dbar x b ∧
      A.theta x b = M.theta x b ∧
      (C).partialPart i x b = (c.partialPart i.1 (first x) b,d.partialPart i.2 (second x) b) ∧
      (C).thetaBarPart Θ Ψ i x b =
        (c.thetaBarPart θ φ i.1 (first x) b,d.thetaBarPart η ψ i.2 (second x) b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let h := (2 : ℝ)⁻¹
  let l := (C).horizontalPart i x
  let m := (C).generatorPart Θ Ψ i x
  let a := c.horizontalPart i.1 (first x)
  let f := d.horizontalPart i.2 (second x)
  let g := c.generatorPart θ φ i.1 (first x)
  let k := d.generatorPart η ψ i.2 (second x)
  have hl (v : B) : l v = (a v,f v) := horizontal_pair P Q t c d H G i hx v
  have hm (v : B) : m v = (g v,k v) := generator_pair P Q t c d θ η φ ψ hs hr i hx v
  have he₁ : plusPart l b = (plusPart a b,plusPart f b) := by
    change h • (l b - Complex.I • l (Complex.I • b)) = _
    rw [hl,hl]
    rfl
  have he₂ : minusPart l b = (minusPart a b,minusPart f b) := by
    change h • (l b + Complex.I • l (Complex.I • b)) = _
    rw [hl,hl]
    rfl
  have he₃ : linearPart m b = (linearPart g b,linearPart k b) := by
    change m b - Complex.I • m (Complex.I • b) = _
    rw [hm,hm]
    rfl
  have he₄ : antiPart m b = (antiPart g b,antiPart k b) := by
    change m b + Complex.I • m (Complex.I • b) = _
    rw [hm,hm]
    rfl
  refine ⟨?_,he₂,he₃,he₁,congrArg Neg.neg he₄⟩
  intro p
  cases p
  · exact congrArg₂ (· + ·) he₂ (congrArg Neg.neg he₄)
  · exact congrArg₂ (· + ·) he₁ he₃

/-- Relative holomorphicity and the smoothness of the two real lifts
provide the regularity needed to differentiate all type coefficients. -/
theorem good_slots {x : X} (a : AdaptedCoordinates (P := P) H x O ι)
    (r : RelativePair H θ φ) (i : ι) {y : B × V} (hy : y ∈ O) :
    (a.coefficients θ φ i).SmoothSlots y.1 y.2 ∧
    (∀ b, Good (fun z => a.partialPart i z b) y.1 y.2) ∧
    (∀ b, Good (fun z => a.thetaBarPart θ φ i z b) y.1 y.2) := by
  let M := a.coefficients θ φ i
  let h := (2 : ℝ)⁻¹
  have hg (b : B) := a.generator_regular θ φ r.conjugate i hy b
  have hl (b : B) := a.lift_regular H i hy b
  have he (b : B) := a.relative_generators r.conjugate r.generators b i y hy
  have hd (b : B) := a.relative_of_quotients r.hpartial r.hdbar b i y hy
  have hb : DifferentiableAt ℝ (fun z => (z,y.2)) y.1 :=
    differentiableAt_id.prodMk (differentiableAt_const y.2)
  have h₁ (b : B) : Good (fun z => a.partialPart i z b) y.1 y.2 := by
    have hreal := ((((hl b).sub ((hl (Complex.I • b)).const_smul Complex.I)).const_smul h).differentiableAt
      (by simp)).comp y.1 hb
    exact ⟨hreal, ((hd b).sub ((hd (Complex.I • b)).const_smul Complex.I)).const_smul h⟩
  have h₂ (b : B) : Good (fun z => M.dbar z b) y.1 y.2 := by
    have hreal := ((((hl b).add ((hl (Complex.I • b)).const_smul Complex.I)).const_smul h).differentiableAt
      (by simp)).comp y.1 hb
    exact ⟨hreal, ((hd b).add ((hd (Complex.I • b)).const_smul Complex.I)).const_smul h⟩
  have h₃ (b : B) : Good (fun z => M.theta z b) y.1 y.2 := by
    have hreal := (((hg b).sub ((hg (Complex.I • b)).const_smul Complex.I)).differentiableAt
      (by simp)).comp y.1 hb
    exact ⟨hreal, (he b).sub ((he (Complex.I • b)).const_smul Complex.I)⟩
  have h₄ (b : B) : Good (fun z => a.thetaBarPart θ φ i z b) y.1 y.2 := by
    have hreal := ((((hg b).add ((hg (Complex.I • b)).const_smul Complex.I)).neg).differentiableAt
      (by simp)).comp y.1 hb
    exact ⟨hreal, ((he b).add ((he (Complex.I • b)).const_smul Complex.I)).neg⟩
  refine ⟨⟨?_,h₂,h₃⟩,h₁,h₄⟩
  intro p b
  cases p
  · exact ⟨(h₂ b).1.add (h₄ b).1,(h₂ b).2.add (h₄ b).2⟩
  · exact ⟨(h₁ b).1.add (h₃ b).1,(h₁ b).2.add (h₃ b).2⟩

variable (r : RelativePair H θ φ) (s : RelativePair G η ψ)
local notation "Ψ'" => productConjugate P Q H G θ η φ ψ r.conjugate s.conjugate

/-- All type components of F and G for the double-prime operator. -/
theorem tensors_pair (i : ι × κ) {x : E} (hx : x ∈ region O N) (v w : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    let m := (c.coefficients θ φ i.1).tensors x.1 x.2.1 v w
    let n := (d.coefficients η ψ i.2).tensors x.1 x.2.2 v w
    ((C).coefficients Θ Ψ' i).tensors x.1 x.2 v w =
      (fun p q => (m.1 p q,n.1 p q),
       (m.2.1,n.2.1), (m.2.2.1,n.2.2.1), (m.2.2.2,n.2.2.2)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let A := (C).coefficients Θ Ψ' i
  let M := c.coefficients θ φ i.1
  let J := d.coefficients η ψ i.2
  let Z₁ := M.prod J
  have hm : M.SmoothSlots x.1 x.2.1 :=
    (good_slots P θ φ c r i.1 (y := first x) hx.1).1
  have hj : J.SmoothSlots x.1 x.2.2 :=
    (good_slots Q η ψ d s i.2 (y := second x) hx.2).1
  refine Eq.trans (b := Z₁.tensors x.1 x.2 v w) ?_ (M.product_tensors J hm hj v w)
  have hn : ∀ᶠ y in 𝓝 x, y ∈ region O N := (region O N).isOpen.eventually_mem hx
  have hT (b : Bool) (k : B) : (fun y => A.total b y k) =ᶠ[𝓝 x] (fun y => Z₁.total b y k) :=
    hn.mono fun _ h => (coefficients_pair P Q t c d θ η φ ψ r.conjugate s.conjugate i h k).1 b
  have hD (k : B) : (fun y => A.dbar y k) =ᶠ[𝓝 x] (fun y => Z₁.dbar y k) :=
    hn.mono fun _ h => (coefficients_pair P Q t c d θ η φ ψ r.conjugate s.conjugate i h k).2.1
  have hθ (k : B) : (fun y => A.theta y k) =ᶠ[𝓝 x] (fun y => Z₁.theta y k) :=
    hn.mono fun _ h => (coefficients_pair P Q t c d θ η φ ψ r.conjugate s.conjugate i h k).2.2.1
  exact Prod.ext (funext fun b => funext fun e => (HolomorphicAxes.curvature_germ v w b e (hT b v) (hT e w)).1)
    (Prod.ext (HolomorphicAxes.curvature_germ v w false false (hD v) (hD w)).1
      (Prod.ext (HolomorphicAxes.curvature_germ v w true false (hθ v) (hD w)).2.1
        (HolomorphicAxes.curvature_germ v w true true (hθ v) (hθ w)).2.2))

theorem harmonic_pair (hc : c.Harmonic θ φ) (hd : d.Harmonic η ψ) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (C).Harmonic Θ Ψ' := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro i x hx v w
  have hy : x ∈ region O N := hx
  rw [tensors_pair P Q t c d θ η φ ψ r s i hy v w]
  have hm := hc i.1 (first x) hy.1 v w
  have hn := hd i.2 (second x) hy.2 v w
  change (c.coefficients θ φ i.1).tensors x.1 x.2.1 v w = _ at hm
  change (d.coefficients η ψ i.2).tensors x.1 x.2.2 v w = _ at hn
  rw [hm,hn]
  rfl

end ProductFamily
end
end NonlinearBKNMorphism.Products
