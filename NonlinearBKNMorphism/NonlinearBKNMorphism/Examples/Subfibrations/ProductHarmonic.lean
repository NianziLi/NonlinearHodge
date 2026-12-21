import NonlinearBKNMorphism.Examples.Subfibrations.ProductCurveConnection
import NonlinearBKNMorphism.Geometry.Products.Pullback

/-!
# Harmonicity and the zero comoment for the product in Example 5.28

The graph of a horizontal splitting in product coordinates has vertical
component dℓ ∘ pr₂ ∘ H ∘ d(k⁻¹), where k, ℓ are base and fiber charts.
Both of its Wirtinger components vanish for the product splitting. We
evaluate the full curvature and all three pseudo-curvature coefficients
and verify the comoment identities over arbitrary open subsets.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

open Coupling Sections VectorField
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open Linearization
open scoped Manifold ContDiff Topology

variable {S Y : Type*} {E : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E]

attribute [local instance] curveCharts curveProductManifold
local instance harmonicBaseReal : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S
local instance harmonicFiberReal : IsManifold 𝓘(ℝ,E) ∞ Y := Graphs.realBaseSmooth E Y

local notation "IX" => 𝓘(ℝ,ℂ × E)
local notation "IM" => 𝓘(ℝ,ℂ)
local notation "IY" => 𝓘(ℝ,E)

section Chart

variable (H : RealConnection ℂ E (@Prod.fst S Y)) (s : S) (y : Y)

/-- Vertical component of the horizontal lift, in product coordinates. -/
def slope (z : ℂ × E) : ℂ →L[ℝ] E :=
  let k := chartAt ℂ s
  let l := chartAt E y
  let x := (k.symm z.1,l.symm z.2)
  let f := (LinearMap.snd ℝ ℂ E).comp (H.lift x)
  (Global.D E E l x.2).comp (f.toContinuousLinearMap.comp (Global.D ℂ ℂ k.symm z.1))

theorem slope_eq (z : ℂ × E) (hz : z ∈ ((chartAt ℂ s).prod (chartAt E y)).target) (a : ℂ) :
    let q := (chartAt ℂ s).prod (chartAt E y)
    slope H s y z a =
      (Global.D (ℂ × E) (ℂ × E) q (q.symm z)
        (H.lift (q.symm z) (Global.D ℂ ℂ (chartAt ℂ s).symm z.1 a))).2 := by
  let k := chartAt ℂ s
  let l := chartAt E y
  let q := k.prod l
  let x := q.symm z
  have hx : x ∈ q.source := q.map_target hz
  have hk := (contMDiffOn_chart (I := IM) (x := s) (n := ∞)).contMDiffAt
    (k.open_source.mem_nhds hx.1)
  have hl := (contMDiffOn_chart (I := IY) (x := y) (n := ∞)).contMDiffAt
    (l.open_source.mem_nhds hx.2)
  have hd : Global.D (ℂ × E) (ℂ × E) q x =
      (Global.D ℂ ℂ k x.1).prodMap (Global.D E E l x.2) := by
    unfold Global.D
    rw [modelWithCornersSelf_prod]
    have h := mfderiv_prodMap (p := x) (hk.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))
    exact h
  exact congrArg (fun A : ℂ × E →L[ℝ] ℂ × E =>
    (A (H.lift x (Global.D ℂ ℂ k.symm z.1 a))).2) hd.symm

private def wirtinger (p : Bool) (A : ℂ →L[ℝ] E) : ℂ →L[ℝ] E :=
  let J := Complex.I • ContinuousLinearMap.id ℝ ℂ
  let B := Complex.I • A.comp J
  (2 : ℂ)⁻¹ • (if p then A - B else A + B)

/-- The connection with zero Higgs field, including its underlying
Dolbeault coefficient. -/
def zeroHiggsCharts : Products.Coefficients ℂ E where
  total p z := wirtinger p (slope H s y z)
  dbar z := wirtinger false (slope H s y z)
  theta := 0

theorem slope_zero (z : ℂ × E) :
    slope (productConnection S Y E) s y z = 0 := by
  ext a
  exact map_zero (Global.D E E (chartAt E y) ((chartAt E y).symm z.2))

theorem trivial_charts :
    zeroHiggsCharts (productConnection S Y E) s y =
      (⟨0,0,0⟩ : Products.Coefficients ℂ E) := by
  simp [zeroHiggsCharts,slope_zero,wirtinger]
  exact ⟨rfl,rfl⟩

theorem product_harmonic :
    (zeroHiggsCharts (productConnection S Y E) s y).Harmonic := by
  rw [trivial_charts]
  intro x z v w
  apply Prod.ext
  · funext p q
    simp [Products.Coefficients.tensors,chartCurvature,delta,splitC,coeff10,coeff01,fieldBracket]
  · simp [Products.Coefficients.tensors,chartCurvature,delta,splitC,coeff10,coeff01,fieldBracket,
      mixedPseudo]

theorem product_regular (x : ℂ) (z : E) :
    (zeroHiggsCharts (productConnection S Y E) s y).Regular x z := by
  rw [trivial_charts]
  simp [Products.Coefficients.Regular,Products.Pure]

theorem pull_product_harmonic (π : ℂ → ℂ) (hπ : ContDiff ℂ 2 π) :
    ((zeroHiggsCharts (productConnection S Y E) s y).pullback π).Harmonic := by
  intro x z v w
  rw [Products.Coefficients.pull_tensors _ hπ.contDiffAt (product_regular s y _ z)]
  exact product_harmonic s y _ _ _ _

end Chart

section Comoment

open Global

variable (Z W : (x : S × Y) → TangentSpace 𝓘(ℝ,ℂ × E) x)
    {U : Set S} (hU : IsOpen U)
    (hW : ∀ s ∈ U, FiberComoment.along Prod.fst W s ∈ (trivialComoment S Y E).space s)
    {x : S × Y} (hx : x.1 ∈ U)

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] in
theorem trivial_comoment_value : (trivialComoment S Y E).value W = 0 := by
  funext p
  unfold FiberComoment.value
  split <;> rfl

include hW hx in
omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] in
private theorem zero_on_domain : W x = 0 := by
  have h : FiberComoment.along Prod.fst W x.1 = 0 := hW x.1 hx
  exact congrFun h ⟨x,rfl⟩

include hU hW hx in
omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] in
/-- Bracket preservation on an arbitrary open subset of the base. The
first field can in particular be any local horizontal lift. -/
theorem trivial_bracket :
    FiberComoment.along Prod.fst (mlieBracket IX Z W) x.1 ∈
      (trivialComoment S Y E).space x.1 := by
  change FiberComoment.along Prod.fst _ x.1 = 0
  funext p
  have hp : p.val.1 ∈ U := by rw [show p.val.1 = x.1 from p.property]; exact hx
  have hw : W =ᶠ[𝓝 p.val] 0 :=
    (continuousAt_fst.eventually (hU.eventually_mem hp)).mono fun _ h =>
      zero_on_domain W hW h
  have hz : Z =ᶠ[𝓝 p.val] Z := Filter.EventuallyEq.rfl
  exact (hz.mlieBracket_vectorField_eq hw).trans (congrFun (mlieBracket_zero_right (W := Z)) p.val)

include hU hW hx in
omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] in
/-- Equivariance on the zero Lie algebra, with domain preservation. -/
theorem trivial_equivariance (ΩX : Subfibrations.TwoForm (ℂ × E) (S × Y)) :
    let c := trivialComoment S Y E
    FiberComoment.along Prod.fst (mlieBracket IX Z W) x.1 ∈ c.space x.1 ∧
      c.value (mlieBracket IX Z W) x = Global.val ΩX x ![Z x,W x] := by
  refine ⟨trivial_bracket Z W hU hW hx,?_⟩
  rw [trivial_comoment_value]
  exact ((Global.val ΩX x).map_coord_zero 1 (zero_on_domain W hW hx)).symm

include hU hW hx in
/-- The parallelism identity for every local base field. -/
theorem trivial_parallel_on (v : S → ℂ) :
    let c := trivialComoment S Y E
    let H := fun p : S × Y => (productConnection S Y E).lift p (v p.1)
    let T := mlieBracket IX H W
    FiberComoment.along Prod.fst T x.1 ∈ c.space x.1 ∧
      Global.D (ℂ × E) ℝ (c.value W) x (H x) = c.value T x := by
  refine ⟨trivial_bracket _ W hU hW hx,?_⟩
  rw [trivial_comoment_value,trivial_comoment_value]
  exact DFunLike.congr_fun (mfderiv_const (I := IX) (I' := 𝓘(ℝ,ℝ)) (x := x) (c := 0)) _

include hW hx in
omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] in
theorem trivial_hamiltonian_on (ΩX : Subfibrations.TwoForm (ℂ × E) (S × Y)) :
    let c := trivialComoment S Y E
    ContMDiff IX 𝓘(ℝ,ℝ) ∞ (c.value W) ∧
      ∀ v : ℂ × E, Global.D (ℂ × E) ℝ (c.value W) x v = -Global.val ΩX x ![W x,v] := by
  dsimp only
  rw [trivial_comoment_value]
  refine ⟨contMDiff_const,?_⟩
  intro v
  have hv : Global.val ΩX x ![W x,v] = 0 :=
    (Global.val ΩX x).map_coord_zero 0 (zero_on_domain W hW hx)
  rw [hv,neg_zero]
  exact DFunLike.congr_fun (mfderiv_const (I := IX) (I' := 𝓘(ℝ,ℝ)) (x := x) (c := 0)) _

end Comoment

end NonlinearBKNMorphism.Subexamples.MultiSection
