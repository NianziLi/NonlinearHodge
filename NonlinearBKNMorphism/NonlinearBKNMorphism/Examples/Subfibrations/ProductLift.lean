import NonlinearBKNMorphism.Examples.Subfibrations.ProductMultiSection
import NonlinearBKNMorphism.Examples.Subfibrations.ProductHarmonic
import NonlinearBKNMorphism.Geometry.Correspondence.MultiDegree
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion
import NonlinearBKNMorphism.Geometry.Correspondence.BundleLifts

/-!
# The multisection of Example 5.28 as a lift of complex bundles

The trivialization is the identity on the whole product. The vertical
complex structure and the product connection induce the original complex
structure on the total space. The projection of a lift can have critical
points.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Coupling Sections Graphs Graphs.Hamiltonian Bochner
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff

variable {M S Y : Type*} {E : Type}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E]
    [T2Space S] [SecondCountableTopology S] [T2Space Y] [SecondCountableTopology Y]
    [Nonempty Y]

attribute [local instance] curveCharts curveProductManifold productFiberReal productFiniteReal

local instance curveProductComplex : IsManifold 𝓘(ℂ,ℂ × E) 1 (S × Y) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ,ℂ)) (I' := 𝓘(ℂ,E)) (n := 1) S Y

variable (S Y E) in
/-- The product bundle, with the vertical complex structure of the
holomorphic submersion. -/
def productBundle : ComplexFiberBundleOver ℂ E (S × Y) S Y := by
  refine Suspension.HolomorphicSubmersion.bundle Prod.fst ?_
    (fun s => ⟨(s,Classical.arbitrary Y),rfl⟩) (productConnection S Y E).smoothProjection ?_
  · rw [modelWithCornersSelf_prod]
    exact mdifferentiable_fst
  intro s
  let _ : ChartedSpace (ℂ × E) (ℂ × E) := chartedSpaceSelf _
  refine ⟨Set.univ, OpenPartialHomeomorph.refl _, Set.mem_univ s,
    isOpen_univ, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · simp
  · simp
  · intro t y
    exact (contMDiffOn_chart (I := 𝓘(ℝ,ℂ × E)) (x := (t,y)) (n := ∞)).mono (fun _ h => h.2)
  · intro t y
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,ℂ × E)) (x := (t,y)) (n := ∞)).mono
      (fun _ h => ⟨h.1,h.2.1⟩)

local notation "P" => productBundle S Y E
local notation "R" => productConnection S Y E
local notation "J₀" => inducedJ P R

/-- The induced complex structure is the product structure. -/
theorem product_inducedJ (x : S × Y) (v : ℂ × E) :
    (J₀).J x v = (Complex.I • v : ℂ × E) := by
  change splitJ P R x v = _
  rw [splitJ_apply P R x v]
  let b := bundleD (B := ℂ) (V := E) Prod.fst x v
  change Complex.I • (v - (b,0)) + (Complex.I • b,0) = Complex.I • v
  rw [smul_sub, show Complex.I • (b,(0 : E)) = (Complex.I • b,0) from
    Prod.ext rfl (smul_zero _),sub_add_cancel]

variable (S Y E) in
def productHiggs : HiggsTensor P where
  theta _ := 0
  linear_I _ _ := by simp

variable {π : M → S} {u : M → Y} (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)

def graphLift : Subfibrations.HolomorphicLift (J₀) ℂ M :=
  Subfibrations.HolomorphicLift.ofMap (J₀) π hπ (graph π u)
    (smooth_graph π u (Suspension.real_smooth hπ) hu) rfl

local notation "L₀" => graphLift hπ hu

theorem graphLift_du (x : M) (v : ℂ) :
    (L₀).du x v = ((L₀).π x v, D (E := E) u x v) := by
  change Global.D ℂ (ℂ × E) (graph π u) x v = (Global.D ℂ ℂ π x v, D (E := E) u x v)
  unfold Global.D
  rw [modelWithCornersSelf_prod]
  exact DFunLike.congr_fun (mfderiv_prodMk
    ((Suspension.real_smooth hπ).mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x)) v

theorem graphLift_higgs :
    (L₀).IsHiggs (productHiggs S Y E) ↔ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u := by
  constructor
  · intro h x
    apply (Suspension.complex_iff x (hu.mdifferentiable (by simp) x)).mpr
    intro v
    have hd := (h x v).1
    rw [graphLift_du,graphLift_du,product_inducedJ] at hd
    exact congrArg Prod.snd hd
  · intro h x v
    refine ⟨?_,rfl⟩
    rw [graphLift_du,graphLift_du,product_inducedJ,map_smul]
    exact Prod.ext rfl ((Suspension.complex_iff x (hu.mdifferentiable (by simp) x)).mp (h x) v)

theorem graphLift_flat_zero :
    (L₀).IsFlat (realHorizontal P R) ↔ ∀ x, D (E := E) u x = 0 := by
  constructor
  · intro h x
    apply ContinuousLinearMap.ext
    intro v
    have hd := h x v
    rw [graphLift_du] at hd
    exact congrArg Prod.snd hd
  · intro h x v
    rw [graphLift_du,h x]
    rfl

theorem graphLift_flat [PreconnectedSpace M] :
    (L₀).IsFlat (realHorizontal P R) ↔ ∀ x y, u x = u y := by
  rw [graphLift_flat_zero, ← flat_iff_constant u (hu.mdifferentiable (by simp))]
  constructor
  · intro h x a
    constructor <;> simp [coefficients, h x]
  · intro h x
    apply ContinuousLinearMap.ext
    intro a
    rw [← split, (h x a).1, (h x a).2]
    exact add_zero (0 : E)

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Ω : Subfibrations.TwoForm ℂ M} (hΩ : Subfibrations.Hermitian (baseComplex ℂ M) Ω)
    (ΩY : Subfibrations.TwoForm E Y)

/-- The correction form is zero, so the exterior degree of the general
multisection specializes to the integral of the graph pullback. -/
theorem graphLift_degree :
    (L₀).exteriorDegree (productForm S ΩY) 0 Ω hΩ =
      curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ (graph π u) (productForm S ΩY)) := by
  apply congrArg (wedgeDegree Ω hΩ)
  funext x v w
  rw [Global.val_pull]
  exact sub_zero _

end NonlinearBKNMorphism.Subexamples.MultiSection
