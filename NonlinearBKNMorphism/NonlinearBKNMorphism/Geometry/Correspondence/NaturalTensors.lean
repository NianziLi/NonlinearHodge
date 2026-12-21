import NonlinearBKNMorphism.Geometry.Correspondence.GeometricHarmonic

/-!
# The harmonic equations of the actual lifted fields

Compute each derivative from the chart components of the horizontal
lifts and Higgs generators. Only the germ of each coefficient matters,
so no extension away from the product domain enters the hypotheses.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

open GeometricData Filter

namespace AdaptedCoordinates

variable (c : AdaptedCoordinates (P := P) H x U ι)

/-- Apply the derivative of the product coordinate map to a family
of tangent vectors, then take its fiber component. -/
def fiberComponent (A : B →ₗ[ℝ] ((y : X) → TangentSpace 𝓘(ℝ,B × V) y))
    (i : ι) (t : B × F) : B →ₗ[ℝ] F where
  toFun a := c.charts.component A a i t
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by rw [map_smul]; rfl

def realAnti (A : B →ₗ⋆[ℂ] F) : B →L[ℝ] F :=
  LinearMap.toContinuousLinearMap {
    toFun := A
    map_add' := map_add _
    map_smul' r a := by
      change A (r • a) = r • A a
      rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul] }

def horizontalPart := c.fiberComponent (lifts (P := P) H (P.f x))

def generatorPart (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) :=
  c.fiberComponent (generators θ θbar (P.f x))

def coefficients (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (i : ι) : Products.Coefficients B F where
  total p t := if p then
      ((plusPart (c.horizontalPart i t) +
        linearPart (c.generatorPart θ θbar i t)).restrictScalars ℝ).toContinuousLinearMap
    else realAnti (minusPart (c.horizontalPart i t) + (-antiPart (c.generatorPart θ θbar i t)))
  dbar t := realAnti (minusPart (c.horizontalPart i t))
  theta t := ((linearPart (c.generatorPart θ θbar i t)).restrictScalars ℝ).toContinuousLinearMap

def Harmonic (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) : Prop :=
  ∀ i t, t ∈ U → ∀ a b, (c.coefficients θ θbar i).tensors t.1 t.2 a b = 0

end AdaptedCoordinates

namespace HolomorphicAxes

open Linearization NzLean.DifferentialGeometry.Lemma232

variable {m : FiberComoment B V P.f} (d : HolomorphicAxes H θ θbar m x U ι)

theorem read_lift (a : B) (i : ι) {t : B × F} (ht : t ∈ U) :
    (d.pair.Γ a i).val t = d.coordinates.horizontalPart i t a :=
  congrArg Prod.snd ((d.lift a).read i ht).symm

theorem read_gen (a : B) (i : ι) {t : B × F} (ht : t ∈ U) :
    (d.pair.R a i).val t = d.coordinates.generatorPart θ θbar i t a :=
  congrArg Prod.snd ((d.gen a).read i ht).symm

theorem values (a : B) (i : ι) {t : B × F} (ht : t ∈ U) :
    (∀ p, (d.pair.coefficients i).total p t a =
      (d.coordinates.coefficients θ θbar i).total p t a) ∧
    (d.pair.coefficients i).dbar t a = (d.coordinates.coefficients θ θbar i).dbar t a ∧
    (d.pair.coefficients i).theta t a = (d.coordinates.coefficients θ θbar i).theta t a := by
  let h := (2 : ℝ)⁻¹
  have ha := d.read_lift a i ht
  have hb := d.read_lift (Complex.I • a) i ht
  have hr := d.read_gen a i ht
  have hs := d.read_gen (Complex.I • a) i ht
  refine ⟨?_,?_,?_⟩
  · intro p
    cases p
    · change h • ((d.pair.Γ a i).val t + Complex.I • (d.pair.Γ (Complex.I • a) i).val t) +
        -((d.pair.R a i).val t + Complex.I • (d.pair.R (Complex.I • a) i).val t) = _
      rw [ha,hb,hr,hs]
      rfl
    · change h • ((d.pair.Γ a i).val t - Complex.I • (d.pair.Γ (Complex.I • a) i).val t) +
        ((d.pair.R a i).val t - Complex.I • (d.pair.R (Complex.I • a) i).val t) = _
      rw [ha,hb,hr,hs]
      rfl
  · change h • ((d.pair.Γ a i).val t + Complex.I • (d.pair.Γ (Complex.I • a) i).val t) = _
    rw [ha,hb]
    rfl
  · change (d.pair.R a i).val t - Complex.I • (d.pair.R (Complex.I • a) i).val t = _
    rw [hr,hs]
    rfl

omit [FiniteDimensional ℂ B] in
private theorem partial_derivatives {u v : B × F → F} {t : B × F} (h : u =ᶠ[𝓝 t] v) :
    fderiv ℝ (fun b => u (b,t.2)) t.1 = fderiv ℝ (fun b => v (b,t.2)) t.1 ∧
    fderiv ℂ (fun z => u (t.1,z)) t.2 = fderiv ℂ (fun z => v (t.1,z)) t.2 := by
  have h₁ : ContinuousAt (fun b => (b,t.2)) t.1 := continuousAt_id.prodMk_nhds continuousAt_const
  have h₂ : ContinuousAt (fun z => (t.1,z)) t.2 := continuousAt_const.prodMk_nhds continuousAt_id
  exact ⟨(h.comp_tendsto h₁).fderiv_eq,(h.comp_tendsto h₂).fderiv_eq⟩

omit [FiniteDimensional ℂ B] in
private theorem curvature_germ {A D A' D' : B × F → F} {t : B × F} (a b : B)
    (p q : Bool) (hA : A =ᶠ[𝓝 t] A') (hD : D =ᶠ[𝓝 t] D') :
    chartCurvature p q A D t a b = chartCurvature p q A' D' t a b ∧
    mixedPseudo D A t b = mixedPseudo D' A' t b ∧
    fieldBracket (fun z => A (t.1,z)) (fun z => D (t.1,z)) t.2 =
      fieldBracket (fun z => A' (t.1,z)) (fun z => D' (t.1,z)) t.2 := by
  simp only [chartCurvature,mixedPseudo,fieldBracket,delta,Prod.mk.eta,
    (partial_derivatives hA).1,(partial_derivatives hA).2,
    (partial_derivatives hD).1,(partial_derivatives hD).2,hA.eq_of_nhds,hD.eq_of_nhds,and_self]

theorem tensors (i : ι) {t : B × F} (ht : t ∈ U) (a b : B) :
    (d.pair.coefficients i).tensors t.1 t.2 a b =
      (d.coordinates.coefficients θ θbar i).tensors t.1 t.2 a b := by
  let C := d.pair.coefficients i
  let E := d.coordinates.coefficients θ θbar i
  have hT (p : Bool) (v : B) : (fun z => C.total p z v) =ᶠ[𝓝 t] fun z => E.total p z v :=
    (U.isOpen.eventually_mem ht).mono fun _ h => (d.values v i h).1 p
  have hD (v : B) : (fun z => C.dbar z v) =ᶠ[𝓝 t] fun z => E.dbar z v :=
    (U.isOpen.eventually_mem ht).mono fun _ h => (d.values v i h).2.1
  have hφ (v : B) : (fun z => C.theta z v) =ᶠ[𝓝 t] fun z => E.theta z v :=
    (U.isOpen.eventually_mem ht).mono fun _ h => (d.values v i h).2.2
  exact Prod.ext (funext fun p => funext fun q => (curvature_germ a b p q (hT p a) (hT q b)).1)
    (Prod.ext (curvature_germ a b false false (hD a) (hD b)).1
      (Prod.ext (curvature_germ a b true false (hφ a) (hD b)).2.1
        (curvature_germ a b true true (hφ a) (hφ b)).2.2))

theorem harmonic_iff : d.pair.Harmonic ↔ d.coordinates.Harmonic θ θbar := by
  constructor
  · intro h i t ht a b
    exact (d.tensors i ht a b).symm.trans (h i t ht a b)
  · intro h i t ht a b
    exact (d.tensors i ht a b).trans (h i t ht a b)

end HolomorphicAxes

def HarmonicCharts.of_operators [Nontrivial F] [FiniteDimensional ℂ F]
    {W : X → Opens (B × F)} {J : X → Type j}
    {m : FiberComoment B V P.f} (q : (x : X) → HolomorphicAxes H θ θbar m x (W x) (J x))
    (hp : m.Parallel H) (he : Equivariant g m)
    (hl : RelativeLaw g m) (hs : PreservesFiberForm g H)
    (h : ∀ x, (q x).coordinates.Harmonic θ θbar) : HarmonicCharts g H θ θbar W J :=
  .of_coordinates q hp he hl hs (fun x => (q x).harmonic_iff.mpr (h x))

end NonlinearBKNMorphism.Graphs.Hamiltonian
