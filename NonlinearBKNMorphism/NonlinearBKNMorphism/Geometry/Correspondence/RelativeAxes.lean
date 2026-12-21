import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedProducts
import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionFields
import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionHarmonic

/-!
# Relative holomorphicity from bracket conditions

The two quotient lift conditions apply to the (1,0) and (0,1)
representatives of a real horizontal lift. Their vertical readings
add to the full vertical coefficient. For a real vertical generator
the test is exactly the bracket criterion on its (1,0) field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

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
  {H : RealConnection B V P.f} {U : Opens (B × F)} {ι : Type j} {x : X}
  (q : AdaptedCoordinates (P := P) H x U ι)

local notation "E" => B × V
local notation "G" => B × F
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IG" => 𝓘(ℝ,B × F)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open VectorField

local instance relativeLiftsBase : IsManifold IB ∞ S := realBaseSmooth B S

variable {A : AlmostConnection P} {d : QuotientDbar P}

/-- Bracket preservation by the two quotient splittings implies
holomorphicity of the full lift along the fibers. -/
theorem relative_lifts {K : RealConnection B V P.f} (hA : RelativeLift A) (hd : Lifting d)
    (ha : InducesPartial P K A) (he : InducesDbar P K d) :
    q.charts.RelativeHol (lifts (P := P) K (P.f x)) := by
  let s := P.f x
  let R := lifts (P := P) K s
  have hs : q.charts.Smooth R :=
    fun _ y hy => horizontal_smooth (K := K) (q.region y hy) _
  intro a i t ht
  let y := q.charts.p i t
  let r := fun z => baseAxis s (axisCoord s a) z
  let W := R a
  let Z := R (Complex.I • a)
  let L₁ := fun z => vec (W z) (-(Z z))
  let L₂ := fun z => vec (W z) (Z z)
  have hw : SmoothTangentAt B V W y :=
    (ConnectionFields.section_iff _ _).mpr (hs a _ (q.charts.covers i ht))
  have hz : SmoothTangentAt B V Z y :=
    (ConnectionFields.section_iff _ _).mpr (hs _ _ (q.charts.covers i ht))
  have h₁ : SmoothComplexAt B V L₁ y := by
    refine ⟨hw,?_⟩
    change SmoothTangentAt B V (fun z => -(Z z)) y
    unfold SmoothTangentAt
    simp only [map_neg]
    exact hz.neg
  have h₂ : SmoothComplexAt B V L₂ y := ⟨hw,hz⟩
  have hv : ∀ᶠ z in 𝓝 y, Z z = K.lift z (Complex.I • r (P.f z)) := by
    have hy : P.f y ∈ (chartAt B s).source := q.region _ (q.charts.covers i ht)
    filter_upwards [(P.smooth y).continuousAt.preimage_mem_nhds
      ((chartAt B s).open_source.mem_nhds hy)] with z hz'
    exact congrArg (K.lift z) (axis_I s _ hz' a)
  have b₁ := hA y r L₁ h₁ (by
    filter_upwards [hv] with z h
    change (P.T01 z).mkQ (vec (W z) (-(Z z))) = A.sectionMap z (r (P.f z))
    rw [h, ← map_neg]
    exact ha z (r (P.f z)))
  have b₂ := hd y r L₂ h₂ (by
    filter_upwards [hv] with z h
    change (P.T01 z).mkQ (vec (W z) (Z z)) = dbarLift P d z (baseBar (r (P.f z)))
    rw [h]
    exact he z (baseBar (r (P.f z))))
  let w : G → F := fun u => (q.charts.push R a i u).2
  let z : G → F := fun u => (q.charts.push R (Complex.I • a) i u).2
  have dw : DifferentiableAt ℝ w t :=
    (q.charts.push_smooth R hs a i ht).snd.differentiableAt (by simp)
  have dz : DifferentiableAt ℝ z t :=
    (q.charts.push_smooth R hs _ i ht).snd.differentiableAt (by simp)
  let g₁ := fun u => (2 : ℂ)⁻¹ • (w u + Complex.I • -z u)
  let g₂ := fun u => (2 : ℂ)⁻¹ • (w u + Complex.I • z u)
  have d₁ : DifferentiableAt ℝ g₁ t :=
    (dw.add (dz.neg.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have d₂ : DifferentiableAt ℝ g₂ t :=
    (dw.add (dz.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have r₁ := q.relative_of_read i ht (L := L₁) d₁ (by
    intro u hu
    let M := fiberComponentD B V (fun v => ((q.charts.p i).symm v).2) u
    change (2 : ℂ)⁻¹ • (M (R a u) + Complex.I • M (-(R (Complex.I • a) u))) = _
    rw [map_neg]
    unfold M
    erw [q.read_push i R a u hu, q.read_push i R _ u hu]) b₁
  have r₂ := q.relative_of_read i ht (L := L₂) d₂ (by
    intro u hu
    let M := fiberComponentD B V (fun v => ((q.charts.p i).symm v).2) u
    change (2 : ℂ)⁻¹ • (M (R a u) + Complex.I • M (R (Complex.I • a) u)) = _
    unfold M
    erw [q.read_push i R a u hu, q.read_push i R _ u hu]) b₂
  have hsum (u : G) : g₁ u + g₂ u = w u := by
    unfold g₁ g₂
    rw [← smul_add,smul_neg,add_add_add_comm,neg_add_cancel,add_zero,half_complex]
  apply (r₁.add r₂).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun b => (hsum (t.1,b)).symm

variable {θ : AlmostHiggsField P} {θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y}

/-- Relative holomorphicity of the vertical (1,0) generators, stated
intrinsically in the complexified tangent bundle. -/
def GeneratorHolomorphic (P : ComplexFiberBundleOver B V X S Y)
    (θ : AlmostHiggsField P) (θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y) : Prop :=
  ∀ (s : S) (b : B) (y : X), P.f y ∈ (chartAt B s).source →
    P.FiberwiseHolomorphicAt
      (fun z => Hamiltonian.intrinsic θ θbar z (baseAxis s b (P.f z))) y

/-- The real generator has holomorphic fiber coefficients, using only
the vertical bracket criterion and the regularity of the conjugate field. -/
theorem relative_generators (hs : SmoothConjugateField P θbar)
    (hh : GeneratorHolomorphic P θ θbar) :
    q.charts.RelativeHol (generators θ θbar (P.f x)) := by
  let s := P.f x
  let R := generators θ θbar s
  have hu : q.charts.Smooth R := fun _ y hy => realGenerator_smooth H hs _ _ y (q.region y hy)
  intro a i t ht
  let b := axisCoord s a
  let K := fun z => Hamiltonian.intrinsic θ θbar z (baseAxis s b (P.f z))
  let L := fun z => (K z).val
  have hb := hh s b _ (q.region _ (q.charts.covers i ht))
  let g := fun u => (q.charts.push R a i u).2
  have dg : DifferentiableAt ℝ g t :=
    (q.charts.push_smooth R hu a i ht).snd.differentiableAt (by simp)
  have hmem := q.product_mem i ht
  have hread : ∀ᶠ y in 𝓝 (q.charts.p i t),
      readCoord (fiberComponentD B V (q.productChart i).g y) (L y) =
        g ((q.productChart i).c y) := by
    filter_upwards [(q.productChart i).c.open_source.mem_nhds hmem] with y hy
    have h : readCoord (fiberComponentD B V (q.productChart i).g y) (L y) =
        fiberComponentD B V (q.productChart i).g y (R a y) := by
      change readCoord (fiberComponentD B V (q.productChart i).g y) (K y).val =
        fiberComponentD B V (q.productChart i).g y (vr (K y).val)
      obtain ⟨v,hv⟩ := (K y).property
      rw [hv]
      exact (q.productChart i).coordinate_graph hy v
    exact h.trans (q.read_push i R a y hy.1)
  have dg' : DifferentiableAt ℝ g ((q.productChart i).c (q.charts.p i t)) := by
    rwa [q.product_read i ht]
  have h := (q.productChart i).relative_of_bracket hmem dg' hread hb
  rw [q.product_read i ht] at h
  exact h.fiber

end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
