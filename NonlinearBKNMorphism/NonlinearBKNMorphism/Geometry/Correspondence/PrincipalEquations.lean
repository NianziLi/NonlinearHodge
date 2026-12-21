import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionHarmonic

/-!
# Passing from principal Higgs equations to the associated bundle

A single Lie algebra valued form in a flat local gauge determines the
two type components on every resulting fiber chart. The first paper's
Wirtinger chain rule and the infinitesimal action identity take the
three Lie algebra equations to the operator tensors of the path model.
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

set_option maxHeartbeats 800000

open Linearization NzLean.DifferentialGeometry.Lemma232
open private HolomorphicAxes.curvature_germ from
  NonlinearBKNMorphism.Geometry.Correspondence.NaturalTensors

variable {D₀ : Type u} [NormedAddCommGroup D₀] [NormedSpace ℂ D₀] [FiniteDimensional ℂ D₀]

namespace PrincipalEquations

def anti (α : B → B →ₗ[ℝ] D₀) (a : B) (s : B) := minusPart (α s) a
def higgs (α : B → B →ₗ[ℝ] D₀) (a : B) (s : B) := -plusPart (α s) a

/-- In a flat trivialization the unitary part has coefficient α.
The Higgs coefficient is the negative of its linear part. -/
structure At (C : D₀ → D₀ → D₀) (α : B → B →ₗ[ℝ] D₀) (s : B) : Prop where
  regular : ∀ a, DifferentiableAt ℝ (anti α a) s ∧ DifferentiableAt ℝ (higgs α a) s
  integrable : ∀ a b, delta false (anti α b) s a - delta false (anti α a) s b +
    C (anti α a s) (anti α b s) = 0
  holomorphic : ∀ a b, delta false (higgs α a) s b + C (anti α b s) (higgs α a s) = 0
  commuting : ∀ a b, C (higgs α a s) (higgs α b s) = 0

variable {C : D₀ → D₀ → D₀} {α : B → B →ₗ[ℝ] D₀} {t : B × F}
    {τ : F → D₀ →L[ℝ] F}

def contract (τ : F → D₀ →L[ℝ] F) (A : B → D₀) (z : B × F) :=
  τ z.2 (A z.1)

omit [FiniteDimensional ℂ B] in
theorem wirtinger (hi : ∀ (c : ℂ) a, τ t.2 (c • a) = c • τ t.2 a)
    {A : B → D₀} (ha : DifferentiableAt ℝ A t.1) (b : B) :
    delta false (fun s => contract τ A (s,t.2)) t.1 b =
      τ t.2 (delta false A t.1 b) :=
  let T : D₀ →ₗ[ℂ] F := ⟨(τ t.2).toLinearMap.toAddMonoidHom,hi⟩
  delta_map T ha false b

omit [FiniteDimensional ℂ B] in
theorem push (h : At C α t.1)
    (hi : ∀ (c : ℂ) a, τ t.2 (c • a) = c • τ t.2 a)
    (hb : ∀ a b, fieldBracket (fun z => τ z a) (fun z => τ z b) t.2 = τ t.2 (C a b))
    (a b : B) :
    chartCurvature false false (contract τ (anti α a)) (contract τ (anti α b)) t a b = 0 ∧
    mixedPseudo (contract τ (anti α b)) (contract τ (higgs α a)) t b = 0 ∧
    fieldBracket (fun z => contract τ (higgs α a) (t.1,z))
      (fun z => contract τ (higgs α b) (t.1,z)) t.2 = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [chartCurvature,wirtinger hi (h.regular b).1,wirtinger hi (h.regular a).1,← map_sub]
    change _ + fieldBracket (fun z => τ z (anti α a t.1)) (fun z => τ z (anti α b t.1)) t.2 = 0
    rw [hb,← map_add,h.integrable,map_zero]
  · rw [mixedPseudo,wirtinger hi (h.regular a).2]
    change _ - fieldBracket (fun z => τ z (anti α b t.1)) (fun z => τ z (higgs α a t.1)) t.2 = 0
    rw [hb,sub_eq_add_neg,← neg_add,← map_add,h.holomorphic,map_zero,neg_zero]
  · exact (hb (higgs α a t.1) (higgs α b t.1)).trans (by rw [h.commuting,map_zero])

end PrincipalEquations

namespace AdaptedCoordinates

open PrincipalEquations

variable (q : AdaptedCoordinates (P := P) H x U ι)
    {C : D₀ → D₀ → D₀} {α : B → B →ₗ[ℝ] D₀}
    {i : ι} {t : B × F} {τ : F → D₀ →L[ℝ] F}

omit [FiniteDimensional ℂ D₀] in
theorem principal_parts
    (ha : ∀ a, q.horizontalPart i t a = τ t.2 (α t.1 a))
    (hi : ∀ (c : ℂ) a, τ t.2 (c • a) = c • τ t.2 a) (a : B) :
    q.antiLift i a t = contract τ (anti α a) t ∧
      q.negLift i a t = contract τ (higgs α a) t := by
  let A := q.horizontalPart i t
  change (2 : ℝ)⁻¹ • (A a + Complex.I • A (Complex.I • a)) =
      τ t.2 ((2 : ℝ)⁻¹ • (α t.1 a + Complex.I • α t.1 (Complex.I • a))) ∧
    -((2 : ℝ)⁻¹ • (A a - Complex.I • A (Complex.I • a))) =
      τ t.2 (-((2 : ℝ)⁻¹ • (α t.1 a - Complex.I • α t.1 (Complex.I • a))))
  simp only [A,ha,map_smul,map_add,map_sub,map_neg,hi,and_self]

/-- The equations at a point transfer by a first-order identity of
coefficients on an open neighborhood. -/
theorem of_principal (h : At C α t.1)
    (ha : ∀ᶠ z in 𝓝 t, ∀ a, q.horizontalPart i z a = τ z.2 (α z.1 a))
    (hi : ∀ᶠ z in 𝓝 t.2, ∀ (c : ℂ) a, τ z (c • a) = c • τ z a)
    (hb : ∀ a b, fieldBracket (fun z => τ z a) (fun z => τ z b) t.2 = τ t.2 (C a b))
    (a b : B) :
    chartCurvature false false (q.antiLift i a) (q.antiLift i b) t a b = 0 ∧
    mixedPseudo (q.antiLift i b) (q.negLift i a) t b = 0 ∧
    fieldBracket (fun z => q.negLift i a (t.1,z)) (fun z => q.negLift i b (t.1,z)) t.2 = 0 := by
  have he := (continuousAt_snd (p := t)).eventually hi
  have hD (v : B) : q.antiLift i v =ᶠ[𝓝 t] contract τ (anti α v) :=
    (ha.and he).mono fun _ hz => (q.principal_parts hz.1 hz.2 v).1
  have hφ (v : B) : q.negLift i v =ᶠ[𝓝 t] contract τ (higgs α v) :=
    (ha.and he).mono fun _ hz => (q.principal_parts hz.1 hz.2 v).2
  obtain ⟨h₁,h₂,h₃⟩ := PrincipalEquations.push (t := t) h hi.self_of_nhds hb a b
  exact ⟨(HolomorphicAxes.curvature_germ a b false false (hD a) (hD b)).1.trans h₁,
    (HolomorphicAxes.curvature_germ a b true false (hφ a) (hD b)).2.1.trans h₂,
    (HolomorphicAxes.curvature_germ a b true true (hφ a) (hφ b)).2.2.trans h₃⟩

end AdaptedCoordinates

namespace PrincipalEquations

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ D₀] in
theorem At.of_components {C : D₀ → D₀ → D₀} {α : B → B →ₗ[ℝ] D₀} {s : B}
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (hd : ∀ a b, delta false (anti α b) s a - delta false (anti α a) s b +
      C (anti α a s) (anti α b s) = 0)
    (hh : ∀ a b, delta false (higgs α a) s b + C (anti α b s) (higgs α a s) = 0)
    (hc : ∀ a b, C (higgs α a s) (higgs α b s) = 0) : At C α s := by
  refine ⟨?_,hd,hh,hc⟩
  intro a
  exact ⟨((hr a).add ((hr (Complex.I • a)).const_smul Complex.I)).const_smul ((2 : ℝ)⁻¹),
    (((hr a).sub ((hr (Complex.I • a)).const_smul Complex.I)).const_smul ((2 : ℝ)⁻¹)).neg⟩

end PrincipalEquations

end NonlinearBKNMorphism.Graphs.Hamiltonian
