import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedExterior
import NonlinearBKNMorphism.Geometry.Subfibrations.TangentialStokes

/-!
# The tangential correction as a symplectic pairing

For a real-linear map the difference between the squared norms of the
projected complex-linear and antilinear parts is the pullback of the
symplectic pairing. Rotating both arguments by i leaves this pairing
unchanged, so the real Hamiltonians are sufficient.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

open Transgression Graphs.LocalMetric

namespace SplitCorrection

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : B →ₗ[ℝ] E) (G : Submodule ℂ E) [G.HasOrthogonalProjection]

def pair : LinearMap.BilinForm ℝ B :=
  let P := (G.starProjection.toLinearMap.restrictScalars ℝ).comp M
  (realDot E).compl₁₂ (Complex.I • P) P

theorem pair_apply (v w : B) :
    pair M G v w = symp (G.starProjection (M v)) (G.starProjection (M w)) := by
  change realDot E (Complex.I • G.starProjection (M v)) (G.starProjection (M w)) = _
  rw [realDot_apply, inner_smul_left,Complex.conj_I,neg_mul,Complex.neg_re,Complex.I_mul_re,
    neg_neg,symp]

theorem pair_skew (v w : B) : pair M G v w = -pair M G w v := by
  rw [pair_apply,pair_apply,symp_skew]

theorem pair_rotated (v w : B) :
    pair M G v w = symp (G.starProjection (Complex.I • M v))
      (G.starProjection (Complex.I • M w)) := by
  rw [pair_apply, map_smul,map_smul,symp,symp,inner_smul_left,inner_smul_right,
    Complex.conj_I,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

theorem difference (v : B) :
    ‖G.starProjection (TypeParts.hol M v)‖ ^ 2 -
      ‖G.starProjection (TypeParts.anti M v)‖ ^ 2 =
      pair M G v (Complex.I • v) := by
  let a := G.starProjection (TypeParts.hol M v)
  let b := G.starProjection (TypeParts.anti M v)
  have h₁ : G.starProjection (M v) = a + b := by
    rw [← TypeParts.add M v,map_add]
  have h₂ : G.starProjection (M (Complex.I • v)) = Complex.I • (a - b) := by
    rw [← TypeParts.rotate M v,map_smul,map_sub]
  rw [pair_apply,h₁,h₂,symp_I]
  change ‖a‖^2 - ‖b‖^2 = _
  rw [inner_add_left,inner_sub_right,inner_sub_right,Complex.add_re,Complex.sub_re,
    Complex.sub_re,← RCLike.re_to_complex,inner_self_eq_norm_sq,
    show (inner ℂ b b).re = ‖b‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) b,
    show (inner ℂ b a).re = (inner ℂ a b).re from inner_re_symm (𝕜 := ℂ) b a]
  ring

omit [IsScalarTower ℝ ℂ B] in
theorem diagonal_rotates (A : LinearMap.BilinForm ℝ B)
    (hs : ∀ u v, A u v = - A v u) (u : B) :
    A (Complex.I • u) (Complex.I • Complex.I • u) = A u (Complex.I • u) := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,hs,neg_neg]

def diagonal (A : LinearMap.BilinForm ℝ B) : LinearMap.BilinForm ℝ B :=
  A.compl₁₂ LinearMap.id (Complex.I • (LinearMap.id : B →ₗ[ℝ] B))

end SplitCorrection
end NonlinearBKNMorphism.Subfibrations


open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42


open Graphs.LocalMetric SplitCorrection Filter Topology

variable (F : ImmersedFamily I D T) (θ : HiggsTensor P) (H : Horizontal P)
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    (e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x))
    {n : ℕ} (f : T → Module.Basis (Fin n) ℂ D)

local notation "J₀" => F.jet θ H e

/-- The Higgs term in the combined degree, before division by the dimension. -/
def thetaTrace (x : T) : ℝ :=
  ∑ i, (‖((J₀) x).tangent.starProjection (((J₀) x).op.t (f x i))‖ ^ 2 -
    ‖((J₀) x).tangent.starProjection (((J₀) x).op.b (f x i))‖ ^ 2)

/-- The horizontal two-form in one base direction. -/
def thetaPair (x : T) : LinearMap.BilinForm ℝ B := SplitCorrection.pair ((J₀) x).K ((J₀) x).tangent

theorem thetaTrace_eq (x : T) :
    F.thetaTrace θ H e f x =
      ∑ i, F.thetaPair θ H e x (F.π x (f x i)) (Complex.I • F.π x (f x i)) := by
  unfold thetaTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  exact difference ((J₀) x).K ((J₀) x).tangent (F.π x (f x i))

section Continuity
variable {θ H e}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    (res : ∀ x (v w : verticalSpace B V P.f x), Ω x v.val w.val = ((m x).form v w).im)
    [IsManifold 𝓘(ℝ,D) ∞ T] [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ D]
    (r : ContinuousData I θ H Ω)
    (g : MetricTensor D T)
    (unit : ∀ y i j, g.form y (realFrame (f y) i) (realFrame (f y) j) =
      if i = j then 1 else 0)

local notation "TT" => TangentBundle 𝓘(ℝ,D) T
local notation "TX" => TangentBundle 𝓘(ℝ,B × V) X

include res r unit

private theorem continuous_tangent_trace (M : (y : T) → D →ₗ[ℝ] F.Space y)
    (reg : ∀ (x : T) (a : T → D), ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x →
      ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (M y (a y))⟩ : TX)) x)
    (k : ℂ) (hk : ‖k‖ = 1) (rotate : ∀ y v, M y (Complex.I • v) = k • M y v) :
    Continuous (fun y => ∑ i, ‖((J₀) y).tangent.starProjection (M y (f y i))‖ ^ 2) := by
  let R := fun y => (((J₀) y).tangent.starProjection.toLinearMap.restrictScalars ℝ).comp (M y)
  let A := fun y => (realDot _).compl₁₂ (R y) (R y)
  have eq (y : T) (v : D) : A y v v =
      ‖((J₀) y).tangent.starProjection (M y v)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (R y v)
  have rot (y : T) (v : D) : A y (Complex.I • v) (Complex.I • v) = A y v v := by
    rw [eq,eq,rotate,map_smul,norm_smul,hk,one_mul]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨c,hc⟩ := exists_basis D (fun y : T => TangentSpace 𝓘(ℝ,D) y) x
  have hA (i j) : ContinuousAt (fun y => A y (c y i) (c y j)) x :=
    F.continuous_projected (e := e) (a := fun y => M y (c y i)) (b := fun y => M y (c y j))
      res r (reg x _ (hc i)) (reg x _ (hc j))
  have ht := continuousAt_trace (T := fun _ : T => D) g.form c g.pos (x := x)
    (fun i j => g.regular x (fun y => c y i) (fun y => c y j) (hc i) (hc j))
    (fun y => realFrame (f y)) (fun y => unitary_expansion _ _ (unit y)) A hA
  simp only [Fintype.sum_sum_type,realFrame,Sum.elim_inl,Sum.elim_inr,rot] at ht
  simp only [eq] at ht
  refine (ht.div_const 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  ring

open private antiReal coefficients
  from NonlinearBKNMorphism.Geometry.Correspondence.ImmersedContinuity

variable [IsManifold 𝓘(ℂ,D) 1 T]

theorem continuous_thetaTrace : Continuous (F.thetaTrace θ H e f) := by
  have ht := F.continuous_tangent_trace (e := e) f res r g unit
    (fun y => ((J₀) y).op.t.restrictScalars ℝ)
    (fun _ _ ha => (coefficients F (e := e) r ha).2.2.2)
    Complex.I Complex.norm_I (fun y v => map_smul ((J₀) y).op.t _ _)
  have hb := F.continuous_tangent_trace (e := e) f res r g unit
    (fun y => antiReal ((J₀) y).op.b)
    (fun _ _ ha => (coefficients F (e := e) r ha).2.1)
    (-Complex.I) ((norm_neg _).trans Complex.norm_I) (fun y v => by
      change ((J₀) y).op.b (Complex.I • v) = -Complex.I • ((J₀) y).op.b v
      rw [map_smulₛₗ,Complex.conj_I])
  unfold thetaTrace
  simp only [Finset.sum_sub_distrib]
  exact ht.sub hb

end Continuity
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

