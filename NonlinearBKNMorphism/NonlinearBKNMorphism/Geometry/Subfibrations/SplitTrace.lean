import NonlinearBKNMorphism.Geometry.Subfibrations.SplitMetric

/-!
# Horizontal traces in the split metric

The real adjoint of the projection is the horizontal lift divided by
the scale. The real Parseval identity, twice, compares the contractions
in arbitrary pointwise unitary frames of the source and of the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open scoped Manifold ContDiff

variable {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {n m : ℕ}
    {a : LinearMap.BilinForm ℝ B} {g : LinearMap.BilinForm ℝ D}

theorem trace_projection (b : Module.Basis (Fin n) ℂ B) (e : Module.Basis (Fin m) ℂ D)
    (hu : ∀ i j, a (realFrame b i) (realFrame b j) = if i = j then 1 else 0)
    (hv : ∀ i j, g (realFrame e i) (realFrame e j) = if i = j then 1 else 0)
    (π : D →ₗ[ℂ] B) (L : B →ₗ[ℂ] D) (right : ∀ v, π (L v) = v)
    {l : ℝ} (hl : l ≠ 0) (adjoint : ∀ v w, g (L v) w = l * a (π w) v)
    (M : LinearMap.BilinForm ℝ B) (rot : ∀ v, M (Complex.I • v) (Complex.I • v) = M v v) :
    (∑ i, M (π (e i)) (π (e i))) = l⁻¹ * ∑ i, M (b i) (b i) := by
  let u := realFrame b
  let w := realFrame e
  have inv (v : B) : ∑ j, (l * a (π (w j)) v) • (π (w j)) = v := by
    have h := congrArg (π.restrictScalars ℝ) (unitary_expansion e g hv (L v))
    simp only [map_sum,map_smul,LinearMap.restrictScalars_apply,right,adjoint] at h
    exact h
  have id₀ (v : B) : M v v = ∑ i, a v (u i) * M v (u i) := by
    have h := congrArg (M v) (unitary_expansion b a hu v)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h.symm
  have id₁ (v : B) : l * ∑ j, a (π (w j)) v * M (π (w j)) v = M v v := by
    have h := congrArg (M.flip v) (inv v)
    simp only [map_sum,map_smul,smul_eq_mul,mul_assoc] at h
    rwa [Finset.mul_sum]
  have full : (∑ j, M (π (w j)) (π (w j))) = l⁻¹ * ∑ i, M (u i) (u i) := by
    rw [inv_mul_eq_div]
    apply (eq_div_iff hl).mpr
    rw [mul_comm]
    simp_rw [fun j => id₀ (π (w j))]
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => id₁ _
  simp only [u,w,realFrame,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    map_smul π,rot] at full
  linarith

end NonlinearBKNMorphism.Bochner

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

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
    {F : ImmersedFamily I D T} {H : F.PureLift} {l : ℝ}
    {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hG : Subfibrations.Hermitian (baseComplex D T) (H.splitForm Ω η l))

local instance : IsManifold 𝓘(ℝ,D) ∞ T := Graphs.realBaseSmooth D T
local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

include hη hG in
theorem PureLift.trace {n m : ℕ}
    {b : S → Module.Basis (Fin n) ℂ B} {e : T → Module.Basis (Fin m) ℂ D}
    (hb : Unitary η b) (he : Unitary (H.splitForm Ω η l) e) (hl : 0 < l)
    (x : T) (M : LinearMap.BilinForm ℝ B)
    (rot : ∀ v, M (Complex.I • v) (Complex.I • v) = M v v) :
    (∑ i, M (F.π x (e x i)) (F.π x (e x i))) =
      l⁻¹ * ∑ i, M (b (P.f (F.u x)) i) (b (P.f (F.u x)) i) := by
  let g := baseMetric (H.splitForm Ω η l) hG
  let a := baseMetric η hη
  apply trace_projection (a := a.form (P.f (F.u x))) (g := g.form x)
    (b _) (e x) (hb _) (he _) (F.π x) (H.lift x) (H.right x) hl.ne' _ M rot
  intro v w
  rw [a.symm]
  change val (H.splitForm Ω η l) x ![H.lift x v,Complex.I • w] =
    l * val η (P.f (F.u x)) ![v,Complex.I • F.π x w]
  rw [H.split_horizontal,map_smul]

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

