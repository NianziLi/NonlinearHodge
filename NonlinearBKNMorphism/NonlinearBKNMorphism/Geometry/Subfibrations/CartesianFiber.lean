import NonlinearBKNMorphism.Geometry.Subfibrations.FiberSlice

/-!
# Canonical biholomorphism on the actual fibers of a base change

The inverse has constant first component. Its differential is determined
by the two projections, including at critical points of the base map.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open Graphs.ComplexCoordinates
universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
attribute [local instance] baseChangeRank baseChangeReal



local notation "C" => Cartesian p P.f
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => 𝓘(ℂ,V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IX" => 𝓘(ℝ,B × V)

set_option maxHeartbeats 1000000 in
theorem fiber_biholomorphic (m : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    letI : ChartedSpace V {t : C // «over» p P.f t = m} := FiberSlice.atlas (bundle P p hp) m
    letI := FiberSlice.atlas P (p m)
    IsManifold IC 1 {t : C // «over» p P.f t = m} ∧
    IsManifold IC 1 {x : X // P.f x = p m} ∧
    MDifferentiable IC IC (fiberHomeomorph p P.f m) ∧
      MDifferentiable IC IC (fiberHomeomorph p P.f m).symm := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let _ : ChartedSpace V {t : C // «over» p P.f t = m} := FiberSlice.atlas (bundle P p hp) m
  let _ := FiberSlice.atlas P (p m)
  let A := {t : C // «over» p P.f t = m}
  let Z := {x : X // P.f x = p m}
  let i : A → C := Subtype.val
  let j : Z → X := Subtype.val
  have hi : ContMDiff IV IE ∞ i := FiberSlice.inclusion (bundle P p hp) m
  have hj : ContMDiff IV IX ∞ j := FiberSlice.inclusion P (p m)
  have hs := smooth P p hp
  refine ⟨FiberSlice.complex (bundle P p hp) m,FiberSlice.complex P (p m),?_,?_⟩
  · apply FiberSlice.map_holomorphic P (p m) (hs.right.comp hi)
    intro t v
    obtain ⟨w,hw,hv⟩ := FiberSlice.vertical (bundle P p hp) m t v
    refine ⟨fiberEquiv P p hp t.val w,?_,?_⟩
    · have h := realD_comp t ((hs.right _).mdifferentiableAt (by simp))
        ((hi _).mdifferentiableAt (by simp))
      exact (DFunLike.congr_fun h v).trans
        (congrArg (realD E (B × V) (forget p P.f) t.val) hw)
    · have h := realD_comp t ((hs.right _).mdifferentiableAt (by simp))
        ((hi _).mdifferentiableAt (by simp))
      exact (DFunLike.congr_fun h (Complex.I • v)).trans
        ((congrArg (realD E (B × V) (forget p P.f) t.val) hv).trans
          (congrArg Subtype.val (fiberEquiv_complex P p hp t.val w)))
  · let g : Z → C := fun z => ((fiberHomeomorph p P.f m).symm z).val
    have hg : ContMDiff IV IE ∞ g := (hs.map_iff g).mpr ⟨contMDiff_const,hj⟩
    apply FiberSlice.map_holomorphic (bundle P p hp) m hg
    intro z v
    obtain ⟨w,hw,hv⟩ := FiberSlice.vertical P (p m) z v
    let t := g z
    let a := (fiberEquiv P p hp t).symm w
    have left (v : V) : realD E D («over» p P.f) t (realD V E g z v) = 0 := by
      have h := realD_comp z ((hs.left _).mdifferentiableAt (by simp))
        ((hg _).mdifferentiableAt (by simp))
      have hc : realD V D («over» p P.f ∘ g) z = 0 :=
        (hasMFDerivAt_const (I := IV) (I' := 𝓘(ℝ,D)) m z).mfderiv
      exact (DFunLike.congr_fun h.symm v).trans (DFunLike.congr_fun hc v)
    have right (v : V) :
        realD E (B × V) (forget p P.f) t (realD V E g z v) = realD V (B × V) j z v := by
      have h := realD_comp z ((hs.right _).mdifferentiableAt (by simp))
        ((hg _).mdifferentiableAt (by simp))
      exact DFunLike.congr_fun h.symm v
    have he : fiberEquiv P p hp t a = w := (fiberEquiv P p hp t).apply_symm_apply w
    refine ⟨a,?_,?_⟩
    · apply hs.injection t
      exact Prod.ext ((left v).trans (Eq.symm a.property))
        (((right v).trans hw).trans (congrArg Subtype.val he.symm))
    · apply hs.injection t
      have h := (fiberEquiv_complex P p hp t a).trans (congrArg (P.J t.val.2) he)
      exact Prod.ext ((left _).trans (Eq.symm (verticalJ P p hp t a).property))
        (((right _).trans hv).trans (congrArg Subtype.val h.symm))

set_option maxHeartbeats 1000000 in
theorem fiber_derivative (m : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    letI : ChartedSpace V {t : C // «over» p P.f t = m} := FiberSlice.atlas (bundle P p hp) m
    letI := FiberSlice.atlas P (p m)
    ∀ (t : {t : C // «over» p P.f t = m}) (v : V),
      FiberSlice.tangentEquiv P (p m) (fiberHomeomorph p P.f m t)
        (realD V V (fiberHomeomorph p P.f m) t v) =
        fiberEquiv P p hp t.val (FiberSlice.tangentEquiv (bundle P p hp) m t v) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let _ : ChartedSpace V {t : C // «over» p P.f t = m} := FiberSlice.atlas (bundle P p hp) m
  let _ := FiberSlice.atlas P (p m)
  let A := {t : C // «over» p P.f t = m}
  let Z := {x : X // P.f x = p m}
  let i : A → C := Subtype.val
  let j : Z → X := Subtype.val
  have hi : ContMDiff IV IE ∞ i := FiberSlice.inclusion (bundle P p hp) m
  have hj : ContMDiff IV IX ∞ j := FiberSlice.inclusion P (p m)
  let e := fiberHomeomorph p P.f m
  have hm := fiber_biholomorphic P p hp m
  let _ : IsManifold IC 1 A := hm.1
  let _ : IsManifold IC 1 Z := hm.2.1
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have he : MDifferentiable IV IV e :=
    (Graphs.Suspension.real_smooth hm.2.2.1).mdifferentiable (by simp)
  intro t v
  have h₁ := realD_comp t ((hj _).mdifferentiableAt (by simp)) (he t)
  have h₂ := realD_comp t (((smooth P p hp).right _).mdifferentiableAt (by simp))
    ((hi _).mdifferentiableAt (by simp))
  exact Subtype.ext ((DFunLike.congr_fun h₁.symm v).trans (DFunLike.congr_fun h₂ v))

end Cartesian
end NonlinearBKNMorphism.Subfibrations
