import NonlinearBKNMorphism.Geometry.Subfibrations.BottChart
import NonlinearBKNMorphism.Geometry.Subfibrations.BottVertical

/-!
The full ambient map in real coordinates. The two real components of
a vertical tangent section are read in the smooth ambient tangent
trivialization, with no holomorphic coordinate requirement.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)

namespace ImmersedFamily

variable {F : ImmersedFamily (dolbeaultJ P D) E T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)



open Bott
local notation "L" => B × V
local notation "ii" => Complex.I

variable (F)

def realPart (o : X) (Z : ∀ t, P.T10 (F.u t)) (t : T) : L :=
  read B V o (F.u t) (vr (Z t).val)

def imagPart (o : X) (Z : ∀ t, P.T10 (F.u t)) (t : T) : L :=
  read B V o (F.u t) (vi (Z t).val)

namespace FamilyChart
variable {F} (a : F.FamilyChart R) (o : X) {y : R}

def window : Set R := a.c.target ∩ a.c.symm ⁻¹' (F.u ⁻¹' (chartAt L o).source)

def ambient (y : R) : L := chartAt L o (F.u (a.c.symm y))

omit [IsScalarTower ℝ ℂ R]

section
omit [IsScalarTower ℝ ℂ E]

theorem open_window : IsOpen (a.window o) :=
  a.c.isOpen_inter_preimage_symm ((chartAt L o).open_source.preimage F.smooth.continuous)

theorem ambient_smooth (hy : y ∈ a.window o) : ContDiffAt ℝ 2 (a.ambient o) y := by
  have h : ContMDiffAt IX IX ∞ (chartAt L o) (F.u (a.c.symm y)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt L o).open_source.mem_nhds hy.2)
  exact (contMDiffAt_iff_contDiffAt.mp
    (h.comp y ((F.smooth _).comp y (a.inv hy.1)))).of_le (by simp)

theorem ambient_deriv (hy : y ∈ a.window o) (v : R) :
    fderiv ℝ (a.ambient o) y v =
      read B V o (F.u (a.c.symm y)) (F.du (a.c.symm y) (a.back y v)) := by
  have hc : MDifferentiableAt IX IX (chartAt L o) (F.u (a.c.symm y)) :=
    (mdifferentiable_chart _).mdifferentiableAt hy.2
  have he := mfderiv_comp y hc
    (((F.smooth _).mdifferentiableAt (by simp)).comp y ((a.inv hy.1).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv,mfderiv_comp _ ((F.smooth _).mdifferentiableAt (by simp))
    ((a.inv hy.1).mdifferentiableAt (by simp))] at he
  exact DFunLike.congr_fun he v

theorem ambient_inj (hy : y ∈ a.window o) :
    Function.Injective (fderiv ℝ (a.ambient o) y) := by
  intro v w h
  rw [a.ambient_deriv o hy,a.ambient_deriv o hy] at h
  have he := congrArg (ret B V o (F.u (a.c.symm y))) h
  rw [ret_read B V _ _ hy.2,ret_read B V _ _ hy.2] at he
  exact (a.right hy.1).injective (F.injective _ he)

theorem ambient_pseudo
    (hu : ∀ t v, F.du t (ii • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))
    (hy : y ∈ a.window o) (v : R) :
    fderiv ℝ (a.ambient o) y (ii • v) =
      Jmatrix D o (a.ambient o y) (fderiv ℝ (a.ambient o) y v) := by
  rw [a.ambient_deriv o hy,a.ambient_deriv o hy,a.back_I hy.1,hu]
  exact (Jmatrix_read D o _ hy.2 _).symm

end

theorem ambient_tangent (hy : y ∈ a.window o)
    (Z : ∀ t, P.T10 (F.u t)) (hZ : Z (a.c.symm y) ∈ F.tangent10 (a.c.symm y)) :
    ∃ v, a.p v = 0 ∧ fderiv ℝ (a.ambient o) y v = F.realPart o Z (a.c.symm y) ∧
      fderiv ℝ (a.ambient o) y (-(ii • v)) = F.imagPart o Z (a.c.symm y) := by
  obtain ⟨b,hb⟩ := hZ
  obtain ⟨v,hv⟩ := (a.left hy.1).surjective b.val
  refine ⟨v,(a.vertical hy.1 v).mp (by rw [hv]; exact b.property),?_⟩
  unfold realPart imagPart
  rw [a.ambient_deriv o hy,a.ambient_deriv o hy,map_neg,a.back_I hy.1,hv,
    map_neg,← hb]
  let k : verticalSpace B V P.f (F.u (a.c.symm y)) :=
    ⟨F.du (a.c.symm y) b.val,(F.project _ _).trans b.property⟩
  have he := (F.hol (a.c.symm y) b.val b.property).trans ((dolbeaultJ P D).vertical _ k)
  exact ⟨rfl,congrArg (read B V o (F.u (a.c.symm y))) (congrArg Neg.neg he)⟩

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
