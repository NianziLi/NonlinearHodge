import NonlinearBKNMorphism.Geometry.Subfibrations.BottGerms

/-!
The invariant-subbundle assertion of Lemma 5.11 via the projected
bracket. No holomorphic target chart, local straightening of the fiber
complex structure, or integrability of the total space is used.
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

namespace FamilyChart

variable {F} (a : F.FamilyChart R)

theorem bott_value [FiniteDimensional ℝ R]
    (hu : ∀ t v, F.du t (ii • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))
    {y : R} (hy : y ∈ a.c.target) {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt IE IX (F.realPart (F.u (a.c.symm y)) Z) (a.c.symm y))
    (ht : ∀ᶠ t in 𝓝 (a.c.symm y), Z t ∈ F.tangent10 t) (w : R) :
    ∃ z ∈ F.tangent10 (a.c.symm y), F.IsBott Z (a.c.symm y) (a.back y w) z := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let x := a.c.symm y
  let o := F.u x
  let U := a.ambient o
  have h : y ∈ a.window o := ⟨hy,mem_chart_source L o⟩
  have hn := (a.open_window o).eventually_mem h
  have hp : ∀ᶠ q in 𝓝 y, ∀ v, fderiv ℝ U q (ii • v) =
      Jmatrix D o (U q) (fderiv ℝ U q v) :=
    hn.mono fun _ hq => a.ambient_pseudo o hu hq
  have hi : ∀ᶠ q in 𝓝 y, Function.Injective (fderiv ℝ U q) :=
    hn.mono fun _ hq => a.ambient_inj o hq
  have hj : DifferentiableAt ℝ (Jmatrix D o) (U y) :=
    (Jmatrix_smooth D o).differentiableAt (by simp)
  have hz : DifferentiableAt ℝ (F.realPart o Z ∘ a.c.symm) y :=
    mdifferentiableAt_iff_differentiableAt.mp
      (hd.comp y ((a.inv hy).mdifferentiableAt (by simp)))
  have hg : ∀ᶠ q in 𝓝 y, ∃ v, a.p v = 0 ∧
      fderiv ℝ U q v = (F.realPart o Z ∘ a.c.symm) q ∧
      fderiv ℝ U q (-(ii • v)) = (F.imagPart o Z ∘ a.c.symm) q := by
    filter_upwards [hn,(a.inv hy).continuousAt.eventually ht] with q hq ht'
    exact a.ambient_tangent o hq Z ht'
  obtain ⟨v,hv,he⟩ := Bott.vertical (a.ambient_smooth o h) hi hj
    (Jmatrix_sq D o) hp hz hg w
  let b : (F.π x).ker := ⟨a.back y v,(a.vertical hy v).mpr hv⟩
  refine ⟨F.vertical10 x b,⟨b,rfl⟩,?_⟩
  intro Y H hY hw hH
  exact (a.bracketField_eq hy w Y H hd).trans
    ((he Y H hY ((a.ambient_deriv o h w).trans hw) hH).trans (a.ambient_deriv o h v))

end FamilyChart

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 T]
  (hu : ∀ t v, F.du t (ii • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))

include hu

theorem bott_value {x : T} {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt IE IX (F.realPart (F.u x) Z) x)
    (ht : ∀ᶠ t in 𝓝 x, Z t ∈ F.tangent10 t) (v : E) :
    ∃ z ∈ F.tangent10 x, F.IsBott Z x v z := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨a,ha⟩ := F.family_chart x
  obtain ⟨y,hy,rfl⟩ : ∃ y, y ∈ a.c.target ∧ a.c.symm y = x :=
    ⟨a.c x,a.c.map_source ha,a.c.left_inv ha⟩
  obtain ⟨w,rfl⟩ := (a.left hy).surjective v
  exact a.bott_value hu hy hd ht w

/-- For each germ tangent to the immersed family there is a unique
projected-bracket value in the ambient vertical tangent bundle,
and this value again belongs to the original subbundle. -/
theorem bott_stability {x : T} {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt IE IX (F.realPart (F.u x) Z) x)
    (ht : ∀ᶠ t in 𝓝 x, Z t ∈ F.tangent10 t) (v : E) :
    (∃! z, F.IsBott Z x v z) ∧ ∀ z, F.IsBott Z x v z → z ∈ F.tangent10 x := by
  obtain ⟨z,hz,h⟩ := F.bott_value hu hd ht v
  refine ⟨⟨z,h,fun _ h' => F.bott_unique h' h⟩,?_⟩
  intro z' h'
  rw [F.bott_unique h' h]
  exact hz

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
