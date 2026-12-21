import NonlinearBKNMorphism.Geometry.Subfibrations.DolbeaultMatrix

/-!
Invariance of the actual relative tangent image under the pulled-back
Dolbeault operator, without integrability of the operator. The test uses
all differentiable germs in the actual fiber coordinates. In particular
the source projection chart and the coefficient equation are consequences
of the geometric input.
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

universe u v w z t
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [IsScalarTower ℝ ℂ W] {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    {D : QuotientDbar P}

local notation "R" => B × W
local notation "IR" => 𝓘(ℝ,B × W)

namespace ImmersedFamily


variable {F : ImmersedFamily (dolbeaultJ P D) (B × W) T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

namespace SourceChart
variable (a : SourceChart F) (C : ProductChart P G) {y : B × W}

local notation "p" => ContinuousLinearMap.fst ℂ B W

/-- Coordinate representative of a section of the pulled-back bundle. -/
def readSection (Z : ∀ t, P.T10 (F.u t)) (y : R) : G :=
  readCoord (fiberComponentD B V C.g (F.u (a.c.symm y))) (Z (a.c.symm y)).val

/-- Dolbeault derivative in this adapted chart, transported back into
the given vertical (1,0) tangent space. -/
def dbar (hy : y ∈ a.domain C) (Z : ∀ t, P.T10 (F.u t)) (w : R) :
    P.T10 (F.u (a.c.symm y)) :=
  (C.frame hy.2).symm (verticalDbar p (Relative.gamma D C a.s w.1)
    (a.fiber C) (a.readSection C Z) y w)

/-- Invariance, expressed in terms of differentiable local sections
with values in the original subspace near the point. -/
def Preserves (hy : y ∈ a.domain C) : Prop :=
  ∀ Z : (t : T) → P.T10 (F.u t), DifferentiableAt ℝ (a.readSection C Z) y →
    (∀ᶠ t in 𝓝 (a.c.symm y), Z t ∈ F.tangent10 t) →
    ∀ w, a.dbar C hy Z w ∈ F.tangent10 (a.c.symm y)

/-- Pseudo-holomorphicity suffices for invariance, in every adapted chart. -/
theorem preserves [FiniteDimensional ℂ W] [FiniteDimensional ℝ G]
    (hu : ∀ x v, F.du x (Complex.I • v) = (dolbeaultJ P D).J (F.u x) (F.du x v))
    (hy : y ∈ a.domain C) : a.Preserves C hy := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans («R» := ℝ) ℂ B
  let _ : FiniteDimensional ℝ W := Module.Finite.trans («R» := ℝ) ℂ W
  intro Z hd hZ w
  rw [a.frame_tangent C hy,dbar,LinearEquiv.apply_symm_apply]
  have hg := Relative.gamma_smooth D C a.s hy.2 (a.maps _ (a.c.map_target hy.1)) w.1
  rw [a.base hy.1] at hg
  have hnear := (a.open_domain C).eventually_mem hy
  apply relativeSection_dbar ((a.smooth_fiber C hy).of_le (by simp))
    (hg.differentiableAt (by simp))
    (hnear.mono fun _ h => a.vertical_I C h) (a.matrix_injective C hy)
    (hnear.mono fun _ h => a.pseudo C hu h w) hd
  filter_upwards [hnear,(a.inv hy.1).continuousAt.eventually hZ] with z hz h
  exact (a.frame_tangent C hz _).mp h

end SourceChart

/-- The invariance tests cover the entire family as soon as adapted
product charts cover its image. Only the target charts are input. -/
theorem dbar_stability [FiniteDimensional ℂ W] [FiniteDimensional ℝ G]
    [IsManifold 𝓘(ℂ,B × W) 1 T]
    (hu : ∀ x v, F.du x (Complex.I • v) = (dolbeaultJ P D).J (F.u x) (F.du x v))
    (cover : ∀ x, ∃ C : ProductChart P G, F.u x ∈ C.c.source) :
    ∀ x, ∃ (a : F.SourceChart) (C : ProductChart P G) (y : B × W),
      a.c.symm y = x ∧ ∃ hy : y ∈ a.domain C, a.Preserves C hy := by
  intro x
  obtain ⟨a,ha⟩ := F.source_chart x
  obtain ⟨C,hC⟩ := cover x
  have h : a.c x ∈ a.domain C :=
    ⟨a.c.map_source ha,show F.u (a.c.symm (a.c x)) ∈ C.c.source by rwa [a.c.left_inv ha]⟩
  exact ⟨a,C,a.c x,a.c.left_inv ha,h,a.preserves C hu h⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
