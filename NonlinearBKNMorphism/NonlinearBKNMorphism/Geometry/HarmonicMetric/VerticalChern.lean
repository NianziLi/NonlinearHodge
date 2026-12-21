import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalJacobian
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DeterminantMetric

/-!
# The first Chern form of the vertical holomorphic tangent

The adapted coordinate frames define a scalar holomorphic atlas for
the determinant. Its metric is induced by the fiberwise Kähler form
on the original vertical tangent. In particular a Chern form can be
used without supplying a line atlas or a curvature representative.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D) (i j k : X) {x : X}

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open MetricChart

variable (g : FiberwiseKahlerMetric P)

omit [FiniteDimensional ℂ E] in
theorem omega_frame (c : ProductChart P E) (hx : x ∈ c.c.source) (v w : P.T10 x) :
    omega c g (c.c x) (c.frame hx v) (c.frame hx w) =
      g.omegaRel.form x (realRepresentative x v) (realRepresentative x w) := by
  have aux (y : B × E) (hy : y ∈ c.c.target) (p : X) (hp : p ∈ c.c.source)
      (e : c.c.symm y = p) (a b : P.T10 p) :
      omega c g y (c.frame hp a) (c.frame hp b) =
        g.omegaRel.form p (realRepresentative _ a) (realRepresentative _ b) := by
    subst p
    rw [omega_eq c g hy,back_frame,back_frame]
  exact aux _ (c.c.map_source hx) x hx (c.c.left_inv hx) v w

omit [FiniteDimensional ℂ E] in
theorem pairing_change (c d : ProductChart P E)
    (hc : x ∈ c.c.source) (hd : x ∈ d.c.source) (a b : E) :
    pairing d g (d.c x) a b =
      pairing c g (c.c x) (c.frame hc ((d.frame hd).symm a))
        (c.frame hc ((d.frame hd).symm b)) := by
  obtain ⟨v,rfl⟩ := (d.frame hd).surjective a
  obtain ⟨w,rfl⟩ := (d.frame hd).surjective b
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact Complex.ext ((pairing_frame d g hd v w).trans (pairing_frame c g hc v w).symm)
    ((omega_frame g d hd v w).trans (omega_frame g c hc v w).symm)

/-- The squared length of the local determinant frame. -/
def density (x : X) : ℝ :=
  DetMetric.weight (pairing (C.product hC i) g ((C.atPoint i).e x))

theorem density_pos (hi : x ∈ (C.atPoint i).e.source) : 0 < density C hC i g x :=
  DetMetric.weight_pos (hermitian (C.product hC i) g ((C.atPoint i).e.map_source hi))

theorem density_smooth (hi : x ∈ (C.atPoint i).e.source) :
    ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ (density C hC i g) x := by
  have h := DetMetric.weight_smooth (h := pairing (C.product hC i) g)
    (pairing_smooth _ _ ((C.atPoint i).e.map_source hi))
  exact (contMDiffAt_iff_contDiffAt.mpr h).comp x
    ((hC i).contMDiffAt ((C.atPoint i).e.open_source.mem_nhds hi))

theorem density_change (hi : x ∈ (C.atPoint i).e.source) (hj : x ∈ (C.atPoint j).e.source) :
    density C hC j g x = density C hC i g x * ‖jacobian C i j x‖ ^ 2 := by
  rw [jacobian,change_eq C hC i j hi hj]
  exact DetMetric.weight_change
    (hermitian (C.product hC i) g ((C.atPoint i).e.map_source hi))
    (hermitian (C.product hC j) g ((C.atPoint j).e.map_source hj))
    (((C.product hC j).frame hj).symm.trans ((C.product hC i).frame hi))
    (pairing_change g _ _ hi hj)

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

/-- The line det T_{X/S} with the determinant metric. -/
def detAtlas : Bochner.Line.Atlas (B × E) X where
  U i := (C.atPoint i).e.source
  opened i := (C.atPoint i).e.open_source
  center i := C.mem i
  g := jacobian C
  reg i j _ := regular C hD i j
  diag i _ := diagonal C hC i
  cocycle i j k _ := cocycle C hC i j k
  h i := density C hC i g
  pos i _ := density_pos C hC i g
  smooth i _ := density_smooth C hC i g
  metric i j _ := density_change C hC i j g

include hD in
/-- The adapted cover can itself be obtained from the realization of
the quotient Dolbeault operator in the original complex atlas. -/
theorem exists_cover :
    ∃ A : BaseCover (dolbeaultJ P D), A.toCover.Smooth := by
  obtain ⟨A,hA⟩ := baseCover_exists (preferredCover (dolbeaultJ P D) hD)
  exact ⟨A,hA (preferredCover_smooth (dolbeaultJ P D) hD)⟩

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
