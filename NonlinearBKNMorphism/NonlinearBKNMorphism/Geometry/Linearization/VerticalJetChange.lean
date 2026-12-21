import NonlinearBKNMorphism.Geometry.Linearization.VerticalJet
import NonlinearBKNMorphism.Geometry.Linearization.HiggsTangent

/-!
# Transformation of vertical holomorphic jets

The coordinate change of the derivative includes the fiber Hessian of
the transition applied to the value and to the transported direction.
No Christoffel symbol occurs in this law.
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

namespace NonlinearBKNMorphism.Linearization.Curved.VerticalJet

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local notation "J" => V × (V →L[ℂ] V)
local notation "End" => Module.End ℂ

open NonlinearBKNMorphism.Graphs
open private BaseCover.smooth_of_complex from NonlinearBKNMorphism.Geometry.Linearization.HiggsTangent
open private ProductChart.d_evaluate from NonlinearBKNMorphism.Geometry.Linearization.FiberTorsion

local instance jetChangeDim : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

omit [FiniteDimensional ℂ B] in
private theorem slice_regular {K : B × V → V} {t : B} {z : V}
    (hv : ∀ᶠ y in 𝓝 (t,z), RelativeAt K y) :
    ContDiffAt ℂ ∞ (fun w => K (t,w)) z := by
  apply BaseCover.smooth_of_complex
  have h : ContinuousAt (fun w : V => (t,w)) z := continuousAt_const.prodMk continuousAt_id
  filter_upwards [h.eventually hv] with w hw
  exact hw.fiber

omit [FiniteDimensional ℂ B] in
private theorem hessian {K : B × V → V} {t : B} {z : V}
    (hd : ContDiffAt ℝ ∞ K (t,z)) (hv : ∀ᶠ y in 𝓝 (t,z), RelativeAt K y) (a b : V) :
    fderiv ℂ (fderiv ℂ (fun w => K (t,w))) z b a =
      fderiv ℝ (fderiv ℝ K) (t,z) (0,b) (0,a) := by
  let k := fun w => K (t,w)
  have h : ContinuousAt (fun w : V => (t,w)) z := continuousAt_const.prodMk continuousAt_id
  have he : (fun w => fderiv ℂ k w a) =ᶠ[𝓝 z] fun w => fderiv ℝ K (t,w) (0,a) := by
    filter_upwards [h.eventually hv] with w hw
    exact (vertical_eq hw a).symm
  have de := ProductChart.d_evaluate hd (0,a)
  have j := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have dr := de.1.hasFDerivAt.comp z j
  have dk := ((slice_regular hv).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have dc := (dk.hasFDerivAt.clm_apply (hasFDerivAt_const a z)).restrictScalars ℝ
  have e := DFunLike.congr_fun (dc.fderiv.symm.trans (he.fderiv_eq.trans dr.fderiv)) b
  change fderiv ℂ k z 0 + fderiv ℂ (fderiv ℂ k) z b a =
    fderiv ℝ (fun y => fderiv ℝ K y (0,a)) (t,z) (0,b) at e
  rwa [map_zero,zero_add,de.2] at e

variable (N : FiberConnection P) (C C' : ProductChart P V)

def first (x : X) : V →L[ℂ] V := verticalD (C.transition C') (C.c x)

def second (x : X) : V →L[ℂ] V →L[ℂ] V :=
  fderiv ℂ (fderiv ℂ (fun w => C.transition C' ((C.c x).1,w))) (C.c x).2

theorem change_value (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (z : Fiber P x) :
    (frame N C' hx' z).1 = first C C' x (frame N C hx z).1 :=
  C.frame_change C' hx hx' z.1

theorem change_derivative (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source)
    (z : Fiber P x) (a : V) :
    (frame N C' hx' z).2 a =
      first C C' x ((frame N C hx z).2 (first C' C x a)) +
        second C C' x (frame N C hx z).1 (first C' C x a) := by
  obtain ⟨v,rfl⟩ := (C'.frame hx').surjective a
  have e₁ : first C' C x (C'.frame hx' v) = C.frame hx v :=
    (C'.frame_change C hx' hx v).symm
  have e₂ (a b : V) : second C C' x b a =
      fderiv ℝ (fderiv ℝ (C.transition C')) (C.c x) (0,b) (0,a) :=
    hessian (C.transition_smooth C' hx hx') (C.transition_near C' hx hx') a b
  have e₃ := N.transform C C' hx hx' (C.frame hx v) (C.frame hx z.1)
  dsimp only at e₃
  rw [e₁,frame_derivative,frame_derivative,e₂]
  rw [show (frame N C hx z).1 = C.frame hx z.1 from rfl]
  unfold first
  rw [N.symbol_eq C hx,N.symbol_eq C' hx',C.frame_change C' hx hx',
    C.frame_change C' hx hx',C.frame_change C' hx hx',map_sub,← e₃]
  abel

/-- The linear change of jet coordinates between product frames. -/
def change (x : X) : J →L[ℂ] J := by
  classical
  exact if h : x ∈ C.c.source ∧ x ∈ C'.c.source then
    ((frame N C h.1).symm.trans (frame N C' h.2)).toLinearMap.toContinuousLinearMap
  else 0

theorem change_read (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (z : Fiber P x) :
    change N C C' x (frame N C hx z) = frame N C' hx' z := by
  rw [change,dite_eq_left (And.intro hx hx')]
  exact congrArg (frame N C' hx') ((frame N C hx).symm_apply_apply z)

theorem change_apply (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (z : J) :
    (change N C C' x z).1 = first C C' x z.1 ∧
      ∀ a, (change N C C' x z).2 a =
        first C C' x (z.2 (first C' C x a)) + second C C' x z.1 (first C' C x a) := by
  obtain ⟨v,rfl⟩ := (frame N C hx).surjective z
  rw [change_read N C C' hx hx']
  exact ⟨change_value N C C' hx hx' v, change_derivative N C C' hx hx' v⟩

end NonlinearBKNMorphism.Linearization.Curved.VerticalJet
