import NonlinearBKNMorphism.Geometry.Correspondence.MatrixPluriharmonic

/-!
# Change of sheet for a matrix reduction

A constant left translation leaves the logarithmic derivative unchanged.
It conjugates the connection coefficient in the flat frame. The matching
deck transformation of the fiber cancels this adjoint action on vertical
vectors in the suspension.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000


namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)


open GeometricData Axes FiberFrame

local notation "X" => CoverAtlas.Space (atlas K) L

local notation "A" => B × V
local notation "JB" => 𝓘(ℝ,B)
local notation "JE" => 𝓘(ℝ,E)
local notation "dev" => development K L

private theorem form_based {g : B → G} {o : B} (hg : MDifferentiableAt JB JE g o) (v : B) :
    GaugeParts.form E g o v = D B E (fun z => (g o)⁻¹ * g z) o v := by
  let _ := MatrixModel.realLie.{u} L.G
  have h : ContMDiff JE JE ∞ (fun q : G => (g o)⁻¹ * q) :=
    contMDiff_const.mul contMDiff_id
  exact (DFunLike.congr_fun (mfderiv_comp o (h.mdifferentiable (by simp) _) hg) v).symm

theorem translate_diff (c : G) {g : B → G} {o : B}
    (hg : MDifferentiableAt JB JE g o) :
    MDifferentiableAt JB JE (fun z => c * g (o + z)) 0 := by
  let _ := MatrixModel.realLie.{u} L.G
  have h : ContMDiff JE JE ∞ (fun q : G => c * q) := contMDiff_const.mul contMDiff_id
  have hg' : MDifferentiableAt JB JE g (o + 0) := by rwa [add_zero]
  have hu : MDifferentiableAt JB JB (fun z : B => o + z) 0 :=
    (differentiableAt_const _ |>.add differentiableAt_id).mdifferentiableAt
  exact (h.mdifferentiable (by simp) _).comp 0 (hg'.comp 0 hu)

theorem coefficient_translate (c : G) {g : B → G} {o : B}
    (hg : MDifferentiableAt JB JE g o) (v : B) :
    m.coefficient (fun z => c * g (o + z)) 0 v = adjoint E c (m.coefficient g o v) := by
  let _ := MatrixModel.realLie.{u} L.G
  let f : B → G := fun z => (g o)⁻¹ * g z
  let t : B → B := fun z => o + z
  have ht : HasFDerivAt t (ContinuousLinearMap.id ℝ B) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : B)).const_add o
  have ht₀ : t 0 = o := add_zero _
  have hf : MDifferentiableAt JB JE f (t 0) := by
    rw [ht₀]
    have h : ContMDiff JE JE ∞ (fun q : G => (g o)⁻¹ * q) :=
      contMDiff_const.mul contMDiff_id
    exact (h.mdifferentiable (by simp) _).comp o hg
  have hp : GaugeParts.form E (fun z => c * g (o + z)) 0 v = GaugeParts.form E g o v := by
    rw [form_based (translate_diff c hg),form_based hg]
    have he : (fun z => (c * g (o + 0))⁻¹ * (c * g (o + z))) = f ∘ t := by
      funext z
      simp only [add_zero,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      rfl
    rw [he]
    unfold D
    rw [mfderiv_comp 0 hf ht.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv,ht.fderiv,ht₀]
    rfl
  change (2 : ℝ)⁻¹ • adjoint E (c * g (o + 0))
    (m.conjugation.realLinear (GaugeParts.form E (fun z => c * g (o + z)) 0 v) -
      GaugeParts.form E (fun z => c * g (o + z)) 0 v) = _
  rw [add_zero,hp,adjoint_mul_apply,← map_smul]
  rfl

variable [Nonempty L.Y.carrier]

theorem deck_vertical (γ : K.PiOne) (p : PathCover K) (y : Y) (a : E) :
    (show A from ((dev).vf (γ • p) (L.ρ γ • y)
      (fundamental G E V (L.ρ γ • y) (adjoint E (L.ρ γ) a))).val) =
      (show A from ((dev).vf p y (fundamental G E V y a)).val) := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  let _ := smoothGroupAction L (MatrixModel.coordinates.{u} L.G)
  let φ := fun z : Y => L.ρ γ • z
  have he : (dev).showPoint p = (dev).showPoint (γ • p) ∘ φ :=
    funext fun z => (dev).deck p γ z
  have hp : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) φ y :=
    (real_smooth (actionHol L (L.ρ γ))).mdifferentiable (by simp) y
  have hd := mfderiv_comp y
    (((dev).fiber_smooth (γ • p) (φ y)).mdifferentiableAt (by simp)) hp
  rw [← he] at hd
  rw [action_adjoint (L.ρ γ) y a]
  exact DFunLike.congr_fun hd.symm (fundamental G E V y a)

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
