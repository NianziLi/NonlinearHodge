import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultCoordinateBracket
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Real chart tests for the involutivity of the quotient plane

The scalar commutator admits a witness in the plane precisely when
its coordinate vector belongs to the graph of the induced endomorphism.
Linear scalar tests suffice to identify the two real components.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.DolbeaultModel

open ComplexCoordinates Linearization.Curved

set_option maxHeartbeats 150000

universe u v w z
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
  (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P) (p : X)
  {x : X} {z : B × V}

local notation "M" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "e" => chartAt (B × V) p

open NonlinearHodge.PaperGeometry.ComplexConnections
local notation "A" => antiPlane P D
variable {a b : (t : X) → antiPlane P D t}

/-- A section of the plane with a prescribed constant real component
in a fixed chart. Smoothness is only claimed inside that chart. -/
def graphAxis (v : M) (t : X) : A t :=
  ⟨vec (axis p v t) (Sections.inducedJ P D t (axis p v t)), (mem_antiPlane_iff P D t _ _).mpr rfl⟩

theorem graphAxis_smooth (hx : x ∈ (e).source) (v : M) :
    SmoothComplexAt B V (fun t => (graphAxis P D p v t).val) x :=
  ⟨axis_smooth p hx v,Subfibrations.induced_smooth D (axis_smooth p hx v)⟩

theorem rCoord_graphAxis (hz : z ∈ (e).target) (v : M) :
    rCoord P D p (graphAxis P D p v) z = v := read_axis p hz v

/-- The unnormalized scalar-function criterion at one point. -/
def RepresentsBracket (a b : (t : X) → A t) (x : X) : Prop :=
  ∃ t : A x, ∀ g : X → ℂ, ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x →
    complexifiedScalarD B V x t.val g =
      complexifiedScalarD B V x (a x).val (fun y => complexifiedScalarD B V y (b y).val g) -
      complexifiedScalarD B V x (b x).val (fun y => complexifiedScalarD B V y (a y).val g)

theorem scalar_separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r t v w y : E} (h : ∀ ℓ : E →L[ℝ] ℝ,
      evaluate (Complex.ofRealCLM.comp ℓ) y r t = evaluate (Complex.ofRealCLM.comp ℓ) y v w) :
    r = v ∧ t = w := by
  have he (ℓ : E →L[ℝ] ℝ) : (ℓ r : ℂ) + Complex.I * ℓ t = ℓ v + Complex.I * ℓ w := by
    have he := h ℓ
    unfold evaluate at he
    rw [(Complex.ofRealCLM.comp ℓ).hasFDerivAt.fderiv] at he
    exact he
  constructor
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro ℓ
    simpa using congrArg Complex.re (he ℓ)
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro ℓ
    simpa using congrArg Complex.im (he ℓ)

theorem witness_iff (hx : x ∈ (e).source)
    (ha : SmoothComplexAt B V (fun t => (a t).val) x)
    (hb : SmoothComplexAt B V (fun t => (b t).val) x) :
    RepresentsBracket P D a b x ↔
      (commutator P D p a b (e x)).2 = j P D p (e x) (commutator P D p a b (e x)).1 := by
  have hz := (e).map_source hx
  constructor
  · rintro ⟨t,ht⟩
    have hv : realD M M (e) x (vr t.val) = (commutator P D p a b (e x)).1 ∧
        realD M M (e) x (vi t.val) = (commutator P D p a b (e x)).2 := by
      apply scalar_separation (y := e x)
      intro ℓ
      let L := Complex.ofRealCLM.comp ℓ
      have hL : ContDiffAt ℝ ∞ L (e x) := L.contDiff.contDiffAt
      have h := ht (L ∘ (e)) (hL.comp_contMDiffAt (forward p hx))
      rw [scalar_coord p hx t.val (f := L) EventuallyEq.rfl (L.differentiableAt),
        chart_commutator P D p hx ha hb (f := L) EventuallyEq.rfl (hL.of_le (by simp))] at h
      exact h
    rw [← hv.1,← hv.2]
    refine (congrArg (realD M M (e) x) (components P D t)).trans ?_
    unfold j
    rw [(e).left_inv hx]
    exact congrArg (fun v : M => realD M M (e) x (Sections.inducedJ P D x v))
      (chart_left p hx (vr t.val)).symm
  · intro h
    let v := (commutator P D p a b (e x)).1
    refine ⟨graphAxis P D p v x,?_⟩
    intro g hg
    let f := g ∘ (e).symm
    have he : g =ᶠ[𝓝 x] f ∘ (e) := by
      filter_upwards [(e).open_source.eventually_mem hx] with y hy
      exact congrArg g ((e).left_inv hy).symm
    have hf : ContDiffAt ℝ 2 f (e x) :=
      (hg.comp_of_eq (backward p hz) ((e).left_inv hx)).contDiffAt.of_le (by simp)
    rw [chart_commutator P D p hx ha hb he hf,
      field_action P D p hx _ he (hf.differentiableAt (by simp)),iCoord_eq P D p hz,
      rCoord_graphAxis P D p hz,h]

end NonlinearBKNMorphism.Graphs.DolbeaultModel
