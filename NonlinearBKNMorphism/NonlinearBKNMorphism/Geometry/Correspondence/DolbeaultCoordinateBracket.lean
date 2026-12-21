import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultModel
import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultBracket

/-!
# The scalar commutator in a real chart

Read both components of a field in the antiholomorphic plane in one
fixed chart. Its action on germs then uses the ordinary real derivative.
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

/-- The real component of a field written in a fixed chart. -/
def rCoord (a : (t : X) → A t) := read p (fun t => vr (a t).val)

/-- The imaginary component of a field written in a fixed chart. -/
def iCoord (a : (t : X) → A t) := read p (fun t => vi (a t).val)

theorem components (t : A x) : vi t.val = Sections.inducedJ P D x (vr t.val) := by
  apply (mem_antiPlane_iff P D x _ _).mp
  rw [show vec (vr t.val) (vi t.val) = t.val from vec_ext rfl rfl]
  exact t.property

theorem iCoord_eq (hz : z ∈ (e).target) (a : (t : X) → A t) :
    iCoord P D p a z = j P D p z (rCoord P D p a z) := by
  unfold iCoord rCoord
  rw [← read_j P D p hz]
  unfold read
  simp only [components P D]

theorem coord_diff (hx : x ∈ (e).source)
    (ha : SmoothComplexAt B V (fun t => (a t).val) x) :
    DifferentiableAt ℝ (rCoord P D p a) (e x) ∧
      DifferentiableAt ℝ (iCoord P D p a) (e x) := by
  have h : SmoothComplexAt B V (fun t => (a t).val) ((e).symm (e x)) := by
    rw [(e).left_inv hx]
    exact ha
  exact ⟨(read_smooth p ((e).map_source hx) h.1).differentiableAt (by simp),
    (read_smooth p ((e).map_source hx) h.2).differentiableAt (by simp)⟩

variable {g : X → ℂ} {f : B × V → ℂ}

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X] in
theorem scalar_coord (hx : x ∈ (e).source) (t : ComplexTangent B V x)
    (he : g =ᶠ[𝓝 x] f ∘ (e)) (hf : DifferentiableAt ℝ f (e x)) :
    complexifiedScalarD B V x t g =
      evaluate f (e x) (realD M M (e) x (vr t)) (realD M M (e) x (vi t)) := by
  have h := he.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,ℂ))
  rw [mfderiv_comp x hf.mdifferentiableAt ((forward p hx).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at h
  have hd (v : RealT B V x) : scalarD B V g x v =
      fderiv ℝ f (e x) (realD M M (e) x v) := DFunLike.congr_fun h v
  unfold complexifiedScalarD evaluate
  rw [hd,hd]
  rfl

theorem field_action (hx : x ∈ (e).source) (a : (t : X) → A t)
    (he : g =ᶠ[𝓝 x] f ∘ (e)) (hf : DifferentiableAt ℝ f (e x)) :
    complexifiedScalarD B V x (a x).val g =
      evaluate f (e x) (rCoord P D p a (e x)) (iCoord P D p a (e x)) := by
  unfold rCoord iCoord read
  rw [(e).left_inv hx]
  exact scalar_coord p hx _ he hf

theorem field_germ (hx : x ∈ (e).source) (a : (t : X) → A t)
    (he : g =ᶠ[𝓝 x] f ∘ (e)) (hf : ContDiffAt ℝ 2 f (e x)) :
    (fun t => complexifiedScalarD B V t (a t).val g) =ᶠ[𝓝 x]
      (act (rCoord P D p a) (iCoord P D p a) f) ∘ (e) := by
  filter_upwards [(e).open_source.eventually_mem hx, he.eventuallyEq_nhds,
    (forward p hx).continuousAt.eventually (hf.eventually (by simp))] with y hy ey fy
  exact field_action P D p hy a ey (fy.differentiableAt (by simp))

/-- The real and imaginary coordinates of the bracket. -/
def commutator (a b : (t : X) → A t) :=
  bracketPair (rCoord P D p a) (iCoord P D p a) (rCoord P D p b) (iCoord P D p b)

theorem chart_commutator (hx : x ∈ (e).source)
    (ha : SmoothComplexAt B V (fun t => (a t).val) x)
    (hb : SmoothComplexAt B V (fun t => (b t).val) x)
    (he : g =ᶠ[𝓝 x] f ∘ (e)) (hf : ContDiffAt ℝ 2 f (e x)) :
    complexifiedScalarD B V x (a x).val (fun t => complexifiedScalarD B V t (b t).val g) -
      complexifiedScalarD B V x (b x).val (fun t => complexifiedScalarD B V t (a t).val g) =
      evaluate f (e x) (commutator P D p a b (e x)).1 (commutator P D p a b (e x)).2 := by
  obtain ⟨ar,ai⟩ := coord_diff P D p hx ha
  obtain ⟨br,bi⟩ := coord_diff P D p hx hb
  rw [field_action P D p hx a (field_germ P D p hx b he hf) (act_diff hf br bi),
    field_action P D p hx b (field_germ P D p hx a he hf) (act_diff hf ar ai)]
  exact act_commutator hf ar ai br bi

end NonlinearBKNMorphism.Graphs.DolbeaultModel
