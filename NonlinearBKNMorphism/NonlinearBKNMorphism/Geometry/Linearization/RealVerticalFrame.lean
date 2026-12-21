import NonlinearBKNMorphism.Geometry.Linearization.RealPatch

/-!
In a projection chart, the inverse differential takes a pure fiber
vector to a vector in the kernel of the actual projection derivative.
This identifies the real vertical spaces and gives their change of frame.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 900000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)
namespace Patch
variable (C C' : Patch B V f) (u : SmoothSection B V f) (H : RealConnection B V f)
    {x : X} {y : B × V} {s : S}

section
omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IX ∞ X]

theorem base_forward : ContMDiffOn IB IB ∞ C.d C.d.source := contMDiffOn_chart
theorem base_inverse : ContMDiffOn IB IB ∞ C.d.symm C.d.target := contMDiffOn_chart_symm

omit [IsManifold IB ∞ S] in
theorem forward_at (hx : x ∈ C.c.source) : ContMDiffAt IX IX ∞ C.c x :=
  C.forward.contMDiffAt (C.c.open_source.mem_nhds hx)

omit [IsManifold IB ∞ S] in
theorem inverse_at (hy : y ∈ C.c.target) : ContMDiffAt IX IX ∞ C.c.symm y :=
  C.inverse.contMDiffAt (C.c.open_target.mem_nhds hy)

omit [IsManifold IB ∞ S] in
theorem back_forward (hx : x ∈ C.c.source) (v : E) :
    D E E C.c.symm (C.c x) (D E E C.c x v) = v :=
  DFunLike.congr_fun (anchor_at C.c x hx C.forward C.inverse) v

omit [IsManifold IB ∞ S] in
theorem forward_back (hx : x ∈ C.c.source) (v : E) :
    D E E C.c x (D E E C.c.symm (C.c x) v) = v :=
  chart_inverse C.c x hx C.forward C.inverse v

theorem back_base (hx : s ∈ C.d.source) (v : B) :
    D B B C.d.symm (C.d s) (D B B C.d s v) = v :=
  DFunLike.congr_fun (anchor_at C.d s hx C.base_forward C.base_inverse) v

omit [IsManifold IB ∞ S] in
theorem fiber_at (hx : x ∈ C.c.source) : ContMDiffAt IX IV ∞ C.g x :=
  (contDiffAt_snd (𝕜 := ℝ) (p := C.c x)).contMDiffAt.comp x (C.forward_at hx)

omit [IsManifold IB ∞ S] in
theorem fiber_deriv (hx : x ∈ C.c.source) (v : E) :
    D E V C.g x v = (D E E C.c x v).2 := by
  have hg : MDifferentiableAt IX IV Prod.snd (C.c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have e := mfderiv_comp x hg ((C.forward_at hx).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,hasFDerivAt_snd.fderiv] at e
  exact DFunLike.congr_fun e v

end

section
omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

include H in
theorem base_deriv (hx : x ∈ C.c.source) (v : E) :
    (D E E C.c x v).1 = D B B C.d (f x) (D E B f x v) := by
  have he : Prod.fst ∘ C.c =ᶠ[𝓝 x] C.d ∘ f :=
    (C.c.open_source.eventually_mem hx).mono (fun _ hy => C.projects _ hy)
  have hf : MDifferentiableAt IX IB Prod.fst (C.c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hd := (C.base_forward.contMDiffAt
    (C.d.open_source.mem_nhds (C.maps _ hx))).mdifferentiableAt (by simp)
  have e := he.mfderiv_eq (I := IX) (I' := IB)
  rw [mfderiv_comp x hf ((C.forward_at hx).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv,
    mfderiv_comp x hd ((H.smoothProjection x).mdifferentiableAt (by simp))] at e
  exact DFunLike.congr_fun e v

include H in
theorem vertical_read (hx : x ∈ C.c.source) (v : verticalSpace B V f x) :
    D E E C.c x v.val = (0,D E V C.g x v.val) := by
  apply Prod.ext
  · rw [C.base_deriv H hx v.val,show D E B f x v.val = 0 from v.property,map_zero]
  · exact (C.fiber_deriv hx v.val).symm

include H in
theorem vertical_inverse (hx : x ∈ C.c.source) (a : V) :
    D E B f x (D E E C.c.symm (C.c x) (0,a)) = 0 := by
  rw [← C.back_base (C.maps _ hx) (D E B f x _), ← C.base_deriv H hx, C.forward_back hx]
  exact map_zero _

/-- The frame is the differential of the fiber coordinate restricted
to the true kernel. -/
def frame (hx : x ∈ C.c.source) : verticalSpace B V f x ≃ₗ[ℝ] V where
  toFun v := D E V C.g x v.val
  invFun a := ⟨D E E C.c.symm (C.c x) (0,a),C.vertical_inverse H hx a⟩
  map_add' a b := map_add (D E V C.g x) a.val b.val
  map_smul' r a := map_smul (D E V C.g x) r a.val
  left_inv v := Subtype.ext (by
    change D E E C.c.symm (C.c x) (0,D E V C.g x v.val) = v.val
    rw [← C.vertical_read H hx, C.back_forward hx v.val])
  right_inv a := by
    change D E V C.g x (D E E C.c.symm (C.c x) (0,a)) = a
    rw [C.fiber_deriv hx, C.forward_back hx]

abbrev K (y : B × V) := C'.g (C.c.symm y)

omit [IsManifold IX ∞ X] [IsManifold IB ∞ S] in
theorem transition_smooth (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) :
    ContDiffAt ℝ ∞ (C.K C') (C.c x) := by
  have hg : ContMDiffAt IX IV ∞ C'.g (C.c.symm (C.c x)) := by
    rw [C.c.left_inv hx]
    exact C'.fiber_at hx'
  exact (hg.comp _ (C.inverse_at (C.c.map_source hx))).contDiffAt

omit [IsManifold IX ∞ X] [IsManifold IB ∞ S] in
theorem transition_deriv (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (v : E) :
    fderiv ℝ (C.K C') (C.c x) (D E E C.c x v) = D E V C'.g x v := by
  have e : C.K C' ∘ C.c =ᶠ[𝓝 x] C'.g := by
    filter_upwards [C.c.open_source.eventually_mem hx] with z hz
    exact congrArg C'.g (C.c.left_inv hz)
  have h := e.mfderiv_eq (I := IX) (I' := IV)
  rw [mfderiv_comp _ ((C.transition_smooth C' hx hx').contMDiffAt.mdifferentiableAt (by simp))
    ((C.forward_at hx).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

theorem frame_change (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source)
    (v : verticalSpace B V f x) :
    fderiv ℝ (C.K C') (C.c x) (0,C.frame H hx v) = C'.frame H hx' v := by
  have e := C.transition_deriv C' hx hx' v.val
  rw [C.vertical_read H hx] at e
  exact e

end

end Patch
end NonlinearBKNMorphism.Linearization.RealChart
