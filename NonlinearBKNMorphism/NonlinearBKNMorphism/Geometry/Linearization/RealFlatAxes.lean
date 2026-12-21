import NonlinearBKNMorphism.Geometry.Linearization.RealLocalLift
import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi

/-!
Coordinates of the curvature on a real submersion. The intrinsic
hypothesis is stated using the Lie bracket of lifted base axes.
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

/-- Flatness of an Ehresmann connection in the original tangent bundle. -/
def Flat (H : RealConnection B V f) : Prop :=
  ∀ r x, f x ∈ (chartAt B r).source → ∀ a b : B, curvatureAxis H r a b x = 0

namespace Patch
variable (C C' : Patch B V f) (u : SmoothSection B V f) (H : RealConnection B V f)
    {x : X} {y : B × V} {s : S}

def axisField (a : B) (y : B × V) := (a,localLift H C.coords y a)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] [IsManifold IB ∞ S]
  [IsManifold IX ∞ X] in
private theorem invert (hx : x ∈ C.c.source) :
    (D E E C.c x).inverse = D E E C.c.symm (C.c x) :=
  ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext (C.forward_back hx))
    (ContinuousLinearMap.ext (C.back_forward hx))

omit [FiniteDimensional ℝ V] in
private theorem pull_axis (hx : x ∈ C.c.source) (a : B) :
    mpullback IX IX C.c (C.axisField H a) =ᶠ[𝓝 x] horizontalAxis H C.center a := by
  filter_upwards [C.c.open_source.eventually_mem hx] with z hz
  change (D E E C.c z).inverse (a,localLift H C.coords (C.c z) a) = _
  rw [C.invert hz,C.lifted_axis H (C.c.map_source hz) a,C.c.left_inv hz,C.projects _ hz,
    C.back_forward hz (H.lift z _)]
  rfl

theorem flat_axis (hH : Flat H) (hy : y ∈ C.c.target) (a b : B) :
    lieBracket ℝ (C.axisField H a) (C.axisField H b) y = 0 := by
  obtain ⟨x,hx,rfl⟩ := C.c.surjOn hy
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold IX (minSmoothness ℝ 2) X := by rw [hmin]; infer_instance
  let _ : CompleteSpace (B × V) := FiniteDimensional.completeSpace ℝ (B × V)
  have haxis (v : B) : MDifferentiableAt IX (ModelWithCorners.prod IX IX)
      (fun z => (⟨z,C.axisField H v z⟩ : TangentBundle IX (B × V))) (C.c x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
    simpa only [trivializationAt_model_space_apply] using!
      (contMDiffAt_iff_contDiffAt.mpr (C.axis_smooth H (C.c.map_source hx) v))
  have h := mpullback_mlieBracket (I := IX) (I' := IX)
    (f := ⇑C.c) (x₀ := x) (V := C.axisField H a) (W := C.axisField H b)
    (haxis a) (haxis b) (C.forward_at hx) (by rw [hmin]; simp)
  have he := h.trans (((C.pull_axis H hx a).mlieBracket_vectorField_eq (C.pull_axis H hx b)).trans
    (hH C.center x (C.maps x hx) a b))
  change (D E E C.c x).inverse
    (mlieBracket IX (C.axisField H a) (C.axisField H b) (C.c x)) = 0 at he
  rw [C.invert hx] at he
  let U (a : B) (z : B × V) : TangentSpace IX z := C.axisField H a z
  have ee := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) («E» := B × V)
    (V := U a) (W := U b) (s := Set.univ)
  rw [lieBracketWithin_univ] at ee
  have hi : Function.Injective (D E E C.c.symm (C.c x)) :=
    Function.LeftInverse.injective (C.forward_back hx)
  exact (congrFun ee _).symm.trans (hi (he.trans (map_zero _).symm))

theorem flat_constant (hH : Flat H) (hy : y ∈ C.c.target) (a b : B) :
    curvature (localLift H C.coords) (fun _ => a) (fun _ => b) y = 0 := by
  have hb : lieBracket ℝ (fun _ : B => a) (fun _ => b) = 0 := by
    funext t
    simp [lieBracket]
  have e (v w : B) :
      (fderiv ℝ (C.axisField H v) y (C.axisField H w y)).2 =
        fderiv ℝ (lift (localLift H C.coords) (fun _ => v)) y (C.axisField H w y) := by
    have d := (C.axis_smooth H hy v).differentiableAt (by simp)
    have g := (hasFDerivAt_snd.comp y d.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun g (C.axisField H w y)).symm
  have h := congrArg Prod.snd (C.flat_axis H hH hy a b)
  rw [lieBracket,Prod.snd_sub,e,e] at h
  rw [curvature,hb]
  simpa only [lift,Pi.zero_apply,map_zero,sub_zero,axisField,Prod.snd_zero] using h


end Patch
end NonlinearBKNMorphism.Linearization.RealChart
