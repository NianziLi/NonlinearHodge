import NonlinearBKNMorphism.Geometry.Linearization.BottNormal

/-!
# Real Bott brackets in adapted coordinates

Transform the manifold Lie bracket to a product chart and compute its
normal projection. The proof only uses flatness at the point in question.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 1000000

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

open private invert pull_axis from NonlinearBKNMorphism.Geometry.Linearization.RealFlatAxes
variable (C : Patch B V f) (H : RealConnection B V f) {x : X}
    {Z W : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}

/-- Transport a tangent field to an adapted coordinate patch. -/
def coordField (Z : (x : X) → TangentSpace IX x) (p : E) : E :=
  D E E C.c (C.c.symm p) (Z (C.c.symm p))

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IB ∞ S]
    [IsManifold IX ∞ X] in
theorem coordField_at (hx : x ∈ C.c.source) (Z : (x : X) → TangentSpace IX x) :
    C.coordField Z (C.c x) = D E E C.c x (Z x) := by
  unfold coordField
  rw [C.c.left_inv hx]

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IB ∞ S] in
theorem coordField_smooth (hx : x ∈ C.c.source) (hZ : RegularFieldAt Z x) :
    ContDiffAt ℝ ∞ (C.coordField Z) (C.c x) := by
  have hi := C.inverse_at (C.c.map_source hx)
  have r : RegularFieldAt Z (C.c.symm (C.c x)) := by rwa [C.c.left_inv hx]
  have d := (C.forward_at (C.c.map_target (C.c.map_source hx))).contMDiffAt_tangentMap
    (X := ⟨C.c.symm (C.c x),Z (C.c.symm (C.c x))⟩) (m := ∞) (by simp)
  unfold RegularFieldAt at r
  have h := d.comp (C.c x) (r.comp (C.c x) hi)
  apply contMDiffAt_iff_contDiffAt.mp
  simpa only [trivializationAt_model_space_apply] using! (Bundle.contMDiffAt_totalSpace_iff.mp h).2

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IB ∞ S]
    [IsManifold IX ∞ X] in
theorem coordField_pull (hx : x ∈ C.c.source) (Z : (x : X) → TangentSpace IX x) :
    mpullback IX IX C.c (C.coordField Z) =ᶠ[𝓝 x] Z := by
  filter_upwards [C.c.open_source.eventually_mem hx] with y hy
  change (D E E C.c y).inverse (C.coordField Z (C.c y)) = _
  rw [invert C hy,C.coordField_at hy,C.back_forward hy (Z y)]

omit [IsManifold IB ∞ S] in
theorem push_bracket (hx : x ∈ C.c.source) {R T : E → E}
    (hr : ContDiffAt ℝ ∞ R (C.c x)) (ht : ContDiffAt ℝ ∞ T (C.c x))
    (hz : mpullback IX IX C.c R =ᶠ[𝓝 x] Z) (hw : mpullback IX IX C.c T =ᶠ[𝓝 x] W) :
    D E E C.c x (mlieBracket IX Z W x) = lieBracket ℝ R T (C.c x) := by
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold IX (minSmoothness ℝ 2) X := by rw [hmin]; infer_instance
  let _ : CompleteSpace (B × V) := FiniteDimensional.completeSpace ℝ (B × V)
  have hd {A : E → E} (ha : ContDiffAt ℝ ∞ A (C.c x)) :
      MDifferentiableAt IX (ModelWithCorners.prod IX IX)
        (fun z => (⟨z,A z⟩ : TangentBundle IX (B × V))) (C.c x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
    simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_iff_contDiffAt.mpr ha)
  have h := mpullback_mlieBracket (I := IX) (I' := IX) (f := ⇑C.c) (x₀ := x) (V := R) (W := T)
    (hd hr) (hd ht) (C.forward_at hx) (by rw [hmin]; simp)
  have he := h.trans (hz.mlieBracket_vectorField_eq hw)
  change (D E E C.c x).inverse (mlieBracket IX R T (C.c x)) = _ at he
  rw [invert C hx] at he
  have ee := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) («E» := B × V)
    (V := R) (W := T) (s := Set.univ)
  rw [lieBracketWithin_univ] at ee
  rw [← he]
  exact (C.forward_back hx (mlieBracket IX R T (C.c x))).trans (congrFun ee _)

theorem flat_axes_at (hx : x ∈ C.c.source) (hH : FlatAt H x) (a b : B) :
    lieBracket ℝ (C.axisField H a) (C.axisField H b) (C.c x) = 0 := by
  have h := C.push_bracket hx (R := C.axisField H a) (T := C.axisField H b)
    (C.axis_smooth H (C.c.map_source hx) a) (C.axis_smooth H (C.c.map_source hx) b)
    (pull_axis C H hx a) (pull_axis C H hx b)
  exact h.symm.trans ((congrArg (D E E C.c x) (hH C.center (C.maps _ hx) a b)).trans (map_zero _))


omit [FiniteDimensional ℝ V] in
theorem normal_read (hx : x ∈ C.c.source) (W : (x : X) → TangentSpace IX x) :
    C.frame H hx (normalEquiv H x (normalClass H x (W x))) =
      Bott.normal (localLift H C.coords) (C.coordField W) (C.c x) := by
  change D E V C.g x (W x - H.lift x (D E B f x (W x))) = _
  erw [C.fiber_deriv hx,map_sub,C.axis H hx,Bott.normal,C.coordField_at hx,C.base_deriv H hx]
  rfl

omit [FiniteDimensional ℝ V] in
theorem normal_congr (hx : x ∈ C.c.source)
    (he : ∀ᶠ y in 𝓝 x, normalClass H y (Z y) = normalClass H y (W y)) :
    Bott.normal (localLift H C.coords) (C.coordField Z) =ᶠ[𝓝 (C.c x)]
      Bott.normal (localLift H C.coords) (C.coordField W) := by
  have hc : ContinuousAt C.c.symm (C.c x) := C.c.continuousAt_symm (C.c.map_source hx)
  have hy : ∀ᶠ y in 𝓝 (C.c.symm (C.c x)), normalClass H y (Z y) = normalClass H y (W y) := by
    rwa [C.c.left_inv hx]
  filter_upwards [hc.eventually hy,C.c.open_target.eventually_mem (C.c.map_source hx)] with y he ht
  have h := C.normal_read H (C.c.map_target ht) Z
  rw [he,C.normal_read H (C.c.map_target ht) W,C.c.right_inv ht] at h
  exact h.symm

omit [FiniteDimensional ℝ V] in
theorem horizontal_read (hx : x ∈ C.c.source)
    (hz : ∀ᶠ y in 𝓝 x, normalClass H y (Z y) = 0) :
    Bott.normal (localLift H C.coords) (C.coordField Z) =ᶠ[𝓝 (C.c x)] fun _ => 0 := by
  have h := C.normal_congr H hx (Z := Z) (W := fun _ => 0) (hz.mono fun y hy =>
    hy.trans (map_zero _).symm)
  apply h.trans
  filter_upwards with y
  have e : C.coordField (fun _ => 0) y = 0 := map_zero (D E E C.c (C.c.symm y))
  simp [Bott.normal,e]

/-- The matrix of the actual normal bracket with an arbitrary horizontal
field. Its dependence on the first field is tensorial. -/
theorem bott_read (hx : x ∈ C.c.source) (hH : FlatAt H x)
    (hZ : RegularFieldAt Z x) (hW : RegularFieldAt W x)
    (hz : ∀ᶠ y in 𝓝 x, normalClass H y (Z y) = 0) :
    let Γ := localLift H C.coords
    let A := Bott.normal Γ (C.coordField W)
    let z := C.coordField Z (C.c x)
    C.frame H hx (normalEquiv H x (bottClass H Z W x)) =
      fderiv ℝ A (C.c x) z - fderiv ℝ Γ (C.c x) (0,A (C.c x)) z.1 := by
  have a := C.coordField_smooth hx hZ
  have b := C.coordField_smooth hx hW
  have h := C.push_bracket hx a b (C.coordField_pull hx Z) (C.coordField_pull hx W)
  have e := C.normal_read H hx (mlieBracket IX Z W)
  unfold Bott.normal at e
  rw [C.coordField_at hx,h] at e
  exact e.trans (Bott.normal_bracket
    ((C.smooth_lift H (C.c.map_source hx)).differentiableAt (by simp))
    (C.flat_axes_at H hx hH) (a.differentiableAt (by simp)) (b.differentiableAt (by simp))
    (C.horizontal_read H hx hz))

end Patch

variable (H : RealConnection B V f) {x : X}
  {Z Z' W W' : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}

/-- Dependence only on the horizontal tangent and the germ of the normal class. -/
theorem bott_congr (hH : FlatAt H x) (hZ : RegularFieldAt Z x) (hZ' : RegularFieldAt Z' x)
    (hW : RegularFieldAt W x) (hW' : RegularFieldAt W' x)
    (hz : ∀ᶠ y in 𝓝 x, normalClass H y (Z y) = 0)
    (hz' : ∀ᶠ y in 𝓝 x, normalClass H y (Z' y) = 0) (he : Z x = Z' x)
    (hw : ∀ᶠ y in 𝓝 x, normalClass H y (W y) = normalClass H y (W' y)) :
    bottClass H Z W x = bottClass H Z' W' x := by
  obtain ⟨C,hx⟩ := Patch.exists_patch x H
  have h := C.normal_congr H hx hw
  apply (normalEquiv H x).injective
  apply (C.frame H hx).injective
  rw [C.bott_read H hx hH hZ hW hz,C.bott_read H hx hH hZ' hW' hz']
  rw [h.fderiv_eq,h.eq_of_nhds,C.coordField_at hx Z,C.coordField_at hx Z',he]

end NonlinearBKNMorphism.Linearization.RealChart
