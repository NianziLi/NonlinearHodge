import ComplexFiberBundle.Geometry.KahlerFibrations.RestrictPolarization

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type u} {L : LineAtlas n Y ι} {U : TopologicalSpace.Opens Y}

private theorem retract_meas (a : U) : Measurable (retract a) := by
  classical
  have h : (Subtype.val ∘ retract a) = (U : Set Y).piecewise id (fun _ => a.val) := by
    funext y
    by_cases hy : y ∈ U
    · simp [retract,hy,Set.piecewise]
    · simp [retract,hy,Set.piecewise]
  have hm : Measurable (Subtype.val ∘ retract a) := by
    rw [h]
    exact measurable_id.piecewise U.isOpen.measurableSet measurable_const
  exact hm.subtype_mk (h := fun y => (retract a y).property)

/-- Restrict a patch to the open subset. The arbitrary value a only
specifies the extension of the parametrization off its chart domain. -/
def down (c : Patch n Y) (a : U) : Patch n U where
  dom := c.dom ∩ c.param ⁻¹' (U : Set Y)
  param := retract a ∘ c.param
  openDom := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (c.openDom.mem_nhds hz.1)
      ((c.hol z hz.1).continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hz.2))
  openImage := by
    have he : (retract a ∘ c.param) '' (c.dom ∩ c.param ⁻¹' (U : Set Y)) =
        Subtype.val ⁻¹' (c.param '' c.dom) := by
      ext y
      constructor
      · rintro ⟨z,⟨hz,hy⟩,rfl⟩
        change c.param z ∈ U at hy
        exact ⟨z,hz,by simp [retract,hy]⟩
      · rintro ⟨z,hz,he⟩
        refine ⟨z,⟨hz,show c.param z ∈ U by rw [he]; exact y.property⟩,?_⟩
        exact (congrArg (retract a) he).trans (retract_eq a y)
    rw [he]
    exact c.openImage.preimage continuous_subtype_val
  meas := (retract_meas a).comp c.meas
  hol z hz := (retract_hol (n:=n) a hz.2).comp z (c.hol z hz.1)
  inverse := by
    obtain ⟨f,hf⟩ := c.inverse
    refine ⟨f ∘ Subtype.val,?_⟩
    intro z hz
    have hy : c.param z ∈ U := hz.2
    have he : (retract a (c.param z)).val = c.param z := by simp [retract,hy]
    refine ⟨(congrArg f he).trans (hf z hz.1).1,?_⟩
    have hd : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) f
        (retract a (c.param z)).val := by rw [he]; exact (hf z hz.1).2
    exact hd.comp _ ((contMDiff_subtype_val (I := 𝓘(ℂ,Coord n)) (n := ∞)
      (U := U)).mdifferentiable (by simp) _)

theorem down_val (c : Patch n Y) (a : U) {z : Coord n} (hz : c.param z ∈ U) :
    ((down c a).param z).val = c.param z := by
  change (retract a (c.param z)).val = _
  simp [retract,hz]

open Classical in
def extendMap (g : U → U) (y : Y) : Y :=
  if h : y ∈ U then (g ⟨y,h⟩).val else y

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem extendMap_in (g : U → U) (y : U) : extendMap g y.val = (g y).val := by
  simp [extendMap,y.property]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem extendMap_out (g : U → U) {y : Y} (hy : y ∉ U) : extendMap g y = y := by
  simp [extendMap,hy]

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem extendMap_left {g k : U → U} (h : Function.LeftInverse k g) :
    Function.LeftInverse (extendMap k) (extendMap g) := by
  intro y
  by_cases hy : y ∈ U
  · let z : U := ⟨y,hy⟩
    change extendMap k (extendMap g z.val) = z.val
    rw [extendMap_in,extendMap_in,h z]
  · rw [extendMap_out g hy,extendMap_out k hy]

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem extendMap_hol (hU : IsClosed (U : Set Y)) {g : U → U}
    (hg : MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) g) :
    MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (extendMap g) := by
  intro y
  by_cases hy : y ∈ U
  · let a : U := ⟨y,hy⟩
    have inc : MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (Subtype.val : U → Y) :=
      (contMDiff_subtype_val (n:=1)).mdifferentiable one_ne_zero
    have h := (inc _).comp y ((hg _).comp y (retract_hol (n:=n) a hy))
    apply h.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hy] with x hx
    change x ∈ U at hx
    simp [extendMap,retract,hx]
  · apply mdifferentiableAt_id.congr_of_eventuallyEq
    filter_upwards [hU.isOpen_compl.mem_nhds hy] with x hx
    exact extendMap_out g hx

def extendBihol (hU : IsClosed (U : Set Y)) (g : Bihol n U) : Bihol n Y where
  e := {
    toFun := extendMap g.e
    invFun := extendMap g.e.symm
    left_inv := extendMap_left g.e.left_inv
    right_inv := extendMap_left g.e.right_inv
    continuous_toFun := (extendMap_hol hU g.hol).continuous
    continuous_invFun := (extendMap_hol hU g.invHol).continuous }
  hol := extendMap_hol hU g.hol
  invHol := extendMap_hol hU g.invHol

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.Component
end