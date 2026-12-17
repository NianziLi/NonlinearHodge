import ComplexFiberBundle.Geometry.KahlerFibrations.ClopenExtension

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

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem extendBihol_in (hU : IsClosed (U : Set Y)) (g : Bihol n U) (x : U) :
    (extendBihol hU g).e x.val = (g.e x).val := extendMap_in g.e x

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem extendBihol_out (hU : IsClosed (U : Set Y)) (g : Bihol n U)
    {x : Y} (hx : x ∉ U) : (extendBihol hU g).e x = x := extendMap_out g.e hx

open Classical in
def extendMultiplier (L : LineAtlas n Y ι) (F : ι → ι → U → ℂ)
    (i j : ι) (y : Y) : ℂ :=
  if h : y ∈ U then F i j ⟨y,h⟩ else L.τ i j y

/-- The lift uses the given local multiplier on the component and
the transition function of the identity map on the complement. -/
theorem extend_lift (hU : IsClosed (U : Set Y)) {g : Bihol n U}
    {F : ι → ι → U → ℂ} (hF : HolLift (line U L) g F) :
    HolLift L (extendBihol hU g) (extendMultiplier L F) := by
  refine ⟨?_,?_,?_⟩
  · intro i j y hi hj
    by_cases hy : y ∈ U
    · let a : U := ⟨y,hy⟩
      rw [extendMultiplier,dite_eq_left hy]
      change (extendBihol hU g).e a.val ∈ L.U j at hj
      rw [extendBihol_in] at hj
      exact hF.1 i j a hi hj
    · rw [extendMultiplier,dite_eq_right hy]
      rw [extendBihol_out hU g hy] at hj
      exact L.nonzero i j y hi hj
  · intro i j c x hx hi hj
    by_cases hy : c.param x ∈ U
    · let a : U := ⟨c.param x,hy⟩
      have he : (down c a).param x = a := retract_eq a a
      have h₁ : (down c a).param x ∈ (line U L).U i := by rw [he]; exact hi
      have h₂ : g.e ((down c a).param x) ∈ (line U L).U j := by
        rw [he]
        change (extendBihol hU g).e a.val ∈ L.U j at hj
        rw [extendBihol_in] at hj
        exact hj
      apply (hF.2.1 i j (down c a) x ⟨hx,hy⟩ h₁ h₂).congr_of_eventuallyEq
      filter_upwards [(c.hol x hx).continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hy)]
        with w hw
      have hw' : c.param w ∈ U := hw
      change extendMultiplier L F i j (c.param w) = F i j (retract a (c.param w))
      simp [extendMultiplier,retract,hw']
    · rw [extendBihol_out hU g hy] at hj
      apply (L.hol i j c x hx hi hj).congr_of_eventuallyEq
      filter_upwards [(c.hol x hx).continuousAt.preimage_mem_nhds
        (hU.isOpen_compl.mem_nhds hy)] with w hw
      exact dite_eq_right (show c.param w ∉ U from hw)
  · intro i j i' j' y hi hj hi' hj'
    by_cases hy : y ∈ U
    · let a : U := ⟨y,hy⟩
      have he : (extendBihol hU g).e y = (g.e a).val := extendBihol_in hU g a
      rw [he] at hj hj'
      simp only [he,extendMultiplier,dite_eq_left hy]
      exact hF.2.2 i j i' j' a hi hj hi' hj'
    · rw [extendBihol_out hU g hy] at hj hj'
      simp only [extendBihol_out hU g hy,extendMultiplier,dite_eq_right hy]
      exact (lift_one L).2.2 i j i' j' y hi hj hi' hj'

def extend (hU : IsClosed (U : Set Y)) (g : polarizedGroup (line U L)) : polarizedGroup L :=
  ⟨extendBihol hU g.val,by
    obtain ⟨F,hF⟩ := g.property
    exact ⟨extendMultiplier L F,extend_lift hU hF⟩⟩

theorem extend_in (hU : IsClosed (U : Set Y)) (g : polarizedGroup (line U L)) (x : U) :
    (extend hU g).val.e x.val = (g.val.e x).val := extendBihol_in hU g.val x

theorem extend_out (hU : IsClosed (U : Set Y)) (g : polarizedGroup (line U L))
    {x : Y} (hx : x ∉ U) : (extend hU g).val.e x = x := extendBihol_out hU g.val hx

theorem extend_one (hU : IsClosed (U : Set Y)) :
    extend (L:=L) hU 1 = 1 := by
  apply Subtype.ext
  apply bihol_ext
  intro x
  by_cases hx : x ∈ U
  · exact extend_in hU (1 : polarizedGroup (line U L)) ⟨x,hx⟩
  · exact extend_out hU _ hx

theorem extend_mul (hU : IsClosed (U : Set Y)) (g k : polarizedGroup (line U L)) :
    extend hU (g * k) = extend hU g * extend hU k := by
  apply Subtype.ext
  apply bihol_ext
  intro x
  change (extend hU (g*k)).val.e x = (extend hU g).val.e ((extend hU k).val.e x)
  by_cases hx : x ∈ U
  · let a : U := ⟨x,hx⟩
    change (extend hU (g*k)).val.e a.val = (extend hU g).val.e ((extend hU k).val.e a.val)
    rw [extend_in,extend_in,extend_in]
    rfl
  · rw [extend_out hU (g*k) hx,extend_out hU k hx,extend_out hU g hx]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.Component
end