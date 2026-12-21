import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-!
# Complex projection on the vertical tangent

Given the differential of a submersion and an ambient chart, choose
complex-linear coordinates on the image of the vertical kernel. Together
with the prescribed base coordinates, they give an invertible real differential.
-/

noncomputable section

namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates

variable {B V G : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]

/-- A complex-linear projection completing the prescribed real base differential
to a coordinate system. Only the vertical image needs to be complex. -/
theorem verticalProjection (A : (B × V) →L[ℝ] B) (D : (B × V) →L[ℝ] G)
    (ha : Function.Surjective A) (hd : Function.Injective D)
    (hI : ∀ v, A v = 0 → ∃ w, A w = 0 ∧ D w = Complex.I • D v) :
    ∃ p : G →L[ℂ] V, Function.Bijective (fun v => (A v, p (D v))) := by
  let K := LinearMap.ker A.toLinearMap
  let L : K →L[ℝ] G := D.comp K.subtypeL
  have hi : Function.Injective L := fun _ _ h => Subtype.ext (hd h)
  have hc (v : K) : Complex.I • L v ∈ LinearMap.range L.toLinearMap := by
    obtain ⟨w,hw,hD⟩ := hI v v.property
    exact ⟨⟨w,hw⟩,hD⟩
  obtain ⟨q,hq⟩ := projection L hi hc
  have hk : Module.finrank ℝ K = Module.finrank ℝ V := by
    have e := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, Module.finrank_prod] at e
    exact Nat.add_left_cancel e
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hm : Module.finrank ℂ (Model K) = Module.finrank ℂ V := by
    have e := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex] at e
    simp [Model, hk, ← e]
  let f := LinearEquiv.ofFinrankEq (Model K) V hm
  let p := f.toLinearMap.toContinuousLinearMap.comp q
  have hp : Function.Bijective (fun z : K => p (D z)) := f.bijective.comp hq
  refine ⟨p, ?_, ?_⟩
  · intro x y h
    have hx : A x = A y := congrArg Prod.fst h
    have hy : p (D x) = p (D y) := congrArg Prod.snd h
    let z : K := ⟨x-y,show A (x-y) = 0 by rw [map_sub,hx,sub_self]⟩
    have hz : z = 0 := by
      apply hp.1
      change p (D (x-y)) = p (D 0)
      rw [map_sub, map_sub, hy, sub_self, map_zero, map_zero]
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  · rintro ⟨b,v⟩
    obtain ⟨x,hx⟩ := ha b
    obtain ⟨z,hz⟩ := hp.2 (v - p (D x))
    have hza : A z = 0 := z.property
    have hzp : p (D z) = v - p (D x) := hz
    refine ⟨z.val + x, Prod.ext ?_ ?_⟩
    · change A (z.val + x) = b
      rw [map_add,hza,hx,zero_add]
    · change p (D (z.val + x)) = v
      rw [map_add,map_add,hzp,sub_add_cancel]

end NonlinearBKNMorphism.Graphs.ComplexCoordinates
