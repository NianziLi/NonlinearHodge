import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardUnitary
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectivePoints

/-!
# The elliptic rulings as actual fibers of the projective bundle

Fix a base point and any lift of its Picard coordinate. The comparison
with the unitary model is bijective on projective lines and preserves
the elliptic coordinate.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff Classical
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare Twisted.Dual
local notation "J" => 𝓘(ℂ,ℂ)
local notation "V" => ℂ × ℂ
set_option maxHeartbeats 950000

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] (B : Branch S)
  (i s : S) (hi : s ∈ B.U i) (u : ℂ)

theorem same_fiber (hu : u = B.multiplier i s)
    (z z' : ℂ) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    point u z (B.unitary i s hi u z v) = point u z' (B.unitary i s hi u z' w) ↔
    B.atlas.project i s z v = B.atlas.project i s z' w := by
  rw [point_eq_iff u ((B.unitary i s hi u z).map_ne_zero_iff.mpr hv)
    ((B.unitary i s hi u z').map_ne_zero_iff.mpr hw),
    B.atlas.project_eq_iff i i s hi hi z z' hv hw]
  constructor
  · rintro ⟨c,hc,t,ht,rfl,e⟩
    refine ⟨c,hc,rfl,t⁻¹,inv_ne_zero ht,?_⟩
    apply (B.unitary i s hi u (z+c)).injective
    change B.unitary i s hi u (z+c) (B.transport i i c s z v) = _
    rw [map_smul,e,inv_smul_smul₀ ht,B.unitary_change i s hi hu c hc]
  · rintro ⟨c,hc,rfl,t,ht,e⟩
    refine ⟨c,hc,t⁻¹,inv_ne_zero ht,rfl,?_⟩
    change B.transport i i c s z v = _ at e
    rw [← B.unitary_change i s hi hu c hc,e,map_smul,inv_smul_smul₀ ht]

omit [T2Space S] in
theorem coordinates (y : Twisted u) :
    ∃ p : ℂ × V, p.2 ≠ 0 ∧ point u p.1 (B.unitary i s hi u p.1 p.2) = y := by
  obtain ⟨z,a,b,h,rfl⟩ := Twisted.cover u y
  refine ⟨(z,(B.unitary i s hi u z).symm (a,b)),?_,?_⟩
  · apply (B.unitary i s hi u z).symm.map_ne_zero_iff.mpr
    intro e
    exact h.elim (fun ha => ha (congrArg Prod.fst e)) (fun hb => hb (congrArg Prod.snd e))
  · simp only [LinearEquiv.apply_symm_apply]
    rfl

def fiber (y : Twisted u) : B.atlas.Projective :=
  let p := (B.coordinates i s hi u y).choose
  B.atlas.project i s p.1 p.2

theorem fiber_point (hu : u = B.multiplier i s) (z : ℂ) {v : V} (hv : v ≠ 0) :
    B.fiber i s hi u (point u z (B.unitary i s hi u z v)) = B.atlas.project i s z v := by
  obtain ⟨h₁,h₂⟩ := (B.coordinates i s hi u (point u z (B.unitary i s hi u z v))).choose_spec
  exact (B.same_fiber i s hi u hu _ _ h₁ hv).mp h₂

theorem fiber_raw (hu : u = B.multiplier i s) (z : ℂ) {v : V} (hv : v ≠ 0) :
    B.fiber i s hi u (point u z v) =
      B.atlas.project i s z ((B.unitary i s hi u z).symm v) := by
  simpa only [LinearEquiv.apply_symm_apply] using B.fiber_point i s hi u hu z
    ((B.unitary i s hi u z).symm.map_ne_zero_iff.mpr hv)

theorem proj_fiber (y : Twisted u) :
    B.atlas.proj (B.fiber i s hi u y) = (s,(Twisted.product u y).1) := by
  unfold fiber
  dsimp only
  rw [B.atlas.proj_project]
  exact Prod.ext rfl (congrArg (fun x => (Twisted.product u x).1)
    (B.coordinates i s hi u y).choose_spec.2)

theorem fiber_bijective (hu : u = B.multiplier i s) :
    Function.Injective (B.fiber i s hi u) ∧
      range (B.fiber i s hi u) = {x | (B.atlas.proj x).1 = s} := by
  constructor
  · intro x y he
    exact ((B.coordinates i s hi u x).choose_spec.2.symm.trans
      ((B.same_fiber i s hi u hu _ _ (B.coordinates i s hi u x).choose_spec.1
        (B.coordinates i s hi u y).choose_spec.1).mpr he)).trans
      (B.coordinates i s hi u y).choose_spec.2
  · ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact congrArg Prod.fst (B.proj_fiber i s hi u x)
    · intro hp
      obtain ⟨z,v,hv,e⟩ := B.atlas.project_surjective_at p hp hi
      exact ⟨_,(B.fiber_point i s hi u hu z hv).trans e⟩

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
