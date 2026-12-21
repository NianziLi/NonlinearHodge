import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardFiber
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineRelation
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedDualQuotient

/-!
# Restriction of the polarization to the elliptic rulings

The twist by the line from the elliptic curve is independent of the
choice of lift of the Picard parameter. Applying the holomorphic gauge
to homogeneous representatives preserves the value of the dual vector.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff Classical
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare Twisted.Dual
local notation "V" => ℂ × ℂ

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] (B : Branch S)
  (i s : S) (hi : s ∈ B.U i) (u : ℂ)

theorem polarizing_relation (hu : u = B.multiplier i s)
    (z : ℂ) (v : V) (l z' : ℂ) (v' : V) (l' : ℂ) :
    B.atlas.LineRelated i i s z v l z' v' l' ↔
      Related u z (B.unitary i s hi u z v) l z' (B.unitary i s hi u z' v') l' := by
  constructor
  · rintro ⟨c,hc,t,ht,rfl,rfl,rfl⟩
    refine ⟨c,hc,t,ht,rfl,?_,rfl⟩
    change B.unitary i s hi u (z+c) (t • B.transport i i c s z v) = _
    rw [map_smul,B.unitary_change i s hi hu c hc]
  · rintro ⟨c,hc,t,ht,rfl,hv,rfl⟩
    refine ⟨c,hc,t,ht,rfl,?_,rfl⟩
    apply (B.unitary i s hi u (z+c)).injective
    change _ = B.unitary i s hi u (z+c) (t • B.transport i i c s z v)
    rw [map_smul,B.unitary_change i s hi hu c hc,hv]

theorem polarizing_coefficients (hu : u = B.multiplier i s)
    (z z' : ℂ) {v v' : V} (hv : v ≠ 0) (hv' : v' ≠ 0) (l l' : ℂ)
    {p : Bool × ℂ} (hp : point u z (B.unitary i s hi u z v) ∈ (Twisted.polarization u).U p) :
    B.atlas.LineRelated i i s z v l z' v' l' ↔
      B.atlas.project i s z v = B.atlas.project i s z' v' ∧
      coeff u p z (B.unitary i s hi u z v) * l =
        coeff u p z' (B.unitary i s hi u z' v') * l' := by
  rw [B.polarizing_relation i s hi u hu, related_iff u
    ((B.unitary i s hi u z).map_ne_zero_iff.mpr hv)
    ((B.unitary i s hi u z').map_ne_zero_iff.mpr hv') hp,
    B.same_fiber i s hi u hu z z' hv hv']

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
