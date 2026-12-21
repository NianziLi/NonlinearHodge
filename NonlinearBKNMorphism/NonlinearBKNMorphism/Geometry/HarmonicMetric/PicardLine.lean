import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardPolarization
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineVectors

/-!
# The restriction of the global holomorphic line bundle

The polarization is identified on each fiber by an actual linear
isomorphism in all lifted frames. The frame ratios are holomorphic
and nonvanishing, including on the central fiber.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff Classical
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare Twisted.Dual
local notation "V" => ℂ × ℂ
local notation "J" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    [IsManifold 𝓘(ℂ,ℂ) ∞ S] (B : Branch S)
    (i s : S) (hi : s ∈ B.U i) (u : ℂ)

/-- Identification with the global line, characterized in every homogeneous frame. -/
theorem line_restriction (hu : u = B.multiplier i s) (y : Twisted u) :
    ∃ e : compatible u y ≃ₗ[ℂ] B.atlas.lineCore.Fiber (B.fiber i s hi u y),
      ∀ (z : ℂ) (v : V) (hv : v ≠ 0)
        (h : point u z (B.unitary i s hi u z v) = y) (l : ℂ),
        (⟨B.fiber i s hi u y, e (evaluate u y z (B.unitary i s hi u z v)
          ((B.unitary i s hi u z).map_ne_zero_iff.mpr hv) h l)⟩ :
          B.atlas.lineCore.TotalSpace) = B.atlas.lineVector i s z v l := by
  obtain ⟨⟨a,w⟩,hw,ha⟩ := B.coordinates i s hi u y
  have he : B.fiber i s hi u y = B.atlas.project i s a w :=
    (congrArg (B.fiber i s hi u) ha.symm).trans (B.fiber_point i s hi u hu a hw)
  rw [he]
  have hne := (B.unitary i s hi u a).map_ne_zero_iff.mpr hw
  let E := evaluateEquiv u y a (B.unitary i s hi u a w) hne ha
  refine ⟨E.symm.trans (B.atlas.lineFrameEquiv i s hi a hw),?_⟩
  intro z v hv h l
  have hv' := (B.unitary i s hi u z).map_ne_zero_iff.mpr hv
  let L := evaluate u y z (B.unitary i s hi u z v) hv' h l
  change B.atlas.lineVector i s a w (E.symm L) = B.atlas.lineVector i s z v l
  rw [B.atlas.lineVector_eq_iff i i s hi hi a z hw hv,
    B.polarizing_relation i s hi u hu]
  exact (coordinates_eq_iff u y ⟨a,_,hne,ha,E.symm L⟩ ⟨z,_,hv',h,l⟩).mp
    (E.apply_symm_apply L)

/-- The ratio carries coordinates in the unitary presentation to coordinates
in the ambient bundle. Both are taken on the same homogeneous vector. -/
def ratio (p : Atlas.LineIndex S) (q : Bool × ℂ) (a : ℂ × V) : ℂ :=
  B.atlas.lineCoeff p i s a.1 a.2 / coeff u q a.1 (B.unitary i s hi u a.1 a.2)

omit [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
theorem ratio_hol {p : Atlas.LineIndex S} {q : Bool × ℂ}
    {z : ℂ} {v : V} (hv : v ≠ 0) (hp : B.atlas.project i s z v ∈ B.atlas.lineDomain p)
    (hq : point u z (B.unitary i s hi u z v) ∈ (Twisted.polarization u).U q) :
    B.ratio i s hi u p q (z,v) ≠ 0 ∧
    ContDiffAt ℂ ∞ (B.ratio i s hi u p q) (z,v) := by
  have hn := (B.unitary i s hi u z).map_ne_zero_iff.mpr hv
  have hq' := coeff_ne u q z _ hn hq
  refine ⟨div_ne_zero (B.atlas.lineCoeff_ne hi hv hp) hq',?_⟩
  have h₁ : ContMDiffAt 𝓘(ℂ,ℂ × V) J ∞ (fun a : ℂ × V => B.atlas.lineCoeff p i s a.1 a.2) (z,v) :=
    (B.atlas.lineCoeff_hol hi hv hp).comp (z,v)
      (((contMDiffAt_const (c := s)).prodMk contDiffAt_fst.contMDiffAt).prodMk
        contDiffAt_snd.contMDiffAt)
  have h₂ := ContDiffAt.comp (f := fun a : ℂ × V => (a.1,B.unitary i s hi u a.1 a.2))
    (g := fun p : ℂ × V => coeff u q p.1 p.2) (z,v)
    (coeff_hol u q z (B.unitary i s hi u z v) hn hq)
    (contDiffAt_fst.prodMk (B.hol_frame i s hi u).contDiffAt)
  exact h₁.contDiffAt.div h₂ hq'

/-- The frame ratio acts on the coefficient of each dual vector. -/
theorem ratio_apply {p : Atlas.LineIndex S} {q : Bool × ℂ}
    {z : ℂ} {v : V} (hv : v ≠ 0) (hp : B.atlas.project i s z v ∈ B.atlas.lineDomain p)
    (hq : point u z (B.unitary i s hi u z v) ∈ (Twisted.polarization u).U q) (l : ℂ) :
    (B.atlas.lineCore.localTriv p (B.atlas.lineVector i s z v l)).2 =
      B.ratio i s hi u p q (z,v) * (coeff u q z (B.unitary i s hi u z v) * l) := by
  rw [B.atlas.read_lineVector i s hi z hv hp,← mul_assoc]
  have hn := coeff_ne u q z _ ((B.unitary i s hi u z).map_ne_zero_iff.mpr hv) hq
  exact congrArg (· * l) (div_mul_cancel₀ _ hn).symm

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
