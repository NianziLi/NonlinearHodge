import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardEmbeddingCharts
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardLine
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardObstruction
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveConnected

/-!
# Supplement to Example 3.7. Failure of smooth selection without further hypotheses

The base is a compact connected ramified cover of a square elliptic
curve. The threefold is the projectivization of a rank-two bundle on
the product of two curves. Its relative polarization is the hyperplane
line twisted by the degree-one theta line from the elliptic factor.

The statement uses a holomorphic line on the total space whose restriction
has a positive representative on every fiber. No projective embedding
theorem for positive line bundles is used here. The obstruction concerns
the general existence sentence in the example, before the additional
anticanonical condition. The section degree formula is separate.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Twisted.Dual
local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "K" => 𝓘(ℂ,M)
local notation "J₂" => 𝓘(ℂ,Coord 2)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 280000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    [IsManifold 𝓘(ℂ,ℂ) ∞ S] (B : Branch S)

/-- Identification of the restriction, including the change of frame in every
homogeneous presentation. The ratio is holomorphic in the lifted coordinates. -/
def IdentifiesLine (s : S) : Prop :=
  let i := B.index s
  let hi := B.in_chart s
  let u := B.twist s
  (∀ y : Twisted u,
    ∃ e : compatible u y ≃ₗ[ℂ] B.atlas.lineCore.Fiber (B.insert s y),
      ∀ (z : ℂ) (v : F) (hv : v ≠ 0)
        (h : Twisted.Dual.point u z (B.unitary i s hi u z v) = y) (l : ℂ),
        (⟨B.insert s y, e (evaluate u y z (B.unitary i s hi u z v)
          ((B.unitary i s hi u z).map_ne_zero_iff.mpr hv) h l)⟩ :
          B.atlas.lineCore.TotalSpace) = B.atlas.lineVector i s z v l) ∧
  (∀ (p : Atlas.LineIndex S) (q : Bool × ℂ) (z : ℂ) (v : F), v ≠ 0 →
    B.atlas.project i s z v ∈ B.atlas.lineDomain p →
    Twisted.Dual.point u z (B.unitary i s hi u z v) ∈ (Twisted.polarization u).U q →
    B.ratio i s hi u p q (z,v) ≠ 0 ∧
    ContDiffAt ℂ ∞ (B.ratio i s hi u p q) (z,v) ∧
    ∀ l : ℂ, (B.atlas.lineCore.localTriv p (B.atlas.lineVector i s z v l)).2 =
      B.ratio i s hi u p q (z,v) * (coeff u q z (B.unitary i s hi u z v) * l))

theorem identifies_line (s : S) : B.IdentifiesLine s := by
  refine ⟨B.line_restriction (B.index s) s (B.in_chart s) (B.twist s) rfl,fun p q z v hv hp hq => ?_⟩
  have h := B.ratio_hol (B.index s) s (B.in_chart s) (B.twist s) hv hp hq
  exact ⟨h.1,h.2,B.ratio_apply _ _ _ _ hv hp hq⟩

/-- Fiberwise positivity, with the cscK representatives in the class of
the same global line. The maps insert the actual compact fibers. -/
structure PolarizedFamily : Prop where
  proper : IsProperMap B.atlas.base
  onto : Function.Surjective B.atlas.base
  hol : ContMDiff K J ∞ B.atlas.base
  submersion : IsSubmersion K J ∞ B.atlas.base
  connected : ∀ s, IsConnected (B.atlas.base ⁻¹' {s})
  line : ContMDiffVectorBundle ∞ ℂ B.atlas.lineCore.Fiber K
  embedding : ∀ s, IsClosedEmbedding (B.insert s)
  immersion : ∀ s, IsImmersion J₂ K ∞ (B.insert s)
  inclusion : ∀ s, ContMDiff J₂ K ∞ (B.insert s)
  image : ∀ s, range (B.insert s) = B.atlas.base ⁻¹' {s}
  restriction : ∀ s, B.IdentifiesLine s
  metrics : ∀ s, ∃ om : Forms 2 (Twisted (B.twist s)), Twisted.inClass (B.twist s) om

theorem polarized [CompactSpace S] : B.PolarizedFamily where
  proper := B.atlas.base_proper
  onto := B.atlas.base_surj
  hol := B.atlas.base_hol
  submersion := B.atlas.base_submersion
  connected := B.atlas.base_fiber_connected
  line := B.atlas.line_holomorphic
  embedding s := B.fiber_closedEmbedding (B.index s) s (B.in_chart s) (B.twist s) rfl
  immersion s := B.fiber_isImmersion (B.index s) s (B.in_chart s) (B.twist s) rfl
  inclusion s := B.fiber_hol (B.index s) s (B.in_chart s) (B.twist s) rfl
  image s := (B.range_insert s).2
  restriction := B.identifies_line
  metrics := B.each_fiber

/-- Separate cscK existence on a compact connected holomorphic submersion
does not imply smooth relative cscK existence. Even local agreement of an
ambient smooth form with cscK representatives is impossible at the branch. -/
theorem counterexample :
    ∃ B : Branch Branched.Curve,
      CompactSpace B.atlas.Projective ∧ ConnectedSpace B.atlas.Projective ∧
      B.PolarizedFamily ∧
      ¬ ∃ Ω : Subfibrations.TwoForm M B.atlas.Projective,
        Subfibrations.SmoothTwo Ω ∧ ∀ᶠ s in 𝓝 B.o,
          Twisted.inClass (B.twist s) (B.restrictForm Ω s) := by
  obtain ⟨B,h⟩ := regular_exists
  refine ⟨B,inferInstance,inferInstance,B.polarized,?_⟩
  rintro ⟨Ω,hΩ,hc⟩
  exact B.no_extension_near h hΩ hc

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
