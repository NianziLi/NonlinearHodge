import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonForward
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonCharts
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonBase

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPoints
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedGluing
namespace Universal


universe u

variable {s : S} (N : MarkedNeighborhood A s)
    [ChartedSpace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.Plane (CurveFiber f s)]
    {B : Type*} {W : Type u} [TopologicalSpace W] {p : W → ↥N.domain}
    [∀ t, ChartedSpace ℂ (MarkedGluing.Fiber p t)]
    (j : ∀ t, MarkedGluing.Fiber p t ≃ₜ CurveFiber f t.val)
    (o : SurfaceOrientation (CurveFiber f s))
    (hx : ∀ t, ComplexAtlas (MarkedGluing.Fiber p t))
    (Y : B → Curve.{u,_} (CurveFiber f s)) (φ : ↥N.domain → B)
    {ψ : ↥N.domain → Classes.{u,_} o}
    {F : W ≃ MarkedGluing.Pullback (forget o) ψ}


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable [TopologicalSpace B] [∀ t : S, ChartedSpace ℂ (CurveFiber f t)]
    {E Z ι κ η Δ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : ∀ b, κ → OpenPartialHomeomorph (Y b).X ℂ)
    (K : Charts G Z η) (k : η)
    (χ : ∀ b, Marked.AtBase J (representedCharts Y c) K k b ≃
      FiberSpace L (curveCoordinates A) s)
    (M : ComplexBase ↥N.domain) (T : ComplexBase B)
    (n : WithTop ℕ∞)

/-- The local smooth forward comparison, as a map on all the
transported stable Higgs branches. The input readout is on the
universal marked family only. Its value on an arbitrary branch
determines the comparison by pullback of the actual flat germ. -/
theorem marked_pullback
    (hfix : ∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x)
    (hj : ∀ t, HolomorphicMap (j t) ∧ HolomorphicMap (j t).symm)
    (h : Matches o hx (onRestriction N j) ψ F)
    (hY : ∀ t, classOf o (Y (φ t)) = ψ t)
    (hM : ComplexBase.Hol M (Common.base A) (Subtype.val : ↥N.domain → S))
    (hφ : ComplexBase.Hol M T φ)
    (hχ : ProductReadout J (representedCharts Y c) K k χ T n) :
    ∃ I : ∀ t, Iso o (Y (φ t)) (MarkedPoints.curve hx (onRestriction N j) t),
      (∀ t, ∀ x : (Y (φ t)).X, (F ((I t).e x).val).val.2 = pointOf o (Y (φ t)) x) ∧
      (∀ t, HolomorphicMap ((I t).e.trans (j t)) ∧
        HolomorphicMap ((I t).e.trans (j t)).symm) ∧
      let α := surfaceMap N j o hx Y φ I
      let d := representedCharts Y c
      let H := localMap N J d K k φ α χ
      (∀ t, familyCharts N d φ α t =
        markedCurveCharts ((I t).e.trans (j t)).symm (c (φ t))) ∧
      (∀ z, (H z).val.val.1 = z.2.1.val) ∧
      (∀ z : Family N J d K k φ α, ∀ y : FiberSpace L (curveCoordinates A) z.2.1.val,
        y.val = (H z).val ↔
        flatValue y = pullClass (LieCharts.ofComplex e L) (α z.2.1).symm
          (flatValue (character J d K k χ (toJoint N J d K k φ α z)))) ∧
      ∀ (C : GeometricChart (sourcePlots N J d K k φ α M))
        (x : C.D.Pts) (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts),
        chartPoint R y = (H (C.c x)).val →
        ∃ g : Coord C.D.dim → Coord R.D.dim, g x.val = y.val ∧ ContDiffAt ℝ n g x.val ∧
          ∀ᶠ w in 𝓝 x.val, ∃ (a : C.D.Pts) (b : R.D.Pts),
            a.val = w ∧ b.val = g w ∧ chartPoint R b = (H (C.c a)).val := by
  obtain ⟨I,hI,hh,he⟩ := classified_marking N j o hx Y φ L hfix hj h hY
  refine ⟨I,hI,hh,?_⟩
  intro α d H
  refine ⟨actual_charts N j o hx Y φ I c,over_base N J d K k φ α χ,?_,?_⟩
  · intro z y
    let v : FiberSpace L (curveCoordinates A) z.2.1.val :=
      ⟨(H z).val,over_base N J d K k φ α χ z⟩
    have hv := (he z.2.1 v (character J d K k χ (toJoint N J d K k φ α z))).mp
      (congrArg Prod.snd (in_marking N J d K k φ α χ z))
    change y.val = v.val ↔ flatValue y = _
    exact ⟨fun he' => (congrArg flatValue (Subtype.ext he' : y = v)).trans hv,
      fun he' => congrArg Subtype.val (flatValue_injective (he'.trans hv.symm))⟩
  · intro C
    exact localMap_smooth N J d K k φ α χ M T n hφ hχ C
      (source_projection N J d K k φ α M hM C)

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
