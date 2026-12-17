import ComplexFiberBundle.Geometry.HodgeVariation.PrepareCTWSlice
import ComplexFiberBundle.Geometry.HodgeVariation.CTWFiberSection
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open RelativeJoint.Coordinates
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

variable {C : GeometricChart (R.actualPlots ss)} {x : C.D.Pts}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts} {r : S}


theorem choose_germ
    (k : ProductGerm (hc.negMap ss χ Hₛ) (flatProduct R.N L).product C x D d₀ r)
    (g : ProductGerm.FiberCoordinates D s d₀)
    (hp : let _ := R.top
          ProductReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ) R.T ∞)
    (hr : r = R.projection ss (C.c x)) :
    let _ := R.top
    ∃ δ : bundleLabels A genus L s ss,
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    let P := toModel (SmoothModel.rep δ).pr
    let f₀ := Representatives.forget hg c P
    let e₀ := Representatives.branchEquiv hg c R.φ α P
    ∀ (O : FiniteSlices (Representatives.ambient hg c P)),
      Representatives.RelativeCharts hg c R.φ α P R.M →
      Representatives.CenterCharts.{_,_,_,uE,u,w,0} hg c P O R.T →
      ∃ (i : O.I) (χ₀ : Coord (O.d i) → Coord g.n),
        Nonempty (FiniteSlices.CenterTangent.{_,_,uE,_,u,w,0} O i Sigma.fst R.T) ∧
        (∃ v, hc.toMarked ss (C.c x) = Sigma.mk δ v ∧ O.label i 0 = f₀ (e₀ v).val.1) ∧
        χ₀ 0 = 0 ∧ ContDiffAt ℝ ∞ χ₀ 0 ∧
        (∀ᶠ z in 𝓝 0, ∀ y, O.label i z = f₀ y →
          g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) ∧
        (∃ u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i),
          let π₀ := O.baseExpression i Sigma.fst R.T
          let T₀ := euclideanFiber g.n
          u 0 = 0 ∧ ContinuousAt u 0 ∧
          (∀ᶠ w in 𝓝 0, π₀ (u w) = π₀ 0 ∧ χ₀ (u w) = T₀ w) ∧
          (∀ᶠ y in 𝓝 0, π₀ y = π₀ 0 → u (T₀.symm (χ₀ y)) = y)) ∧
        ∀ {X₀ : Type u} {ι : Type w} [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
          {j : CurveAtlas X₀ ι} {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
          {J : AdjointFrames j 𝔤} {Q : HiggsData J} {D₀ : PrincipalJet J}
          {M₀ : HitchinConnection Q D₀}
          {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
          (σ : Coord (O.d i) → E) (t : O.TangentData i Sigma.fst R.T M₀ σ),
          ∃ (F : Coord C.D.dim → Coord (O.d i)) (τ : k.JointReading M₀),
            F x.val = 0 ∧ AnalyticAt ℂ F x.val ∧
            (∀ v, τ.total v = t.d (fderiv ℂ F x.val v)) ∧
            (∀ᶠ u in 𝓝 x, ∃ v, hc.toMarked ss (C.c u) = Sigma.mk δ v ∧
              F u.val ∈ O.U i ∧ O.label i (F u.val) = f₀ (e₀ v).val.1) ∧
            ∀ᶠ u in 𝓝 x, ∀ hu : (hc.negMap ss χ Hₛ (C.c u)).val.val.1 ∈ R.N.domain,
              g.value (χ₀ (F u.val)) = markedClass R.N (hc.negMap ss χ Hₛ (C.c u)).val hu := by
  let _ := R.top
  intro _
  have hb (y : R.actual ss) : (hc.negMap ss χ Hₛ y).val.val.1 = R.projection ss y := by
    rfl
  obtain ⟨δ,hd⟩ := prepare_slice.{u,v,w,uE,u,w,0,_,u,w,0,uE,_} hc ss χ Hₛ k g hp hb hr
  refine ⟨δ,?_⟩
  intro hg α P f₀ e₀ O hs h
  obtain ⟨i,χ₀,⟨t⟩,hl,h₀,hχ,he,hf⟩ := hd O hs h
  refine ⟨i,χ₀,⟨t⟩,hl,h₀,hχ,he,?_,hf⟩
  let _ := t.top
  let _ := t.compact
  let _ := t.sep
  let _ := t.lr
  let _ := t.la
  let _ := t.fd
  let _ := t.nag
  let _ := t.ns
  obtain ⟨F,τ,h₁,h₂,h₃,_,h₄⟩ := hf t.σ t.data
  have hu : DifferentiableAt ℂ g.ψ (χ₀ 0) := by
    rw [h₀]; exact g.h.differentiableAt
  have ht : τ.Slice F t.data.d 0 χ₀ g.ψ :=
    τ.from_marked_classes g.value h₁ h₂.differentiableAt h₃
      (hχ.differentiableAt (by simp)) hu (by rw [h₀]; exact g.value_spec) h₄
  exact ctw_fiber_section τ g t.data (euclideanFiber g.n)
    (Representatives.marked_base hg c P O h i) t.hs ht h₀ hχ

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
