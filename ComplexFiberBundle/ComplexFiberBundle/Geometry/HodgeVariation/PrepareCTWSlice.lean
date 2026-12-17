import ComplexFiberBundle.Geometry.HodgeVariation.CTWCharacterChart
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredJointTangent
import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedMarkedPairs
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
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w v₁ v₂ v₃ v₄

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


/-- Select a genuine component and read the signed flat class on the
whole smooth slice before choosing its configuration tangent. -/
theorem prepare_slice
    (k : ProductGerm (hc.negMap ss χ Hₛ) (flatProduct R.N L).product C x D d₀ r)
    (g : ProductGerm.FiberCoordinates D s d₀)
    (hp : let _ := R.top
          ProductReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ) R.T ∞)
    (hb : ∀ y, (hc.negMap ss χ Hₛ y).val.val.1 = R.projection ss y)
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
      Representatives.CenterCharts.{_,_,_,v₁,v₂,v₃,v₄} hg c P O R.T →
      ∃ (i : O.I) (χ₀ : Coord (O.d i) → Coord g.n),
        Nonempty (FiniteSlices.CenterTangent.{_,_,v₁,_,v₂,v₃,v₄} O i Sigma.fst R.T) ∧
        (∃ v, hc.toMarked ss (C.c x) = Sigma.mk δ v ∧ O.label i 0 = f₀ (e₀ v).val.1) ∧
        χ₀ 0 = 0 ∧ ContDiffAt ℝ ∞ χ₀ 0 ∧
        (∀ᶠ z in 𝓝 0, ∀ y, O.label i z = f₀ y →
          g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) ∧
        ∀ {X₀ ι : Type*} [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
          {j : CurveAtlas X₀ ι} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
          {J : AdjointFrames j 𝔤} {Q : HiggsData J} {D₀ : PrincipalJet J}
          {M₀ : HitchinConnection Q D₀}
          {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
  obtain ⟨δ,B,b,z,hz,dz,iz,he⟩ := hc.branch_chart ss C x
  refine ⟨δ,?_⟩
  intro hg α P f₀ e₀ O hrel h
  obtain ⟨i,hx,htan⟩ := h.tangent (e₀ (B.c b)).val.1
  have hv (u : C.D.Pts) (v) (heq : hc.toMarked ss (C.c u) = Sigma.mk δ v) :
      ((flatProduct R.N L).τ (hc.negMap ss χ Hₛ (C.c u))).2 =
        hc.readSigned ss χ Hₛ ⟨δ,(e₀ v).val.1⟩ := by
    rw [hc.signed_marking ss χ Hₛ,heq]
    rfl
  have hv₀ : hc.toMarked ss (C.c x) = Sigma.mk δ (B.c b) := by
    have he' := he.self_of_nhds.2
    rw [hz] at he'
    simpa only [coord,OrbitDefect.ProductChart.ret_val] using he'
  have hc₀ : chartPoint D d₀ = (hc.readSigned ss χ Hₛ ⟨δ,(e₀ (B.c b)).val.1⟩).val :=
    k.center.symm.trans (congrArg Subtype.val (hv x (B.c b) hv₀))
  have hs := O.center_saturated h.overlap h.centered
    (Marked.families_stable (ℂ × Coord d) (X := fun _ => CurveFiber f s)
      (V := fun _ => (Representatives.onModel hg P).Total)
      (fun _ => (Representatives.onModel hg P).A) c (hodgeGroup L) 1 R.T) h.localFamilies i
  obtain ⟨χ₀,h₀,ds,hs⟩ := slice_character g (R.bundleAtlas ss) c (hodgeGroup L) 1
    (hc.jointRead ss χ Hₛ) R.T hp δ O i (Representatives.marked_charts hg c P O h).op
    hs (Representatives.forget_injective hg c P) (e₀ (B.c b)).val.1 hx
    (neg_ne_zero.mpr factor_nonzero) hc₀
  refine ⟨i,χ₀,htan,⟨B.c b,hv₀,hx⟩,h₀,ds,hs,?_⟩
  intro X₀ ι _ _ _ j 𝔤 _ _ _ J Q D₀ M₀ E _ _ σ t
  obtain ⟨F,τ,hf,hd,ht,hu⟩ := hc.center_joint_reading ss k hb hr hz dz iz he
    O hrel h i hx σ t
  refine ⟨F,τ,hf,hd,ht,hu,?_⟩
  have t : Tendsto (fun u : C.D.Pts => F u.val) (𝓝 x) (𝓝 0) := by
    rw [← hf]
    exact hd.continuousAt.tendsto.comp (continuous_subtype_val.tendsto x)
  filter_upwards [hu,t.eventually hs] with u hu hr
  obtain ⟨w,hw,_,e'⟩ := hu
  intro hu
  rw [markedClass_eq]
  exact (hr _ e').trans (congrArg (flatValue (L := L) (A := A)) (hv u w hw).symm)

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
