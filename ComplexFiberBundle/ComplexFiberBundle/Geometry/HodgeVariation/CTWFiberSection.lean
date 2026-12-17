import ComplexFiberBundle.Geometry.HodgeVariation.CTWRealProduct

noncomputable section
open Complex LieAlgebra Filter Set
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
open OrbitDefect OrbitDefect.Marked OrbitDefect.JointReal OrbitDefect.Unramified

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J} {c : HitchinConnection P D}
    {Y' S G' : Type*} [TopologicalSpace Y'] [TopologicalSpace S]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {n' : ℕ} {e : OpenPartialHomeomorph G' (Coord n')}
    {f : Y' → S} {𝒜 : SmoothProjectiveCurves f} {L' : ComplexLieChart e}
    {D' : Type*} {plots : Plots D'} {U : Set S} {s : S}
    {N' : MarkedNeighborhood 𝒜 s} {H' : D' ≃ Part L' 𝒜 U}
    {C' : GeometricChart plots} {a' : C'.D.Pts}
    {B' : QuotientChart L' (curveCoordinates 𝒜)} {b' : B'.D.Pts} {r : S}
    {K' : ProductGerm H' (flatProduct N' L').product C' a' B' b' r}
    (τ : K'.JointReading c) (g : ProductGerm.FiberCoordinates B' s b')

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {y : Y} {θ : Y ≃ₗ[ℂ] SemiharmonicTangent c}
    {χ : Y → Coord g.n} {F : Coord C'.D.dim → Y}

/-- On the kernel of the true projection, the differential of the marked
character readout is bijective. This follows by comparing the two
parameterizations of the fixed-fiber tangent. -/
private theorem vertical_for_frames (h : τ.Slice F θ y χ g.ψ) (h₀ : χ y = 0) :
    (∀ v, tangentProjection c (θ v) = 0 → fderiv ℝ χ y v = 0 → v = 0) ∧
    ∀ w, ∃ v, tangentProjection c (θ v) = 0 ∧ fderiv ℝ χ y v = w := by
  have hread (v : LinearMap.ker τ.π) :
      (τ.fiberVelocity v).val =
        fderiv ℂ g.ψ 0 (fderiv ℝ χ y (θ.symm (τ.vertical v).val)) := by
    have hv := τ.read_velocity h v.val
    rw [h₀,τ.restricted] at hv
    exact hv
  constructor
  · intro v hv hz
    obtain ⟨a,ha⟩ := τ.vertical.surjective ⟨θ v,hv⟩
    have ha' : (τ.vertical a).val = θ v := congrArg Subtype.val ha
    have e := hread a
    rw [ha',θ.symm_apply_apply,hz,map_zero] at e
    have ez : τ.fiberVelocity a = 0 := Subtype.ext e
    have ea : a = 0 := τ.fiberVelocity.injective (ez.trans (map_zero _).symm)
    rw [ea,map_zero] at ha'
    exact θ.injective (ha'.symm.trans (map_zero _).symm)
  · intro w
    let u : HolProduct.velocities B' s b' :=
      ⟨fderiv ℂ g.ψ 0 w,(g.tangent _).mpr ⟨w,rfl⟩⟩
    obtain ⟨a,ha⟩ := τ.fiberVelocity.surjective u
    refine ⟨θ.symm (τ.vertical a).val,?_,?_⟩
    · rw [θ.apply_symm_apply]
      exact (τ.vertical a).property
    · exact g.regular ((hread a).symm.trans (congrArg Subtype.val ha))
end

variable {Ω B E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O : FiniteSlices Ω} {i : O.I} {p : Ω → B} {N : ComplexBase B}
    {σ : Coord (O.d i) → E}
    (t : O.TangentData i p N c σ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (T₀ : W ≃L[ℝ] Coord g.n)
    {F : Coord C'.D.dim → Coord (O.d i)}
    {χ : Coord (O.d i) → Coord g.n}

/-- Fix the central Teichmüller coordinate while allowing all nearby marked
character values. The section is constructed before choosing a family of
representatives on the fixed curve. -/
theorem ctw_fiber_section
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hst : Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0))
    (h : τ.Slice F t.d 0 χ g.ψ) (h₀ : χ 0 = 0) (hχ : ContDiffAt ℝ ∞ χ 0) :
    let π₀ := O.baseExpression i p N
    ∃ u : W → Coord (O.d i), u 0 = 0 ∧ ContinuousAt u 0 ∧
      (∀ᶠ w in 𝓝 0, π₀ (u w) = π₀ 0 ∧ χ (u w) = T₀ w) ∧
      ∀ᶠ y in 𝓝 0, π₀ y = π₀ 0 → u (T₀.symm (χ y)) = y := by
  intro π₀
  have hπ : AnalyticAt ℂ π₀ 0 := O.base_analytic i p N hp
  have dπ : fderiv ℝ π₀ 0 = (fderiv ℂ π₀ 0).restrictScalars ℝ :=
    (hπ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have ho : Function.Surjective (fderiv ℝ π₀ 0) := by
    rw [dπ]
    exact hst
  have hpr (v) : t.k (fderiv ℝ π₀ 0 v) = tangentProjection c (t.d v) := by
    rw [dπ]
    exact t.hk v
  obtain ⟨hi,hs⟩ := vertical_for_frames τ g h h₀
  have hproj (v) : fderiv ℝ π₀ 0 v = 0 ↔ tangentProjection c (t.d v) = 0 := by
    rw [← hpr,map_eq_zero_iff t.k t.k.injective]
  have hπ' : ContDiffAt ℝ ∞ π₀ 0 := (hπ.contDiffAt (n := ∞)).restrict_scalars ℝ
  obtain ⟨T,_,ht,hd,_,he,hinv,_⟩ := inverse_product π₀ χ T₀ 0 hπ' hχ h₀ ho
    (fun v hv => hi v ((hproj v).mp hv)) (by
      intro w
      obtain ⟨v,hv,hw⟩ := hs w
      exact ⟨v,(hproj v).mpr hv,hw⟩)
  let m := Coord (N.dim (p (O.label i 0)))
  have hc : ContinuousAt (fun w : W => ((0 : m),w)) 0 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  refine ⟨fun w => T (0,w),ht,hd.continuousAt.comp hc,?_,?_⟩
  · filter_upwards [hc.eventually he] with w hw
    exact ⟨hw.1.trans (add_zero _),hw.2⟩
  · filter_upwards [hinv] with y hy
    intro hb
    rw [hb,sub_self] at hy
    exact hy

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
