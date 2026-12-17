import ComplexFiberBundle.Geometry.HodgeVariation.MarkedEnergyTwist
import ComplexFiberBundle.Geometry.HodgeVariation.ActualJointTangent
import ComplexFiberBundle.Geometry.HodgeVariation.CTWInverseProduct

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

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {G Y₁ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y₁]
    {n : ℕ} {g₀ : Energy.HiggsJets.GroupFrame G L n} {Q : Energy.HiggsJets.Principal g₀ j Y₁}
    {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint} {c : HitchinConnection P D}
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
theorem character_vertical (h : τ.Slice F θ y χ g.ψ) (h₀ : χ y = 0) :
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
    [T2Space X] [CompactSpace X]

/-- The Teichmüller projection of the actual slice and its marked
character projection give the same product coordinates used to compute
the energy. The differential is read in the original configuration
tangent and the second projection agrees on the level of marked classes. -/
theorem ctw_product
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hst : ∀ s : Sec Q.adjoint, gaugeD P s = 0 → s = 0)
    (h : τ.Slice F t.d 0 χ g.ψ) (h₀ : χ 0 = 0) (hχ : ContDiffAt ℝ ∞ χ 0) :
    let M := Coord (N.dim (p (O.label i 0)))
    let π₀ := O.baseExpression i p N
    ∃ (k : ProductCoordinates (Q := Q) c M W) (T : M × W → Coord (O.d i)),
      (∀ m, k.base m = t.k m) ∧ (∀ m, k.base (I • m) = I • k.base m) ∧
      T (0,0) = 0 ∧ ContDiffAt ℝ ∞ T (0,0) ∧
      (∀ᶠ z in 𝓝 (0,0), π₀ (T z) = π₀ 0 + z.1) ∧
      (χ ∘ T =ᶠ[𝓝 (0,0)] T₀ ∘ Prod.snd) ∧
      (∀ᶠ z in 𝓝 (0,0), g.value (χ (T z)) = g.value (T₀ z.2)) ∧
      (∀ᶠ y in 𝓝 0, T (π₀ y - π₀ 0,T₀.symm (χ y)) = y) ∧
      ∀ v, t.d (fderiv ℝ T (0,0) v) = k.joint v := by
  intro M π₀
  have hπ : AnalyticAt ℂ π₀ 0 := O.base_analytic i p N hp
  have dπ : fderiv ℝ π₀ 0 = (fderiv ℂ π₀ 0).restrictScalars ℝ :=
    (hπ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have ho : Function.Surjective (fderiv ℝ π₀ 0) := by
    rw [dπ]
    exact t.onto hst
  have hpr (v) : t.k (fderiv ℝ π₀ 0 v) = tangentProjection c (t.d v) := by
    rw [dπ]
    exact t.hk v
  obtain ⟨hi,hs⟩ := character_vertical τ g h h₀
  have hproj (v) : fderiv ℝ π₀ 0 v = 0 ↔ tangentProjection c (t.d v) = 0 := by
    rw [← hpr,map_eq_zero_iff t.k t.k.injective]
  have hπ' : ContDiffAt ℝ ∞ π₀ 0 := (hπ.contDiffAt (n := ∞)).restrict_scalars ℝ
  obtain ⟨T,d,ht,hd,hT,he,hinv,hm⟩ := inverse_product π₀ χ T₀ 0 hπ' hχ h₀ ho
    (fun v hv => hi v ((hproj v).mp hv)) (by
      intro w
      obtain ⟨v,hv,hw⟩ := hs w
      exact ⟨v,(hproj v).mpr hv,hw⟩)
  let k : ProductCoordinates (Q := Q) c M W :=
    { base := t.k.restrictScalars ℝ
      joint := d.toLinearEquiv.trans (t.d.restrictScalars ℝ)
      forget := fun v => (hpr (d v)).symm.trans (congrArg t.k (hm v).1) }
  refine ⟨k,T,fun _ => rfl,fun m => map_smul t.k I m,ht,hd,
    he.mono (fun _ h => h.1),he.mono (fun _ h => h.2),
    he.mono (fun _ h => congrArg g.value h.2),hinv,?_⟩
  intro v
  rw [hT.fderiv]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
