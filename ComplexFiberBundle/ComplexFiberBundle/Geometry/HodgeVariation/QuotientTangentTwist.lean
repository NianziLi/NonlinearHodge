import ComplexFiberBundle.Geometry.HodgeVariation.QuotientStationary

noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



namespace JointReading
variable {k} (τ : JointReading k M₀)
variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy

def gm : Splittings.Splitting (τ.π.restrictScalars ℝ) :=
  ⟨k.horizontalMap,τ.lift_projection⟩

abbrev Lift (τ : JointReading k M₀) :=
  Splittings.Splitting (τ.π.restrictScalars ℝ)

def shift : Coord (A.baseDimension r) →ₗ[ℝ] LinearMap.ker (τ.π.restrictScalars ℝ) :=
  let h := τ.harmonic.restrictScalars ℝ
  h.symm.toLinearMap.comp ((2:ℝ) • ((LinearMap.id - VerticalHarmonic.C P).comp
    (h.toLinearMap.comp (τ.ks.restrictScalars ℝ))))

def symplectic : τ.Lift := Splittings.translate τ.gm (-τ.shift)

theorem harmonic_real (t : ℝ) (v) : τ.harmonic (t • v) = t • τ.harmonic v :=
  (τ.harmonic.restrictScalars ℝ).map_smul _ _

theorem shift_value (μ) :
    τ.harmonic (τ.shift μ) =
      (2:ℝ) • (τ.harmonic (τ.ks μ) - VerticalHarmonic.C P (τ.harmonic (τ.ks μ))) :=
  τ.harmonic.apply_symm_apply _

theorem difference :
    Splittings.difference τ.symplectic τ.gm = τ.shift := by
  have h : τ.gm = Splittings.translate τ.symplectic τ.shift := by
    unfold symplectic
    erw [← Splittings.translate_add]
    exact (Splittings.translate_zero τ.gm).symm.trans
      (congrArg (Splittings.translate τ.gm) (add_neg_cancel τ.shift).symm)
  exact (congrArg (Splittings.difference τ.symplectic) h).trans
    (Splittings.difference_translate _ _)

def Orthogonal (q : τ.Lift) : Prop :=
  ∀ μ, ∀ v : V P,
    levi P (τ.harmonic (τ.ks μ)) (-τ.harmonic (Splittings.difference q τ.gm μ)) v = 0

theorem orthogonal_iff (q : τ.Lift) : τ.Orthogonal q ↔ q = τ.symplectic := by
  constructor
  · intro h
    have he : Splittings.difference q τ.gm = τ.shift := by
      apply LinearMap.ext
      intro μ
      apply τ.harmonic.injective
      exact ((levi_criterion M₀ _ _).mp (h μ)).trans (τ.shift_value μ).symm
    have e : τ.gm = Splittings.translate q τ.shift := by
      erw [← he,Splittings.translate_difference]
    unfold symplectic
    erw [e,← Splittings.translate_add]
    exact (Splittings.translate_zero q).symm.trans
      (congrArg (Splittings.translate q) (neg_add_cancel τ.shift).symm)
  · rintro rfl μ
    apply (levi_criterion M₀ _ _).mpr
    erw [τ.difference]
    exact τ.shift_value μ

def twist (P : HiggsData J) : V P →ₗ[ℝ] V P :=
  HitchinTwist.twist (VerticalHarmonic.A P) (VerticalHarmonic.B P)

theorem isometry (c : HitchinConnection P D₀) (v w : V P) :
    g P (twist P v) (twist P w) = g P v w := by
  have hs : g P v (VerticalHarmonic.C P w) = -g P (VerticalHarmonic.C P v) w := by
    have he := g_C P c v (VerticalHarmonic.C P w)
    rw [C_sq,map_neg] at he
    exact he.symm
  change g P ((Real.sqrt 2)⁻¹ • (v + VerticalHarmonic.C P v))
    ((Real.sqrt 2)⁻¹ • (w + VerticalHarmonic.C P w)) = _
  rw [map_smul (g P),LinearMap.smul_apply,map_smul,map_add (g P),LinearMap.add_apply,map_add,map_add,
    hs,g_C P c,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem recover (q : τ.Lift) (hq : τ.Orthogonal q) (μ) :
    τ.harmonic (τ.ks μ) = (2 * Real.sqrt 2)⁻¹ •
      twist P (τ.harmonic (Splittings.difference q τ.gm μ)) := by
  erw [(τ.orthogonal_iff q).mp hq,τ.difference,τ.shift_value]
  unfold twist
  rw [← AB P,← HitchinTwist.two_sqrt_mul_inverse (VerticalHarmonic.A P) (VerticalHarmonic.B P)
      (τ.harmonic (τ.ks μ)),map_smul,inv_smul_smul₀ (by positivity : (2:ℝ) * Real.sqrt 2 ≠ 0),
    HitchinTwist.twist_inverse _ _ (A_sq P) (B_sq P) (BA P)]

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end

noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



namespace JointReading
variable {k} (τ : JointReading k M₀)
variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy

omit [T2Space X₀] [CompactSpace X₀] in
theorem actual_velocity (μ : Coord (A.baseDimension r)) (v : Coord C.D.dim) :
    fderiv ℝ k.Z a.val v = (μ,0) ↔ v = k.horizontalMap μ := by
  rw [k.velocity]
  constructor
  · intro h
    apply k.E.injective
    rw [k.horizontalMap_spec]
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (Subtype.ext h₂)
  · rintro rfl
    rw [k.horizontalMap_spec]
    rfl

def fiberVelocity : LinearMap.ker τ.π ≃ₗ[ℝ] ↥(HolProduct.velocities B s b) where
  toFun v := (k.E v.val).2
  invFun w := ⟨k.E.symm (0,w), by
    rw [LinearMap.mem_ker,τ.projected,k.E.apply_symm_apply]⟩
  left_inv := by
    intro v
    apply Subtype.ext
    apply k.E.injective
    rw [k.E.apply_symm_apply]
    exact Prod.ext (show 0 = (k.E v.val).1 by rw [← τ.projected,v.property]) rfl
  right_inv := by
    intro w
    dsimp only
    rw [k.E.apply_symm_apply]
  map_add' := by
    intro u v
    rw [Submodule.coe_add,map_add]
    rfl
  map_smul' := by
    intro t v
    rw [Submodule.coe_smul_of_tower,map_smul]
    rfl

def representativeRate : ↥(HolProduct.velocities B s b) →ₗ[ℝ] FlatQuotient (oppositeData P) :=
  (signedDifferential M₀).comp ((τ.total.restrictScalars ℝ).comp
    (((LinearMap.ker τ.π).subtype.restrictScalars ℝ).comp τ.fiberVelocity.symm.toLinearMap))

theorem rate_injective : Function.Injective τ.representativeRate := by
  intro v w h
  have e : τ.total (τ.fiberVelocity.symm v).val = τ.total (τ.fiberVelocity.symm w).val := by
    apply signed_pair_injective M₀
    refine Prod.ext ?_ h
    change tangentProjection M₀ (τ.total (τ.fiberVelocity.symm v).val) =
      tangentProjection M₀ (τ.total (τ.fiberVelocity.symm w).val)
    rw [τ.covers,τ.covers,(τ.fiberVelocity.symm v).property,(τ.fiberVelocity.symm w).property]
  exact τ.fiberVelocity.symm.injective (τ.vertical_injective (congrArg (sliceCoordinates M₀) e))

theorem rate_total (hc : τ.Corrections) (v : Coord C.D.dim) :
    τ.representativeRate (k.E v).2 = signedDifferential M₀ (τ.total v) := by
  have h : (τ.fiberVelocity.symm (k.E v).2).val = v - k.horizontalMap (τ.π v) := by
    apply k.E.injective
    change k.E (k.E.symm (0,(k.E v).2)) = _
    rw [k.E.apply_symm_apply,map_sub,k.horizontalMap_spec,τ.projected]
    exact Prod.ext (sub_self _).symm (sub_zero _).symm
  change signedDifferential M₀ (τ.total (τ.fiberVelocity.symm (k.E v).2).val) = _
  rw [h,map_sub,map_sub,τ.stationary hc,sub_zero]

theorem zero_iff (hc : τ.Corrections) (v : Coord C.D.dim) :
    signedDifferential M₀ (τ.total v) = 0 ↔ (fderiv ℝ k.Z a.val v).2 = 0 := by
  rw [← τ.rate_total hc,k.velocity,map_eq_zero_iff _ τ.rate_injective]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem signed_vertical (c : HitchinConnection P D₀) (u : V P) :
    signedDifferential c (intoKernel c u).val =
      (exactForms (oppositeData P)).mkQ (signedRate P u) := by
  have hs := (semiharmonic_at_zero P _ _).mpr (harmonic_pair u)
  have h : verticalRate P u = LinearizedHodge.velocity (RotateSemiharmonicLift.representative hs) := by
    apply form_ext
    intro i z _
    rw [velBar,velHol,curvePart_representative]
    have hM : beltramiHiggs P (zeroBase j) i z = 0 := zero_smul ℂ _
    rw [hM,add_zero,map_zero,sub_zero,add_comm (P.dag i z _)]
    exact ⟨rfl,rfl⟩
  rw [← compact_vertical,h]
  exact signedClass_rep c (RotateSemiharmonicLift.representative hs)

theorem signed_fiber_complex (c : HitchinConnection P D₀) (u : V P) :
    signedDifferential c (intoKernel c (VerticalHarmonic.A P u)).val =
      I • signedDifferential c (intoKernel c u).val := by
  rw [signed_vertical,signed_vertical]
  exact (signed_rotation c u).2



def coordinate : V P ≃ₗ[ℝ] ↥(HolProduct.velocities B s b) :=
  (τ.harmonic.symm.restrictScalars ℝ).trans τ.fiberVelocity

theorem rate (u : V P) :
    τ.representativeRate (τ.coordinate u) =
      signedDifferential M₀ (intoKernel M₀ u).val := by
  change signedDifferential M₀ (τ.total
    (τ.fiberVelocity.symm (τ.fiberVelocity (τ.harmonic.symm u))).val) = _
  rw [τ.fiberVelocity.symm_apply_apply,τ.restricted]
  change signedDifferential M₀ (τ.vertical (τ.vertical.symm (intoKernel M₀ u))).val = _
  rw [τ.vertical.apply_symm_apply]

theorem complex_rate (u : V P) :
    τ.representativeRate (τ.coordinate (VerticalHarmonic.A P u)) =
      I • τ.representativeRate (τ.coordinate u) := by
  rw [τ.rate,τ.rate, signed_fiber_complex]

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
