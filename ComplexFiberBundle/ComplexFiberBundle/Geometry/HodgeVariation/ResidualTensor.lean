import ComplexFiberBundle.Geometry.HodgeVariation.ResidualFieldChange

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

section

variable {T : HolProduct L A s} (k : ProductGerm H T C a B b r)

def horizontalProjection (v : Coord C.D.dim) : Coord C.D.dim :=
  v - k.E.symm (0,(k.E v).2)

theorem horizontalProjection_eq (v : Coord C.D.dim) :
    k.horizontalProjection v = k.E.symm ((k.E v).1,0) := by
  apply k.E.injective
  rw [horizontalProjection,map_sub,k.E.apply_symm_apply,k.E.apply_symm_apply]
  exact Prod.ext (sub_zero _) (sub_self _)

/-- Pullback to the total tangent. This is the form whose source has a
fixed dimension as the base point moves in the quotient chart. -/
def ksTensor (v : Coord C.D.dim) : Coord C.D.dim :=
  -(I • k.characterTurn ((2:ℝ)⁻¹ •
    (k.horizontalProjection v + I • k.horizontalProjection (I • v))))

theorem horizontalProjection_change {C' : GeometricChart plots} {a' : C'.D.Pts}
    {B' : QuotientChart L (curveCoordinates A)} {b' : B'.D.Pts}
    (k' : ProductGerm H T C' a' B' b' r)
    (hr : ParamStable plots) (hc : C.c a = C'.c a') (v : Coord C.D.dim) :
    fderiv ℂ (C.transition C') a.val (k.horizontalProjection v) =
      k'.horizontalProjection (fderiv ℂ (C.transition C') a.val v) := by
  rw [horizontalProjection_eq,horizontalProjection_eq,k.lift_change k' hr hc,
    k.base_velocity_change k' hr hc]

theorem ksTensor_change {C' : GeometricChart plots} {a' : C'.D.Pts}
    {B' : QuotientChart L (curveCoordinates A)} {b' : B'.D.Pts}
    (k' : ProductGerm H T C' a' B' b' r)
    (hr : ParamStable plots) (hc : C.c a = C'.c a') (v : Coord C.D.dim) :
    fderiv ℂ (C.transition C') a.val (k.ksTensor v) =
      k'.ksTensor (fderiv ℂ (C.transition C') a.val v) := by
  unfold ksTensor
  rw [map_neg,map_smul,k.characterTurn_change k' hr hc,← Complex.coe_smul,
    ← Complex.coe_smul (2:ℝ)⁻¹,map_smul,map_add,map_smul,k.horizontalProjection_change k' hr hc,
    k.horizontalProjection_change k' hr hc,map_smul]

end

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



namespace JointReading
variable {k} (τ : JointReading k M₀)
variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy


theorem ksTensor_eq (ht : τ.TwistedComparison) (v : Coord C.D.dim) :
    k.ksTensor v = τ.ksMap (τ.π v) := by
  rw [ksTensor,horizontalProjection_eq,horizontalProjection_eq,← τ.projected,
    ← τ.projected,map_smul,τ.ksMap_eq_field ht]
  rfl

theorem ksTensor_nilpotent (ht : τ.TwistedComparison) (v : Coord C.D.dim) :
    k.ksTensor (k.ksTensor v) = 0 := by
  rw [τ.ksTensor_eq ht,τ.ksTensor_eq ht,τ.ks_vertical,map_zero]

end JointReading

section

variable {m n d₀ : ℕ}

/-- An ambient representative of the tensor using the differential and
any smoothly varying left inverse on vertical velocities. -/
def ksAmbient (D₁ : Coord m →L[ℝ] Coord n × Coord d₀)
    (L₁ : Coord n × Coord d₀ →L[ℝ] Coord m) : Coord m →L[ℝ] Coord m :=
  let P₁ := ContinuousLinearMap.snd ℝ (Coord n) (Coord d₀)
  let U₁ := ContinuousLinearMap.inr ℝ (Coord n) (Coord d₀)
  let W₁ := P₁.comp D₁
  let H₁ := ContinuousLinearMap.id ℝ (Coord m) - L₁.comp (U₁.comp W₁)
  let R₁ := L₁.comp (U₁.comp (I • W₁))
  let J₁ := I • ContinuousLinearMap.id ℝ (Coord m)
  show Coord m →L[ℝ] Coord m from -(I • R₁.comp ((2:ℝ)⁻¹ • (H₁ + I • H₁.comp J₁)))

theorem ksAmbient_smooth {F : Coord m → Coord n × Coord d₀}
    {L₁ : Coord m → Coord n × Coord d₀ →L[ℝ] Coord m} {z : Coord m}
    (hF : ContDiffAt ℝ ∞ (fderiv ℝ F) z) (hL : ContDiffAt ℝ ∞ L₁ z) :
    ContDiffAt ℝ ∞ (fun u => ksAmbient (fderiv ℝ F u) (L₁ u)) z := by
  let P₁ := ContinuousLinearMap.snd ℝ (Coord n) (Coord d₀)
  let U₁ := ContinuousLinearMap.inr ℝ (Coord n) (Coord d₀)
  let W₁ := fun u => P₁.comp (fderiv ℝ F u)
  have hw : ContDiffAt ℝ ∞ W₁ z := contDiffAt_const.clm_comp hF
  let H₁ := fun u => ContinuousLinearMap.id ℝ (Coord m) - (L₁ u).comp (U₁.comp (W₁ u))
  have hh : ContDiffAt ℝ ∞ H₁ z :=
    contDiffAt_const.sub (hL.clm_comp (contDiffAt_const.clm_comp hw))
  let R₁ := fun u => (L₁ u).comp (U₁.comp (I • W₁ u))
  have hr : ContDiffAt ℝ ∞ R₁ z :=
    hL.clm_comp (contDiffAt_const.clm_comp ((contDiffAt_const (c := I)).smul hw))
  let J₁ := I • ContinuousLinearMap.id ℝ (Coord m)
  exact ((contDiffAt_const (c := I)).smul (hr.clm_comp ((contDiffAt_const (c := (2:ℝ)⁻¹)).smul
    (hh.add ((contDiffAt_const (c := I)).smul (hh.clm_comp (contDiffAt_const (c := J₁)))))))).neg

theorem ksAmbient_eq {T : HolProduct L A s} (k : ProductGerm H T C a B b r)
    {D₁ : Coord C.D.dim →L[ℝ] Coord n × Coord B.D.dim}
    {L₁ : Coord n × Coord B.D.dim →L[ℝ] Coord C.D.dim}
    (hd : ∀ v, (k.E v).2.val = (D₁ v).2)
    (hl : ∀ v : ↥(HolProduct.velocities B s b), k.E.symm (0,v) = L₁ (0,v.val))
    (v : Coord C.D.dim) :
    ksAmbient D₁ L₁ v = k.ksTensor v := by
  have he (v : Coord C.D.dim) : k.horizontalProjection v = v - L₁ (0,(D₁ v).2) := by
    rw [horizontalProjection,hl,hd]
  have hr (v : Coord C.D.dim) : k.characterTurn v = L₁ (0,I • (D₁ v).2) := by
    rw [characterTurn,hl,← hd]
    rfl
  rw [ksTensor,hr,he,he]
  rfl

end
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
