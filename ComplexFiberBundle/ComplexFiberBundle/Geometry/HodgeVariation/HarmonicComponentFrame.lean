import ComplexFiberBundle.Geometry.HodgeVariation.ActualHarmonicNorm

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open Dirichlet.Evolution
variable [Nonempty X] (C : HitchinConnection P D) (K : Choices P)
    {i : ι} {z : ℂ} {E : ℂ → L ≃ₗ[ℂ] L} {τ : ℂ → L → L}
    {B B' q : L}

/-- Product rule for a change of frame between the two flat connections. -/
theorem bar_in_frame (u : L)
    (h : ∀ x, DbarAt (fun w => E w x) z (E z ⁅B',x⁆ - ⁅u,E z x⁆))
    {a : ℂ → L} {b : L} (ha : DbarAt a z b) :
    DbarAt (fun w => E w (a w)) z
      (E z b + (E z ⁅B',a z⁆ - ⁅u,E z (a z)⁆)) := by
  let T := (E z).toLinearMap.comp (bracketLin L B') - (bracketLin L u).comp (E z).toLinearMap
  exact dbar_apply (f := fun w => (E w).toLinearMap) (g := T) h ha

/-- Compare the metric identities of the transported reduction with
the covariant derivatives in the new frame. Faithfulness of the
adjoint action identifies the self-adjoint part pointwise. -/
theorem component_in_frame (hz : z ∈ (j.e i).target)
    (he : ∀ a b, E z ⁅a,b⁆ = ⁅E z a,E z b⁆)
    (hd : ∀ᶠ w in 𝓝 z, ∀ x, (alter P K).dag i w (E w x) = E w (τ w x))
    (hb : ∀ x, DbarAt (fun w => E w x) z
      (E z ⁅B' + τ z q,x⁆ - ⁅adjointPart P i z,E z x⁆))
    (hz' : ∀ x, DzAt (fun w => E w x) z
      (E z ⁅B + q,x⁆ - ⁅C.A i z + higgsPart P i z,E z x⁆))
    (hm : ∀ x, DbarAt (fun w => τ w x) z (τ z ⁅B,x⁆ - ⁅B',τ z x⁆)) :
    (component C K).val i z = E z q := by
  let _ := killing C
  let R := alter P K
  let a := (component C K).val i z
  let b := R.dag i z a
  let u := adjointPart P i z
  have ht : ∀ x, R.dag i z (E z x) = E z (τ z x) := hd.self_of_nhds
  have eq (x : L) : ⁅b,E z (τ z x)⁆ = ⁅E z (τ z q),E z (τ z x)⁆ := by
    have h₁ := new_metric C (component_spec C K) hz (hz' x)
    have h₂ := bar_in_frame u hb (hm x)
    have h₃ := dbarUnique P h₁ (HiggsJets.bar_congr h₂
      (show (fun w => R.dag i w (E w x)) =ᶠ[𝓝 z] fun w => E w (τ w x) from
        hd.mono fun _ h => h x))
    have e₁ : E z ⁅B + q,x⁆ - ⁅C.A i z + higgsPart P i z,E z x⁆ +
        ⁅connectionZ C (component C K) i z,E z x⁆ =
        E z ⁅B,x⁆ + ⁅E z q,E z x⁆ - ⁅a,E z x⁆ := by
      rw [connectionZ,add_lie,map_add,he q,sub_lie]
      dsimp only [a]
      abel
    rw [e₁] at h₃
    change R.dag i z _ - ⁅u - b,R.dag i z (E z x)⁆ = _ at h₃
    rw [map_sub,map_add,dag_bracket R i z hz,dag_bracket R i z hz,
      ht,ht,ht,sub_lie,map_sub,add_lie,map_add,he (τ z q),
      ← lie_skew (E z (τ z x)) (E z (τ z q)),
      ← lie_skew (E z (τ z x)) (R.dag i z a)] at h₃
    apply smul_right_injective L (show (2 : ℂ) ≠ 0 by norm_num)
    simp only [two_smul]
    have h₄ := congrArg (fun v => v - E z (τ z ⁅B,x⁆) + ⁅u,E z (τ z x)⁆ +
      ⁅E z (τ z q),E z (τ z x)⁆) h₃
    dsimp only [b] at h₄ ⊢
    convert h₄ using 1 <;> abel
  apply (R.dag i z).injective
  rw [ht]
  apply MetricJet.rightAd_injective
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx⟩ := (E z).surjective (R.dag i z y)
  have hy : E z (τ z x) = y := by rw [← ht,hx,dag_square]
  change ⁅y,b⁆ = ⁅y,E z (τ z q)⁆
  rw [← lie_skew y,← lie_skew y,← hy,eq]

/-- Recover the real exterior equation from the anti-Hermitian
covariant derivative of the rotated coefficient. -/
theorem closed_at_of_anti {v : Hol J} (hz : z ∈ (j.e i).target)
    {b : L} (hb : DbarAt (v.val i) z b)
    (ha : (alter P K).dag i z (b + ⁅connectionBar P (alter P K) (component C K) i z,v.val i z⁆) =
      -(b + ⁅connectionBar P (alter P K) (component C K) i z,v.val i z⁆)) :
    ∃ b c : L, DbarAt (v.val i) z b ∧
      DzAt (fun w => (alter P K).dag i w (v.val i w)) z c ∧
      b + ⁅connectionBar P (alter P K) (component C K) i z,v.val i z⁆ +
        (c + ⁅connectionZ C (component C K) i z,(alter P K).dag i z (v.val i z)⁆) = 0 := by
  let R := alter P K
  let f : ℂ → L := fun w => R.dag i w (v.val i w)
  have hs : Evolution.Smooth (fun w => P.dag i w (f w)) z :=
    SmoothAt.dag P i (SmoothAt.dag R i (v.property.2.1 i z hz) hz) hz
  obtain ⟨d,hd⟩ := hs.dbar
  have h : ChernAt P i f z (P.dag i z d) := by
    unfold ChernAt
    rwa [dag_square]
  rw [(ofHitchin C).formula i z hz] at h
  refine ⟨b,_,hb,h,?_⟩
  have h₁ := new_metric C (component_spec C K) hz h
  simp only [f,R,dag_square] at h₁
  have e := dbarUnique P hb h₁
  have e' := congrArg ((alter P K).dag i z) (eq_sub_iff_add_eq.mp e)
  rw [ha,dag_square] at e'
  exact eq_neg_iff_add_eq_zero.mp (neg_eq_iff_eq_neg.mp e')

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
