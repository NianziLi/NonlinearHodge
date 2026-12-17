import ComplexFiberBundle.Geometry.Energy.JacobiSectionFlow
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicChernSection
import Mathlib.Analysis.SpecialFunctions.Exponential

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

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set

namespace Evolution

theorem position_speed (s : Sec J) (a c : Hol J) (i : ι) (z : ℂ) (t : ℝ) :
    Velocity (fun r => (position s a c r).val i z) ((speed s a c t).val i z) t := by
  have h := velocity (jac (s.val i z)) (a.val i z,c.val i z) t
  rw [jac_apply] at h
  exact h.linear (LinearMap.fst ℂ L L)

theorem acceleration (s : Sec J) (a c : Hol J) (i : ι) (z : ℂ) (t : ℝ) :
    Velocity (fun r => (speed s a c r).val i z) ⁅⁅(position s a c t).val i z,s.val i z⁆,s.val i z⁆ t := by
  have h := velocity (jac (s.val i z)) (a.val i z,c.val i z) t
  rw [jac_apply] at h
  exact h.linear (LinearMap.snd ℂ L L)

omit [FiniteDimensional ℂ L] in
theorem split_rate {f : ℝ → L} {u : L} {r : ℝ} (h : Velocity f u r)
    (d : L →ₛₗ[starRingEnd ℂ] L) (v : ℂ) :
    RateAt (fun t => splitCoeff (f t) (d (f t)) v) (splitCoeff u (d u) v) r := by
  intro l
  simp only [splitCoeff,map_add,map_smul,smul_eq_mul]
  exact ((h l).const_mul _).add (((h.anti d) l).const_mul _)

theorem split_double (P : HiggsData J) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {s : L} (hs : P.dag i z s = s) (x : L) (v : ℂ) :
    splitCoeff ⁅⁅x,s⁆,s⁆ (P.dag i z ⁅⁅x,s⁆,s⁆) v =
      ⁅⁅splitCoeff x (P.dag i z x) v,s⁆,s⁆ := by
  have e : P.dag i z ⁅⁅x,s⁆,s⁆ = ⁅⁅P.dag i z x,s⁆,s⁆ := by
    rw [dag_bracket P i z hz,dag_bracket P i z hz,hs,← lie_skew s (P.dag i z x),
      lie_neg,lie_skew]
  simp only [e,splitCoeff,add_lie,smul_lie]

def initialSpeed (P : HiggsData J) (s : Sec J) := (chernSection P s).choose

/-- The genuine global solution of the Hermitian Jacobi equation for
each Hermitian generator. -/
def ray (P : HiggsData J) (s : Sec J) (hs : Hermitian P s) : Ray P where
  s := s
  herm := hs
  q := position s (central P) (initialSpeed P s)
  u := speed s (central P) (initialSpeed P s)
  start := by
    apply Subtype.ext
    funext i z
    exact congrArg Prod.fst (step_zero s (central P) (initialSpeed P s) i z)
  speed := by
    intro i z hz
    have h : (speed s (central P) (initialSpeed P s) 0).val i z = (initialSpeed P s).val i z :=
      congrArg Prod.snd (step_zero s (central P) (initialSpeed P s) i z)
    rw [h]
    exact (chernSection P s).choose_spec i z hz
  first := by
    intro i z _ v r
    exact split_rate (position_speed s (central P) (initialSpeed P s) i z r)
      (P.dag i z).toLinearMap v
  second := by
    intro i z hz v r
    unfold realForm
    rw [← split_double P hz (hs i z)]
    exact split_rate (acceleration s (central P) (initialSpeed P s) i z r)
      (P.dag i z).toLinearMap v

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem Velocity.add {f g : ℝ → M} {x y : M} {t : ℝ}
    (h : Velocity f x t) (k : Velocity g y t) :
    Velocity (fun r => f r + g r) (x+y) t := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem Velocity.prod {f : ℝ → M} {g : ℝ → N} {x : M} {y : N} {t : ℝ}
    (h : Velocity f x t) (k : Velocity g y t) :
    Velocity (fun r => (f r,g r)) (x,y) t := by
  have e := (h.linear (LinearMap.inl ℂ M N)).add (k.linear (LinearMap.inr ℂ M N))
  simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using e

theorem ray_value (R : Ray P) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) (v : ℂ) (t : ℝ) :
    (realForm P (R.q t) i z v,realForm P (R.u t) i z v) =
    solve (jac (R.s.val i z)) (realForm P (central P) i z v,
      realForm P (initialSpeed P R.s) i z v) t := by
  let f := fun r => (realForm P (R.q r) i z v,realForm P (R.u r) i z v)
  have hd (r : ℝ) : Velocity f (jac (R.s.val i z) (f r)) r := by
    rw [jac_apply]
    exact Velocity.prod (R.first i z hz v r) (R.second i z hz v r)
  have h := unique hd t
  have he : (R.u 0).val i z = (initialSpeed P R.s).val i z :=
    chernUnique P (R.speed i z hz) ((chernSection P R.s).choose_spec i z hz)
  simp only [f,R.start,realForm,he] at h
  exact h

theorem energy_eq_ray (R : Ray P) (M : Partition j) (m : BeltramiRep j) (t r : ℝ) :
    energy P M m (R.q r) t = energy P M m ((ray P R.s R.herm).q r) t := by
  apply M.congr_density
  intro i z hz
  have e : realForm P (R.q r) i z = realForm P ((ray P R.s R.herm).q r) i z := by
    funext v
    exact congrArg Prod.fst ((ray_value R hz v r).trans (ray_value (ray P R.s R.herm) hz v r).symm)
  simp only [density,e]

theorem least_eq_sections (P : HiggsData J) (M : Partition j)
    (m : BeltramiRep j) (t : ℝ) :
    leastEnergy P M m t = sInf (range fun s : {u : Sec J // Hermitian P u} =>
      energy P M m ((ray P s.val s.property).q 1) t) := by
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨R,rfl⟩
    exact ⟨⟨R.s,R.herm⟩,(energy_eq_ray R M m t 1).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨ray P s.val s.property,rfl⟩

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
