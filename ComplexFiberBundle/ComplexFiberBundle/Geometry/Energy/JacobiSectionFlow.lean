import ComplexFiberBundle.Geometry.Energy.JacobiSmoothEvolution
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

open MetricJet

def lower : Module.End ℂ L →ₗ[ℂ] Module.End ℂ (L × L) where
  toFun A := (0 : L × L →ₗ[ℂ] L).prod (A.comp (LinearMap.fst ℂ L L))
  map_add' := by intros; ext x <;> simp
  map_smul' := by intros; ext x <;> simp

def shift (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Module.End ℂ (L × L) :=
  (LinearMap.snd ℂ L L).prod 0

def jac (s : L) : Module.End ℂ (L × L) := shift L + lower (rightAd L s * rightAd L s)

omit [FiniteDimensional ℂ L] in
theorem jac_apply (s : L) (x : L × L) : jac s x = (x.2,⁅⁅x.1,s⁆,s⁆) := by
  change (x.2, (0:L)) + (0, ⁅⁅x.1,s⁆,s⁆) = _
  simp only [Prod.mk_add_mk,add_zero,zero_add]

theorem jac_smooth {f : ℂ → L} {z : ℂ} (h : Smooth f z) :
    Smooth (fun w => jac (f w)) z := by
  have h₁ := h.linear (rightAd L)
  have h₂ := h₁.bilinear h₁ (LinearMap.mul ℂ (Module.End ℂ L))
  have h₃ : Smooth (fun _ : ℂ => shift L) z := fun _ => contDiffAt_const
  exact h₃.add (h₂.linear lower)

def step (s : Sec J) (a c : Hol J) (t : ℝ) (i : ι) (z : ℂ) : L × L :=
  solve (jac (s.val i z)) (a.val i z,c.val i z) t

theorem step_smooth (s : Sec J) (a c : Hol J) (t : ℝ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : Smooth (step s a c t i) z :=
  smooth_solve (jac_smooth (f := s.val i) (s.property.2.1 i z hz))
    (Smooth.prod (f := a.val i) (g := c.val i)
      (a.property.2.1 i z hz) (c.property.2.1 i z hz)) contDiffAt_const

theorem step_zero (s : Sec J) (a c : Hol J) (i : ι) (z : ℂ) :
    step s a c 0 i z = (a.val i z,c.val i z) := initial _ _

theorem step_off (s : Sec J) (a c : Hol J) (t : ℝ) (i : ι) (z : ℂ)
    (hz : z ∉ (j.e i).target) : step s a c t i z = 0 := by
  rw [step,a.property.1 i z hz,c.property.1 i z hz,Prod.mk_zero_zero]
  simp only [solve,map_zero]

theorem step_change (s : Sec J) (a c : Hol J) (t : ℝ) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    step s a c t i (j.e i x) =
      (j.jac i k x • J.g i k x (step s a c t k (j.e k x)).1,
       j.jac i k x • J.g i k x (step s a c t k (j.e k x)).2) := by
  let m := j.jac i k x • (J.g i k x).toLinearMap
  let g := m.prodMap m
  have he (v : L × L) : g (jac (s.val k (j.e k x)) v) =
      jac (s.val i (j.e i x)) (g v) := by
    rw [jac_apply,jac_apply,s.property.2.2 i k x hi hk,one_smul]
    simp only [m,g,LinearMap.prodMap_apply,LinearMap.smul_apply,LinearEquiv.coe_coe,
      J.bracket i k x hi hk,smul_lie]
  rw [step,a.property.2.2 i k x hi hk,c.property.2.2 i k x hi hk]
  exact (natural g he (a.val k (j.e k x),c.val k (j.e k x)) t).symm

theorem step_hol (s : Sec J) (a c : Hol J) (t : ℝ) (p : L × L →ₗ[ℂ] L)
    (h : ∀ (f : L →ₗ[ℂ] L) (y : L × L), p (f y.1,f y.2) = f (p y)) :
    (fun i z => p (step s a c t i z)) ∈ forms J id := by
  refine ⟨?_,?_,?_⟩
  · intro i z hz
    dsimp only
    rw [step_off s a c t i z hz,map_zero]
  · intro i z hz
    exact (step_smooth s a c t i z hz).linear p
  · intro i k x hi hk
    dsimp only
    rw [step_change s a c t i k x hi hk]
    exact h (j.jac i k x • (J.g i k x).toLinearMap) _

def position (s : Sec J) (a c : Hol J) (t : ℝ) : Hol J :=
  ⟨_,step_hol s a c t (LinearMap.fst ℂ L L) (fun _ _ => rfl)⟩

def speed (s : Sec J) (a c : Hol J) (t : ℝ) : Hol J :=
  ⟨_,step_hol s a c t (LinearMap.snd ℂ L L) (fun _ _ => rfl)⟩

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
