import ComplexFiberBundle.Geometry.Energy.FixedMonodromyDirichlet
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

namespace Reduction
open Evolution
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
variable {R : HiggsData J}

namespace Harmonic
open MetricJet

/-- The relative gauge law with a possibly nonzero initial (0,1)
Chern coefficient. The shift by b−a accounts for the covariant initial
velocity ∂̄s+[a−b,s]. -/
theorem shifted_dbar {u : ℂ → L} {z : ℂ} (h : Evolution.Smooth u z)
    {a b d : L} {f g : ℝ → L} (hd : DbarAt u z d) (h₀ : f 0 = b)
    (h₁ : g 0 = d + ⁅a-b,u z⁆)
    (hf : ∀ t, Velocity f (g t) t) (hg : ∀ t, Velocity g ⁅⁅f t,u z⁆,u z⁆ t)
    (x : L) (r : ℝ) :
    let Q := evolve (doubled (u z)) r
    let y := evolve (ad ℂ L (u z)) r (f r)
    DbarAt (fun w => evolve (doubled (u w)) r x) z
      (⁅y+y-a,Q x⁆ - Q ⁅b+b-a,x⁆) := by
  obtain ⟨v,hv,hv'⟩ := solution_dbar_at (f := fun w => doubled (u w))
    (g := doubled d) (h.linear (doubleLinear L))
    (fun l => hd (l.comp (doubleLinear L))) x
  let Q := evolve (doubled (u z))
  let V := fun t => acted (u z) f t + (b-a)
  let Z := fun t => ⁅V t,Q t x⁆ - Q t ⁅b+b-a,x⁆
  have hc (t : ℝ) : Velocity V (doubled (u z) (V t) + (d+d)) t := by
    refine ((acted_derivative hf hg t).add (Velocity.const (b-a) t)).eq ?_
    rw [h₁,show ⁅a-b,u z⁆ = ⁅u z,b-a⁆ by
      rw [← lie_skew (a-b) (u z),← lie_neg,neg_sub]]
    dsimp only [V]
    rw [map_add,doubled_apply (u z) (b-a)]
    abel
  have he : v = Z := by
    apply unique_inhomogeneous (A := doubled (u z))
      (b := fun t => ⁅d + d,Q t x⁆)
    · have hV : V 0 = b+b-a := by
        simp only [V,acted,evolve_zero,h₀]
        abel
      simp only [hv,Z,Q,hV,evolve_zero,sub_self]
    · intro t
      rw [add_lie]
      exact (hv' t).2
    · intro t
      have hQ (y : L) : Velocity (fun r => Q r y) (doubled (u z) (Q t y)) t := velocity _ _ _
      exact (((hc t).lie (hQ x)).sub (hQ ⁅b+b-a,x⁆)).eq
        (by rw [map_sub,doubled_lie,add_lie]; abel)
  have hZ : DbarAt (fun w => evolve (doubled (u w)) r x) z (Z r) := he ▸ (hv' r).1
  have hV : V r = evolve (ad ℂ L (u z)) r (f r) + evolve (ad ℂ L (u z)) r (f r) - a := by
    simp only [V,acted,h₀]
    abel
  dsimp only [Z] at hZ
  rw [hV] at hZ
  exact hZ

variable {S : HiggsData J}

theorem composition (P R S : HiggsData J) (i : ι) (z : ℂ) (x : L) :
    changeOp R S i z (changeOp P R i z x) = changeOp P S i z x := by
  rw [change_apply,change_apply,change_apply,dag_square]

theorem corrected [IsKilling ℂ L] {fr fs : Hol J}
    (hr : SymmetricPart P R fr) (hs : SymmetricPart P S fs)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {b : L} (h : ∀ x,
      DbarAt (fun w => changeOp R S i w x) z
        (⁅b+b-adjointPart P i z,changeOp R S i z x⁆ -
        changeOp R S i z ⁅R.dag i z (fr.val i z) + R.dag i z (fr.val i z) -
          adjointPart P i z,x⁆)) :
    b = S.dag i z (fs.val i z) := by
  let a := adjointPart P i z
  let p := R.dag i z (fr.val i z)
  let g := S.dag i z (fs.val i z)
  let Q := changeOp R S i z
  let D := (bracketLin L (b+b-a)).comp Q - Q.comp (bracketLin L (p+p-a))
  have he (x : L) :
      DbarAt (fun w => changeOp P S i w x) z
        (⁅b+b-a,changeOp P S i z x⁆ - changeOp P S i z ⁅a,x⁆) := by
    have hx := dbar_apply (f := changeOp R S i) (g := D)
      (y := fun w => changeOp P R i w x) h (hr i z hz x)
    change DbarAt _ _ (changeOp R S i z (⁅p+p-a,changeOp P R i z x⁆ -
      changeOp P R i z ⁅a,x⁆) + (⁅b+b-a,changeOp R S i z (changeOp P R i z x)⁆ -
        changeOp R S i z ⁅p+p-a,changeOp P R i z x⁆)) at hx
    simp only [map_sub,composition] at hx
    convert hx using 1
    abel
  have hh : b+b-a = g+g-a := by
    apply MetricJet.rightAd_injective
    apply LinearMap.ext
    intro y
    let x := P.dag i z (S.dag i z y)
    have hx : changeOp P S i z x = y := by simp only [x,change_apply,dag_square]
    have hh := sub_left_inj.mp (dbarUnique P (he x) (hs i z hz x))
    rw [hx] at hh
    change ⁅y,b+b-a⁆ = ⁅y,g+g-a⁆
    rw [← lie_skew y,← lie_skew y,hh]
  have ht := sub_left_inj.mp hh
  rw [← two_smul ℂ,← two_smul ℂ] at ht
  exact (smul_right_injective L (show (2:ℂ) ≠ 0 by norm_num)) ht

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
