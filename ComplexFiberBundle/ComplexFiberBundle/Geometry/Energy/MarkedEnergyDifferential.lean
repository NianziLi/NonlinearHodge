import ComplexFiberBundle.Geometry.Energy.FlatEnergyCovector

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

open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G} {C : HitchinConnection P D}

section Coordinates
variable {U : Transport X G} (B : Frames V A U (ofHitchin C))
  (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)

/-- A character velocity and a connection deformation are compared by
evaluating every marked polygonal loop modulo one common frame change. -/
def Reads (τ : R.ProductTangent) (u : BaseTangent j × FlatQuotient P) : Prop :=
  u.1 = baseEquiv j (markedBaseMap B R hj hl τ.1) ∧
  ∃ a : AdForm V A U, holonomyDifferential a = (R.read τ).2 ∧
    (exactForms P).mkQ (B.oneForm a) = u.2

theorem reads_unique [ConnectedSpace X] {τ : R.ProductTangent}
    {u v : BaseTangent j × FlatQuotient P}
    (hu : Reads B R hj hl τ u) (hv : Reads B R hj hl τ v) : u = v := by
  obtain ⟨h₁,a,ha,ea⟩ := hu
  obtain ⟨h₂,b,hb,eb⟩ := hv
  exact Prod.ext (h₁.trans h₂.symm)
    (ea.symm.trans ((B.gauge_change a b (flatClass_eq_of_holonomy (ha.trans hb.symm))).trans eb))

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem trivial_holonomy (U : Transport X G) :
    holonomyDifferential (zeroForm V A U) = 0 := by
  have hw {x y : X} (c : MarkedWalk A x y) : walkRate (zeroForm V A U) c = 0 := by
    induction c with
    | stay => rfl
    | edge => simp [walkRate,increment,zeroForm]
    | cat _ _ hc hd => rw [walkRate,hc,hd,map_zero,add_zero]
  unfold holonomyDifferential
  rw [show (fun c : MarkedWalk A p p => walkRate (zeroForm V A U) c) = 0 from funext hw,
    map_zero]

theorem reads_horizontal [ConnectedSpace X] (ν : TeichTangent R.surface) :
    Reads B R hj hl (R.lift ν) (baseEquiv j (markedBaseMap B R hj hl ν),0) := by
  have hz : holonomyDifferential (zeroForm V A U) = 0 := trivial_holonomy _
  obtain ⟨s,hs⟩ := primitive_of_stationary _ hz
  refine ⟨rfl,zeroForm V A U,?_,?_⟩
  · rw [R.lift_coordinates]
    exact hz
  · rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨B.toSection s,B.primitive _ s hs⟩

end Coordinates

section Solutions

variable {F : ℝ → Transport X G}
    (B : Frames V A (F 0) (ofHitchin C)) (W : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (H : MetricJet.Germ P)

theorem reads_solution (hc : W.HitchinThrough R)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B) :
    Reads B R hj hl (jointProjection W hc)
      (baseEquiv j (classOf (markedBeltrami B R hj hl (baseRate W hc))),
       (exactForms P).mkQ (B.oneForm W.aTr)) := by
  refine ⟨?_,W.aTr,?_,rfl⟩
  · exact congrArg (baseEquiv j) (markedBaseMap_tangent B R hj hl (baseRate W hc)).symm
  · rw [holonomyDifferential_curve W.regular W.aTr W.firstCoeff_eq]
    rfl

variable [T2Space X] [CompactSpace X] [IsSemisimple ℂ L]

/-- Derivative of the actual marked energy for arbitrary character motion.
The metric velocity contributes the divergence of a global form, even
when the connection velocity is not exact. -/
theorem solution_differential (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B) (M : Partition j) :
    HasDerivAt (energy B W M)
      (productDifferential C M (baseEquiv j (classOf
          (markedBeltrami B R hj hl (baseRate W hc))), (exactForms P).mkQ (B.oneForm W.aTr))) 0 := by
  let m := markedBeltrami B R hj hl (baseRate W hc)
  let a := B.oneForm W.aTr
  let r := traceSection P H.speed
  let f := fun i z => baseArea P (baseForm m) i z + flatArea P a i z
  have hf (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ContinuousAt (f i) z :=
    (baseArea_cont P _ _ _ hz).add (flatArea_cont P _ _ _ hz)
  have hg (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ContinuousAt (fun w => -8 * r.divergence i w) z :=
    continuousAt_const.mul (r.divergence_cont i z hz)
  have he : M.integral (fun i z => f i z + -8 * r.divergence i z) = M.integral f := by
    rw [M.integral_add' f (fun i z => -8 * r.divergence i z) hf hg,
      M.integral_scale,M.stokes,mul_zero,add_zero]
  rw [productDifferential_form]
  change HasDerivAt _ (M.integral f) 0
  rw [← he]
  apply M.germDeriv (area_smooth B W hc)
  intro i z hz
  apply (area_deriv B W H hc h hj hl i z hz).congr_deriv
  have hs := H.speed_chern hz
  unfold ChernAt at hs
  simp only [H.hermitian_speed i,dag_square] at hs
  unfold r
  rw [trace_divergence C _ i z hz _ hs]
  change (-2 * I * (kill (P.H.a i z) (P.H.a i z) * m.v i z)).re +
      8 * (kill (higgsPart P i z)
        (a.1.val i z + P.dag i z (a.2.val i z) - H.symBar i z)).re =
    ((-2 * I * (kill (P.H.a i z) (P.H.a i z) * m.v i z)).re +
      flatArea P a i z) + _
  simp only [flatArea,kill,map_sub,sub_re]
  ring

theorem derivative_on_reading [ConnectedSpace X] (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B) (M N : Partition j)
    (u : BaseTangent j × FlatQuotient P) (hr : Reads B R hj hl (jointProjection W hc) u) :
    HasDerivAt (energy B W M) (productDifferential C N u) 0 := by
  rw [reads_unique B R hj hl hr (reads_solution B W hc hj hl),productDifferential_independent C N M]
  exact solution_differential B W H hc h hj hl M

end Solutions

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
