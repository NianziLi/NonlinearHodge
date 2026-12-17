import ComplexFiberBundle.Geometry.Energy.MarkedGaugeProduct
import ComplexFiberBundle.Geometry.Energy.GaugeEnergyCharts
import ComplexFiberBundle.Geometry.Energy.MarkedSemiharmonicEnergy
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace GaugeEnergy
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NzLean.VariationNonabelianHodgeStructure.JointLiftRotationCriterion

open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G}


variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The real lift is the first component of the complexified connection
on the real vector. This definition makes sense before computing energy. -/
def liftAt (C : HitchinConnection P D)
    (s : RightInverse (NonlinearHodge.PaperGeometry.ComplexConnections.projection
      (tangentProjection C))) (ξ : RealTangent j) : SemiharmonicTangent C :=
  (s.val (realVector (baseEquiv j ξ))).1

/-- Li–Sheng, Lemma 6.28. At a Hitchin representative with the marked
splitting of the joint moduli problem, the derivative of the restricted
finite-gauge invariant squared norm on the real tangent quotient of
L2678 has the stated value on the lift of every base class. -/
theorem energyFirstVariation (C : HitchinConnection P D)
    {U : Transport X G} (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (s : RightInverse (NonlinearHodge.PaperGeometry.ComplexConnections.projection
      (tangentProjection C))) (hs : MarkedSplitting B R s) :
    (RestrictionDerivative C (energyD C) ∧
      ∀ d, RestrictionDerivative C d → d = energyD C) ∧
    (∀ x : SemiharmonicTangent C, ∃ (W : FamilyOfPairs P ℝ) (w : semiharmonicTriples P),
      tangentClass C w = x ∧ projection W 0 = (centralSolution C).val ∧ Tangent W 1 w ∧
      Linearized P (curvePart w) (higgsFactor • w.val.2.1) w.val.2.2 ∧
      FirstVariation w (velocity w)) ∧
    (∀ (q : ℝ → Solution P) (W : FamilyOfPairs P ℝ),
      (∀ᶠ t in 𝓝 (0:ℝ), (q t).val = projection W t) →
      ∀ w, Tangent W 1 w →
        q 0 = centralSolution C ∧ HasDerivAt (fun t => energy P (q t))
          (energyD C (tangentClass C w)) 0) ∧
    ∀ ξ : RealTangent j,
      s.val (realVector (baseEquiv j ξ)) = realVector (liftAt C s ξ) ∧
      (∃ ν, IsomonodromicLift B ν (liftAt C s ξ) ∧ markedBaseMap B R hj hl ν = ξ) ∧
      ∀ (M : Partition j) (m : BeltramiRep j), classOf m = ξ →
        energyD C (liftAt C s ξ) = 2 * beltramiInner P M m ∧
        2 * beltramiInner P M m = 4 * (phiMu Q ξ (Quot.mk _ (reference (centralPair Q P)))).re := by
  refine ⟨⟨energyD_spec C,fun _ hd => (restriction_unique C).unique hd (energyD_spec C)⟩,
    all_jets C,solution_derivative C,?_⟩
  intro ξ
  obtain ⟨u,hu,hν,hm⟩ := markedSemiharmonicEnergy Q C B R hj hl s hs ξ
  have he : liftAt C s ξ = u := congrArg Prod.fst hu
  rw [he,energyD_eq]
  exact ⟨hu,hν,hm⟩

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end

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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
  [T2Space X] [CompactSpace X]

namespace ProductVariation

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Nonempty X]
    {Qw : W → Principal g j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}
    {c : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {F : Family E j} (M : Partition j)
    (K : ∀ w, E → Parametric.Point F (c w))

/-- Isomonodromic product coordinates of L2690. At (s,w) the flat
connection is the one at (0,w), and the harmonic reduction is taken
for the conformal structure determined by F(s). Outside the chart
the harmless extension of K need not lie over s. -/
def jointEnergy (z : E × W) : ℝ :=
  higgsNorm F (c z.2) M (K z.2 z.1)

/-- The tangent of the leaf through w in the marked product. -/
def leafLift (b : E ≃ₗ[ℝ] BaseTangent j) (ξ : RealTangent j) : E × W :=
  (b.symm (baseEquiv j ξ),0)

omit [T2Space X] [CompactSpace X] [Nonempty X] in
theorem leafLift_curve (b : E ≃ₗ[ℝ] BaseTangent j) (ξ : RealTangent j) (w : W) :
    HasDerivAt (fun t : ℝ => (t • b.symm (baseEquiv j ξ),w))
      (leafLift b ξ) 0 := by
  have h : HasDerivAt (fun t : ℝ => t • b.symm (baseEquiv j ξ))
      (b.symm (baseEquiv j ξ)) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (b.symm (baseEquiv j ξ))
  exact h.prodMk (hasDerivAt_const _ _)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The leaf differential exists before one uses the smoothness of
the total energy as a Kähler potential. It is independent of K and
of the partition. -/
theorem leaf_differential (w : W)
    (hk : ∀ᶠ s in 𝓝 (0:E), (K w s).x = s)
    (N : Partition j) :
    HasFDerivAt (fun s => jointEnergy M K (s,w))
      (fderiv ℝ (envelope F (c w) N) 0) 0 :=
  (physical_rate F (c w) N M (K w) hk).1

/-- Actual derivative of the norm along a line of fixed monodromy.
The proof uses pointwise existence of the harmonic reductions, with
no smoothness or differentiability of the total energy as an input. -/
theorem leaf_rate (w : W)
    (hk : ∀ᶠ s in 𝓝 (0:E), (K w s).x = s)
    (b : E ≃ₗ[ℝ] BaseTangent j)
    (hb : ∀ u : E, baseEquiv j (classOf (direction F u)) = b u)
    (ξ : RealTangent j) (N : Partition j) (m : BeltramiRep j) (hm : classOf m = ξ) :
    HasDerivAt (fun t : ℝ => jointEnergy M K (t • b.symm (baseEquiv j ξ),w))
      (2 * beltramiInner (Pw w) N m) 0 ∧
    2 * beltramiInner (Pw w) N m =
      4 * (phiMu (Qw w) ξ (Quot.mk _ (reference (centralPair (Qw w) (Pw w))))).re := by
  let v := b.symm (baseEquiv j ξ)
  have hv : classOf (direction F v) = ξ :=
    (baseEquiv j).injective ((hb v).trans (b.apply_symm_apply _))
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have he : HasFDerivAt (fun s => jointEnergy M K (s,w))
      (fderiv ℝ (envelope F (c w) M) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact leaf_differential M K w hk M
  have hr : HasDerivAt (fun t : ℝ => jointEnergy M K (t • v,w))
      (fderiv ℝ (envelope F (c w) M) 0 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) (l := fun s => jointEnergy M K (s,w))
      (l' := fderiv ℝ (envelope F (c w) M) 0) 0 he ht
  have hh := (principalVariation (Qw w) (c w) M N m).2
  rw [hm] at hh
  rw [envelope_rate,hv,← hh] at hr
  exact ⟨hr,hh⟩

/-- The total differential evaluated on the actual product
lift, for every Beltrami class and every representative. The total
energy need only be differentiable at the specified point. -/
theorem joint_first_variation (w : W)
    (hk : ∀ᶠ s in 𝓝 (0:E), (K w s).x = s)
    (b : E ≃ₗ[ℝ] BaseTangent j)
    (hb : ∀ u : E, baseEquiv j (classOf (direction F u)) = b u)
    (hd : DifferentiableAt ℝ (jointEnergy M K) (0,w))
    (ξ : RealTangent j) :
    let u := leafLift (W := W) b ξ
    HasDerivAt (fun t : ℝ => (t • b.symm (baseEquiv j ξ),w)) u 0 ∧
    ∀ (N : Partition j) (m : BeltramiRep j), classOf m = ξ →
      fderiv ℝ (jointEnergy M K) (0,w) u = 2 * beltramiInner (Pw w) N m ∧
      2 * beltramiInner (Pw w) N m =
        4 * (phiMu (Qw w) ξ (Quot.mk _ (reference (centralPair (Qw w) (Pw w))))).re := by
  refine ⟨leafLift_curve b ξ w,?_⟩
  intro N m hm
  let v := b.symm (baseEquiv j ξ)
  have hv : classOf (direction F v) = ξ :=
    (baseEquiv j).injective ((hb v).trans (b.apply_symm_apply _))
  have inc := (hasFDerivAt_id (𝕜 := ℝ) (0:E)).prodMk (hasFDerivAt_const (𝕜 := ℝ) w (0:E))
  have ht := hd.hasFDerivAt.comp (0:E) inc
  have eq : fderiv ℝ (jointEnergy M K) (0,w) (leafLift b ξ) =
      fderiv ℝ (envelope F (c w) M) 0 v :=
    DFunLike.congr_fun (ht.unique (leaf_differential M K w hk M)) v
  rw [eq,envelope_rate,hv]
  have hh := (principalVariation (Qw w) (c w) M N m).2
  rw [hm] at hh
  exact ⟨hh.symm,hh⟩

/-- A pointwise choice of a harmonic reduction is possible on the
realized set. Away from the chart use the central solution. -/
def choosePoint (s : E) (w : W) : Parametric.Point F (c w) := by
  classical
  exact if h : s ∈ locus F (c w) then h.choose else basePoint F (c w)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [T2Space X] [CompactSpace X] in
theorem choosePoint_covers (s : E) (w : W) (h : s ∈ locus F (c w)) :
    (choosePoint (F := F) (c := c) s w).x = s := by
  classical
  rw [choosePoint,dite_eq_left h]
  exact h.choose_spec

/-- The squared norm on the realized parameter space without a chosen
family. This uses only the pointwise nonlinear harmonic equations. -/
def canonicalEnergy (F : Family E j) (c : ∀ w, HitchinConnection (Pw w) (Dw w))
    (M : Partition j) (z : E × W) :=
  jointEnergy M (fun w s => choosePoint (F := F) (c := c) s w) z

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem canonical_value (s : E) (w : W) (N : Partition j) (p : Parametric.Point F (c w))
    (hp : p.x = s) :
    canonicalEnergy F c M (s,w) = higgsNorm F (c w) N p :=
  norm_independent F (c w) M N
    ((choosePoint_covers (F := F) (c := c) s w ⟨p,hp⟩).trans hp.symm)

theorem product_energy_differential (F : Family E j)
    (c : ∀ w, HitchinConnection (Pw w) (Dw w))
    (w : W) (hl : locus F (c w) ∈ 𝓝 (0:E))
    (b : E ≃ₗ[ℝ] BaseTangent j)
    (hb : ∀ u : E, baseEquiv j (classOf (direction F u)) = b u)
    (ξ : RealTangent j) :
    let en := canonicalEnergy F c M
    let u := leafLift (W := W) b ξ
    HasDerivAt (fun t : ℝ => (t • b.symm (baseEquiv j ξ),w)) u 0 ∧
    HasFDerivAt (fun s => en (s,w)) (fderiv ℝ (envelope F (c w) M) 0) 0 ∧
    (∀ s (p : Parametric.Point F (c w)), p.x = s →
      ∀ N, en (s,w) = higgsNorm F (c w) N p) ∧
    (∀ (N : Partition j) (m : BeltramiRep j), classOf m = ξ →
      HasDerivAt (fun t : ℝ => en (t • b.symm (baseEquiv j ξ),w))
        (2 * beltramiInner (Pw w) N m) 0 ∧
      2 * beltramiInner (Pw w) N m =
        4 * (phiMu (Qw w) ξ (Quot.mk _ (reference (centralPair (Qw w) (Pw w))))).re) ∧
    (DifferentiableAt ℝ en (0,w) →
      ∀ (N : Partition j) (m : BeltramiRep j), classOf m = ξ →
        fderiv ℝ en (0,w) u = 2 * beltramiInner (Pw w) N m ∧
        2 * beltramiInner (Pw w) N m =
          4 * (phiMu (Qw w) ξ (Quot.mk _ (reference (centralPair (Qw w) (Pw w))))).re) := by
  let R := fun w s => choosePoint (F := F) (c := c) s w
  have hr : ∀ᶠ s in 𝓝 (0:E), (R w s).x = s := by
    filter_upwards [hl] with s hs
    exact choosePoint_covers s w hs
  exact ⟨leafLift_curve b ξ w,leaf_differential M R w hr M,
    fun s p hp N => canonical_value M s w N p hp,leaf_rate M R w hr b hb ξ,fun hd =>
      (joint_first_variation M R w hr b hb hd ξ).2⟩

variable {Z Y' : Type*} [TopologicalSpace Z] [TopologicalSpace Y']
  {σ : Z ≃ₜ X} {Q' : Principal g (remarked j σ) Y'} {P' : HiggsData Q'.adjoint}
  [T2Space Z] [CompactSpace Z]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The same norm, read in a finite gauge class after any transported
change of marking, at any actual product point. -/
theorem jointEnergy_gauge (y : E × W) (x : GaugeEnergy.Solution P')
    {U : Over (Qw y.2) σ Q'} {S : GaugeEnergy.Config Q'}
    (h : PullsFields F (c y.2) (K y.2 y.1) U S P')
    (hx : GaugeEnergy.point P' S = x.val) :
    GaugeEnergy.energy P' x = jointEnergy M K y :=
  (solution_pull F (c y.2) M x (K y.2 y.1) h hx).trans
    (physical_extension F (c y.2) M M (K y.2 y.1)).symm

end ProductVariation
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
