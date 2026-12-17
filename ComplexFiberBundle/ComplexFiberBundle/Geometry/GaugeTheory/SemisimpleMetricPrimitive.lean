import ComplexFiberBundle.Geometry.GaugeTheory.AdjointMetricVelocity
import Mathlib.Algebra.Lie.CartanCriterion

noncomputable section
open Complex LieAlgebra
open scoped ContDiff ComplexConjugate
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
namespace ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
set_option maxHeartbeats 2400000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J}



namespace MetricJet

open Filter
open scoped Manifold Topology
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {F : ℝ → Transport X G} {K : CompactForm V G} {C : CentralConnection P}
  (B : Frames V A (F 0) C) (W : HiggsCurve V A F)
  {R : ReducedSurface V A (F 0) K} (T : JointTriple R)
  (Y : AutomorphismField V A (F 0))

variable (H : Germ P)

/-- Equality to first order, tested against scalar covectors. -/
def SameJet (f g : ℝ → L) : Prop :=
  f 0 = g 0 ∧ ∀ l : L →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (f t) - l (g t)) 0 0

theorem SameJet.rates {f g : ℝ → L} {u v : L}
    (h : SameJet f g) (hf : Rate f u) (hg : Rate g v) : u = v := by
  let b := Module.finBasis ℂ L
  apply b.repr.injective
  ext k
  exact sub_eq_zero.mp (((hf (b.coord k)).sub (hg (b.coord k))).unique (h.2 _))

/-- Only comparison of tensor components and of the uncombined
curves of the Chern connection and adjoint involution. The germ
represents the actual pulled-back fields to first order. -/
def Matched (w : semiharmonicTriples P) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    let k := B.chart i
    let x := B.coord i z
    let d := fderiv ℝ (B.coord i) z
    let E := B.e i z
    let g := P.dag i z
    (∀ v, (W.surface 0).value k x (d v) = d (I * v)) ∧
    (∀ v, (T.fields k x).nu (d v) = d ((curvePart w).v i z * starRingEnd ℂ v)) ∧
    (∀ v, E ((T.fields k x).beta (d v)) = starRingEnd ℂ v • w.val.2.1.val i z) ∧
    (∀ v, E ((T.fields k x).psi (d v)) = v • w.val.2.2.val i z) ∧
    (∀ v, E ((W.phi 0).coeff k x (d v)) = v • P.H.a i z) ∧
    (∀ u, SameJet (fun t => H.Q t i z (g (E u)))
      (fun t => E (W.dagger t k x u + t • W.daggerOrbit Y k x u))) ∧
    (∀ v, SameJet (fun t => starRingEnd ℂ v • H.b t i z + v • H.a t i z)
      (fun t => E ((W.chern t).coeff k x (d v) + t • W.chernOrbit Y k x (d v) -
        (W.chern 0).coeff k x (d v))))

private theorem corrected {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → U} {x : U} (hf : HasDerivAt f x 0) (y : U) :
    HasDerivAt (fun t => f t + t • y) (x + y) 0 := by
  have dy : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const y
  exact hf.add dy

omit [FiniteDimensional ℂ L] in
private theorem framed {f : ℝ → V} {x : V} (hf : HasDerivAt f x 0) (E : V ≃ₗ[ℂ] L) :
    Rate (fun t => E (f t)) (E x) := by
  intro l
  exact (row E l).hasFDerivAt.comp_hasDerivAt 0 hf

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem evaluate {f : ℝ → (ℂ →L[ℝ] V)} (hf : DifferentiableAt ℝ f 0) (v : ℂ) :
    HasDerivAt (fun t => f t v) (deriv f 0 v) 0 := by
  simpa using hf.hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) v)

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem evaluateAdj {f : ℝ → (V →L[ℝ] V)} (hf : DifferentiableAt ℝ f 0) (u : V) :
    HasDerivAt (fun t => f t u) (deriv f 0 u) 0 := by
  simpa using hf.hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) u)

omit [FiniteDimensional ℂ L] in
private theorem scale {f : ℝ → L} {x : L} (h : Rate f x) (v : ℂ) :
    Rate (fun t => v • f t) (v • x) := h.linear (v • LinearMap.id)

omit [FiniteDimensional ℂ L] in
private theorem symmetrize (g : L ≃ₛₗ[starRingEnd ℂ] L) (hg : ∀ x, g (g x) = x)
    (v : ℂ) (a b : L) :
    starRingEnd ℂ v • b + v • a + g (starRingEnd ℂ v • b + v • a) =
      starRingEnd ℂ v • g (g (b + g a)) + v • g (b + g a) := by
  rw [hg,map_add,map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply,map_add,hg]
  simp only [smul_add]
  abel

variable [IsSemisimple ℂ L]

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem Matched.coordinates {w : semiharmonicTriples P} (h : Matched B W T Y H w) :
    Coordinates B W T Y w H.speed := by
  intro i z hz
  obtain ⟨hJ,hν,hβ,hψ,hφ,hg,ha⟩ := h i z hz
  let k := B.chart i
  let x := B.coord i z
  let d := fderiv ℝ (B.coord i) z
  have h₀ (u : V) : B.e i z (W.dagger 0 k x u) = P.dag i z (B.e i z u) := by
    have e := (hg u).1
    simp only [(H.center i z hz).1,one_apply_eq_self,zero_smul,add_zero] at e
    exact e.symm
  obtain ⟨hq,hd,he⟩ := H.rates i z hz
  refine ⟨hJ,hν,hβ,hψ,hφ,h₀,?_,P.dag i z (H.symBar i z),H.speed_chern hz,?_⟩
  · intro u
    have e := (hg u).rates (eval_rate hq _) (framed
      (corrected (evaluateAdj (W.dagger_diff k x) u) (W.daggerOrbit Y k x u)) (B.e i z))
    rw [H.commutator hz] at e
    exact e.symm
  · intro v
    have e := (ha v).rates ((scale he _).add (scale hd _)) (framed
      ((corrected (evaluate (W.chern_diff k x) (d v)) (W.chernOrbit Y k x (d v))).sub_const
        ((W.chern 0).coeff k x (d v))) (B.e i z))
    unfold HiggsCurve.metricPart
    dsimp only
    rw [map_add,h₀,← e]
    exact symmetrize (P.dag i z) (dag_square P i z) v _ _

/-- For a semisimple structure group the Hermitian speed and both
first-order metric identities follow from a compatible family. -/
theorem ofMatchedFamily [ConnectedSpace G] [ConnectedSpace X]
    [T2Space X] [CompactSpace X] (hc : W.HitchinThrough R)
    (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ))
    (hreg : ∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (hf : ∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0))
    (ht : R.Semiharmonic T.fields) (he : R.orbit T = R.centerCurve.jointClass W.components)
    (w : semiharmonicTriples P) (hy : W.Moves Y T.fields W.components)
    (hm : Matched B W T Y H w) :
    ∃ ζ : Sec J, Hermitian P ζ ∧ HiggsPrimitive w ζ :=
  markedHermitianPrimitive B W T Y hc U hu hreg hf ht he w H.speed H.hermitian_speed
    hy (Matched.coordinates B W T Y H hm)

end MetricJet
end ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
end