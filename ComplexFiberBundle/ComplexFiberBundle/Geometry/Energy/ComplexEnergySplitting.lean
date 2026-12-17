import ComplexFiberBundle.Geometry.Energy.EnergyHarmonicShift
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
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]


open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy
variable {p : X} {κ : Type*} {N : ParallelCover X p κ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace Z G] [LieGroup 𝓘(ℂ,Z) ∞ G]
  {K : CompactForm Z G} [ConnectedSpace X]

/-- A horizontal curve of a marked product chart, at a point of the
fixed fiber represented by S. Only germs modulo compact gauge enter.
The central holomorphic principal frames may vary with the point. -/
def HorizontalGerm (N : ParallelCover X p κ) (K : CompactForm Z G)
    (S : CurveSolution Q) (ξ : RealTangent j) (f : ℝ → ℝ) : Prop :=
  ∃ (Q' : Principal g₀ j Y) (P' : HiggsData Q'.adjoint) (D' : PrincipalJet Q'.adjoint)
    (c : HitchinConnection P' D') (U : Transport X G)
    (b : Frames Z N U (ofHitchin c)) (R : ReducedSurface Z N U K)
    (s : RightInverse (NonlinearHodge.PaperGeometry.ComplexConnections.projection
      (tangentProjection c))) (q : ℝ → Solution P') (W : FamilyOfPairs P' ℝ)
    (w : semiharmonicTriples P'),
    Reframes (reference (centralPair Q' P')) S ∧
    CenterCompatible b R ∧ InverseChartsSmooth b ∧ MarkedSplitting b R s ∧
    (∀ᶠ t in 𝓝 0, (q t).val = GaugeEnergy.projection W t) ∧
    Tangent W 1 w ∧ tangentClass c w = liftAt c s ξ ∧
    f =ᶠ[𝓝 0] fun t => GaugeEnergy.energy P' (q t)

theorem horizontal_derivative {S : CurveSolution Q} {ξ : RealTangent j} {f : ℝ → ℝ}
    (h : HorizontalGerm N K S ξ f) :
    HasDerivAt f (4 * (phiMu Q ξ (Quot.mk _ S)).re) 0 := by
  obtain ⟨Q',P',D',c,U,b,R,s,q,W,w,hf,hj,hl,hs,hq,hw,he,hg⟩ := h
  have d := ((energyFirstVariation c b R hj hl s hs).2.2.1 q W hq w hw).2
  have e : phiMu Q' ξ (Quot.mk _ (reference (centralPair Q' P'))) = phiMu Q ξ (Quot.mk _ S) :=
    congrArg (quarterIntegral ξ) (frameIndependent _ _ hf)
  rw [he,slope_at b R hj hl s hs,realSlope_eq,e] at d
  exact d.congr_of_eventuallyEq hg

variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem horizontal_rate {E : M × W → ℝ} {s μ : M} {x : W} {S : CurveSolution Q}
    {ξ : RealTangent j} (hE : DifferentiableAt ℝ E (s,x))
    (h : HorizontalGerm N K S ξ (fun t => E (s + t • μ,x))) :
    energyRate E s μ x = 4 * (phiMu Q ξ (Quot.mk _ S)).re := by
  have hd : HasDerivAt (fun t : ℝ => (s + t • μ,x)) (μ,0) 0 := by
    have hm : HasDerivAt (fun t : ℝ => s + t • μ) μ 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const μ).const_add s
    exact hm.prodMk (hasDerivAt_const 0 x)
  have h0 : (s + (0:ℝ) • μ,x) = (s,x) := by simp
  have hh := hE.hasFDerivAt
  rw [← h0] at hh
  have he := hh.comp_hasDerivAt 0 hd
  rw [h0] at he
  exact he.unique (horizontal_derivative h)

end Connection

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
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]


open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy
variable {p : X} {κ : Type*} {N : ParallelCover X p κ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace Z G] [LieGroup 𝓘(ℂ,Z) ∞ G]
  {K : CompactForm Z G} [ConnectedSpace X]
variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : M × W → ℝ} {s μ : M} {i : M →L[ℝ] M} {a : W → W →L[ℝ] W}
  {b : BaseTangent j}


/-- Local data of two horizontal coordinate directions and all vertical
coordinates in a flat product chart. The two families of horizontal curves
need only be given pointwise, without a smooth gauge relating the centers. -/
def ProductGerms (N : ParallelCover X p κ) (K : CompactForm Z G)
    (E : M × W → ℝ) (s μ : M) (i : M →L[ℝ] M)
    (r : Variation (centralPair Q P) W) (b : BaseTangent j) : Prop :=
  ∀ᶠ v in 𝓝 (0:W),
    HorizontalGerm N K (r.S v) ((baseEquiv j).symm b) (fun t => E (s + t • μ,v)) ∧
    HorizontalGerm N K (r.S v) ((baseEquiv j).symm (I • b)) (fun t => E (s + t • (i μ),v))

theorem rates (r : Variation (centralPair Q P) W)
    (hE : ContDiffAt ℝ 2 E (s,0)) (hn : ProductGerms N K E s μ i r b) :
    let φ := fun v => phiMu Q ((baseEquiv j).symm b) (r.point v)
    energyRate E s μ =ᶠ[𝓝 (0:W)] (fun v => 4 * (φ v).re) ∧
    energyRate E s (i μ) =ᶠ[𝓝 (0:W)] (fun v => -4 * (φ v).im) := by
  have hd : ∀ᶠ v in 𝓝 (0:W), DifferentiableAt ℝ E (s,v) := by
    have ht : Tendsto (fun v : W => (s,v)) (𝓝 0) (𝓝 (s,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually (hE.eventually (by simp))).mono fun _ h => h.differentiableAt (by norm_num)
  constructor
  · filter_upwards [hd,hn] with v hv h
    exact horizontal_rate hv h.1
  · filter_upwards [hd,hn] with v hv h
    rw [horizontal_rate hv h.2]
    have e : (baseEquiv j).symm (I • b) = rotateBase ((baseEquiv j).symm b) := by
      simp [rotateBase]
    rw [e,phi_rotate]
    change 4 * (I * phiMu Q ((baseEquiv j).symm b) (r.point v)).re = _
    simp

omit [FiniteDimensional ℂ L] in
theorem quarter_rate (r : Variation (centralPair Q P) W)
    (ξ : RealTangent j) (v : W) :
    fderiv ℝ (fun z => phiMu Q ξ (r.point z)) 0 v =
      omegaB (centralPair Q P) (thetaClass (centralPair Q P) ξ) (r.tangent v) := by
  rw [(r.hasFDeriv ξ).fderiv,r.covector_eq,(hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ _).1]

end Connection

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
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]


open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy
variable {p : X} {κ : Type*} {N : ParallelCover X p κ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace Z G] [LieGroup 𝓘(ℂ,Z) ∞ G]
  {K : CompactForm Z G} [ConnectedSpace X]
variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : M × W → ℝ} {s μ : M} {i : M →L[ℝ] M} {a : W → W →L[ℝ] W}
  {b : BaseTangent j}


theorem product_mixed (r : Variation (centralPair Q P) W)
    (T : W ≃ₗ[ℝ] V P) (hT : ∀ v, r.tangent v = toClass P (T v))
    (hA : ∀ v, T (a 0 v) = A P (T v))
    (hE : ContDiffAt ℝ 2 E (s,0)) (ha : DifferentiableAt ℝ a 0)
    (hn : ProductGerms N K E s μ i r b) (v : W) :
    energyLeviTwoForm E i a (s,0) (μ,0) (0,a 0 v) = mixedLevi P b (A P (T v)) := by
  have sq (x : W) : a 0 (a 0 x) = -x := by
    apply T.injective
    rw [hA,hA,A_sq,map_neg]
  let ξ := (baseEquiv j).symm b
  obtain ⟨hr,hi⟩ := rates r hE hn
  have dre : HasFDerivAt (energyRate E s μ) ((4:ℝ) • reCLM.comp (r.covector ξ)) 0 :=
    ((reCLM.hasFDerivAt.comp 0 (r.hasFDeriv ξ)).const_smul (4:ℝ)).congr_of_eventuallyEq hr
  have dim : HasFDerivAt (energyRate E s (i μ)) ((-4:ℝ) • imCLM.comp (r.covector ξ)) 0 :=
    ((imCLM.hasFDerivAt.comp 0 (r.hasFDeriv ξ)).const_smul (-4:ℝ)).congr_of_eventuallyEq hi
  have d (w : W) : mixedDifferential ξ (centralPair Q P) (toClass P (T w)) =
      (2:ℂ) * r.covector ξ w := by
    have h : r.covector ξ w =
        omegaB (centralPair Q P) (thetaClass (centralPair Q P) ξ) (r.tangent w) :=
      (congrArg (fun f : W →L[ℝ] ℂ => f w) (r.hasFDeriv ξ).fderiv.symm).trans (quarter_rate r ξ w)
    rw [h,hT w]
    rfl
  rw [energyLeviTwoForm_apply E i a _ _ _ _ hE ha,
    productLeviForm_mixed E i.toLinearMap a s μ 0 (a 0 v) hE ha]
  refine (mixedLeviForm_eq_energyRates E i.toLinearMap (a 0).toLinearMap s μ 0 v hE sq).trans ?_
  change (fderiv ℝ (energyRate E s μ) 0 v + fderiv ℝ (energyRate E s (i μ)) 0 (a 0 v)) / 2 = _
  rw [dre.fderiv,dim.fderiv]
  unfold mixedLevi
  dsimp only
  rw [A_sq,← hA,← map_neg T,d,d]
  change (4 * (r.covector ξ v).re + -4 * (r.covector ξ (a 0 v)).im) / 2 =
    -(2 * r.covector ξ (a 0 v)).im - (2 * r.covector ξ (-v)).re
  simp only [map_neg,mul_re,mul_im,Complex.re_ofNat,Complex.im_ofNat,neg_re,neg_im]
  ring

theorem product_pairing (r : Variation (centralPair Q P) W)
    (T : W ≃ₗ[ℝ] V P) (hT : ∀ v, r.tangent v = toClass P (T v))
    (hA : ∀ v, T (a 0 v) = A P (T v))
    (hE : ContDiffAt ℝ 2 E (s,0)) (ha : DifferentiableAt ℝ a 0)
    (hn : ProductGerms N K E s μ i r b)
    (hv : ∀ u v, energyLeviTwoForm E i a (s,0) (0,u) (0,v) = omegaA P (T u) (T v))
    (u v : W) :
    energyLeviTwoForm E i a (s,0) (μ,u) (0,v) = againstVertical P (b,T u) (T v) := by
  have he : a 0 (-(a 0 v)) = v := by
    apply T.injective
    rw [hA,map_neg,hA,map_neg,A_sq,neg_neg]
  have hm := product_mixed r T hT hA hE ha hn (-a 0 v)
  rw [he,← hA,he] at hm
  have hp : (μ,u) = (μ,0) + (0,u) := by simp
  rw [hp,map_add,add_apply,hm,hv]
  rfl

end Connection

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
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]


open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
variable {c : HitchinConnection P D}
  (e : V P ≃ₗ[ℂ] LinearMap.ker (tangentProjection c))
  (s : RightInverse (NonlinearHodge.PaperGeometry.ComplexConnections.projection
    (tangentProjection c)))

def inc : V P →ₗ[ℂ] SemiharmonicTangent c :=
  (LinearMap.ker (tangentProjection c)).subtype.comp e.toLinearMap

def insertVertical (z : SplitComplexification (V P)) :
    SplitComplexification (SemiharmonicTangent c) :=
  ((e z.1).val, toConj (e (ofConj z.2)).val)

/-- C is B-antilinear, so its complexification exchanges the slots. -/
def complexC (P : HiggsData Q.adjoint) (z : SplitComplexification (V P)) :
    SplitComplexification (V P) := (C P (ofConj z.2), toConj (C P z.1))

def theta10 (P : HiggsData Q.adjoint) (H : ∀ ξ, HasHarmonicTheta P ξ)
    (b : BaseTangent j) : SplitComplexification (V P) :=
  (thetaOperator P H b,0)

def realLift (b : BaseTangent j) : SemiharmonicTangent c :=
  (s.val (realVector b)).1

def holomorphicPart (q : BaseTangent j → SemiharmonicTangent c) (b : BaseTangent j) :
    SplitComplexification (SemiharmonicTangent c) :=
  (2:ℂ)⁻¹ • (realVector (q b) - I • realVector (q (I • b)))

def Orthogonal (q : BaseTangent j → SemiharmonicTangent c) : Prop :=
  ∀ b, tangentProjection c (q b) = b ∧
    ∃ v, q b = realLift s b + inc e v ∧
      ∀ w, againstVertical P (b,v) w = 0

def horizontal (H : ∀ ξ, HasHarmonicTheta P ξ) (b : BaseTangent j) :
    SemiharmonicTangent c :=
  realLift s b - inc e (shift P H b)

theorem unique_horizontal (H : ∀ ξ, HasHarmonicTheta P ξ)
    (q : BaseTangent j → SemiharmonicTangent c) :
    Orthogonal e s q ↔ q = horizontal e s H := by
  constructor
  · intro h
    funext b
    obtain ⟨_,v,hv,hw⟩ := h b
    have he : -v = shift P H b := (lift_unique c H b (-v)).mp (by rwa [neg_neg])
    rw [horizontal,← he,map_neg (inc e),sub_neg_eq_add]
    exact hv
  · rintro rfl b
    constructor
    · rw [horizontal,map_sub,show tangentProjection c (inc e (shift P H b)) = 0 from
        (e (shift P H b)).property,sub_zero]
      exact congrArg Prod.fst (s.property (realVector b))
    · refine ⟨-shift P H b,?_,(lift_unique c H b _).mpr rfl⟩
      rw [horizontal,map_neg (inc e),sub_eq_add_neg]


private theorem difference {E : Type*} [AddCommGroup E] [Module ℂ E] (x y u v : E) :
    (2:ℂ)⁻¹ • (realVector x - I • realVector y) -
      (2:ℂ)⁻¹ • (realVector (x-u) - I • realVector (y-v)) =
      (2:ℂ)⁻¹ • (realVector u - I • realVector v) := by
  have sub (a b : E) : realVector (a-b) = realVector a - realVector b := rfl
  rw [← smul_sub,sub,sub,smul_sub I (realVector y)]
  congr 1
  abel

private theorem paired {E : Type*} [AddCommGroup E] [Module ℂ E] (x y : E) :
    (2:ℂ)⁻¹ • (realVector ((x-y)+(x-y)) -
      I • realVector ((I • x + I • y) + (I • x + I • y))) =
      (2:ℂ) • ((x,(0 : Conj E)) - (0,toConj y)) := by
  have sub (a b : E) : realVector (a-b) = realVector a - realVector b := rfl
  have add (a b : E) : realVector (a+b) = realVector a + realVector b := rfl
  rw [add,sub,add,add,← vector10 x,← vector01 y,two_smul,← smul_sub,← smul_add]
  rw [smul_add I,smul_add I]
  congr 1
  abel

private theorem shift_pair (H : ∀ ξ, HasHarmonicTheta P ξ) (b : BaseTangent j) :
    holomorphicPart (c := c) (fun v => inc e (shift P H v)) b =
      (2:ℂ) • insertVertical e (theta10 P H b - complexC P (theta10 P H b)) := by
  let u := thetaOperator P H b
  let x := inc e u
  let y := inc e (C P u)
  have he : inc e (shift P H b) = (x-y)+(x-y) := by
    rw [shift_apply,two_smul,map_add (inc e),map_sub (inc e)]
  have hi : inc e (shift P H (I • b)) = (I • x + I • y) + (I • x + I • y) := by
    rw [shift_apply,two_smul,map_add (inc e),map_smul (thetaOperator P H),← B_apply,
      CB,sub_neg_eq_add, ← BC P (thetaOperator P H b),B_apply,B_apply,map_add (inc e),
      map_smul (inc e),map_smul (inc e)]
  have hC : insertVertical e (theta10 P H b - complexC P (theta10 P H b)) =
      (x,0) - (0,toConj y) := by
    change (inc e (u - C P 0),toConj (inc e (0 - C P u))) = _
    rw [map_zero,sub_zero,zero_sub,map_neg (inc e)]
    exact Prod.ext (sub_zero _).symm (zero_sub _).symm
  rw [holomorphicPart,he,hi,hC]
  exact paired x y

theorem split_difference (H : ∀ ξ, HasHarmonicTheta P ξ)
    (q : BaseTangent j → SemiharmonicTangent c) (hq : Orthogonal e s q)
    (hr : ∀ b, s.val (realVector b) = realVector (realLift s b)) (b : BaseTangent j) :
    s.val (b,0) - holomorphicPart q b =
      (2:ℂ) • insertVertical e (theta10 P H b - complexC P (theta10 P H b)) := by
  rw [(unique_horizontal e s H q).mp hq,← shift_pair e H b,← vector10 b,
    map_smul,map_sub,map_smul,hr,hr]
  exact difference _ _ _ _

end Connection

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
