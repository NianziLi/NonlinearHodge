import ComplexFiberBundle.Geometry.HodgeVariation.HitchinChernFrameTransfer

/-!
The Hermitian primitive in semiharmonic coordinates with moving reduction.

We do not impose the linearized Hitchin curvature equation on the
reduction velocity s. Metric compatibility gives the two terms
([q*,s], ∂_A s) that distinguish the measured derivative from the
fixed-reduction derivative. If the former is d_D u, the section
ζ=(u+u*−s)/2 is Hermitian. Set η=(u−u*+s)/2. The compact-curve
Green formula applies to η without any assumption of skew symmetry.
-/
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


private def half : ℂ := (2:ℂ)⁻¹

private theorem half_star : starRingEnd ℂ half = half := by
  simp [half,show (2:ℂ) = 1+1 from one_add_one_eq_two.symm]

omit [FiniteDimensional ℂ L] in
private theorem half_add (x : L) : half • (x + x) = x := by
  rw [← two_smul ℂ x,smul_smul,half,inv_mul_cancel₀ two_ne_zero,one_smul]

def realSection (P : HiggsData J) (u s : Sec J) : Sec J :=
  half • (u+(adjSec P u-s))

def residual (P : HiggsData J) (u s : Sec J) : Sec J :=
  half • (u-(adjSec P u-s))

def Hermitian (P : HiggsData J) (s : Sec J) : Prop :=
  ∀ i z, P.dag i z (s.val i z) = s.val i z

theorem hermitian (u s : Sec J) (hs : Hermitian P s) :
    Hermitian P (realSection P u s) := by
  intro i z
  change P.dag i z (half • (u.val i z + (P.dag i z (u.val i z) - s.val i z))) =
    half • (u.val i z + (P.dag i z (u.val i z) - s.val i z))
  rw [map_smulₛₗ,map_add,map_sub,half_star,dag_square,hs i z]
  congr 1
  abel

theorem residual_adj (u s : Sec J) (hs : Hermitian P s) (i : ι) (z : ℂ) :
    -P.dag i z ((residual P u s).val i z) =
      half • ((u.val i z - s.val i z) - P.dag i z (u.val i z)) := by
  change -P.dag i z (half • (u.val i z - (P.dag i z (u.val i z) - s.val i z))) = _
  rw [map_smulₛₗ,map_sub,map_sub,half_star,dag_square,hs i z,← smul_neg,neg_sub]

/-- The two local effects of the Hermitian velocity s. This condition
does not mention a primitive, monodromies or the curvature equation. -/
def Shift (w : semiharmonicTriples P) (s : Sec J) (a : OneForm J) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    a.1.val i z = (velocity w).1.val i z + ⁅adjointPart P i z,s.val i z⁆ ∧
    ChernAt P i (s.val i) z (a.2.val i z - (velocity w).2.val i z)

omit [FiniteDimensional ℂ L] in
private theorem splitCoefficients (b p m r s t : L) :
    half • ((higgsFactor • (b - p + m) - ⁅r,s⁆) +
      ((-higgsFactor) • (b + p - m) - ⁅t,r⁆)) =
      higgsFactor • (m-p) - ⁅r,half • (s-t)⁆ ∧
    half • ((higgsFactor • (b - p + m) - ⁅r,s⁆) -
      ((-higgsFactor) • (b + p - m) - ⁅t,r⁆)) =
      higgsFactor • b - ⁅r,half • (s+t)⁆ := by
  simp only [neg_smul,lie_smul,← lie_skew t r,lie_sub,lie_add]
  constructor
  · rw [show (higgsFactor • (b - p + m) - ⁅r,s⁆) +
        (-(higgsFactor • (b + p - m)) - -⁅r,t⁆) =
      (higgsFactor • (m-p) + higgsFactor • (m-p)) - (⁅r,s⁆ - ⁅r,t⁆) from by
        simp only [smul_sub,smul_add]; abel,smul_sub,half_add]
  · rw [show (higgsFactor • (b - p + m) - ⁅r,s⁆) -
        (-(higgsFactor • (b + p - m)) - -⁅r,t⁆) =
      (higgsFactor • b + higgsFactor • b) - (⁅r,s⁆ + ⁅r,t⁆) from by
        simp only [smul_sub,smul_add]; abel,smul_sub,half_add]


theorem splitDerivative (w : semiharmonicTriples P) (u s : Sec J) (a : OneForm J)
    (hs : Hermitian P s) (ha : Shift w s a) (hu : Derivative P u a)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt ((realSection P u s).val i) z
      (higgsFactor • (beltramiHiggs P (curvePart w) i z - P.dag i z (w.val.2.2.val i z)) -
        ⁅adjointPart P i z,-P.dag i z ((residual P u s).val i z)⁆) ∧
    DbarAt ((residual P u s).val i) z
      (higgsFactor • w.val.2.1.val i z - ⁅adjointPart P i z,(realSection P u s).val i z⁆) := by
  obtain ⟨h,k⟩ := hu i z hz
  obtain ⟨e,d⟩ := ha i z hz
  rw [e,velBar,show ∀ b r c t : L, b+⁅r,c⁆-⁅r,t⁆=b-⁅r,t-c⁆ from by
    intros; rw [lie_sub]; abel] at h
  unfold ChernAt at k d
  have hdg : ∀ i z, P.dag i z (s.val i z) = s.val i z := hs
  simp only [hdg] at d
  have hd := barMinus k d
  rw [← map_sub,show ∀ x y z : L, x-y-(x-z)=z-y from by intros;abel,
    velHol,map_sub,map_smulₛₗ,map_sub,map_add,dag_square,dag_square,starFactor,
    dag_bracket P i z hz] at hd
  have he := splitCoefficients (w.val.2.1.val i z) (P.dag i z (w.val.2.2.val i z))
    (beltramiHiggs P (curvePart w) i z) (P.dag i z (higgsPart P i z))
    (u.val i z - s.val i z) (P.dag i z (u.val i z))
  unfold adjointPart at h
  have h₁ := DbarAt.scale (DbarAt.add h hd) half
  have h₂ := DbarAt.scale (barMinus h hd) half
  rw [he.1] at h₁
  rw [he.2] at h₂
  rw [residual_adj u s hs i z]
  have hu : (realSection P u s).val i z =
      half • ((u.val i z - s.val i z) + P.dag i z (u.val i z)) := by
    change half • (u.val i z + (P.dag i z (u.val i z)-s.val i z)) = _
    congr 1
    abel
  rw [hu]
  exact ⟨h₁,h₂⟩

omit [FiniteDimensional ℂ L] in
private theorem energyCoefficients (q r p t : L) (μ : ℂ) :
    (-higgsFactor) • ⁅p,q⁆ - ⁅higgsFactor • (μ • q - p) - ⁅r,t⁆,q⁆ =
      -⁅q,⁅r,t⁆⁆ := by
  rw [sub_lie,smul_lie,sub_lie,smul_lie,lie_self,smul_zero,zero_sub,smul_neg,
    neg_smul,← lie_skew ⁅r,t⁆ q]
  abel

/-- The substituted equation for the imaginary part is coercive.
The resulting global one-form is p = (∂̄η)*. -/
theorem residualParallel [T2Space X] [CompactSpace X]
    (w : semiharmonicTriples P) (u s : Sec J) (a : OneForm J)
    (hs : Hermitian P s) (ha : Shift w s a) (hu : Derivative P u a) :
    ∀ i z, z ∈ (j.e i).target →
      higgsFactor • w.val.2.1.val i z - ⁅adjointPart P i z,(realSection P u s).val i z⁆ = 0 ∧
      ⁅higgsPart P i z,(residual P u s).val i z⁆ = 0 := by
  let ξ := realSection P u s
  let η := residual P u s
  let p : Hol J := (-higgsFactor) • holStar P w.val.2.1 -
    (⟨fun i z => ⁅ξ.val i z,higgsPart P i z⁆,mixedBracket ξ ⟨higgsPart P,q_form P⟩⟩ : Hol J)
  let b := fun i z => higgsFactor • w.val.2.1.val i z - ⁅adjointPart P i z,ξ.val i z⁆
  apply energy P η p b
  intro i z hz
  obtain ⟨hξ,hη⟩ := splitDerivative w u s a hs ha hu i z hz
  refine ⟨hη,?_,?_⟩
  · change (-higgsFactor) • P.dag i z (w.val.2.1.val i z) -
      ⁅(realSection P u s).val i z,higgsPart P i z⁆ =
      P.dag i z (higgsFactor • w.val.2.1.val i z -
        ⁅adjointPart P i z,(realSection P u s).val i z⁆)
    rw [map_sub,map_smulₛₗ,starFactor,dag_bracket P i z hz,adjointPart,dag_square,
      hermitian u s hs i z]
  · have h := barMinus (DbarAt.scale (gaugeBar w i z hz) (-higgsFactor))
      (barBracketHol P i z hz hξ)
    rw [beltramiHiggs,energyCoefficients] at h
    rw [dag_bracket P i z hz]
    rw [lie_neg,lie_skew (P.dag i z ((residual P u s).val i z))] at h
    exact h

def HiggsPrimitive (w : semiharmonicTriples P) (s : Sec J) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    DbarAt (s.val i) z
      (higgsFactor • (-P.dag i z (w.val.2.2.val i z) + beltramiHiggs P (curvePart w) i z)) ∧
    ⁅higgsPart P i z,s.val i z⁆ = higgsFactor • P.dag i z (w.val.2.1.val i z)

theorem realPrimitive [T2Space X] [CompactSpace X]
    (w : semiharmonicTriples P) (u s : Sec J) (a : OneForm J)
    (hs : Hermitian P s) (ha : Shift w s a) (hu : Derivative P u a) :
    HiggsPrimitive w (realSection P u s) := by
  intro i z hz
  obtain ⟨hb,hq⟩ := residualParallel w u s a hs ha hu i z hz
  constructor
  · have hr := congrArg (P.dag i z) hq
    rw [map_zero,dag_bracket P i z hz,← lie_skew,neg_eq_zero] at hr
    have h := (splitDerivative w u s a hs ha hu i z hz).1
    rw [adjointPart,lie_neg,hr,neg_zero,sub_zero,sub_eq_add_neg,add_comm] at h
    exact h
  · have hr := congrArg (P.dag i z) (sub_eq_zero.mp hb)
    rw [map_smulₛₗ,starFactor,neg_smul,dag_bracket P i z hz,adjointPart,
      dag_square,hermitian u s hs i z,← lie_skew] at hr
    exact (neg_injective hr).symm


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

/-- Ordinary tensor coordinate identities on the central fibre. They
include the two compatibility laws for the velocity s of the metric,
namely the variations of adjoint involution and metric compatibility.
The varying associated connection does not enter these identities. -/
def Coordinates (w : semiharmonicTriples P) (s : Sec J) : Prop :=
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
    (∀ u, E (W.dagger 0 k x u) = g (E u)) ∧
    (∀ u, E (W.pulledAdjointRate Y k x u) = ⁅g (E u),s.val i z⁆) ∧
    ∃ c, ChernAt P i (s.val i) z c ∧
      ∀ v, E (W.metricPart Y k x (d v)) = starRingEnd ℂ v • g c + v • c

omit [FiniteDimensional ℂ L] in
private theorem chernAlgebra (v : ℂ) (b c d e : L) :
    higgsFactor • (starRingEnd ℂ v • b + v • c +
      I • (starRingEnd ℂ v • d + v • e) + (starRingEnd ℂ (I*v) • d + (I*v) • e)) =
    starRingEnd ℂ v • (higgsFactor • b) + v • (higgsFactor • c + e) := by
  rw [map_mul,Complex.conj_I,neg_mul,neg_smul,mul_smul,mul_smul,smul_add I]
  have h : ∀ a b x y : L, a+b+(x+y)+(-x+y)=a+b+(2:ℂ) • y := by
    intros; rw [two_smul]; abel
  rw [h,smul_add,smul_add,smul_comm higgsFactor (starRingEnd ℂ v),smul_comm higgsFactor v,
    smul_smul (2:ℂ) I,smul_smul higgsFactor (2*I),higgsFactor,one_div,inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero),
    one_smul,smul_add]
  abel

omit [FiniteDimensional ℂ L] in
private theorem higgsAlgebra (v μ : ℂ) (p : L) :
    higgsFactor • ((μ * starRingEnd ℂ v) • p) =
    starRingEnd ℂ v • (μ • (higgsFactor • p)) := by
  simp only [smul_smul]
  congr 1
  ring

omit [FiniteDimensional ℂ L] in
private theorem rateAlgebra (v : ℂ) (b b' m m' u u' p s c : L) :
    starRingEnd ℂ v • (higgsFactor • b) + v • (higgsFactor • b' + c) +
      higgsFactor • ((v • u + starRingEnd ℂ v • m) -
        (⁅starRingEnd ℂ v • p,s⁆ + (starRingEnd ℂ v • u' + v • m'))) =
    starRingEnd ℂ v • (higgsFactor • (b - u' + m) + ⁅(-higgsFactor) • p,s⁆) +
      v • (higgsFactor • (b' + u - m') + c) := by
  simp only [smul_add,smul_sub,smul_lie,neg_smul,neg_lie,smul_neg,
    smul_comm higgsFactor (starRingEnd ℂ v),smul_comm higgsFactor v]
  abel

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem coordinateRate (w : semiharmonicTriples P) (s : Sec J)
    (hc : Coordinates B W T Y w s) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ∃ c, ChernAt P i (s.val i) z c ∧ ∀ v : ℂ,
      B.e i z (W.variationValue Y T.fields (B.chart i) (B.coord i z)
        (fderiv ℝ (B.coord i) z v)) =
      starRingEnd ℂ v • ((velocity w).1.val i z + ⁅adjointPart P i z,s.val i z⁆) +
        v • ((velocity w).2.val i z + c) := by
  obtain ⟨hJ,hν,hβ,hψ,hφ,hg,hg',c,hd,hm⟩ := hc i z hz
  refine ⟨c,hd,?_⟩
  intro v
  let k := B.chart i
  let x := B.coord i z
  let d := fderiv ℝ (B.coord i) z
  have ha : B.e i z (W.representativeChern Y T.fields k x (d v)) =
      starRingEnd ℂ v • (higgsFactor • w.val.2.1.val i z) +
        v • (higgsFactor • P.dag i z (w.val.2.1.val i z) + c) := by
    rw [HiggsCurve.representativeChern,hJ,map_smul,map_add,map_add,map_add,map_smul,
      hm,hm,hg,hβ,map_smulₛₗ,starRingEnd_self_apply]
    rw [← one_div,← higgsFactor]
    exact chernAlgebra _ _ _ _ _
  have hr : B.e i z (W.representativeHiggs T.fields k x (d v)) =
      v • w.val.2.2.val i z + starRingEnd ℂ v • beltramiHiggs P (curvePart w) i z := by
    rw [HiggsCurve.representativeHiggs,hν,map_add,map_smul,hψ,hφ]
    rw [← one_div,← higgsFactor,beltramiHiggs,higgsPart,higgsAlgebra]
  let q := (W.phi 0).coeff k x (d v)
  let r := W.representativeHiggs T.fields k x (d v)
  unfold HiggsCurve.variationValue
  rw [← one_div,← higgsFactor]
  change B.e i z (W.representativeChern Y T.fields k x (d v) +
    higgsFactor • (r - (W.pulledAdjointRate Y k x q + W.dagger 0 k x r))) = _
  dsimp only [r,q]
  rw [map_add,ha,map_smul,map_sub,map_add,hg',hg,hr,hφ,map_smulₛₗ,map_add,map_smulₛₗ,
    map_smulₛₗ,starRingEnd_self_apply,velBar,velHol,adjointPart,higgsPart,map_smulₛₗ,starFactor]
  exact rateAlgebra _ _ _ _ _ _ _ _ _ _

private theorem separate {x y : L} (h : ∀ l : L →ₗ[ℂ] ℂ, l x = l y) : x = y := by
  let e := Module.finBasis ℂ L
  apply e.repr.injective
  ext k
  exact h (e.coord k)

omit [FiniteDimensional ℂ L] in
private theorem uniqueSplit {u v s t : L}
    (h : ∀ w : ℂ, (starRingEnd ℂ w) • u + w • v = (starRingEnd ℂ w) • s + w • t) :
    u = s ∧ v = t := by
  have h₁ := h 1
  have h₂ := h I
  simp only [map_one,one_smul] at h₁
  rw [Complex.conj_I,neg_smul,neg_smul] at h₂
  have hm := congrArg (fun u : L => (I:ℂ) • u) h₂
  simp only [smul_neg,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg] at hm
  have e : (2:ℂ) • u = (2:ℂ) • s := by
    rw [two_smul,two_smul,show u+u=u+v+(u+ -v) by abel,hm,h₁]; abel
  have hu := (smul_right_injective L (two_ne_zero : (2:ℂ) ≠ 0)) e
  exact ⟨hu,add_left_cancel (hu ▸ h₁ : s + v = s + t)⟩

theorem shiftOfRate (w : semiharmonicTriples P) (s : Sec J)
    (hy : W.Moves Y T.fields W.components) (hc : Coordinates B W T Y w s)
    (a : OneForm J) (ha : IsRate B W Y a) : Shift w s a := by
  intro i z hz
  obtain ⟨c,hd,hr⟩ := coordinateRate B W T Y w s hc i z hz
  have h : ∀ v : ℂ, starRingEnd ℂ v • a.1.val i z + v • a.2.val i z =
      starRingEnd ℂ v • ((velocity w).1.val i z + ⁅adjointPart P i z,s.val i z⁆) +
        v • ((velocity w).2.val i z + c) := by
    intro v
    rw [← hr v]
    apply separate
    intro l
    refine (ha i z hz v l).unique ?_
    have e := ((row (B.e i z) l).hasFDerivAt.comp_hasDerivAt 0
      (W.pulled_derivative Y hy (B.chart i) (B.coord i z)
        (fderiv ℝ (B.coord i) z v))).const_add (l (centerForm C i z v))
    simp only [inHolomorphicFrame,map_add]
    exact e
  obtain ⟨h₁,h₂⟩ := uniqueSplit h
  refine ⟨h₁,?_⟩
  rw [h₂,add_sub_cancel_left]
  exact hd

/-- A horizontal solution germ already suffices. A fixed marked
character near the centre is stronger than this first-order condition. -/
theorem ofHorizontal [ConnectedSpace X] [T2Space X] [CompactSpace X]
    (hc : W.HitchinThrough R) (ν : TeichTangent R.surface)
    (h : jointProjection W hc = R.lift ν)
    (w : semiharmonicTriples P) (s : Sec J) (hs : Hermitian P s)
    (hy : W.Moves Y T.fields W.components) (hm : Coordinates B W T Y w s) :
    ∃ ζ : Sec J, Hermitian P ζ ∧ HiggsPrimitive w ζ := by
  obtain ⟨a,_,ha⟩ := measured B W T Y hy
  obtain ⟨⟨u,hu⟩,_⟩ := horizontal B W hc ν h T Y hy _ ha
  have e := shiftOfRate B W T Y w s hy hm _ ha
  exact ⟨_,hermitian u s hs,realPrimitive w u s (B.oneForm a) hs e hu⟩

/-- For the pulled-back semiharmonic representative of a marked
isomonodromic family, the Higgs primitive is Hermitian. -/
theorem markedHermitianPrimitive [ConnectedSpace G] [ConnectedSpace X]
    [T2Space X] [CompactSpace X] (hc : W.HitchinThrough R)
    (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ))
    (hreg : ∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (hf : ∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0))
    (ht : R.Semiharmonic T.fields) (he : R.orbit T = R.centerCurve.jointClass W.components)
    (w : semiharmonicTriples P) (s : Sec J) (hs : Hermitian P s)
    (hy : W.Moves Y T.fields W.components) (hm : Coordinates B W T Y w s) :
    ∃ ζ : Sec J, Hermitian P ζ ∧ HiggsPrimitive w ζ := by
  have h := (markedFamilyFlatClass B W hc U hu hreg hf T ht he).1
  exact ofHorizontal B W T Y hc _ h w s hs hy hm
end ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
end
