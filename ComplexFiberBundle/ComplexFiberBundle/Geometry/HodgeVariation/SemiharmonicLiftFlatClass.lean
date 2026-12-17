import ComplexFiberBundle.Geometry.GaugeTheory.SemisimpleMetricPrimitive

/-!
First variation of the flat connection in semiharmonic coordinates.
We compare the two presentations of the full moving variation before
applying any horizontality condition. Marked product velocities are
tested by the group-valued transport derivative, with one based frame
change for all loops. No integration of abstract tangent vectors to
families of solutions is needed.
-/
noncomputable section
open Complex LieAlgebra Filter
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
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D₀ : PrincipalJet J}

/-- Recombine the two equations for a Hermitian section into the
covariant derivative of that same section for the full flat connection. -/
theorem derivative_of_hermitian (w : semiharmonicTriples P) (ζ : Sec J)
    (hs : Hermitian P ζ) (hh : HiggsPrimitive w ζ) : Derivative P ζ (velocity w) := by
  intro i z hz
  obtain ⟨hd,hq⟩ := hh i z hz
  have hr := congrArg (P.dag i z) hq
  rw [dag_bracket P i z hz,hs,map_smulₛₗ,starFactor,dag_square,
    ← lie_skew (ζ.val i z),neg_smul,neg_inj] at hr
  constructor
  · rw [velBar,adjointPart,hr,smul_add,smul_sub]
    rw [smul_add,smul_neg] at hd
    convert hd using 1
    abel
  · unfold ChernAt
    simp only [hs i,velHol,hq,map_sub,map_smulₛₗ,map_add,dag_square,starFactor,
      neg_smul,smul_add,smul_sub]
    simp only [smul_add,smul_neg] at hd
    convert hd using 1
    abel

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {D : Transport X G} {K : CompactForm V G}
  {C : HitchinConnection P D₀} (B : Frames V A D (ofHitchin C))
  {R : ReducedSurface V A D K}

/-- Read the derivative on the base and on marked polygons. These
readings distinguish the full product tangent, including its
group-valued character velocity modulo infinitesimal conjugacy. -/
def ProjectsTo (T : JointTriple R) (a : AdForm V A D) (τ : R.ProductTangent) : Prop :=
  (T.nu.tangent.val, holonomyDifferential a) = R.read τ

omit [FiniteDimensional ℝ V] in
theorem projectsTo_unique {T : JointTriple R} {a : AdForm V A D}
    {σ τ : R.ProductTangent} (h : ProjectsTo T a σ) (k : ProjectsTo T a τ) : σ = τ := by
  have e := h.symm.trans k
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (evaluate_injective A D (congrArg Prod.snd e))

omit [FiniteDimensional ℝ V] in
theorem projectsTo_lift_iff (T : JointTriple R) (a : AdForm V A D)
    (ν : TeichTangent R.surface) :
    ProjectsTo T a (R.lift ν) ↔ T.nu.tangent = ν ∧ holonomyDifferential a = 0 := by
  rw [ProjectsTo,R.lift_coordinates, Prod.mk.injEq, Subtype.val_inj]

/-- The same three tensors in real parallel and holomorphic frames.
Only values of tensors on the central fibre occur here. -/
def SameTensors (T : JointTriple R) (w : semiharmonicTriples P) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    let k := B.chart i
    let x := B.coord i z
    let d := fderiv ℝ (B.coord i) z
    let E := B.e i z
    (∀ v, R.surface.value k x (d v) = d (I * v)) ∧
    (∀ v, T.nu.value k x (d v) = d ((curvePart w).v i z * starRingEnd ℂ v)) ∧
    (∀ v, E (T.beta.coeff k x (d v)) = starRingEnd ℂ v • w.val.2.1.val i z) ∧
    (∀ v, E (T.psi.coeff k x (d v)) = v • w.val.2.2.val i z) ∧
    (∀ v, E (R.phi.coeff k x (d v)) = v • P.H.a i z) ∧
    (∀ u, E (R.dagger k x u) = P.dag i z (E u))

/-- The adjoint and symmetric Chern velocities of the same infinitesimal
metric change, expressed in the two frames. -/
def SameMetricRate (S : κ → ℂ → ℂ → V) (Q : κ → ℂ → (V →L[ℝ] V)) (s : Sec J) : Prop :=
  Hermitian P s ∧ ∀ i z, z ∈ (j.e i).target →
    let k := B.chart i
    let x := B.coord i z
    let d := fderiv ℝ (B.coord i) z
    let E := B.e i z
    (∀ u, E (Q k x u) = ⁅P.dag i z (E u),s.val i z⁆) ∧
    ∃ c, ChernAt P i (s.val i) z c ∧
      ∀ v, E (S k x (d v)) = starRingEnd ℂ v • P.dag i z c + v • c

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
/-- For a fixed compact reduction both rates vanish. -/
theorem sameMetricRate_zero : SameMetricRate B (fun _ _ _ => 0) (fun _ _ => 0) 0 := by
  constructor
  · intro i z
    exact map_zero _
  intro i z hz
  refine ⟨fun u => ?_, 0, ?_, fun v => ?_⟩
  · change B.e i z (0:V) = ⁅_,(0:L)⁆
    rw [map_zero,lie_zero]
  · change ChernAt P i (fun _ => (0:L)) z 0
    unfold ChernAt
    simp only [map_zero]
    exact DbarAt.zero z
  · simp only [map_zero,smul_zero,add_zero]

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

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
/-- Split the full real first-order formula, without restricting the
character velocity. The mixed-type Higgs term is obtained from the
variation of the complex structure. -/
theorem full_to_shift (T : JointTriple R) (w : semiharmonicTriples P)
    (S : κ → ℂ → ℂ → V) (Q : κ → ℂ → (V →L[ℝ] V)) (s : Sec J)
    (a : AdForm V A D) (ht : SameTensors B T w) (hm : SameMetricRate B S Q s)
    (ha : R.IsFullVariation T S Q a) : Shift w s (B.oneForm a) := by
  intro i z hz
  obtain ⟨hJ,hν,hβ,hψ,hφ,hg⟩ := ht i z hz
  obtain ⟨hg',c,hd,hs⟩ := hm.2 i z hz
  let k := B.chart i
  let x := B.coord i z
  let d := fderiv ℝ (B.coord i) z
  let q := R.phi.coeff k x
  let r := fun v => T.psi.coeff k x v + (2 * I)⁻¹ • q (T.nu.value k x v)
  let b := fun v => T.beta.coeff k x v
  let ch := fun v => (2 * I)⁻¹ • (b v + R.dagger k x (b v) +
    I • S k x v + S k x (R.surface.value k x v))
  have hch (v : ℂ) : B.e i z (ch (d v)) =
      starRingEnd ℂ v • (higgsFactor • w.val.2.1.val i z) +
        v • (higgsFactor • P.dag i z (w.val.2.1.val i z) + c) := by
    unfold ch b
    rw [hJ,map_smul,map_add,map_add,map_add,map_smul,hs,hs,hg,hβ,map_smulₛₗ,
      starRingEnd_self_apply,← one_div,← higgsFactor]
    exact chernAlgebra _ _ _ _ _
  have hr (v : ℂ) : B.e i z (r (d v)) =
      v • w.val.2.2.val i z + starRingEnd ℂ v • beltramiHiggs P (curvePart w) i z := by
    unfold r q
    rw [hν,map_add,map_smul,hψ,hφ,← one_div,← higgsFactor,beltramiHiggs,higgsPart,higgsAlgebra]
  have he (v : ℂ) :
      starRingEnd ℂ v • (B.oneForm a).1.val i z + v • (B.oneForm a).2.val i z =
      starRingEnd ℂ v • ((velocity w).1.val i z + ⁅adjointPart P i z,s.val i z⁆) +
        v • ((velocity w).2.val i z + c) := by
    rw [← B.oneForm_apply a i z hz v]
    change B.e i z (a.coeff k x (d v)) = _
    rw [ha k x (d v)]
    change B.e i z (ch (d v) + (2 * I)⁻¹ • (r (d v) -
      (Q k x (q (d v)) + R.dagger k x (r (d v))))) = _
    rw [map_add,hch,map_smul,map_sub,hr,map_add,hg',hg,hr]
    unfold q
    rw [hφ,map_smulₛₗ,map_add,map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply,
      velBar,velHol,adjointPart,higgsPart,map_smulₛₗ,starFactor,← one_div,← higgsFactor]
    exact rateAlgebra _ _ _ _ _ _ _ _ _ _
  obtain ⟨h₁,h₂⟩ := uniqueSplit he
  refine ⟨h₁,?_⟩
  rw [h₂,add_sub_cancel_left]
  exact hd

/-- In a fixed compact reduction the linearized fields define a
global variation on the marked bundle without any family of solutions. -/
def fixedMetricRate (R : ReducedSurface V A D K) : R.ReductionRate where
  symm := zeroForm V A D
  dP := fun _ _ => 0
  smooth _ := contDiff_const
  glue := by
    intro i k z hz x
    exact (map_zero _).symm

/-- Compute the fixed-reduction derivative in *both* frames.
The mixed-type Higgs term is included in this identity. -/
theorem fixed_measured (T : JointTriple R) (w : semiharmonicTriples P)
    (h : SameTensors B T w) :
    B.oneForm (R.induced T (fixedMetricRate R)) = velocity w := by
  have hs := full_to_shift B T w _ _ _ _ h (sameMetricRate_zero B)
    (R.induced_formula T (fixedMetricRate R))
  apply form_ext
  intro i z hz
  obtain ⟨hb,ha⟩ := hs i z hz
  have h₀ : ChernAt P i ((0 : Sec J).val i) z 0 := by
    change ChernAt P i (fun _ => (0:L)) z 0
    unfold ChernAt
    simp only [map_zero]
    exact DbarAt.zero z
  refine ⟨?_,sub_eq_zero.mp (chernUnique P ha h₀)⟩
  change _ = _ + ⁅_,(0:L)⁆ at hb
  rwa [lie_zero,add_zero] at hb

/-- A representative and its full variation are given in both atlases.
The two reduction velocities record the adjoint and symmetric Chern
terms. The only test on transport is equality of the marked product
coordinates with the prescribed tangent. -/
def MarkedRepresentative (T : JointTriple R) (w : semiharmonicTriples P)
    (a : AdForm V A D) (τ : R.ProductTangent) : Prop :=
  SameTensors B T w ∧
  (∃ S Q s, SameMetricRate B S Q s ∧ R.IsFullVariation T S Q a) ∧
  ProjectsTo T a τ

/-- The zero metric jet is always available. This gives a marked
first-order test for *every* semiharmonic triple in the two atlases. -/
theorem fixed_representative_iff (T : JointTriple R) (w : semiharmonicTriples P)
    (h : SameTensors B T w) (τ : R.ProductTangent) :
    MarkedRepresentative B T w (R.induced T (fixedMetricRate R)) τ ↔
    ProjectsTo T (R.induced T (fixedMetricRate R)) τ :=
  ⟨fun k => k.2.2,fun k => ⟨h,⟨_,_,_,sameMetricRate_zero B,
    R.induced_formula T (fixedMetricRate R)⟩,k⟩⟩

/-- The horizontal lift is the product tangent (ν,0). A presentation
can use any representative in the semiharmonic quotient. -/
def IsomonodromicLift (ν : TeichTangent R.surface) (x : SemiharmonicTangent C) : Prop :=
  ∃ (T : JointTriple R) (v : semiharmonicTriples P) (a : AdForm V A D),
    tangentClass C v = x ∧ MarkedRepresentative B T v a (R.lift ν)

/-- First obtain a primitive for the measured variation by the marked
transport equation. Separate off the moving metric and use the compact
Green identity to recover a primitive of the semiharmonic variation. -/
theorem measured_and_fixed [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (T : JointTriple R) (w : semiharmonicTriples P) (a : AdForm V A D)
    (ν : TeichTangent R.surface) (h : MarkedRepresentative B T w a (R.lift ν)) :
    T.nu.tangent = ν ∧ (∃ u : Sec J, Derivative P u (B.oneForm a)) ∧
    ∃ ζ : Sec J, Hermitian P ζ ∧ Derivative P ζ (velocity w) := by
  obtain ⟨ht,⟨S,Q,s,hm,hf⟩,hp⟩ := h
  obtain ⟨hn,ha⟩ := (projectsTo_lift_iff T a ν).mp hp
  obtain ⟨u,hu⟩ := primitive_of_stationary a ha
  have h₁ := B.primitive a u hu
  have h₂ := full_to_shift B T w S Q s a ht hm hf
  have h₃ := hermitian (B.toSection u) s hm.1
  exact ⟨hn,⟨_,h₁⟩,_,h₃,derivative_of_hermitian w _ h₃
    (realPrimitive w _ _ _ hm.1 h₂ h₁)⟩

/-- Li–Sheng, proof of Proposition 6.25. Every full first variation
in every semiharmonic representative of the marked horizontal tangent
has zero image in the quotient by the covariant differentials. -/
theorem semiharmonicLiftFlatClass [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (ν : TeichTangent R.surface) (x : SemiharmonicTangent C)
    (w : semiharmonicTriples P)
    (hx : IsomonodromicLift B ν x) (hw : tangentClass C w = x)
    (a : OneForm J) (ha : FirstVariation w a) :
    (exactForms P).mkQ a = 0 := by
  obtain ⟨T,v,b,hv,hb⟩ := hx
  obtain ⟨ζ,_,hζ⟩ := (measured_and_fixed B T v b ν hb).2.2
  rw [(first_iff w a).mp ha,descent C w v (hw.trans hv.symm)]
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨ζ,hζ⟩

/-- The fixed-reduction formulation directly in marked coordinates.
There is no path or family among the hypotheses. -/
theorem fixed_projection_exact [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (ν : TeichTangent R.surface) (T : JointTriple R) (v w : semiharmonicTriples P)
    (ht : SameTensors B T v) (h : ProjectsTo T (R.induced T (fixedMetricRate R)) (R.lift ν))
    (he : tangentClass C w = tangentClass C v) :
    (exactForms P).mkQ (velocity w) = 0 := by
  apply semiharmonicLiftFlatClass B ν _ w _ he _ (fixed_first w)
  exact ⟨T,v,_,rfl,(fixed_representative_iff B T v ht _).mpr h⟩

section Family
variable {F : ℝ → Transport X G} (E : Frames V A (F 0) (ofHitchin C))
  (W : HiggsCurve V A F) {R₀ : ReducedSurface V A (F 0) K}
  (T : JointTriple R₀) (Y : AutomorphismField V A (F 0))

/-- For a genuine marked solution, the two-coordinate test on an
arbitrary representative computes exactly the product derivative.
In particular this part does not require a metric chart in the
holomorphic frames or a vanishing hypothesis. -/
theorem projectsTo_family_iff (hc : W.HitchinThrough R₀)
    (a : AdForm V A (F 0)) (ha : computed W T a) (τ : R₀.ProductTangent) :
    ProjectsTo T a τ ↔ jointProjection W hc = τ := by
  obtain ⟨hb,hh,_⟩ := project_computed W hc ha
  have h : ProjectsTo T a (jointProjection W hc) :=
    Prod.ext (congrArg Subtype.val hb) hh
  exact ⟨projectsTo_unique h,fun e => e ▸ h⟩

/-- Compute the derivative after a joint pullback and test it in the
marked product. For a compatible metric germ the two rates used above
are consequences of the uncombined tensor identities. -/
theorem family_representative_iff [IsSemisimple ℂ L]
    (hc : W.HitchinThrough R₀) (hy : W.Moves Y T.fields W.components)
    (H : MetricJet.Germ P) (w : semiharmonicTriples P)
    (hm : MetricJet.Matched E W T Y H w)
    (a : AdForm V A (F 0))
    (ha : ∀ i z v, HasDerivAt (W.pulledExpression Y i z v) (a.coeff i z v) 0)
    (τ : R₀.ProductTangent) :
    MarkedRepresentative E T w a τ ↔ jointProjection W hc = τ := by
  rw [← projectsTo_family_iff W T hc a ⟨Y,hy,ha⟩ τ]
  have h := MetricJet.Matched.coordinates E W T Y H hm
  refine ⟨fun k => k.2.2,fun k => ⟨?_,⟨_,_,H.speed,?_,
    (W.fullVariation_iff_derivative hc.center T Y hy a).mpr ha⟩,k⟩⟩
  · intro i z hz
    obtain ⟨hj,hν,hβ,hψ,hφ,hg,_⟩ := h i z hz
    rw [hc.center.1] at hj
    rw [hc.center.2.2.1] at hφ
    rw [hc.center.2.2.2] at hg
    exact ⟨hj,hν,hβ,hψ,hφ,hg⟩
  · refine ⟨H.hermitian_speed,?_⟩
    intro i z hz
    obtain ⟨_,_,_,_,_,_,h'⟩ := h i z hz
    exact h'

/-- No prescribed variation is needed in a family. Recover one by
differentiating the pulled connection, and identify its product
projection even when the family is not horizontal. -/
theorem family_representation [IsSemisimple ℂ L] (hc : W.HitchinThrough R₀)
    (hy : W.Moves Y T.fields W.components)
    (H : MetricJet.Germ P) (w : semiharmonicTriples P)
    (hm : MetricJet.Matched E W T Y H w) :
    ∃ a : AdForm V A (F 0),
      (∀ i z v, HasDerivAt (W.pulledExpression Y i z v) (a.coeff i z v) 0) ∧
      MarkedRepresentative E T w a (jointProjection W hc) := by
  obtain ⟨a,ha⟩ := W.variation_form Y hy
  have h := (W.fullVariation_iff_derivative hc.center T Y hy a).mp
    ((W.fullVariation_iff hc.center T Y a).mpr ha)
  exact ⟨a,h,(family_representative_iff E W T Y hc hy H w hm a h _).mpr rfl⟩

/-- Horizontality of the actual product derivative gives the same
zero class for the moving derivative and for every semiharmonic
representative. No smooth conjugator or fixed holonomy path is required. -/
theorem family_semiharmonic_flat [IsSemisimple ℂ L]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hc : W.HitchinThrough R₀) (hy : W.Moves Y T.fields W.components)
    (H : MetricJet.Germ P) (w : semiharmonicTriples P)
    (hm : MetricJet.Matched E W T Y H w)
    (ν : TeichTangent R₀.surface) (hh : jointProjection W hc = R₀.lift ν) :
    IsomonodromicLift E ν (tangentClass C w) ∧
    (∃! b : OneForm J, IsRate E W Y b) ∧
    (∀ b : OneForm J, IsRate E W Y b → (exactForms P).mkQ b = 0) ∧
    ∀ (v : semiharmonicTriples P), tangentClass C v = tangentClass C w →
      ∀ b : OneForm J, FirstVariation v b → (exactForms P).mkQ b = 0 := by
  obtain ⟨a,_,ha⟩ := family_representation E W T Y hc hy H w hm
  rw [hh] at ha
  have hl : IsomonodromicLift E ν (tangentClass C w) := ⟨T,w,a,rfl,ha⟩
  obtain ⟨u,_,hu⟩ := measured E W T Y hy
  exact ⟨hl,⟨_,hu,fun b hb => rate_unique E W Y b _ hb hu⟩,
    fun b hb => (horizontal E W hc ν hh T Y hy b hb).2,
    fun v he b hb => semiharmonicLiftFlatClass E ν _ v hl he b hb⟩

/-- For locally constant marked monodromy there exists a principal
pullback realizing the chosen representative. Every compatible
holomorphic presentation of any such pullback gives the claimed class. -/
theorem constant_family_flat [IsSemisimple ℂ L] [ConnectedSpace G]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hc : W.HitchinThrough R₀) (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ))
    (hreg : ∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (hf : ∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0))
    (ht : R₀.Semiharmonic T.fields) (he : R₀.orbit T = R₀.centerCurve.jointClass W.components) :
    jointProjection W hc = R₀.lift T.nu.tangent ∧
    (∃ Z : AutomorphismField V A (F 0), W.Moves Z T.fields W.components) ∧
    ∀ Z : AutomorphismField V A (F 0), W.Moves Z T.fields W.components →
      ∀ (H : MetricJet.Germ P) (w : semiharmonicTriples P), MetricJet.Matched E W T Z H w →
        (exactForms P).mkQ (velocity w) = 0 := by
  obtain ⟨hh,hex,_⟩ := markedFamilyFlatClass E W hc U hu hreg hf T ht he
  refine ⟨hh,hex,?_⟩
  intro Z hz H w hm
  exact (family_semiharmonic_flat E W T Z hc hz H w hm _ hh).2.2.2 w rfl _ (fixed_first w)

end Family

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
