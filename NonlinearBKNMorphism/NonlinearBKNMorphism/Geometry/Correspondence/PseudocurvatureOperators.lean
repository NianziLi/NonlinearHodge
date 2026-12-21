import NonlinearBKNMorphism.Geometry.Correspondence.ConjugateSections

/-!
# Mixed terms as genuine Lie brackets on the total manifold

This identifies both coordinate expressions with the mixed operators
of the bundle. In particular the first mixed equation in the vanishing
criterion is exactly the mixed field occurring in `PseudoFlat`.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling LocalField TopologicalSpace Linearization

namespace CoordinatePair

universe u l
variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : Opens (B × V)} {ι : Type l} (q : CoordinatePair U ι)

attribute [local instance 100] LieRing.ofAssociativeRing
local instance pseudoOpTower : IsScalarTower ℝ ℂ (fields U ι) := inferInstance

def comm (a : B) (Z : ι → functions U) := bracket a 0 (q.Γ a) Z

theorem bracket_parts (i : ι) (t : B × V) (ht : t ∈ U) (a b : B) :
    let P := q.comm a (linearPart q.R b)
    let Q := q.comm (Complex.I • a) (linearPart q.R b)
    let R := q.comm a ((-antiPart q.R) b)
    let S := q.comm (Complex.I • a) ((-antiPart q.R) b)
    q.Gdouble i t b a = -(2 : ℝ)⁻¹ • ((P i).val t + Complex.I • (Q i).val t) ∧
    q.Gprime i t a b = (2 : ℝ)⁻¹ • ((R i).val t - Complex.I • (S i).val t) := by
  rcases subsingleton_or_nontrivial V with h|h
  · exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  let c := (atlas i ht).patch i
  have hv (Z : ι → functions U) : c.coeff (includeVertical U ι Z) = (Z i).val :=
    atlas_coeff i ht 0 0 Z i
  have hd : c.Lift false a (q.D a) := (atlas i ht).lift01 (symbol_minus q.Γ i ht a) i
  have ha : c.Lift true a (q.A a) := (atlas i ht).lift10 (symbol_plus q.Γ i ht a) i
  have hφ : c.Vertical (q.φ b) := vertical i ht (linearPart q.R b) i
  have hψ : c.Vertical (q.ψ b) := vertical i ht ((-antiPart q.R) b) i
  have eA : c.coeff (q.A a) = q.gamma i a := by
    rw [A,horizontal_plus]
    exact atlas_coeff i ht _ _ _ i
  have eD : c.coeff (q.D a) = q.deltaBar i a := by
    rw [D,horizontal_minus]
    exact atlas_coeff i ht _ _ _ i
  have eφ : c.coeff (q.φ b) = q.thetaCoeff i b := hv _
  have eψ : c.coeff (q.ψ b) = q.barCoeff i b := hv _
  have h₁ := c.coeff_pseudo hφ hd t ht
  have h₂ := c.coeff_prime ha hψ t ht
  rw [eD,eφ] at h₁
  rw [eA,eψ] at h₂
  let H := LocalField.horizontal q.Γ
  have e (v : B) (Z : ι → functions U) :
      ⁅H v,includeVertical U ι Z⁆ = includeVertical U ι (q.comm v Z) :=
    bracket_lie v 0 (q.Γ v) Z
  constructor
  · rw [Gdouble,← h₁,← lie_skew]
    change c.coeff (-⁅(2 : ℝ)⁻¹ • (H a + Complex.I • H (Complex.I • a)),
      includeVertical U ι (linearPart q.R b)⁆) t = _
    rw [← Complex.coe_smul,smul_lie,add_lie,smul_lie,e,e,← map_smul,
      ← map_add,← map_smul,← map_neg,hv]
    rw [neg_smul,← Complex.coe_smul]
    rfl
  · rw [Gprime,← h₂]
    change c.coeff ⁅(2 : ℝ)⁻¹ • (H a - Complex.I • H (Complex.I • a)),
      includeVertical U ι ((-antiPart q.R) b)⁆ t = _
    rw [← Complex.coe_smul,smul_lie,sub_lie,smul_lie,e,e,← map_smul,
      ← map_sub,← map_smul,hv]
    rw [← Complex.coe_smul]
    rfl

end CoordinatePair

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance pseudoOpBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pseudoOpBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance pseudoOpBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


local notation "IX" => 𝓘(ℝ,B × V)

def conjugateAxis (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (s : S) (b : B) (y : X) : TangentSpace IX y :=
  (realVertical P y (θbar y (baseBar (baseAxis s b (P.f y))))).val

def doubleOperator (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
    (s : S) (a b : B) (y : X) : TangentSpace IX y :=
  -(2 : ℝ)⁻¹ • (mlieBracket IX (horizontalAxis H s b) (higgsAxis θ s a) y +
    (inducedJ P H).J y (mlieBracket IX (horizontalAxis H s (Complex.I • b)) (higgsAxis θ s a) y))

def primeOperator (H : RealConnection B V P.f)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (s : S) (a b : B) (y : X) : TangentSpace IX y :=
  (2 : ℝ)⁻¹ • (mlieBracket IX (horizontalAxis H s a) (conjugateAxis (P := P) θbar s b) y -
    (inducedJ P H).J y (mlieBracket IX (horizontalAxis H s (Complex.I • a))
      (conjugateAxis (P := P) θbar s b) y))

namespace RelativePair

variable {x : X} {U : Opens (B × V)} {ι : Type l}
    (r : RelativePair H θ θbar) (c : AdaptedCoordinates (P := P) H x U ι)

theorem related_fields (b : B) :
    c.charts.Related (higgsAxis θ (P.f x) b) 0 (linearPart (r.coefficientPair c).R b) ∧
    c.charts.Related (conjugateAxis (P := P) θbar (P.f x) b) 0
      ((-antiPart (r.coefficientPair c).R) b) := by
  let q := r.coefficientPair c
  have ax (i : ι) (t : B × V) (ht : t ∈ U) :
      baseAxis (P.f x) (Complex.I • b) (P.f (c.charts.p i t)) =
        Complex.I • baseAxis (P.f x) b (P.f (c.charts.p i t)) := by
    let s := P.f x
    let k := chartAt B s
    have hy : P.f (c.charts.p i t) ∈ k.source := c.region _ (c.charts.covers i ht)
    have hm := k.map_source hy
    have hc := (mdifferentiable_chart (I := 𝓘(ℂ,B)) s).symm.mdifferentiableAt hm
    have hr := ((contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (x := s) (n := ∞)).contMDiffAt
      (k.open_target.mem_nhds hm)).mdifferentiableAt (by simp)
    exact Subfibrations.complexJ_mfderiv hc hr b
  constructor
  · intro i t ht
    have e : ((0 : B),(linearPart q.R b i).val t) =
        (0,(q.R b i).val t) - (0,Complex.I • (q.R (Complex.I • b) i).val t) :=
      Prod.ext (sub_zero _).symm rfl
    rw [e,map_sub,c.hol i t ht,r.related_gen c b i t ht,r.related_gen c (Complex.I • b) i t ht]
    unfold realGenerator
    rw [ax i t ht,(inducedJ P H).vertical,← realVertical_I]
    let y := c.charts.p i t
    change _ = (realVertical P y (θ.field y (baseAxis (P.f x) b (P.f y)))).val
    rw [(intrinsic_parts (θbar := θbar) y (baseAxis (P.f x) b (P.f y))).1]
    rfl
  · intro i t ht
    have e : ((0 : B),((-antiPart q.R) b i).val t) =
        -(0,(q.R b i).val t) - (0,Complex.I • (q.R (Complex.I • b) i).val t) := by
      apply Prod.ext
      · simp
      · change -((q.R b i).val t + Complex.I • (q.R (Complex.I • b) i).val t) =
          -(q.R b i).val t - Complex.I • (q.R (Complex.I • b) i).val t
        abel
    rw [e,map_sub,map_neg,c.hol i t ht,r.related_gen c b i t ht,r.related_gen c (Complex.I • b) i t ht]
    unfold realGenerator
    rw [ax i t ht,(inducedJ P H).vertical,← realVertical_I]
    let y := c.charts.p i t
    change _ = (realVertical P y (θbar y (baseBar (baseAxis (P.f x) b (P.f y))))).val
    rw [(intrinsic_parts (θ := θ) (θbar := θbar) y (baseAxis (P.f x) b (P.f y))).2]
    rfl

theorem related_operators (i : ι) (t : B × V) (ht : t ∈ U) (a b : B) :
    let q := r.coefficientPair c
    let L := D (B × V) (B × V) (c.charts.p i) t
    L (0,q.Gdouble i t b a) = doubleOperator H θ (P.f x) b a (c.charts.p i t) ∧
    L (0,q.Gprime i t a b) = primeOperator H θbar (P.f x) a b (c.charts.p i t) := by
  let q := r.coefficientPair c
  let L := D (B × V) (B × V) (c.charts.p i) t
  obtain ⟨p,h⟩ := r.related_fields c b
  obtain ⟨d,e⟩ := q.bracket_parts i t ht a b
  let J : B × V → B × V := (inducedJ P H).J (c.charts.p i t)
  have g (u v : V) (z : ℝ) :
      L (0,z • (u + Complex.I • v)) =
        z • (L (0,u) + J (L (0,v))) := by
    rw [show ((0 : B),z • (u + Complex.I • v)) =
      z • (((0 : B),u) + (0,Complex.I • v)) from Prod.ext (by simp) rfl,map_smul,map_add]
    unfold L J
    rw [c.hol i t ht]
  have g' (u v : V) (z : ℝ) :
      L (0,z • (u - Complex.I • v)) =
        z • (L (0,u) - J (L (0,v))) := by
    rw [show ((0 : B),z • (u - Complex.I • v)) =
      z • (((0 : B),u) - (0,Complex.I • v)) from Prod.ext (by simp) rfl,map_smul,map_sub]
    unfold L J
    rw [c.hol i t ht]
  change L (0,q.Gdouble i t b a) = _ ∧ L (0,q.Gprime i t a b) = _
  rw [d,e,g,g',CoordinatePair.comm,CoordinatePair.comm,CoordinatePair.comm,CoordinatePair.comm]
  unfold L
  rw [((r.related_lift c a).lie p) i t ht,((r.related_lift c (Complex.I • a)).lie p) i t ht,
    ((r.related_lift c a).lie h) i t ht,((r.related_lift c (Complex.I • a)).lie h) i t ht]
  exact ⟨rfl,rfl⟩

end RelativePair

namespace AdaptedCoordinates.RealFormData

variable [PreconnectedSpace Y] (d : RealFormData P θ)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))

include ha hd in
theorem operators (s : S) (a b : B) (y : {x : X // P.f x = s}) :
    doubleOperator H θ s b a y.val = (realVertical P y.val (d.doubleSection H s b a y)).val ∧
    primeOperator H d.conjugate s a b y.val =
      (realVertical P y.val (d.primeSection H s a b y)).val := by
  obtain ⟨U,ι,⟨e⟩⟩ := adapted_of_bundle P H
  let r := d.relative ha hd
  let c := e y.val
  obtain ⟨h,k⟩ := d.chart_pseudocurvatures r y c a b
  have p := r.related_operators c c.index c.point c.mem a b
  dsimp only at p h k
  rw [h,k,c.at_center,y.property] at p
  have f (v : P.T10 y.val) : D (B × V) (B × V) (c.charts.p c.index) c.point
      (0,c.frame v) = (realVertical P y.val v).val := by
    change c.coordinates.symm (0,c.frame v) = _
    rw [← c.vertical]
    exact c.coordinates.symm_apply_apply _
  rw [f,f] at p
  exact ⟨p.1.symm,p.2.symm⟩

omit [PreconnectedSpace Y] in
private theorem section_zero_iff (s : S) (Z : FiberSections P s) :
    (∀ y, (realVertical P y.val (Z y)).val = 0) ↔ Z = 0 := by
  constructor
  · intro h
    funext y
    have e : realVertical P y.val (Z y) = realVertical P y.val 0 :=
      Subtype.ext (h y)
    rw [realVertical_eq,realVertical_eq] at e
    exact (Bochner.graph10_representative y.val (Z y)).symm.trans
      ((congrArg (graph10 P y.val) e).trans (Bochner.graph10_representative y.val 0))
  · rintro rfl y
    rfl

include ha hd in
/-- The vanishing equivalence on the two concrete Lie brackets.
Total reality is needed on the fiber and imposes no pointwise
independence of values of real sections. -/
theorem operator_zero_iff (hp : d.Preserves H) (s : S) (a b : B) :
    (∀ y : {x : X // P.f x = s}, doubleOperator H θ s b a y.val = 0) ↔
    (∀ y : {x : X // P.f x = s}, primeOperator H d.conjugate s a b y.val = 0) := by
  have e := d.pseudocurvature_zero_iff hp s a b
  rw [← section_zero_iff,← section_zero_iff] at e
  simp only [(fun y => (d.operators ha hd s a b y).1),
    (fun y => (d.operators ha hd s a b y).2)]
  exact e

include ha hd in
theorem prime_zero_of_pseudoFlat (hp : d.Preserves H) (h : PseudoFlat H θ)
    (s : S) (a b : B) (y : {x : X // P.f x = s}) :
    primeOperator H d.conjugate s a b y.val = 0 := by
  apply (d.operator_zero_iff ha hd hp s a b).mp _ y
  intro z
  have hz : P.f z.val ∈ (chartAt B s).source := by rw [z.property]; exact mem_chart_source B s
  rw [doubleOperator,h.mixed s z.val hz a b,smul_zero]

end AdaptedCoordinates.RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian
