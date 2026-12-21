import NonlinearBKNMorphism.Geometry.Correspondence.LiftedCurvature
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-!
# The two pseudocurvatures as sections over a fiber

The real and imaginary parts are obtained from horizontal brackets
with real generators. Total reality is used only on whole sections,
never on their values at one point of the total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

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

local instance conjugateSectionsBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance conjugateSectionsBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance conjugateSectionsBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


namespace AdaptedCoordinates.RealFormData

variable (d : RealFormData P θ)

/-- Membership in the real form, after taking real representatives. -/
def RealAlong (s : S) (W : {x : X // P.f x = s} → B × V) : Prop :=
  ∃ Z ∈ d.k s, ∀ y, W y = (realVertical P y.val (Z y)).val

/-- The part of equation `k_parallel` on constant coordinate axes. -/
def Preserves (H : RealConnection B V P.f) : Prop :=
  ∀ (s : S) (a : B) (W : (x : X) → TangentSpace 𝓘(ℝ,B × V) x),
    (∀ x, P.f x ∈ (chartAt B s).source →
      ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
        (fun y => (⟨y,W y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x ∧
      d.RealAlong (P.f x) (FiberComoment.along P.f W (P.f x))) →
    ∀ x, P.f x ∈ (chartAt B s).source →
      d.RealAlong (P.f x) (FiberComoment.along P.f
        (mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H s a) W) (P.f x))

/-- For a restricted comoment its parallelism already includes
preservation of its real domain. -/
theorem preserves_of_stable
    (domain : ∀ s W, W ∈ m.space s ↔ d.RealAlong s W)
    (h : StableDomain (P := P) H m) : d.Preserves H := by
  intro s a W hW x hx
  have he : m.Admissible W s :=
    fun y hy => ⟨(hW y hy).1,(domain _ _).mpr (hW y hy).2⟩
  exact (domain _ _).mp (h s a W he x hx)

theorem preserves_of_parallel
    (domain : ∀ s W, W ∈ m.space s ↔ d.RealAlong s W)
    (h : m.Parallel H) : d.Preserves H :=
  d.preserves_of_stable domain (stable_of_parallel h)

def realDerivative (H : RealConnection B V P.f) (s : S) (a b : B)
    (y : X) : TangentSpace 𝓘(ℝ,B × V) y :=
  mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H s a) (realGenerator θ d.conjugate s b) y

/-- Projection along the original lift, before imposing preservation. -/
def bracketSection (H : RealConnection B V P.f) (s : S) (a b : B) : FiberSections P s :=
  fun y =>
    let v : B × V := d.realDerivative H s a b y.val
    let L := D (B × V) B P.f y.val
    let w : B × V := H.lift y.val (L v)
    graph10 P y.val ⟨v - w, by
      change L (v - w) = 0
      rw [map_sub,show L w = L v from H.right _ _,sub_self]⟩

theorem bracket_mem (hp : d.Preserves H) (s : S) (a b : B) :
    d.bracketSection H s a b ∈ d.k s := by
  have h (x : X) (hx : P.f x ∈ (chartAt B s).source) :=
    realGenerator_smooth (θ := θ) H d.smooth s b x hx
  have k (t : S) : d.RealAlong t (FiberComoment.along P.f (realGenerator θ d.conjugate s b) t) := by
    rw [along_realGenerator]
    exact ⟨_,d.intrinsic_mem t (baseAxis s b t),fun _ => rfl⟩
  rcases isEmpty_or_nonempty {x : X // P.f x = s} with he|hy
  · rw [show d.bracketSection H s a b = 0 from funext fun z => isEmptyElim z]
    exact (d.k s).zero_mem
  obtain ⟨y⟩ := hy
  have p := hp s a _ (fun x hx => ⟨h x hx,k _⟩) y.val
    (y.property.symm ▸ mem_chart_source B s)
  rw [y.property] at p
  obtain ⟨Z,hZ,e⟩ := p
  have eq : d.bracketSection H s a b = Z := by
    funext z
    have hv : d.realDerivative H s a b z.val = (realVertical P z.val (Z z)).val := e z
    have h₀ : D (B × V) B P.f z.val (d.realDerivative H s a b z.val) = 0 := by
      rw [hv]
      exact (realVertical P z.val (Z z)).property
    apply Eq.trans _ (Bochner.graph10_representative z.val (Z z))
    apply congrArg (graph10 P z.val)
    apply Subtype.ext
    change d.realDerivative H s a b z.val -
      H.lift z.val (D (B × V) B P.f z.val (d.realDerivative H s a b z.val)) =
        (Bochner.realRepresentative z.val (Z z)).val
    rw [h₀,map_zero,sub_zero,hv,realVertical_eq]
  exact eq.symm ▸ hZ

def realPart (H : RealConnection B V P.f) (s : S) (a b : B) : FiberSections P s :=
  (2 : ℝ)⁻¹ • (-d.bracketSection H s a b - d.bracketSection H s (Complex.I • a) (Complex.I • b))

def imagPart (H : RealConnection B V P.f) (s : S) (a b : B) : FiberSections P s :=
  (2 : ℝ)⁻¹ • (d.bracketSection H s a (Complex.I • b) - d.bracketSection H s (Complex.I • a) b)

theorem parts_mem (hp : d.Preserves H) (s : S) (a b : B) :
    d.realPart H s a b ∈ d.k s ∧ d.imagPart H s a b ∈ d.k s := by
  have h := d.bracket_mem hp s
  exact ⟨(d.k s).smul_mem _ ((d.k s).sub_mem ((d.k s).neg_mem (h _ _)) (h _ _)),
    (d.k s).smul_mem _ ((d.k s).sub_mem (h _ _) (h _ _))⟩

/-- Holomorphic axis first in both definitions. -/
def doubleSection (H : RealConnection B V P.f) (s : S) (b a : B) : FiberSections P s :=
  d.realPart H s a b + Complex.I • d.imagPart H s a b

def primeSection (H : RealConnection B V P.f) (s : S) (a b : B) : FiberSections P s :=
  d.realPart H s a b - Complex.I • d.imagPart H s a b

/-- The graph of conjugation on the complex span of the real form. -/
def Conjugate (s : S) (A B : FiberSections P s) : Prop :=
  ∃ U ∈ d.k s, ∃ V ∈ d.k s, A = U + Complex.I • V ∧ B = U - Complex.I • V

theorem conjugate_symm {s : S} {Z W : FiberSections P s}
    (h : d.Conjugate s Z W) : d.Conjugate s W Z := by
  obtain ⟨U,hU,V,hV,rfl,rfl⟩ := h
  refine ⟨U,hU,-V,(d.k s).neg_mem hV,?_,?_⟩
  · rw [smul_neg,sub_eq_add_neg]
  · rw [smul_neg,sub_neg_eq_add]

theorem conjugate_unique_image {s : S} {Z W W' : FiberSections P s}
    (h : d.Conjugate s Z W) (h' : d.Conjugate s Z W') : W = W' := by
  obtain ⟨U,hU,V,hV,e,rfl⟩ := h
  obtain ⟨U',hU',V',hV',e',rfl⟩ := h'
  have eq : Complex.I • (V - V') = U' - U := by
    rw [smul_sub]
    have h := e.symm.trans e'
    rw [← add_sub_cancel_left U (Complex.I • V),h]
    abel
  have hv := d.totallyReal s _ ((d.k s).sub_mem hV hV')
    (by rw [eq]; exact (d.k s).sub_mem hU' hU)
  have hu : U' = U := sub_eq_zero.mp (by rw [← eq,hv,smul_zero])
  rw [sub_eq_zero.mp hv,hu]

theorem conjugate_zero_iff {s : S} {Z W : FiberSections P s}
    (h : d.Conjugate s Z W) : Z = 0 ↔ W = 0 := by
  have z : d.Conjugate s 0 0 :=
    ⟨0,(d.k s).zero_mem,0,(d.k s).zero_mem,by simp,by simp⟩
  exact ⟨fun e => d.conjugate_unique_image h (by rwa [e]),
    fun e => d.conjugate_unique_image (d.conjugate_symm h) (by rwa [e])⟩

/-- Conjugation is an equality of sections, after interchanging
the two base directions. -/
theorem pseudocurvature_conjugate (hp : d.Preserves H) (s : S) (a b : B) :
    d.Conjugate s (d.doubleSection H s b a) (d.primeSection H s a b) := by
  obtain ⟨h₁,h₂⟩ := d.parts_mem hp s a b
  exact ⟨_,h₁,_,h₂,rfl,rfl⟩

theorem pseudocurvature_zero_iff (hp : d.Preserves H) (s : S) (a b : B) :
    d.doubleSection H s b a = 0 ↔ d.primeSection H s a b = 0 :=
  d.conjugate_zero_iff (d.pseudocurvature_conjugate hp s a b)

section Charts

variable {s : S} (r : RelativePair H θ d.conjugate)
    {U : Opens (B × V)} {ι : Type l} (y : {x : X // P.f x = s})
    (c : AdaptedCoordinates (P := P) H y.val U ι)

theorem read_bracket (a b : B) :
    ((r.coefficientPair c).realBracket a b c.index).val c.point =
      c.frame (d.bracketSection H s a b y) := by
  have p := ((r.related_lift c a).lie (r.related_gen c b)).read c.index c.mem
  rw [c.at_center,y.property] at p
  have hv : D (B × V) B P.f y.val (d.realDerivative H s a b y.val) = 0 := by
    rw [← c.projection]
    exact congrArg Prod.fst p
  apply r.read_lie
  rw [y.property,realVertical_eq,bracketSection,Bochner.realRepresentative_graph10]
  change d.realDerivative H s a b y.val = d.realDerivative H s a b y.val -
    H.lift y.val (D (B × V) B P.f y.val (d.realDerivative H s a b y.val))
  rw [hv,map_zero,sub_zero]

/-- The intrinsic sections evaluate to the two local mixed coefficients
of Lemma 4.9 in every adapted chart, independently of preservation. -/
theorem chart_pseudocurvatures (a b : B) :
    let q := r.coefficientPair c
    q.Gdouble c.index c.point b a = c.frame (d.doubleSection H s b a y) ∧
    q.Gprime c.index c.point a b = c.frame (d.primeSection H s a b y) := by
  let q := r.coefficientPair c
  have e (v w : B) : (q.realBracket v w c.index).val c.point =
      c.frame (d.bracketSection H s v w y) := d.read_bracket r y c v w
  have u : (q.realMixed a b c.index).val c.point = c.frame (d.realPart H s a b y) := by
    change (2 : ℂ)⁻¹ • (-(q.realBracket a b c.index).val c.point -
      (q.realBracket (Complex.I • a) (Complex.I • b) c.index).val c.point) =
      c.frame ((2 : ℝ)⁻¹ • (-d.bracketSection H s a b y -
        d.bracketSection H s (Complex.I • a) (Complex.I • b) y))
    rw [e,e,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,map_smul,map_sub,map_neg]
  have v : (q.imagMixed a b c.index).val c.point = c.frame (d.imagPart H s a b y) := by
    change (2 : ℂ)⁻¹ • ((q.realBracket a (Complex.I • b) c.index).val c.point -
      (q.realBracket (Complex.I • a) b c.index).val c.point) =
      c.frame ((2 : ℝ)⁻¹ • (d.bracketSection H s a (Complex.I • b) y -
        d.bracketSection H s (Complex.I • a) b y))
    rw [e,e,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,map_smul,map_sub]
  have p := q.mixed_parts c.index c.point c.mem a b
  rw [u,v,← map_smul,← map_add,← map_sub] at p
  exact p


variable [PreconnectedSpace Y]

/-- Whole-fiber vanishing can be tested in the actual coordinate systems.
The two tests quantify over arbitrary adapted charts at every point. -/
theorem chart_zero_iff (hp : d.Preserves H) (s : S) (a b : B) :
    (∀ (y : {x : X // P.f x = s}) (U : Opens (B × V)) (ι : Type v)
      (c : AdaptedCoordinates (P := P) H y.val U ι),
      (r.coefficientPair c).Gdouble c.index c.point b a = 0) ↔
    (∀ (y : {x : X // P.f x = s}) (U : Opens (B × V)) (ι : Type v)
      (c : AdaptedCoordinates (P := P) H y.val U ι),
      (r.coefficientPair c).Gprime c.index c.point a b = 0) := by
  obtain ⟨U,ι,⟨e⟩⟩ := adapted_of_bundle P H
  constructor
  · intro h y W J c
    have hz : d.doubleSection H s b a = 0 := by
      funext z
      apply (e z.val).frame.injective
      rw [← (d.chart_pseudocurvatures r z (e z.val) a b).1,h]
      exact (map_zero (e z.val).frame).symm
    rw [(d.chart_pseudocurvatures r y c a b).2,(d.pseudocurvature_zero_iff hp s a b).mp hz]
    exact map_zero c.frame
  · intro h y W J c
    have hz : d.primeSection H s a b = 0 := by
      funext z
      apply (e z.val).frame.injective
      rw [← (d.chart_pseudocurvatures r z (e z.val) a b).2,h]
      exact (map_zero (e z.val).frame).symm
    rw [(d.chart_pseudocurvatures r y c a b).1,(d.pseudocurvature_zero_iff hp s a b).mpr hz]
    exact map_zero c.frame

/-- Lemma 4.10 in the two independently chosen directions. The required
chart family and the conjugate Higgs field are both obtained from the
bundle, the given real form and the original quotient lifting conditions. -/
theorem mixed_conjugation (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H)) (hp : d.Preserves H)
    (s : S) (a b : B) :
    d.Conjugate s (d.doubleSection H s b a) (d.primeSection H s a b) ∧
    (d.doubleSection H s b a = 0 ↔ d.primeSection H s a b = 0) ∧
    (∀ (y : {x : X // P.f x = s}) (U : Opens (B × V)) (ι : Type v)
      (c : AdaptedCoordinates (P := P) H y.val U ι),
      let q := (d.relative ha hd).coefficientPair c
      q.Gdouble c.index c.point b a = c.frame (d.doubleSection H s b a y) ∧
      q.Gprime c.index c.point a b = c.frame (d.primeSection H s a b y)) :=
  ⟨d.pseudocurvature_conjugate hp s a b,d.pseudocurvature_zero_iff hp s a b,
   fun y _ _ c => d.chart_pseudocurvatures (d.relative ha hd) y c a b⟩

end Charts
end AdaptedCoordinates.RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian
