import NonlinearBKNMorphism.Geometry.Correspondence.RelativeBrackets

/-!
# Vertical generators and the direct image of the vertical tangent bundle

The fiber coefficients are holomorphic exactly when the vertical (1,0)
generators define sections of the direct image on the base charts.
The equivalent quotient bracket criterion permits arbitrary smooth
representatives over projectable axes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {U : Opens (B × F)} {ι : Type j} {x : X}
  (q : AdaptedCoordinates (P := P) H x U ι)

local notation "E" => B × V
local notation "G" => B × F
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IG" => 𝓘(ℝ,B × F)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


open private HolomorphicAxes.rotate from NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti

set_option maxHeartbeats 900000

variable {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

def fiberReading (R : (y : X) → B → P.T10 y) (b : B) (z : F) : F :=
  let y := q.charts.p q.index (q.point.1,z)
  (D E G (q.charts.p q.index).symm y (realVertical P y (R y b)).val).2

theorem fiberReading_vec (R : (y : X) → B → P.T10 y) (b : B) {z : F}
    (hz : (q.point.1,z) ∈ U) :
    let y := q.charts.p q.index (q.point.1,z)
    let C := D E G (q.charts.p q.index).symm y
    C (vr (R y b).val) = (0,q.fiberReading R b z) ∧
      C (vi (R y b).val) = (0,-(Complex.I • q.fiberReading R b z)) := by
  let y := q.charts.p q.index (q.point.1,z)
  let C := D E G (q.charts.p q.index).symm y
  let v := realVertical P y (R y b)
  have hr := HolomorphicAxes.rotate q q.index hz v
  have hv : C v.val = (0,q.fiberReading R b z) := Prod.ext hr.1 rfl
  have hi : vi (R y b).val = -(P.J y v).val := by
    obtain ⟨a,ha⟩ := (R y b).property
    have he : v = a := Subtype.ext (by change vr (R y b).val = _; rw [ha]; rfl)
    rw [he,ha]
    rfl
  refine ⟨hv,?_⟩
  change C (vi (R y b).val) = _
  erw [hi,map_neg,show C (P.J y v).val = Complex.I • C v.val from hr.2,hv]
  simp

theorem fiberReading_intrinsic {z : F} (hz : (q.point.1,z) ∈ U) (b : B) :
    q.fiberReading (Hamiltonian.intrinsic θ θbar) b z =
      (q.charts.push (generators θ θbar (P.f x)) b q.index (q.point.1,z)).2 := by
  let y := q.charts.p q.index (q.point.1,z)
  let C := D E G (q.charts.p q.index).symm y
  change (C (realVertical P y (Hamiltonian.intrinsic θ θbar y b)).val).2 =
    (C (realVertical P y (Hamiltonian.intrinsic θ θbar y
      (baseAxis (P.f x) (axisCoord (P.f x) b) (P.f y)))).val).2
  rw [show P.f y = P.f x from q.center_fiber hz,center_axis]

variable {W : X → Opens (B × F)} {J : X → Type j}
  (c : (y : X) → AdaptedCoordinates (P := P) H y (W y) (J y))

theorem preserves_vertical {R : (y : X) → B → P.T10 y}
    (hr : ∀ x b, DifferentiableAt ℂ ((c x).fiberReading R b) (c x).point.2) :
    PreservesAnti P (fun y b => (P.T01 y).mkQ (R y b).val) := by
  intro y a L hL hq
  let d := c y
  let b := a (P.f y)
  let i := d.index
  let t := d.point
  apply d.class_bracket hL (u := 0) (v := 0) (hr y b) ((hr y b).const_smul Complex.I).neg
  have hn : Tendsto (d.charts.p i) (𝓝 t) (𝓝 y) := by
    simpa only [i,t,d.at_center] using (d.charts.forward d.mem d.index).continuousAt.tendsto
  have h : Tendsto (fun z => (t.1,z)) (𝓝 t.2) (𝓝 t) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [h.eventually ((W y).isOpen.eventually_mem d.mem),
    h.eventually (hn.eventually hq)] with z hz ez
  let w := d.charts.p i (t.1,z)
  have ec : (P.T01 w).mkQ (L w) = (P.T01 w).mkQ (R w (a (P.f w))).val := ez
  rw [show P.f w = P.f y from d.center_fiber hz] at ec
  exact ⟨_,ec,d.fiberReading_vec R b hz⟩

theorem intrinsic_reading (hh : q.charts.RelativeHol (generators θ θbar (P.f x)))
    (b : B) : DifferentiableAt ℂ (q.fiberReading (Hamiltonian.intrinsic θ θbar) b) q.point.2 := by
  apply (hh b q.index q.point q.mem).congr_of_eventuallyEq
  have h : Tendsto (fun z => (q.point.1,z)) (𝓝 q.point.2) (𝓝 q.point) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [h.eventually (U.isOpen.eventually_mem q.mem)] with z hz
  exact q.fiberReading_intrinsic hz b

theorem preserves_intrinsic
    (hh : ∀ y, (c y).charts.RelativeHol (generators θ θbar (P.f y))) :
    PreservesAnti P (fun y b => (P.T01 y).mkQ (Hamiltonian.intrinsic θ θbar y b).val) :=
  preserves_vertical c (fun y => (c y).intrinsic_reading (hh y))

include H in
theorem smooth_intrinsic_axis (hs : SmoothConjugateField P θbar)
    (s : S) (b : B) (y : X) (hy : P.f y ∈ (chartAt B s).source) :
    SmoothComplexAt B V
      (fun z => (Hamiltonian.intrinsic θ θbar z (baseAxis s b (P.f z))).val) y := by
  let R := fun z => Hamiltonian.intrinsic θ θbar z (baseAxis s b (P.f z))
  let v := fun z => realVertical P z (R z)
  have h : SmoothTangentAt B V (fun z => (v z).val) y :=
    (ConnectionFields.section_iff _ _).mpr (realGenerator_smooth H hs s b y hy)
  refine ⟨h,?_⟩
  have hj := P.smooth_J v y h
  have hi : (fun z => vi (R z).val) = (fun z => -(P.J z (v z)).val) := by
    funext z
    obtain ⟨a,ha⟩ := (R z).property
    have he : v z = a := Subtype.ext (by change vr (R z).val = _; rw [ha]; rfl)
    rw [he,ha]
    rfl
  change SmoothTangentAt B V (fun z => vi (R z).val) y
  rw [hi]
  unfold SmoothTangentAt
  simp only [map_neg]
  exact hj.neg

/-- A test on arbitrary germ representatives is equivalent to the local
test with the given generators in one family of adapted charts. -/
theorem relative_generators_iff (hs : SmoothConjugateField P θbar) :
    (∀ y, (c y).charts.RelativeHol (generators θ θbar (P.f y))) ↔
      PreservesAnti P (fun y b => (P.T01 y).mkQ (Hamiltonian.intrinsic θ θbar y b).val) := by
  refine ⟨preserves_intrinsic c,fun h y => (c y).relative_generators hs ?_⟩
  intro s b x hx
  exact h x (baseAxis s b) _ (smooth_intrinsic_axis (H := H) hs s b x hx)
    (Eventually.of_forall fun _ => rfl)

theorem relative_generators_iff_axis (hs : SmoothConjugateField P θbar) :
    (∀ y, (c y).charts.RelativeHol (generators θ θbar (P.f y))) ↔
      GeneratorHolomorphic P θ θbar := by
  constructor
  · intro hh s b y hy
    exact (preserves_intrinsic c hh) y (baseAxis s b) _
      (smooth_intrinsic_axis (H := H) hs s b y hy) (Eventually.of_forall fun _ => rfl)
  · exact fun h y => (c y).relative_generators hs h

/-- The generators as sections of the direct image in Definition 2.1. -/
def GeneratorSections (P : ComplexFiberBundleOver B V X S Y)
    (θ : AlmostHiggsField P) (θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y) : Prop :=
  ∀ s : S, ∀ b : B,
    P.IsSection ⟨(chartAt B s).source,(chartAt B s).open_source⟩
      (fun y _ => Hamiltonian.intrinsic θ θbar y (baseAxis s b (P.f y)))

include H in
theorem generator_sections (hs : SmoothConjugateField P θbar)
    (hh : GeneratorHolomorphic P θ θbar) :
    GeneratorSections P θ θbar := by
  intro s b y hy
  exact ⟨_,smooth_intrinsic_axis (H := H) hs s b y hy,hh s b y hy,
    univ,isOpen_univ,mem_univ _,fun _ _ _ => rfl⟩

theorem generator_brackets (hs : GeneratorSections P θ θbar) :
    GeneratorHolomorphic P θ θbar := by
  intro s b y hy
  obtain ⟨R,_,hr,O,hO,hyo,e⟩ := hs s b y hy
  let L := fun z => (Hamiltonian.intrinsic θ θbar z (baseAxis s b (P.f z))).val
  have he : ∀ᶠ z in 𝓝 y, L z = (R z).val := by
    filter_upwards [hO.mem_nhds hyo,(P.smooth y).continuousAt.preimage_mem_nhds
      ((chartAt B s).open_source.mem_nhds hy)] with z hz ez
    exact congrArg Subtype.val (e z hz ez)
  intro Z hZ
  obtain ⟨a,ha⟩ := hr Z hZ
  refine ⟨a,fun g hg => ?_⟩
  have h : fieldAction B V L g =ᶠ[𝓝 y] fieldAction B V (fun z => (R z).val) g :=
    he.mono fun z hz => congrArg (fun w => tangentAction B V z w g) hz
  have hd := h.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,ℂ))
  change tangentAction B V y a.val g =
    tangentAction B V y (Z y).val (fieldAction B V L g) -
      tangentAction B V y (L y) (fieldAction B V (fun z => (Z z).val) g)
  rw [he.self_of_nhds,ha g hg]
  unfold fieldAction tangentAction scalarD
  unfold fieldAction tangentAction scalarD at hd
  erw [hd]
  rfl

theorem relative_generators_iff_sections (hs : SmoothConjugateField P θbar) :
    (∀ y, (c y).charts.RelativeHol (generators θ θbar (P.f y))) ↔
      GeneratorSections P θ θbar :=
  (relative_generators_iff_axis c hs).trans
    ⟨generator_sections (H := H) hs,generator_brackets⟩
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
