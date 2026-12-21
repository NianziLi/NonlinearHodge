import NonlinearBKNMorphism.Geometry.Correspondence.NaturalTensors

/-!
# Geometric adaptedness on a whole fiber

For a smooth conjugate field the comoment domain test is pointwise
on the base. The two real fields comprising a conjugate pair are
recovered intrinsically from the Higgs fields, and comparison with
a shifted connection supplies smoothness over the whole base chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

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
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open GeometricData SmoothMorphism Transgression Filter

variable {m : FiberComoment B V P.f}

def realField (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (b : B) (y : X) : TangentSpace 𝓘(ℝ,B × V) y :=
  (realVertical P y (intrinsic θ θbar y b)).val

/-- Only the fiberwise values on the real subspace enter this test. -/
def FiberDomain (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) : Prop :=
  ∀ s b, FiberComoment.along P.f (realField θ θbar b) s ∈ m.space s

/-- The two real components of each pair over a single fiber. -/
def FiberAdapted (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) : Prop :=
  ∀ (s : S) (b : B), ∃ X₀ Y₀ : (y : {x : X // P.f x = s}) → P.T10 y.val,
    (fun y : {x : X // P.f x = s} => ((realVertical P y.val (X₀ y)).val : B × V)) ∈ m.space s ∧
    (fun y : {x : X // P.f x = s} => ((realVertical P y.val (Y₀ y)).val : B × V)) ∈ m.space s ∧
    ∀ y : {x : X // P.f x = s}, θ.field y.val b = X₀ y + Complex.I • Y₀ y ∧
      θbar y.val (baseBar b) = -X₀ y + Complex.I • Y₀ y

theorem fiberAdapted_iff : FiberAdapted θ θbar m ↔ FiberDomain θ θbar m := by
  constructor
  · intro h s b
    obtain ⟨X₀,Y₀,hx,_,eq⟩ := h s b
    have e : FiberComoment.along P.f (realField θ θbar b) s =
        (fun y : {x : X // P.f x = s} => ((realVertical P y.val (X₀ y)).val : B × V)) := by
      funext y
      have he : intrinsic θ θbar y.val b = X₀ y := by
        rw [intrinsic,(eq y).1,(eq y).2]
        module
      exact congrArg (fun z => (realVertical P y.val z).val) he
    rwa [e]
  · intro h s b
    refine ⟨fun y => intrinsic θ θbar y.val b,fun y => -intrinsic θ θbar y.val (Complex.I • b),
      h s b,?_,?_⟩
    · have he : (fun y : {x : X // P.f x = s} =>
          ((realVertical P y.val (-intrinsic θ θbar y.val (Complex.I • b))).val : B × V)) =
          -FiberComoment.along P.f (realField θ θbar (Complex.I • b)) s :=
        funext fun y => vr_neg (intrinsic θ θbar y.val (Complex.I • b)).val
      rw [he]
      exact (m.space s).neg_mem (h s (Complex.I • b))
    · intro y
      rw [smul_neg,← sub_eq_add_neg,← sub_eq_add_neg]
      exact intrinsic_parts y.val b

private theorem negative_smooth (hs : SmoothConjugateField P θbar) :
    SmoothConjugateField P (-θbar) := by
  intro a x ha
  obtain ⟨h₁,h₂⟩ := hs a x ha
  unfold SmoothComplexAt SmoothTangentAt at *
  constructor
  · change ContMDiffAt _ _ _ (fun y => chartD B V x y (-vr (θbar y (a y)).val)) _
    simp only [map_neg]
    exact h₁.neg
  · change ContMDiffAt _ _ _ (fun y => chartD B V x y (-vi (θbar y (a y)).val)) _
    simp only [map_neg]
    exact h₂.neg

theorem real_shift_difference (x : X) (b : B) :
    realShift P θ (-θbar) x b = (2 : ℝ) • realField θ θbar b x := by
  change vr (θ.field x b).val + (-vr (θbar x (baseBar b)).val) = _
  rw [← vr_neg,← vr_add,← Submodule.coe_neg,← Submodule.coe_add]
  have h : θ.field x b + -(θbar x (baseBar b)) =
      intrinsic θ θbar x b + intrinsic θ θbar x b := by
    unfold intrinsic
    module
  rw [h,Submodule.coe_add,vr_add,two_smul]
  rfl

theorem realGenerator_smooth (H : RealConnection B V P.f) (hs : SmoothConjugateField P θbar)
    (r : S) (a : B) (x : X) (hx : P.f x ∈ (chartAt B r).source) :
    ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,realGenerator θ θbar r a y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x := by
  let _ := realBaseSmooth B S
  let K := totalConnection P H θ (-θbar) (negative_smooth hs)
  have h₁ := horizontal_smooth (P := P) (K := K) hx a
  have h₂ := horizontal_smooth (P := P) (K := H) hx a
  have hd := (contMDiffAt_const (c := (2 : ℝ)⁻¹) (I := 𝓘(ℝ,B × V))
    (x := x) (n := ∞)).smul_section (h₁.sub_section h₂)
  apply hd.congr_of_eventuallyEq
  filter_upwards with y
  let b := baseAxis r a (P.f y)
  change (⟨y,realGenerator θ θbar r a y⟩ : TangentBundle 𝓘(ℝ,B × V) X) =
    ⟨y,(2 : ℝ)⁻¹ • (H.lift y b + realShift P θ (-θbar) y b - H.lift y b)⟩
  rw [add_sub_cancel_left,real_shift_difference,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

theorem along_realGenerator (s r : S) (b : B) :
    FiberComoment.along P.f (realGenerator θ θbar r b) s =
      FiberComoment.along P.f (realField θ θbar (baseAxis r b s)) s := by
  funext y
  change realGenerator θ θbar r b y.val = realField θ θbar (baseAxis r b s) y.val
  unfold realGenerator
  rw [y.property]
  rfl

theorem FiberDomain.admissible (h : FiberDomain θ θbar m) (H : RealConnection B V P.f)
    (hs : SmoothConjugateField P θbar) (r : S) (b : B) :
    m.Admissible (realGenerator θ θbar r b) r := by
  intro y hy
  refine ⟨realGenerator_smooth H hs r b y hy,?_⟩
  rw [along_realGenerator]
  exact h _ _

theorem fiberDomain_of_admissible
    (h : ∀ x b, m.Admissible (realGenerator θ θbar (P.f x) b) (P.f x)) :
    FiberDomain θ θbar m := by
  intro s b
  by_cases hy : ∃ y, P.f y = s
  · obtain ⟨y,rfl⟩ := hy
    have e := (h y (axisCoord (P.f y) b) y (mem_chart_source _ _)).2
    rwa [along_realGenerator,center_axis] at e
  · have e : FiberComoment.along P.f (realField θ θbar b) s = 0 := by
      funext y
      exact (hy ⟨y.val,y.property⟩).elim
    rw [e]
    exact (m.space _).zero_mem


section Geometry

variable [Nontrivial F] [FiniteDimensional ℂ F]
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (hH : ∀ x, (q x).charts.RelativeHol (lifts (P := P) H (P.f x)))
    (hR : ∀ x, (q x).charts.RelativeHol (generators θ θbar (P.f x)))
    (hp : m.Parallel H) (he : Equivariant g m)
    (hl : RelativeLaw g m) (hw : PreservesFiberForm g H)
    (h : ∀ x, (q x).Harmonic θ θbar)

include q hH hR hp he hl hw h in
theorem adapted_iff_admissible :
    SmoothConjugateField P θbar ∧ FiberAdapted θ θbar m ↔
      ∀ x b, m.Admissible (realGenerator θ θbar (P.f x) b) (P.f x) := by
  constructor
  · rintro ⟨hs,ha⟩ x b
    exact (fiberAdapted_iff.mp ha).admissible H hs _ _
  · intro ha
    let axes (x : X) : HolomorphicAxes H θ θbar m x (U x) (ι x) := ⟨q x,hH x,hR x,ha x⟩
    exact ⟨(HarmonicCharts.of_operators axes hp he hl hw h).conjugate,
      fiberAdapted_iff.mpr (fiberDomain_of_admissible ha)⟩

include q hH hR hp he hl hw h in
def HarmonicCharts.of_fiberAdapted (hs : SmoothConjugateField P θbar)
    (ha : FiberAdapted θ θbar m) : HarmonicCharts g H θ θbar U ι :=
  HarmonicCharts.of_operators (fun x => ⟨q x,hH x,hR x,(fiberAdapted_iff.mp ha).admissible H hs _⟩)
    hp he hl hw h

end Geometry

end NonlinearBKNMorphism.Graphs.Hamiltonian
