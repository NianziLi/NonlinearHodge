import NonlinearBKNMorphism.Geometry.Subfibrations.SplitTransgression
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitRelativeClosed
import NonlinearBKNMorphism.Geometry.Correspondence.FiberAdapted
import NonlinearBKNMorphism.Geometry.Correspondence.BundleContinuity

/-!
# Split degree from the actual Higgs pair and fiber comoment

The rotated shift is one of the real generators in a doubled,
rotated base direction. Its ambient Hamiltonian is supplied by the
fiber comoment. The restriction of the inducing form to each immersed
fiber is closed by the relative Kähler condition.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]


namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42




open Coupling.Global MeasureTheory MetricTensor

local instance splitComomentSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance splitComomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance splitComomentBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance splitComomentFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W


open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (ha : FiberAdapted θ θbar m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

private theorem rotated_intrinsic (x : X) (b : B) :
    intrinsic θ θbar x (Complex.I • (b + b)) =
    Complex.I • (θ.field x b + θbar x (baseBar b)) := by
  simp only [intrinsic,map_smulₛₗ,RingHom.id_apply,Complex.conj_I,neg_smul,map_neg,map_add]
  module

theorem rotated_shift (x : X) (b : B) :
    (P.J x (shift (I₀) (θ₀) (A₀) x b)).val =
      realField θ θbar (Complex.I • (b + b)) x := by
  rw [shift_eq,shifted_anti,realField,rotated_intrinsic,realVertical_I]
  have he : realVertical P x (θ.field x b + θbar x (baseBar b)) =
      (realHiggs P θ).theta x b + realVertical P x (θbar x (baseBar b)) := by
    apply Subtype.ext
    exact vr_add _ _
  rw [he]

include ha law ind in
theorem fiberHamiltonian_of_comoment :
    FiberHamiltonian (I₀) (θ₀) (A₀) Ω := by
  intro s b
  let a := axisCoord s (Complex.I • (b+b))
  let Y₀ := realGenerator θ θbar s a
  have hd : m.Admissible Y₀ s := (fiberAdapted_iff.mp ha).admissible R hs s a
  refine ⟨m.value Y₀,?_⟩
  intro x hx
  have he := (relativeLaw_iff ind).mp law s Y₀ hd x (hx.symm ▸ mem_chart_source B s)
  refine ⟨he.1,fun v => ?_⟩
  have hy : Y₀ x = realField θ θbar (Complex.I • (b+b)) x := by
    unfold Y₀ realGenerator a
    rw [hx,center_axis]
    rfl
  rw [rotated_shift,← hy]
  exact he.2 v.val v.property

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)



variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace W (U s)]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice W (U s) (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ s y v, D W (B × W) (Z s).incl y (Complex.I • v) =
      Complex.I • D W (B × W) (Z s).incl y v)

local instance splitComomentFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

include ind hΩ in
omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)] in
theorem closed_slice (s : S) : ClosedTwo (Z s).omega := by
  have he : (Z s).omega = pullTwo W (F.u ∘ (Z s).incl) Ω := by
    funext y
    unfold FiberSlice.omega pullTwo
    erw [mfderiv_comp y ((F.smooth _).mdifferentiableAt (by simp))
      (((Z s).smooth y).mdifferentiableAt (by simp))]
    rfl
  rw [he]
  intro n p U ho hp t ht
  exact closedTwo_of_fiber ind hΩ (f := F.u ∘ (Z s).incl)
    (F.smooth.comp (Z s).smooth) (Z s).projects p U ho hp t ht

include ha law hol

/-- Lemma 5.23 for an inducing two-form and a smooth adapted Higgs
pair. The split metric and the fiber potentials are constructed. -/
theorem thetaDegree_of_comoment (hl : 0 < l) :
    let G := H.splitForm Ω η l
    let hG := H.hermitian_of_induces ind hΩ hη hl
    (∫ x, F.thetaTrace (θ₀) (A₀) (verticalModel g) (unitaryFrame G hG) x / (a₀ : ℝ)
      ∂wedgeVolume G hG) = 0 := by
  let hG := H.hermitian_of_induces ind hΩ hη hl
  exact thetaDegree_zero hη hG
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    Z hol (closed_slice ind hΩ Z) (fun _ => fiberHamiltonian_of_comoment hs ha law ind)
    (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ))
    _ (unitaryFrame_spec _ hG) hl

include hζ in
/-- Remark 5.24 with two independent adapted Higgs pairs. The pure
source connection and the inducing form are held fixed. -/
theorem degree_independent_of_higgs
    {τ : AlmostHiggsField P} {τbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (ht : SmoothConjugateField P τbar) (hb : FiberAdapted τ τbar m)
    (hn : 0 < a₀) (hl : 0 < l) :
    let G := H.splitForm Ω η l
    let hG := H.hermitian_of_induces ind hΩ hη hl
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ G hG =
      F.exteriorDegree (realHiggs P τ) (shiftedHorizontal P R τ τbar ht)
        (verticalModel g) Ω ζ G hG := by
  have hG := H.hermitian_of_induces ind hΩ hη hl
  obtain ⟨L⟩ := PureLift.exists_orthogonalLift hη hG
  have he {α : AlmostHiggsField P} {β : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
      (hβ : SmoothConjugateField P β) (hα : FiberAdapted α β m) :
      F.exteriorDegree (realHiggs P α) (shiftedHorizontal P R α β hβ)
        (verticalModel g) Ω ζ (H.splitForm Ω η l) hG = L.horizontalDegree hG ζ := by
    refine L.exteriorDegree_eq_horizontal hη hG
      (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
      ?_ hΩ hζ Z hol (closed_slice ind hΩ Z)
      (fun _ => fiberHamiltonian_of_comoment hβ hα law ind)
      (bundle_continuousData P R α β hβ (Graphs.continuousForm_of_smooth hΩ)) hn hl
    intro x b v
    rw [shifted_unshift]
    exact ind.orthogonal x b v
  exact (he hs ha).trans (he ht hb).symm

include hζ in
/-- Lemma 5.33 for the induced metric. Both degrees are exterior
integrals, and the scaling factor is independent of the immersion. -/
theorem combined_degree_of_comoment (hn : 0 < n₀) (hl : 0 < l) :
    ∃ L : F.OrthogonalLift Ω,
      F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * L.transgressedDegree hη Z ζ := by
  have hG := H.hermitian_of_induces ind hΩ hη hl
  obtain ⟨L⟩ := PureLift.exists_orthogonalLift hη hG
  refine ⟨L, L.combined_transgressed_degree hη hG
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    ?_ hΩ hζ Z hol (closed_slice ind hΩ Z) (fun _ => fiberHamiltonian_of_comoment hs ha law ind)
    (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ)) hn hl⟩
  intro x b v
  rw [shifted_unshift]
  exact ind.orthogonal x b v

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
