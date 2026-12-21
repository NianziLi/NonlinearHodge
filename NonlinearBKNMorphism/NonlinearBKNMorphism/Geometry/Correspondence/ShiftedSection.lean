import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import NonlinearBKNMorphism.Geometry.Correspondence.BundleSection
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormConjugation

/-!
# The Higgs norm and the two shifted connections on sections

The construction uses the original smooth operators on the bundle. The
two shifts have opposite signs on the holomorphic and antiholomorphic
summands. Their vertical extensions are pulled back along the section
before taking the difference of their traces.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Sections Graphs Graphs.Hamiltonian
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f) (A : AlmostConnection P) (D : QuotientDbar P)
  (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hs : SmoothConjugateField P θbar)

set_option maxHeartbeats 800000

/-- Lemma 4.1 in any decomposition of the two evaluations on the fiber. -/
theorem section_higgs_norm (s : S) (a : B) (X₀ Y₀ : P.T10 (u.map s))
    (ht : θ.field (u.map s) a = X₀ + Complex.I • Y₀)
    (hb : θbar (u.map s) (baseBar a) = -X₀ + Complex.I • Y₀) :
    verticalNormSq g (u.map s) (θbar (u.map s) (baseBar a)) -
      verticalNormSq g (u.map s) (higgsRestriction P u θ s a) =
    4 * g.omegaRel.form (u.map s) (realVertical P (u.map s) X₀) (realVertical P (u.map s) Y₀) := by
  let M := verticalModel g (u.map s)
  rw [higgsRestriction_apply, ht, hb, ← fiberCoordinates_norm M, ← fiberCoordinates_norm M,
    map_add, map_add, map_neg, map_smul, Coupling.higgs_norm_identity]
  change 4 * (inner ℂ (M.toEuclidean (realVertical P (u.map s) X₀))
    (M.toEuclidean (realVertical P (u.map s) Y₀))).im = _
  rw [M.isometric, fiberHermitian_im]

/-- The real and imaginary fields are recovered from the Higgs pair itself.
For a real form they belong to the prescribed space by `RealFormData.intrinsic_mem`. -/
theorem section_higgs_norm_intrinsic (s : S) (a : B) :
    let x := u.map s
    let X₀ := intrinsic θ θbar x a
    let Y₀ := -intrinsic θ θbar x (Complex.I • a)
    verticalNormSq g x (θbar x (baseBar a)) -
      verticalNormSq g x (higgsRestriction P u θ s a) =
    4 * g.omegaRel.form x (realVertical P x X₀) (realVertical P x Y₀) := by
  obtain ⟨ht,hb⟩ := intrinsic_parts (θ := θ) (θbar := θbar) (u.map s) a
  exact section_higgs_norm g u θ θbar s a _ _
    (by rw [smul_neg, ← sub_eq_add_neg]; exact ht)
    (by rw [smul_neg, ← sub_eq_add_neg]; exact hb)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space X]
  [SecondCountableTopology X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem smooth_negative {Z : (x : X) → ComplexTangent B V x} {x : X}
    (h : SmoothComplexAt B V Z x) : SmoothComplexAt B V (fun y => -Z y) x := by
  obtain ⟨hr,hi⟩ := h
  unfold SmoothTangentAt at hr hi
  constructor
  · change ContMDiffAt _ _ _ (fun y => chartD B V x y (-vr (Z y))) _
    simp only [map_neg]
    exact hr.neg
  · change ContMDiffAt _ _ _ (fun y => chartD B V x y (-vi (Z y))) _
    simp only [map_neg]
    exact hi.neg

def oppositeHiggs : AlmostHiggsField P where
  field x := -θ.field x
  smooth a x h := smooth_negative (θ.smooth a x h)

include hs in
private theorem smoothOpposite : SmoothConjugateField P (-θbar) :=
  fun a x h => smooth_negative (hs a x h)

/-- The real vertical correction K of §4.2. -/
def sectionShift (x : X) : B →ₗ[ℝ] RealT B V x := -realShift P θ (-θbar) x

theorem sectionShift_apply (x : X) (a : B) :
    sectionShift θ θbar x a =
      (realVertical P x (θbar x (baseBar a) - θ.field x a)).val := by
  change -(vr (θ.field x a).val + -vr (θbar x (baseBar a)).val) =
    vr ((θbar x (baseBar a)).val - (θ.field x a).val)
  rw [sub_eq_add_neg, vr_add, vr_neg]
  abel

theorem sectionShift_eq (x : X) (a : B) :
    sectionShift θ θbar x a = (-2 : ℝ) • realField θ θbar a x := by
  rw [sectionShift, LinearMap.neg_apply, real_shift_difference, neg_smul]

/-- The real connection whose lift is H + K. -/
def plusConnection : RealConnection B V P.f :=
  totalConnection P H (oppositeHiggs θ) θbar hs

/-- The real connection whose lift is H − K. -/
def minusConnection : RealConnection B V P.f :=
  totalConnection P H θ (-θbar) (smoothOpposite θbar hs)

theorem plusConnection_lift (x : X) (a : B) :
    (plusConnection H θ θbar hs).lift x a = H.lift x a + sectionShift θ θbar x a := by
  change H.lift x a + (-vr (θ.field x a).val + vr (θbar x (baseBar a)).val) =
    H.lift x a + -(vr (θ.field x a).val + -vr (θbar x (baseBar a)).val)
  abel

theorem minusConnection_lift (x : X) (a : B) :
    (minusConnection H θ θbar hs).lift x a = H.lift x a - sectionShift θ θbar x a := by
  rw [sectionShift, LinearMap.neg_apply, sub_neg_eq_add]
  rfl

/-- One complex direction in the pointwise BKN identity for a shifted splitting. -/
theorem totalConnection_line (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (s : S) (a : B) :
    sectionForm u (connectionForm g (totalConnection P H θ θbar hs)) s a (Complex.I • a) =
      verticalNormSq g (u.map s) (partialOp P u A s a - higgsRestriction P u θ s a) -
      verticalNormSq g (u.map s) (dbar P u D s (baseBar a) - θbar (u.map s) (baseBar a)) := by
  obtain ⟨hp,hq⟩ := total_derivative P u A D θ θbar
    (totalConnection_spec P H A D θ θbar hs hA hD) s a
  rw [hp,hq,verticalNormSq,verticalNormSq,realRepresentative_graph10,realRepresentative_graph10]
  let K := totalConnection P H θ θbar hs
  exact (line_identity (P.J (u.map s)) (g.omegaRel.form (u.map s)) (P.square _)
    (g.omegaRel.invariant _) (g.omegaRel.alternating _)
    (realDerivative u K s a) (realDerivative u K s (Complex.I • a))).symm

local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))

/-- Corollary 4.16 on a section with specified quotient operators.
The identity holds in each frame, including the empty frame. -/
theorem section_shifted_identity (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (fr : S → Module.Basis (Fin n) ℂ B) (s : S) :
    let C := sectionComponents P u A D θ θbar fr e₀
    Frame.conjugate C s - Frame.energy C s =
      contraction (fr s) (sectionForm u (connectionForm g (plusConnection H θ θbar hs)) s) -
      contraction (fr s) (sectionForm u (connectionForm g (minusConnection H θ θbar hs)) s) := by
  intro C
  unfold Frame.conjugate Frame.energy contraction
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := fr s i
  let x := u.map s
  let e := fiberEquiv (verticalModel g x)
  let p := partialOp P u A s a
  let q := dbar P u D s (baseBar a)
  let t := higgsRestriction P u θ s a
  let b := θbar x (baseBar a)
  have hn (v : P.T10 x) : ‖e v‖ ^ 2 = verticalNormSq g x v :=
    fiberCoordinates_norm (verticalModel g x) v
  rw [(C s i).shifted, plusConnection, minusConnection,
    totalConnection_line g u H A D _ _ _ hA hD, totalConnection_line g u H A D _ _ _ hA hD]
  change (‖e p + e t‖ ^ 2 - ‖e q - e b‖ ^ 2) -
    (‖e p - e t‖ ^ 2 - ‖e q + e b‖ ^ 2) =
    (verticalNormSq g x (p - -t) - verticalNormSq g x (q - b)) -
    (verticalNormSq g x (p - t) - verticalNormSq g x (q - -b))
  simp only [← map_add, ← map_sub, hn, sub_neg_eq_add]

/-- Corollary 4.16 starting with just the two fields, metric, section and real connection. -/
theorem section_dc_difference (fr : S → Module.Basis (Fin n) ℂ B) (s : S) :
    let C := sectionComponents P u (RealConnection.quotientPartial P H)
      (RealConnection.quotientDbar P H) θ θbar fr e₀
    Frame.conjugate C s - Frame.energy C s =
      contraction (fr s) (sectionForm u (connectionForm g (plusConnection H θ θbar hs)) s) -
      contraction (fr s) (sectionForm u (connectionForm g (minusConnection H θ θbar hs)) s) :=
  section_shifted_identity g u H _ _ θ θbar hs (RealConnection.inducesPartial P H)
    (RealConnection.inducesDbar P H) fr s

open Graphs.Hamiltonian.AdaptedCoordinates

/-- Lemma 4.1 with both fields in the prescribed real space on the whole fiber. -/
theorem adapted_section_higgs_norm (d : RealFormData P θ) (s : S) (a : B) :
    ∃ X₀ ∈ d.k s, ∃ Y₀ ∈ d.k s,
      (∀ y : {x : X // P.f x = s},
        θ.field y.val a = X₀ y + Complex.I • Y₀ y ∧
        d.conjugate y.val (baseBar a) = -X₀ y + Complex.I • Y₀ y) ∧
      let y : {x : X // P.f x = s} := ⟨u.map s,u.right s⟩
      verticalNormSq g (u.map s) (d.conjugate (u.map s) (baseBar a)) -
        verticalNormSq g (u.map s) (higgsRestriction P u θ s a) =
        4 * g.omegaRel.form (u.map s) (realVertical P (u.map s) (X₀ y))
          (realVertical P (u.map s) (Y₀ y)) := by
  refine ⟨_,d.intrinsic_mem s a,_,(d.k s).neg_mem (d.intrinsic_mem s (Complex.I • a)),?_,
    section_higgs_norm_intrinsic g u θ d.conjugate s a⟩
  intro y
  simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg]
  exact intrinsic_parts y.val a

/-- The metric form of Corollary 4.16. Both the conjugate and the unitary base
frame are constructed, without assuming a chosen frame, a comoment or compactness. -/
theorem adapted_section_dc_difference (d : RealFormData P θ)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (s : S) :
    let fr := unitaryFrame Ω hΩ
    let C := sectionComponents P u (RealConnection.quotientPartial P H)
      (RealConnection.quotientDbar P H) θ d.conjugate fr e₀
    Frame.conjugate C s - Frame.energy C s =
      contraction (fr s) (sectionForm u (connectionForm g (plusConnection H θ d.conjugate d.smooth)) s) -
      contraction (fr s) (sectionForm u (connectionForm g (minusConnection H θ d.conjugate d.smooth)) s) :=
  section_dc_difference g u H θ d.conjugate d.smooth (unitaryFrame Ω hΩ) s

end NonlinearBKNMorphism.Bochner
