import NonlinearBKNMorphism.Geometry.Subfibrations.SplitBlock
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitVanishing
import NonlinearBKNMorphism.Cohomology.Transgression.Cohomology

/-!
# The exterior degree in a split metric

The transgression uses the next exterior power of the pullback to
the immersed family, divided by the top exterior power of its fiber.
Using the symplectically orthogonal connection eliminates all mixed
components. The normalized contraction then follows by Fubini.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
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
    {I : TotalJ P}

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42




open Coupling.Global MeasureTheory MetricTensor

local instance transgressionSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance transgressionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance transgressionBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance transgressionFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

variable {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily I (B × W) T} {H : F.PureLift} {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hG : Subfibrations.Hermitian (baseComplex (B × W) T) (H.splitForm Ω η l))

local notation "E₀" => B × W
local notation "π₀" => P.f ∘ F.u
local notation "θ₀" => pullTwo (B × W) F.u Ω
local notation "G₀" => baseMetric (H.splitForm Ω η l) hG
local notation "A₀" => baseMetric η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W


variable {θ : HiggsTensor P} {A : Horizontal P}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    {e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x)}
    (res : ∀ x (v w : verticalSpace B V P.f x),
      bilinear (val Ω x) v.val w.val = ((m x).form v w).im)


    (orth : ∀ x r (v : verticalSpace B V P.f x),
      bilinear (val Ω x) ((A.unshift I θ).lift x r) v.val = 0)
    {ζ : Subfibrations.TwoForm B S}
    (hΩ : SmoothTwo Ω) (hζ : SmoothTwo ζ)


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

local instance transgressionFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)
local notation "N₀" => (Nat.choose (n₀+k₀) k₀ : ℝ) * l ^ n₀


variable (hc : ∀ s, ClosedTwo (Z s).omega)
    (hθ : 0 < Module.finrank ℂ W → FiberHamiltonian I θ A Ω)
    (r : ContinuousData I θ A (fun x => bilinear (val Ω x)))


local notation "a₀" => Module.finrank ℂ (B × W)
local notation "vol₀" => wedgeVolume (H.splitForm Ω η l) hG
local notation "fr₀" => unitaryFrame (H.splitForm Ω η l) hG
local notation "b₀" => unitaryFrame η hη

namespace OrthogonalLift

variable (L : F.OrthogonalLift Ω)

/-- The form obtained from the two fiber integrals, in the notation
of the transgressed degree. -/
def transgression (ζ : Subfibrations.TwoForm B S) (s : S) (b c : B) : ℝ :=
  (Z s).powerPush L.lift b c / ((k₀ : ℝ) + 1) - (Z s).volume * val ζ s ![b,c]

def transgressedDegree (ζ : Subfibrations.TwoForm B S) : ℝ :=
  Bochner.wedgeDegree η hη (L.transgression Z ζ)

include hη hG hΩ

section Fiber

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]

private theorem integrable_fiber (s : S) (b c : B) :
    Integrable ((Z s).horizontal L.lift b c) (Z s).measure := by
  have := (Z s).finite
  exact (L.continuous_fiber hη hG hΩ (p := (Z s).incl)
    (Z s).smooth.continuous (Z s).projects b c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem transgression_eq (ζ : Subfibrations.TwoForm B S) (s : S) (b c : B) :
    L.transgression Z ζ s b c = ∫ y, L.block ζ ((Z s).incl y) b c ∂(Z s).measure := by
  have := (Z s).finite
  have h (x : T) (a : B) (v : E₀) (hv : D E₀ B (π₀) x v = 0) :
      val (θ₀) x ![L.lift x a,v] = 0 := L.orth x a v ((F.projection x v).trans hv)
  have he (y : U s) : L.block ζ ((Z s).incl y) b c =
      (Z s).horizontal L.lift b c y - val ζ s ![b,c] := by
    rw [block_apply,show P.f (F.u ((Z s).incl y)) = s from (Z s).projects y]
    rfl
  have hk : (k₀ : ℝ) + 1 ≠ 0 := by positivity
  simp_rw [transgression,FiberSlice.powerPush,
    (Z s).powerCoeff_eq L.lift (P.smooth.comp F.smooth) h,he]
  rw [integral_const_mul,mul_div_cancel_left₀ _ hk,
    integral_sub (integrable_fiber hη hG hΩ Z L s b c) (integrable_const _),
    integral_const,smul_eq_mul]
  rfl

theorem integrable_block (ζ : Subfibrations.TwoForm B S) (s : S) (b c : B) :
    Integrable (fun y => L.block ζ ((Z s).incl y) b c) (Z s).measure := by
  have := (Z s).finite
  refine ((integrable_fiber hη hG hΩ Z L s b c).sub (integrable_const (val ζ s ![b,c]))).congr
    (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [Pi.sub_apply]
  rw [block_apply,show P.f (F.u ((Z s).incl y)) = s from (Z s).projects y]
  rfl

end Fiber

/-- The horizontal expression for the degree involves only the pullback
form, the base correction and the split metric. -/
def horizontalDegree (ζ : Subfibrations.TwoForm B S) : ℝ :=
  ∫ x, (∑ i, L.block ζ x (F.π x ((fr₀) x i)) (Complex.I • F.π x ((fr₀) x i))) /
    (a₀ : ℝ) ∂vol₀

include hζ res orth hol hc hθ r in
/-- Remark 5.24. The combined degree in a split metric has an
expression independent of the choice of Higgs field. -/
theorem exteriorDegree_eq_horizontal (hn : 0 < a₀) (hl : 0 < l) :
    F.exteriorDegree θ A e Ω ζ (H.splitForm Ω η l) hG =
      L.horizontalDegree hG ζ := by
  have hf := unitaryFrame_spec (H.splitForm Ω η l) hG
  have ha := L.continuous_trace hη hG hΩ hζ hf
  have ht := F.continuous_thetaTrace (e := e) (fr₀) res r (G₀) hf
  have hm : IsFiniteMeasure (vol₀) := by
    rw [wedgeVolume_eq_metric]
    have := (G₀).locallyFinite (Module.finBasis ℝ E₀) a₀
    infer_instance
  rw [F.exteriorDegree_eq θ A e Ω ζ _ hG hn (fr₀) hf]
  unfold degree horizontalDegree
  simp_rw [L.density_eq ζ res orth, add_div]
  rw [integral_add
    ((ha.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((ht.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    thetaDegree_zero hη hG res Z hol hc hθ r (fr₀) hf hl,add_zero]

omit [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T]
    [SecondCountableTopology T] in
theorem transgressedDegree_eq (ζ : Subfibrations.TwoForm B S) (hn : 0 < n₀) :
    L.transgressedDegree hη Z ζ =
      (∫ s, ∫ y, (∑ i, L.block ζ ((Z s).incl y) ((b₀) s i) (Complex.I • (b₀) s i))
        ∂(Z s).measure ∂wedgeVolume η hη) / (n₀ : ℝ) := by
  rw [transgressedDegree,wedgeDegree_eq_degree hη hn,← wedgeVolume_eq_metric]
  unfold Bochner.degree
  rw [integral_div]
  refine congrArg (fun z : ℝ => z / (n₀ : ℝ)) (integral_congr_ae
    (Filter.Eventually.of_forall fun s => ?_))
  dsimp only
  rw [integral_finsetSum _ (fun i _ =>
    integrable_block hη hG hΩ Z L ζ s ((b₀) s i) (Complex.I • (b₀) s i))]
  exact Finset.sum_congr rfl (fun i _ => L.transgression_eq hη hG hΩ Z ζ s _ _)

omit hη hG hΩ in
private theorem scaling (n k : ℕ) (hn : 0 < n) (t : ℝ) (hl : 0 < l) :
    ((n+k).choose k : ℝ) * l ^ n * (l⁻¹ * t) / ((n : ℝ) + k) =
      ((n+k-1).choose k : ℝ) * l ^ (n-1) * (t / n) := by
  have hpow : l ^ n = l ^ (n-1) * l := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have hnk : (n : ℝ) + k ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hpow]
  field_simp
  linear_combination -t * Transgression.split_binomial n k hn

include hζ hol in
theorem horizontalDegree_eq (hn : 0 < n₀) (hl : 0 < l) :
    L.horizontalDegree hG ζ =
      ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * L.transgressedDegree hη Z ζ := by
  have hf := unitaryFrame_spec (H.splitForm Ω η l) hG
  have hb := unitaryFrame_spec η hη
  have ha := L.continuous_trace hη hG hΩ hζ hf
  have he (s : S) (y : U s) :
      (∑ i, L.block ζ ((Z s).incl y) (F.π ((Z s).incl y) ((fr₀) ((Z s).incl y) i))
        (Complex.I • F.π ((Z s).incl y) ((fr₀) ((Z s).incl y) i))) =
        l⁻¹ * ∑ i, L.block ζ ((Z s).incl y) ((b₀) s i) (Complex.I • (b₀) s i) := by
    let x := (Z s).incl y
    have h := PureLift.trace hη hG hb hf hl x (SplitCorrection.diagonal (L.block ζ x))
      (SplitCorrection.diagonal_rotates _ (L.block_skew ζ x))
    rw [show P.f (F.u x) = s from (Z s).projects y] at h
    exact h
  rw [horizontalDegree,integral_div,PureLift.integral hη hG Z hol hl _ ha,
    L.transgressedDegree_eq hη hG hΩ Z ζ hn]
  simp_rw [he,integral_const_mul]
  rw [Module.finrank_prod (R := ℂ),Nat.cast_add]
  exact scaling _ _ hn _ hl

include hζ res orth hol hc hθ r in
/-- Lemma 5.33. The two degrees are the actual exterior integrals, with
the unnormalized volume forms used on both sides. -/
theorem combined_transgressed_degree (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree θ A e Ω ζ (H.splitForm Ω η l) hG =
      ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * L.transgressedDegree hη Z ζ := by
  have ha : 0 < a₀ := by rw [Module.finrank_prod]; exact Nat.add_pos_left hn _
  rw [L.exteriorDegree_eq_horizontal hη hG res orth hΩ hζ Z hol hc hθ r ha hl,
    L.horizontalDegree_eq hη hG hΩ hζ Z hol hn hl]

end OrthogonalLift

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
