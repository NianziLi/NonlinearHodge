import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedRelativeAll
import NonlinearBKNMorphism.Geometry.Correspondence.LevelBeta
import NonlinearBKNMorphism.Geometry.Correspondence.NormalConjugate
import NonlinearBKNMorphism.Geometry.Correspondence.MomentCovariant

/-!
# Conjugate energy on proper immersed fibers

The real identity applies to a symplectic connection. A separate
specialization uses relative holomorphy to express the last term by
mixed pseudocurvatures. No global trivialization or transport of the
immersed family is chosen.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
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

local instance levelConjugateSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance levelConjugateBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance levelConjugateBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance levelConjugateFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (hm : FiberDomain θ θbar m) (he : Equivariant g m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]

local instance levelConjugateV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance levelConjugateMV : MeasurableSpace V := borel V
local instance levelConjugateMY : MeasurableSpace Y := borel Y
local instance levelConjugateBV : BorelSpace V := ⟨rfl⟩
local instance levelConjugateBY : BorelSpace Y := ⟨rfl⟩

variable (F) (hw : PreservesFiberForm g R) (hp : IsProperMap (P.f ∘ F.u))

local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W
local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)

set_option maxHeartbeats 900000



open Set Filter
open scoped Topology

local notation "K₀" => canonicalLift ind hΩ F hη
local notation "φ₀" => fun s b => m.value (kAxis θ θbar s b) ∘ F.u
local notation "β" => levelBeta hs hm law ind hΩ F hη hw hp
variable (par : m.Parallel R)

section
omit [MeasurableSpace S] [BorelSpace S]

def levelEnergy (s : S) : ℝ :=
  ∫ y, ∑ i, (((J₀) (F.fiberInclusion s y)).coeff ((b₀) s i)).energy ∂((Z₀) s).measure

def levelConjugateEnergy (s : S) : ℝ :=
  ∫ y, ∑ i, (((J₀) (F.fiberInclusion s y)).coeff ((b₀) s i)).conjugateEnergy ∂((Z₀) s).measure

omit [MeasurableSpace B] [BorelSpace B] in
include hp hs hm law par in
theorem level_kcov_integrable (s : S) (a b : B) :
    Integrable (fun y => kCovariant R θ θbar m (F.u (F.fiberInclusion s y)) a b)
      ((Z₀) s).measure := by
  let : ∀ s, CompactSpace (F.Fiber s) := F.compactFiber hp
  let Z := (Z₀) s
  have := Z.finite
  have he (y : F.Fiber s) : P.f (F.u (F.fiberInclusion s y)) = s := Z.projects y
  simp only [kCovariant,he]
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  have h (v w : B) : Continuous (m.value (kBracket R θ θbar s v w) ∘ (F.u ∘ Z.incl)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hy : P.f (F.u (Z.incl y)) ∈ (chartAt B s).source := by
      rw [show P.f (F.u (Z.incl y)) = s from Z.projects y]
      exact mem_chart_source _ _
    exact ((kBracket_smooth hm law par hs s v w _ hy).continuousAt.comp
      F.smooth.continuous.continuousAt).comp Z.smooth.continuous.continuousAt
  exact (h a b).sub (h b a)

include hp hw hm law par in
theorem level_conjugate_direction (s : S) (b : B) :
    let c := fun y => ((J₀) (F.fiberInclusion s y)).coeff b
    let ν := ((Z₀) s).measure
    Integrable (fun y => (c y).conjugateEnergy) ν ∧
      Integrable (fun y => (c y).energy) ν ∧
      (∫ y, (c y).conjugateEnergy ∂ν) - (∫ y, (c y).energy ∂ν) =
      -2 * val (derivativeOne β) s ![b,Complex.I • b] +
      2 * ∫ y, kCovariant R θ θbar m (F.u (F.fiberInclusion s y)) b (Complex.I • b) ∂ν := by
  let : ∀ s, CompactSpace (F.Fiber s) := F.compactFiber hp
  obtain ⟨J⟩ := F.pureLift_nonempty
  let K := (K₀)
  let Z := (Z₀) s
  let i := Complex.I • b
  let x := F.fiberInclusion s
  let ν := Z.measure
  let c := fun y => ((J₀) (x y)).coeff b
  let E := fun y => (c y).energy
  let E' := fun y => (c y).conjugateEnergy
  let D₀ := fun u v y => D (B × W) ℝ ((φ₀) s v) (x y) (K.lift (x y) u)
  let Q := fun y => kCovariant R θ θbar m (F.u (x y)) b i
  have h₁ := levelBeta_derivative hs hm law ind hΩ F hη hw hp s b i
  have h₂ := levelBeta_derivative hs hm law ind hΩ F hη hw hp s i b
  have h₃ := level_kcov_integrable hs hm law ind hΩ F hp par s b i
  have hi : Integrable (D₀ b i - D₀ i b) ν := h₁.1.sub h₂.1
  have hj : Integrable Q ν := h₃
  have he : E' - E = (fun y => -2 * (D₀ b i y - D₀ i b y)) + (fun y => 2 * Q y) := by
    funext y
    have h := normal_conjugate hs hm law ind K par (x y) b
    dsimp only at h
    rw [show P.f (F.u (x y)) = s from Z.projects y] at h
    exact h
  have hdiff : Integrable (E' - E) ν := by
    rw [he]
    exact (hi.const_mul _).add (hj.const_mul _)
  have hsum : Integrable (E' + E) ν := by
    have := Z.finite
    have hG := J.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1)
    obtain ⟨h₄,h₅⟩ := K.continuous_fiber_energies (e := verticalModel g) hη hG hΩ
      (fun z v w => (ind.restricts z v w).trans (fiberHermitian_im P g z v w).symm)
      (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ))
      (p := Z.incl) Z.smooth.continuous Z.projects b
    have h : Integrable (fun y => (c y).prime + (c y).doublePrime) ν :=
      (h₄.add h₅).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (h.const_mul (2 : ℝ)).congr (Eventually.of_forall fun y => ?_)
    change 2 * ((c y).prime + (c y).doublePrime) = (c y).conjugateEnergy + (c y).energy
    unfold Components.prime Components.doublePrime Components.conjugateEnergy Components.energy
    linarith only [parallelogram_law_with_norm ℂ (c y).p (c y).t,
      parallelogram_law_with_norm ℂ (c y).q (c y).b]
  have hE : Integrable E ν := by
    refine ((hsum.sub hdiff).const_mul (2 : ℝ)⁻¹).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have hE' : Integrable E' ν := by
    simpa only [sub_add_cancel] using hdiff.add hE
  refine ⟨hE',hE,?_⟩
  change (∫ y, E' y ∂ν) - (∫ y, E y ∂ν) =
    -2 * val (derivativeOne β) s ![b,i] + 2 * ∫ y, Q y ∂ν
  rw [derivativeOne_apply _ _ ((levelBeta_smooth hs hm law ind hΩ F hη hw hp s).differentiableAt
      (by simp)),h₁.2,h₂.2]
  calc
    _ = ∫ y, (E' - E) y ∂ν := (integral_sub hE' hE).symm
    _ = _ := by
      rw [he]
      exact (integral_add (hi.const_mul (-2)) (hj.const_mul 2)).trans (by
        rw [integral_const_mul,integral_const_mul]
        exact congrArg (fun u => -2 * u + 2 * (∫ y, Q y ∂ν)) (integral_sub h₁.1 h₂.1))

include hp hw hm law par in
theorem level_conjugate_real (s : S) :
    levelConjugateEnergy (θ := θ) hs ind hΩ F hη s -
      levelEnergy (θ := θ) hs ind hΩ F hη s =
      -2 * (∑ i, val (derivativeOne β) s ![(b₀) s i,Complex.I • (b₀) s i]) +
      2 * ∑ i, ∫ y, kCovariant R θ θbar m (F.u (F.fiberInclusion s y))
        ((b₀) s i) (Complex.I • (b₀) s i) ∂((Z₀) s).measure := by
  have h (i) := level_conjugate_direction hs hm law ind hΩ F hη hw hp par s ((b₀) s i)
  unfold levelEnergy levelConjugateEnergy
  rw [integral_finsetSum _ (fun i _ => (h i).1),
    integral_finsetSum _ (fun i _ => (h i).2.1),← Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2

include hp hw hm law par in
theorem level_dBeta (s : S) (a b : B) :
    let c := fun y => ((J₀) (F.fiberInclusion s y)).coeff
    let ν := ((Z₀) s).measure
    val (derivativeOne β) s ![a,b] =
      (∫ y, symp (realA (c y a)) (realK (c y b)) -
        symp (realA (c y b)) (realK (c y a)) ∂ν) +
      ∫ y, kCovariant R θ θbar m (F.u (F.fiberInclusion s y)) a b ∂ν := by
  let K := (K₀)
  let Z := (Z₀) s
  let x := F.fiberInclusion s
  let ν := Z.measure
  let c := fun y => ((J₀) (x y)).coeff
  let D₀ := fun u v y => D (B × W) ℝ ((φ₀) s v) (x y) (K.lift (x y) u)
  let Q := fun y => kCovariant R θ θbar m (F.u (x y)) a b
  have h₁ := levelBeta_derivative hs hm law ind hΩ F hη hw hp s a b
  have h₂ := levelBeta_derivative hs hm law ind hΩ F hη hw hp s b a
  have hi : Integrable (D₀ a b - D₀ b a) ν := h₁.1.sub h₂.1
  have hj : Integrable Q ν := level_kcov_integrable hs hm law ind hΩ F hp par s a b
  dsimp only
  rw [derivativeOne_apply _ _ ((levelBeta_smooth hs hm law ind hΩ F hη hw hp s).differentiableAt
      (by simp)),h₁.2,h₂.2]
  apply sub_eq_iff_eq_add.mp
  rw [← integral_sub h₁.1 h₂.1]
  refine (integral_sub hi hj).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  have h (u v : B) : D₀ u v y =
      m.value (kBracket R θ θbar (P.f (F.u (x y))) u v) (F.u (x y)) +
      symp (realA (c y u)) (realK (c y v)) := by
    have he := normal_weight_derivative hs hm law ind K par (x y) u v
    let κ := fun t => m.value (kBracket R θ θbar t u v) (F.u (x y))
    change _ = κ (P.f (F.u (x y))) + _
    have hx : P.f (F.u (x y)) = s := Z.projects y
    rw [hx]
    rw [hx] at he
    exact he
  change (D₀ a b y - D₀ b a y) - Q y = _
  rw [h,h]
  unfold Q kCovariant
  dsimp only [c,x]
  abel

variable [PreconnectedSpace Y]

include hp hw hm law par he in
theorem level_conjugate_mixed (r : RelativePair R θ θbar) (s : S) :
    let A := GeneratorAction.of_relative r hm par he
    levelConjugateEnergy (θ := θ) hs ind hΩ F hη s -
      levelEnergy (θ := θ) hs ind hΩ F hη s =
      -2 * (∑ i, val (derivativeOne β) s ![(b₀) s i,Complex.I • (b₀) s i]) +
      2 * ∑ i, ∫ y, A.difference (F.u (F.fiberInclusion s y)) ((b₀) s i) ∂((Z₀) s).measure := by
  dsimp only
  simp_rw [← (GeneratorAction.of_relative r hm par he).covariant_difference hm law par]
  exact level_conjugate_real hs hm law ind hΩ F hη hw hp par s

variable (d : ParallelOperators g R θ θbar m)

local notation "β₁" =>
  levelBeta d.conjugate d.domain d.vertical ind hΩ F hη d.preserves hp

omit [MeasurableSpace B] [BorelSpace B] in
include d in
theorem kCovariant_harmonic (x : X) (b : B) :
    kCovariant R θ θbar m x b (Complex.I • b) = 0 := by
  let q := d.stable.degree
  let A : GeneratorAction g R θ θbar q.moment := {
    L := q.L
    E := q.E
    index := q.index
    presentation := q.presentation
    action := q.action.toFiberAction
    conjugate := q.conjugate }
  have e : q.moment = m := d.stable.degree_moment
  have hd : FiberDomain θ θbar q.moment := e.symm ▸ d.domain
  have hl : RelativeLaw g q.moment := e.symm ▸ d.vertical
  have hp' : q.moment.Parallel R := e.symm ▸ d.parallel
  rw [← e,A.covariant_difference hd hl hp',A.difference_eq]
  let c := q.presentation x
  let v := BundleDirection.inModel (Presentation.direction c b) (verticalModel g x)
  have hg := c.pseudo_zero (q.higgs x) b b
  rw [c.adapted] at hg
  exact (comoment_difference v).symm.trans
    (sub_eq_zero.mpr (parallel_of_harmonic v (c.preserves b) hg))

include hp in
theorem level_conjugate_harmonic (s : S) :
    levelConjugateEnergy (θ := θ) d.conjugate ind hΩ F hη s -
      levelEnergy (θ := θ) d.conjugate ind hΩ F hη s =
      -2 * (∑ i, val (derivativeOne β₁) s ![(b₀) s i,Complex.I • (b₀) s i]) := by
  rw [level_conjugate_real d.conjugate d.domain d.vertical ind hΩ F hη
    d.preserves hp d.parallel]
  simp only [kCovariant_harmonic d,integral_zero,Finset.sum_const_zero,mul_zero,add_zero]

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] in
include hp hη in
theorem level_flat_higgs [CompactSpace S]
    (hd : ClosedPowerOn η (Module.finrank ℂ B - 1))
    (flat : F.IsFlat (shiftedHorizontal P R θ θbar d.conjugate)) :
    F.IsHiggs (realHiggs P θ) := by
  let : CompactSpace T := isCompact_univ_iff.mp (by
    simpa using hp.isCompact_preimage (show IsCompact (Set.univ : Set S) from isCompact_univ))
  let a := d.unified
  exact relative_flat_of_base_power_all a.presentation d.conjugate a.flat a.higgs
    a.preserves a.action.toFiberAction a.vertical a.parallel F η hη hd flat

end
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
