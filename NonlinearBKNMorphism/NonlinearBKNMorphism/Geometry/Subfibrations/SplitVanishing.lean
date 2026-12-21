import NonlinearBKNMorphism.Geometry.Subfibrations.SplitVolume
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitTrace
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitCorrection

/-!
# The tangential Higgs degree in a split metric

For each ambient real Hamiltonian, pull its potential back to the
actual fiber of the immersed family. Identify the tangential
projection there with the Hamiltonian vector of this pullback.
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

local instance vanishingSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance vanishingBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance vanishingBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance vanishingFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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

local notation "J₀" => F.jet θ A e

/-- Fiber Hamiltonians of the two real components of the Higgs pair.
We use smooth extensions defined near the given fiber. Outside it
the values and derivatives are irrelevant. -/
def FiberHamiltonian (I : TotalJ P) (θ : HiggsTensor P) (A : Horizontal P)
    (Ω : Subfibrations.TwoForm (B × V) X) : Prop :=
  ∀ s : S, ∀ b : B, ∃ h : X → ℝ, ∀ x, P.f x = s →
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ) ∞ h x ∧
    ∀ v : verticalSpace B V P.f x, D (B × V) ℝ h x v.val =
      -val Ω x ![(P.J x (shift I θ A x b)).val,v.val]

section OneFiber

variable {s : S} {U : Type d} [TopologicalSpace U] [ChartedSpace W U]
    [IsManifold 𝓘(ℂ,W) 1 U]
    (Z : FiberSlice W U (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))

local instance vanishingFiber : IsManifold 𝓘(ℝ,W) ∞ U := Graphs.realBaseSmooth W U


omit [IsManifold 𝓘(ℂ,B × W) 1 T] [IsManifold 𝓘(ℂ,W) 1 U] in
theorem tangent_slice (y : U) (v : E₀) (hv : F.π (Z.incl y) v = 0) :
    ∃ z, D W E₀ Z.incl y z = v := by
  let i := (D W E₀ Z.incl y).toLinearMap
  let p := (F.π (Z.incl y)).restrictScalars ℝ
  have h : LinearMap.range i = LinearMap.ker p := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨z,rfl⟩
      exact (F.projection _ _).trans (Z.vertical (P.smooth.comp F.smooth) y z)
    have hp : Function.Surjective p := F.onto _
    have he := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top, Module.finrank_prod] at he
    rw [LinearMap.finrank_range_of_inj (f := i) (Z.immersion y)]
    omega
  exact (show v ∈ LinearMap.range i from h.symm ▸ (show v ∈ LinearMap.ker p from hv))

omit [IsManifold 𝓘(ℂ,B × W) 1 T] [IsManifold 𝓘(ℂ,W) 1 U] in
theorem tangential_preimage (y : U) (v : F.Space (Z.incl y)) :
    ∃ z, ((J₀) (Z.incl y)).A (D W E₀ Z.incl y z) =
      ((J₀) (Z.incl y)).tangent.starProjection v := by
  let J := (J₀) (Z.incl y)
  obtain ⟨w,hw,h⟩ := (J.tangent_iff _).mp (J.tangent.starProjection_apply_mem v)
  obtain ⟨z,rfl⟩ := tangent_slice Z y w hw
  exact ⟨z,h⟩

include res in
omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
theorem symp_vertical (x : T) (v w : E₀) (hv : F.π x v = 0) (hw : F.π x w = 0) :
    symp (((J₀) x).A v) (((J₀) x).A w) = val (pullTwo E₀ F.u Ω) x ![v,w] := by
  rw [val_pull F.u]
  simp only [jet, LinearMap.comp_apply, LinearEquiv.coe_coe, symp, Graphs.Hermitian.Model.isometric]
  rw [← res,F.vertical_val _ _ _ hv,F.vertical_val _ _ _ hw]
  rfl

include res in
omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] [IsManifold 𝓘(ℂ,W) 1 U] in
theorem fiber_potential (hθ : FiberHamiltonian I θ A Ω) (b : B) :
    ∃ h : U → ℝ, ContMDiff 𝓘(ℝ,W) 𝓘(ℝ) ∞ h ∧
      ∀ y v, D W ℝ h y v =
        -symp (Complex.I • ((J₀) (Z.incl y)).K b)
          (((J₀) (Z.incl y)).A (D W E₀ Z.incl y v)) := by
  obtain ⟨h,hh⟩ := hθ s b
  have hc : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,B × V) ∞ (F.u ∘ Z.incl) := F.smooth.comp Z.smooth
  refine ⟨h ∘ F.u ∘ Z.incl,fun y => (hh _ (Z.projects y)).1.comp y (hc y),?_⟩
  intro y v
  have d : D W ℝ (h ∘ F.u ∘ Z.incl) y =
      (D (B × V) ℝ h (F.u (Z.incl y))).comp (D W (B × V) (F.u ∘ Z.incl) y) :=
    mfderiv_comp y ((hh _ (Z.projects y)).1.mdifferentiableAt (by simp))
      ((hc y).mdifferentiableAt (by simp))
  have dd : D W (B × V) (F.u ∘ Z.incl) y =
      (D E₀ (B × V) F.u (Z.incl y)).comp (D W E₀ Z.incl y) :=
    mfderiv_comp y ((F.smooth _).mdifferentiableAt (by simp))
      ((Z.smooth y).mdifferentiableAt (by simp))
  have hv : F.π (Z.incl y) (D W E₀ Z.incl y v) = 0 :=
    (F.projection _ _).trans (Z.vertical (P.smooth.comp F.smooth) y v)
  have ht := (hh _ (Z.projects y)).2 (F.derivative (A.unshift I θ) _ (D W E₀ Z.incl y v))
  rw [F.vertical_val _ _ _ hv] at ht
  rw [d,dd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  simp only [jet,LinearMap.comp_apply, LinearEquiv.coe_coe,← Graphs.Hermitian.Model.complex,
    symp, Graphs.Hermitian.Model.isometric]
  rw [← res,F.vertical_val _ _ _ hv]
  exact ht


omit [IsManifold 𝓘(ℂ,B × W) 1 T] [IsManifold 𝓘(ℂ,W) 1 U] in
theorem thetaPair_zero (hk : Module.finrank ℂ W = 0) (y : U) (b c : B) :
    F.thetaPair θ A e (Z.incl y) b c = 0 := by
  have : Subsingleton W := Module.finrank_zero_iff.mp hk
  let J := (J₀) (Z.incl y)
  obtain ⟨z,hz⟩ := tangential_preimage (θ := θ) (e := e) (A := A) Z y (J.K b)
  rw [Subsingleton.elim z 0,map_zero,map_zero] at hz
  rw [thetaPair,SplitCorrection.pair_apply,← hz]
  simp [symp]

variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U] [CompactSpace U] [T2Space T]

include res in
omit [IsManifold 𝓘(ℂ,B × W) 1 T] in
/-- The Poisson bracket has zero integral on the compact fiber. No
smoothness of ambient unitary frames is required. -/
theorem thetaPair_integral (hc : ClosedTwo Z.omega)
    (hθ : 0 < Module.finrank ℂ W → FiberHamiltonian I θ A Ω) (b c : B) :
    Integrable (fun y => F.thetaPair θ A e (Z.incl y) b c) Z.measure ∧
      (∫ y, F.thetaPair θ A e (Z.incl y) b c ∂Z.measure) = 0 := by
  by_cases hk : 0 < Module.finrank ℂ W
  · have : T2Space U :=
      ((show Continuous Z.incl from Z.smooth.continuous).isClosedEmbedding
        (fun _ _ h => Z.e.injective (Subtype.ext h))).isEmbedding.t2Space
    obtain ⟨a,ha,da⟩ := fiber_potential (e := e) res Z (hθ hk) b
    obtain ⟨p,hp,dp⟩ := fiber_potential (e := e) res Z (hθ hk) c
    have he : (fun y => F.thetaPair θ A e (Z.incl y) b c) =
        FiberPoisson.trace Z.frame a p := by
      funext y
      let J := (J₀) (Z.incl y)
      let i := D W E₀ Z.incl y
      have hv (v : W) : F.π (Z.incl y) (i v) = 0 :=
        (F.projection _ _).trans (Z.vertical (P.smooth.comp F.smooth) y v)
      obtain ⟨z,hz⟩ := tangential_preimage (θ := θ) (e := e) (A := A) Z y (Complex.I • J.K c)
      have eq (v : W) : D W ℝ p y v = -val Z.omega y ![z,v] := by
        have hm : J.A (i v) ∈ J.tangent := (J.tangent_iff _).mpr ⟨i v,hv v,rfl⟩
        have h := tangential_hamiltonian J.tangent (Complex.I • J.K c) (J.A (i v))
        rw [Submodule.starProjection_eq_self_iff.mpr hm] at h
        rw [dp]
        change -symp (Complex.I • J.K c) (J.A (i v)) = -val (pullTwo W Z.incl θ₀) y ![z,v]
        rw [val_pull Z.incl,← symp_vertical (θ := θ) (e := e) (A := A) res _ _ _ (hv z) (hv v),
          hz,h]
      rw [thetaPair,SplitCorrection.pair_rotated,FiberSlice.frame,
        FiberPoisson.trace_eq Z.positive (unitaryFrame_spec Z.omega Z.positive) a y z eq,
        da,hz,neg_neg,tangential_hamiltonian J.tangent (Complex.I • J.K b) (Complex.I • J.K c)]
    rw [he]
    exact FiberPoisson.compact_stokes Z.positive hk hc ha hp
  simp_rw [thetaPair_zero Z (Nat.eq_zero_of_not_pos hk)]
  simp

end OneFiber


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

local instance vanishingFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)
local notation "N₀" => (Nat.choose (n₀+k₀) k₀ : ℝ) * l ^ n₀


variable (hc : ∀ s, ClosedTwo (Z s).omega)
    (hθ : 0 < Module.finrank ℂ W → FiberHamiltonian I θ A Ω)
    (r : ContinuousData I θ A (fun x => bilinear (val Ω x)))

include hol hc hθ res r hη hG

/-- Lemma 5.23 for an immersed submersion with compact complex fibers.
The degree of the tangential Higgs component vanishes for every positive
scale and every unitary source frame. -/
theorem thetaTrace_integral {a : ℕ} (f : T → Module.Basis (Fin a) ℂ E₀)
    (hf : Unitary (H.splitForm Ω η l) f) (hl : 0 < l) :
    (∫ x, F.thetaTrace θ A e f x ∂wedgeVolume (H.splitForm Ω η l) hG) = 0 := by
  let b := unitaryFrame η hη
  have hb := unitaryFrame_spec η hη
  have t := F.continuous_thetaTrace (e := e) f res r (G₀) hf
  rw [PureLift.integral hη hG Z hol hl _ t]
  have hz (s : S) : (∫ y, F.thetaTrace θ A e f ((Z s).incl y) ∂(Z s).measure) = 0 := by
    have he (y : U s) : F.thetaTrace θ A e f ((Z s).incl y) =
        l⁻¹ * ∑ i, F.thetaPair θ A e ((Z s).incl y) (b s i) (Complex.I • b s i) := by
      let x := (Z s).incl y
      let M := F.thetaPair θ A e x
      have h := PureLift.trace hη hG hb hf hl x (SplitCorrection.diagonal M)
        (SplitCorrection.diagonal_rotates M (SplitCorrection.pair_skew _ _))
      rw [show P.f (F.u x) = s from (Z s).projects y] at h
      rw [thetaTrace_eq]
      exact h
    have p (i : Fin n₀) := thetaPair_integral (e := e) res (Z s) (hc s) hθ (b s i)
      (Complex.I • b s i)
    simp_rw [he]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (p i).1),
      Finset.sum_eq_zero (fun i _ => (p i).2),mul_zero]
  simp_rw [hz]
  rw [integral_zero,mul_zero]

theorem thetaDegree_zero {a : ℕ} (f : T → Module.Basis (Fin a) ℂ E₀)
    (hf : Unitary (H.splitForm Ω η l) f) (hl : 0 < l) :
    (∫ x, F.thetaTrace θ A e f x / (a : ℝ) ∂wedgeVolume (H.splitForm Ω η l) hG) = 0 := by
  rw [integral_div,thetaTrace_integral hη hG res Z hol hc hθ r f hf hl,zero_div]

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
