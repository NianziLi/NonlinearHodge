import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveCharts
import NonlinearBKNMorphism.Geometry.Subbundles.AffineSubbundles

/-!
# Projectivizing an adapted subbundle

The transitions preserve the indicated summand. The ambient and
restricted frame degrees can therefore be read from the slope formula.
In the harmonic case this also identifies the vanishing of the
adiabatic degree with flatness.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor


open Subbundles Filter
open scoped LinearAlgebra.Projectivization InnerProductSpace Topology

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G]
    {j : S → G →ₗᵢ[ℂ] E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T}
    {Ω : Subfibrations.TwoForm (B × V) X}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "X₀" => B × V
local notation "π₀" => P.f ∘ F.u
local notation "J₀" => F.fiberInclusion


namespace ProjectiveCharts

open GeometricData

local instance harmonicRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance harmonicRealFamily : IsManifold 𝓘(ℝ,B × Affine.Model k) ∞ T :=
  Graphs.realBaseSmooth (B × Affine.Model k) T

variable {m : ℕ} {C : AffineLines P m E} (D : ProjectiveCharts C)
    {U Z : Type*} [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    (L : Adapted.Gauges B S U Z) (e : S → OrthonormalBasis (U ⊕ Z) ℂ E)
    (d : S → OrthonormalBasis U ℂ G)
    (hj : ∀ s i, j s (d s i) = e s (.inl i))
    (ha : D.AdaptedTo j) (hd : Module.finrank ℂ G = k+1)
    (hi : Function.Injective F.u)
    (hr : ∀ s, Set.range (C.point s ∘ F.u ∘ F.fiberInclusion s) =
      Set.range (projectiveMap (j s)))

local notation "K" => (fun s => L.projectiveGauge (e s) s)
local notation "n₀" => Module.finrank ℂ B

universe u

section Full
variable {X' : Type u} [TopologicalSpace X'] [ChartedSpace (B × Affine.Model m) X']
    {Q : ImmersedFamily (inducedJ P R) (B × Affine.Model m) X'}
    (hQ : Function.Bijective Q.u)

include D hQ in
theorem all_lines (s : S) : Function.Bijective (C.point s ∘ Q.u ∘ Q.fiberInclusion s) := by
  let f := C.point s ∘ Q.u ∘ Q.fiberInclusion s
  have he (a : Q.Fiber s) : D.fromLine s s (f a) = Q.u (Q.fiberInclusion s a) := by
    have hs : P.f (Q.u (Q.fiberInclusion s a)) = s :=
      (show {x // (P.f ∘ Q.u) x = s} from a).property
    have h := D.recovers s (Q.u (Q.fiberInclusion s a)) (by rw [hs];exact D.center s)
    rw [hs] at h
    exact h
  constructor
  · intro x y hxy
    have h := hQ.1 ((he x).symm.trans ((congrArg (D.fromLine s s) hxy).trans (he y)))
    change (show {t // (P.f ∘ Q.u) t = s} from x) =
      (show {t // (P.f ∘ Q.u) t = s} from y)
    exact Subtype.ext h
  · intro p
    obtain ⟨x,hx⟩ := hQ.2 (D.fromLine s s p)
    have hs : P.f (Q.u x) = s := by rw [hx];exact D.basepoint s s (D.center s) p
    refine ⟨(show {t // (P.f ∘ Q.u) t = s} from ⟨x,hs⟩),?_⟩
    exact (congrArg (C.point s) hx).trans (D.reads s s (D.center s) _)

end Full

variable (ind : Induces g R (fun x => bilinear (val (C.dual (fun s => L.projectiveGauge (e s) s)) x)))
    (hΩ : SmoothTwo (C.dual (fun s => L.projectiveGauge (e s) s)))
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace T] [T2Space T]

section Mean
variable [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)] [CompactSpace S]
    {X' : Type u} [TopologicalSpace X'] [ChartedSpace (B × (Affine.Model m)) X']
    [IsManifold 𝓘(ℂ,B × (Affine.Model m)) 1 X']
    [MeasurableSpace X'] [BorelSpace X'] [SecondCountableTopology X']
    [CompactSpace X'] [T2Space X']
    {Q : ImmersedFamily (inducedJ P R) (B × Affine.Model m) X'}
    (hQ : Function.Bijective Q.u)

include hj ha hd hi hr hQ in
theorem slope (hn : 0 < n₀) :
    F.canonicalDegree ind hΩ hη (intrinsicTransgression hΩ (Q.slice_of_induces ind hΩ) 0) =
      Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (K s) 0) / Module.finrank ℂ E -
      L.degree η hη / ((k : ℝ) + 1) := by
  have h := C.projective_degree
    (fun s => L.projectiveGauge_differentiable (e s) s)
    (fun s => L.projectiveGauge_unitary (e s) s) (D.image ha hd hi hr)
    ind hΩ hη (Q := Q) (D.all_lines hQ) hn
  have he : (fun s => firstChern (induced (K s) (j s)) 0) = L.firstChern :=
    funext fun s => L.firstChern_induced (e s) (d s) (j s) (hj s) s
  rw [he] at h
  exact h

end Mean

variable {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (hs : SmoothConjugateField P θbar) (H : F.PureLift) {l : ℝ}
    (hm : C.acts (fun s v => Adapted.Gauges.action (e s) (L.T (L.atPoint s) s v)) θ θbar)

local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

include hj ha hd hi hr hm

theorem adiabatic (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) (C.dual (fun s => L.projectiveGauge (e s) s)) 0 (H.splitForm (C.dual (fun s => L.projectiveGauge (e s) s)) η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) * L.degree η hη := by
  have h := C.split_adiabatic
    (fun s => L.projectiveGauge_differentiable (e s) s)
    (fun s => L.projectiveGauge_unitary (e s) s) (D.image ha hd hi hr)
    ind hΩ hη hs H hm hn hl
  have he : (fun s => firstChern (induced (K s) (j s)) 0) = L.firstChern :=
    funext fun s => L.firstChern_induced (e s) (d s) (j s) (hj s) s
  rw [he] at h
  exact h

theorem zero_iff_flat (hh : L.Harmonic) (hg : L.Higgs) (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) (C.dual (fun s => L.projectiveGauge (e s) s)) 0 (H.splitForm (C.dual (fun s => L.projectiveGauge (e s) s)) η l)
        (H.hermitian_of_induces ind hΩ hη hl) = 0 ↔ L.Flat := by
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  have hk : 0 < (n₀+k-1).choose k := Nat.choose_pos (by omega)
  have hne : -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hl.ne')) (by positivity))
      (by positivity)
  rw [D.adiabatic L e d hj ha hd hi hr ind hΩ hη hs H hm hn hl, mul_eq_zero,
    or_iff_right hne, L.flat_iff_degree_zero η hη hh hg]

end ProjectiveCharts
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
