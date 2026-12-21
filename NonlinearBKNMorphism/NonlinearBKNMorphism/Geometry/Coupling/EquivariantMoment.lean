import NonlinearBKNMorphism.Geometry.Coupling.MixedFiber
import NonlinearBKNMorphism.Geometry.Coupling.MomentBracket
import NonlinearBKNMorphism.Geometry.Coupling.RealStokes

/-!
# Equivariance of the normalized comoment

The real Hamiltonian Stokes formula fixes the constant in the bracket
identity on compact symplectic fibers of arbitrary dimension.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Sections Subfibrations MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

open NzLean.ComplexGeometry.Definition21
universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S] [SecondCountableTopology S]
    [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [SecondCountableTopology Z]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y] [CompactSpace Y]
    (P : ComplexFiberBundleOver B V X S Z) {W : Subfibrations.TwoForm (B × V) X}
    (F : ∀ s, SymplecticSlice V Y P.f s W)

local instance equivariantMomentBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance equivariantMomentRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)
    (hw : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B P.f W)

local notation "E" => B × V
local notation "μ" => SymplecticSlice.comoment F

open VectorField

variable {r : S} {T ξ : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
    (ht : (SymplecticSlice.comoment F).Admissible T r)
    (ha : (SymplecticSlice.comoment F).Admissible ξ r)

include H hw hc ht ha

theorem moment_action_zero {s : S} (hs : s ∈ (chartAt B r).source) :
    (∫ y, D E ℝ ((μ).value ξ) ((F s).incl y) (T ((F s).incl y)) ∂(F s).measure) = 0 := by
  let Z₀ := F s
  let g := (μ).value ξ ∘ Z₀.incl
  let h := (μ).value T ∘ Z₀.incl
  have law := bundle_moment_law P F H hw hc
  have hs' (y : Y) : P.f (Z₀.incl y) ∈ (chartAt B r).source := by rw [Z₀.projects]; exact hs
  have hd (y : Y) : ∃ v : V, D V E Z₀.incl y v = T (Z₀.incl y) :=
    Z₀.vertical_surjective H y _ (SymplecticSlice.admissible_vertical P F ht (hs' y))
  choose v hv using hd
  have : T2Space Y :=
    ((show Continuous Z₀.incl from Z₀.smooth.continuous).isClosedEmbedding
      (fun _ _ h => Z₀.e.injective (Subtype.ext h))).isEmbedding.t2Space
  have hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ g :=
    fun y => (law r ξ ha _ (hs' y)).1.comp y (Z₀.smooth y)
  have hh : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ h :=
    fun y => (law r T ht _ (hs' y)).1.comp y (Z₀.smooth y)
  have hcl : ClosedTwo Z₀.omega := hc.closed_fiber P.smooth hw (j := Z₀.incl) Z₀.smooth Z₀.projects
  have h' (y : Y) (w : V) : D V ℝ h y w = -val Z₀.omega y ![v y,w] := by
    have hd' := (SymplecticSlice.admissible_normalized F ht hs).differential y
    change D V ℝ h y w = -val (pullTwo V Z₀.incl W) y ![v y,w]
    rw [val_pull,hv]
    exact (DFunLike.congr_fun hd' w).trans (Z₀.contraction_eval _ _ _)
  have hz := (real_hamiltonian_stokes Z₀.metric Z₀.omega (Module.finrank ℝ V / 2)
    (SmoothTwo.pull Z₀.smooth hw) hcl (Z₀.skew_density) hg hh h').2
  refine Eq.trans ?_ hz
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change D E ℝ ((μ).value ξ) (Z₀.incl y) (T (Z₀.incl y)) = D V ℝ g y (v y)
  rw [← hv]
  have d := mfderiv_comp y ((law r ξ ha _ (hs' y)).1.mdifferentiableAt (by simp))
    (show MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) Z₀.incl y from
      (Z₀.smooth y).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun d (v y)).symm

/-- Equivariance and closure of the Hamiltonian domain under the Lie bracket. -/
theorem bundle_moment_equivariant {x : X} (hx : P.f x ∈ (chartAt B r).source) :
    FiberComoment.along P.f (mlieBracket 𝓘(ℝ,E) T ξ) (P.f x) ∈ (μ).space (P.f x) ∧
      (μ).value (mlieBracket 𝓘(ℝ,E) T ξ) x = val W x ![T x,ξ x] := by
  have law := bundle_moment_law P F H hw hc
  have hp (y : X) (hy : P.f y ∈ (chartAt B r).source) :
      D E B (chartAt B r ∘ P.f) y (T y) = 0 := by
    have hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B r) (P.f y) :=
      (mdifferentiable_chart r).mdifferentiableAt hy
    have h := mfderiv_comp y hd ((P.smooth y).mdifferentiableAt (by simp))
    refine (DFunLike.congr_fun h (T y)).trans ?_
    change D B B (chartAt B r) (P.f y) (D E B P.f y (T y)) = 0
    rw [SymplecticSlice.admissible_vertical P F ht hy,map_zero]
  have hb := SymplecticSlice.moment_bracket P F H hw hc ha hx T 0 ((μ).value T)
    (fun y hy => (ht y hy).1) hp (fun y hy => (law r T ht y hy).1)
    (fun y hy => (law r T ht y hy).2) (moment_action_zero P F H hw hc ht ha hx)
  refine ⟨hb.1, (hb.2 x rfl).trans ?_⟩
  rw [(law r ξ ha x hx).2 _ (SymplecticSlice.admissible_vertical P F ht hx)]
  exact (congrArg Neg.neg (swap_two (val W x) (ξ x) (T x))).trans (neg_neg _)

end NonlinearBKNMorphism.Coupling.Global

