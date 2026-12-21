import NonlinearBKNMorphism.Geometry.Subbundles.AffineSectionDegree
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveImage

/-!
# Sections and subbundles in adapted projective trivializations

Inverting the local product coordinates on a fixed line gives a global
smooth section whenever the transitions preserve that line. For higher
rank, the same preservation transports mere fibrewise incidence to a
neighbourhood. These are statements about projective points throughout.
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
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T}
    {Ω : Subfibrations.TwoForm (B × V) X}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "X₀" => B × V
local notation "π₀" => P.f ∘ F.u
local notation "J₀" => F.fiberInclusion


local instance projectiveChartSource : IsManifold 𝓘(ℝ,B × Affine.Model k) ∞ T :=
  Graphs.realBaseSmooth (B × Affine.Model k) T
local instance projectiveChartBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable {m : ℕ} {C : AffineLines P m E}

structure ProjectiveCharts (C : AffineLines P m E) where
  U : S → Set S
  neighborhood : ∀ s, U s ∈ 𝓝 s
  fromLine : S → S → ℙ ℂ E → X
  basepoint : ∀ s y, y ∈ U s → ∀ p, P.f (fromLine s y p) = y
  reads : ∀ s y, y ∈ U s → ∀ p, C.point s (fromLine s y p) = p
  recovers : ∀ s x, P.f x ∈ U s → fromLine s (P.f x) (C.point s x) = x
  smooth : ∀ s p, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,X₀) ∞ (fun y => fromLine s y p) s
  change : S → S → E ≃ₗᵢ[ℂ] E
  overlap : ∀ s y, y ∈ U s → ∀ x, P.f x = y →
    C.point s x = projectiveMap (change s y).toLinearIsometry (C.point y x)

namespace ProjectiveCharts

variable (D : ProjectiveCharts C)

theorem center (s : S) : s ∈ D.U s := mem_of_mem_nhds (D.neighborhood s)

def Compatible (l : S → ℙ ℂ E) : Prop :=
  ∀ s y, y ∈ D.U s → projectiveMap (D.change s y).toLinearIsometry (l y) = l s

def total (l : S → ℙ ℂ E) (s : S) : X := D.fromLine s s (l s)

theorem projection (l : S → ℙ ℂ E) (s : S) : P.f (D.total l s) = s :=
  D.basepoint s s (D.center s) _

theorem local_eq {l : S → ℙ ℂ E} (hl : D.Compatible l) {s y : S} (hy : y ∈ D.U s) :
    C.point s (D.total l y) = l s := by
  rw [D.overlap s y hy _ (D.projection l y),show C.point y (D.total l y) = l y from
    D.reads y y (D.center y) _,hl _ _ hy]

def lineSection (l : S → ℙ ℂ E) (hl : D.Compatible l) : SmoothSection B V P.f where
  map := D.total l
  right := D.projection _
  smooth s := by
    apply (D.smooth s (l s)).congr_of_eventuallyEq
    filter_upwards [D.neighborhood s] with y hy
    have h := D.recovers s (D.total l y) (by rw [D.projection];exact hy)
    rw [D.local_eq hl hy,D.projection] at h
    exact h.symm

theorem section_unique (l : S → ℙ ℂ E) (hl : D.Compatible l) (u : SmoothSection B V P.f)
    (hu : ∀ s, C.point s (u.map s) = l s) : u.map = (D.lineSection l hl).map := by
  funext s
  have h := D.recovers s (u.map s) (by rw [u.right];exact D.center s)
  rw [u.right,hu] at h
  exact h.symm

def AdaptedTo (j : S → G →ₗᵢ[ℂ] E) : Prop :=
  ∀ s y, y ∈ D.U s → ∀ w, D.change s y (j y w) ∈ Set.range (j s)

omit [FiniteDimensional ℂ G] in
theorem transport (hj : D.AdaptedTo j) {s y : S} (hy : y ∈ D.U s)
    {x : X} (hx : P.f x = y) (hp : C.point y x ∈ Set.range (projectiveMap (j y))) :
    C.point s x ∈ Set.range (projectiveMap (j s)) := by
  rw [D.overlap _ _ hy x hx]
  obtain ⟨p,hp⟩ := hp
  rw [← hp]
  induction p using Projectivization.ind with
  | h w hw =>
    obtain ⟨u,hu⟩ := hj s _ hy w
    have hne := (map_ne_zero_iff (D.change s y) (D.change s y).injective).mpr
      ((map_ne_zero_iff (j y) (j y).injective).mpr hw)
    have hn : u ≠ 0 := fun e => hne (by rw [← hu,e,map_zero])
    refine ⟨Projectivization.mk ℂ u hn,?_⟩
    unfold projectiveMap
    rw [projective_inclusion,projective_inclusion,projective_inclusion]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul];exact hu.symm⟩

omit [FiniteDimensional ℂ G] [IsManifold 𝓘(ℂ,B × Affine.Model k) 1 T] in
/-- The ordinary inclusion of a projectivized subspace, checked on each fibre. -/
theorem image (hj : D.AdaptedTo j) (hdim : Module.finrank ℂ G = k+1)
    (hi : Function.Injective F.u)
    (hr : ∀ s, Set.range (C.point s ∘ F.u ∘ F.fiberInclusion s) =
      Set.range (projectiveMap (j s))) : ImageOfLines F C.point j := by
  have hf (s : S) (p : F.Fiber s) :
      P.f (F.u (F.fiberInclusion s p)) = s :=
    (show {x // (P.f ∘ F.u) x = s} from p).property
  refine ⟨hdim,?_,fun s => (hr s).symm.subset,?_⟩
  · intro s a b hab
    have he (p : F.Fiber s) :
        D.fromLine s s ((C.point s ∘ F.u ∘ F.fiberInclusion s) p) =
          F.u (F.fiberInclusion s p) := by
      have h := D.recovers s (F.u (F.fiberInclusion s p)) (by rw [hf];exact D.center s)
      rw [hf] at h
      exact h
    have h := hi ((he a).symm.trans ((congrArg (D.fromLine s s) hab).trans (he b)))
    change (show {t // (P.f ∘ F.u) t = s} from a) =
      (show {t // (P.f ∘ F.u) t = s} from b)
    exact Subtype.ext h
  · intro s x hx
    have hu : D.U s ∈ 𝓝 ((P.f ∘ F.u) x) := by rw [hx];exact D.neighborhood s
    have he : (P.f ∘ F.u) ⁻¹' D.U s ∈ 𝓝 x :=
      (P.smooth.comp F.smooth).continuous.continuousAt.preimage_mem_nhds hu
    filter_upwards [he] with y hy
    apply D.transport hj (y := (P.f ∘ F.u) y) hy rfl
    rw [← hr]
    exact ⟨(show {z // (P.f ∘ F.u) z = (P.f ∘ F.u) y} from ⟨y,rfl⟩),rfl⟩

end ProjectiveCharts

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations

namespace NonlinearBKNMorphism.Subbundles.Adapted.Gauges

open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian Filter
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing
open Subfibrations.ImmersedFamily.Projective
open scoped Matrix Manifold Topology ContDiff InnerProductSpace LinearAlgebra.Projectivization

universe v w z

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
    {U Z E : Type*} [Unique U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance adaptedLineBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S


variable {m : ℕ} {C : AffineLines P m E} (D : ProjectiveCharts C)
    (H : Gauges B S U Z) (e : S → OrthonormalBasis (U ⊕ Z) ℂ E)
    (hj : D.AdaptedTo (fun s => firstAxis (e s)))

def axisPoint (s : S) : ℙ ℂ E :=
  Projectivization.mk ℂ (e s (.inl default)) ((e s).orthonormal.ne_zero _)

omit [DecidableEq U] [DecidableEq Z] in
include hj in
theorem compatible_axis : D.Compatible (axisPoint e) := by
  intro s y hy
  obtain ⟨c,hc⟩ := hj s y hy 1
  change c • e s (.inl default) = D.change s y ((1 : ℂ) • e y (.inl default)) at hc
  rw [one_smul] at hc
  unfold axisPoint projectiveMap
  rw [Projective537.projective_inclusion]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,hc⟩

def tautologicalSection : SmoothSection B V P.f :=
  D.lineSection (axisPoint e) (compatible_axis D e hj)

omit [DecidableEq U] [DecidableEq Z] in
theorem tautological_point : FirstPoint (tautologicalSection D e hj) e C.point := by
  intro s
  filter_upwards [D.neighborhood s] with y hy
  exact D.local_eq (compatible_axis D e hj) hy

omit [DecidableEq U] [DecidableEq Z] in
theorem tautological_unique (u : SmoothSection B V P.f)
    (hp : ∀ s, C.point s (u.map s) = axisPoint e s) :
    u.map = (tautologicalSection D e hj).map :=
  D.section_unique _ (compatible_axis D e hj) u hp

local notation "K" => (fun s => H.projectiveGauge (e s) s)
local notation "W" => (fun x => bilinear (Global.val (C.dual K) x))

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- Lemma 4.25 for the canonical section of the adapted line. -/
theorem tautological_degree (hn : 0 < Module.finrank ℂ B) :
    wedgeDegree Ω hΩ (sectionForm (tautologicalSection D e hj) W) =
      -wedgeDegree Ω hΩ H.firstChern :=
  affine_wedge_degree _ H e C Ω hΩ (tautological_point D e hj) hn

end NonlinearBKNMorphism.Subbundles.Adapted.Gauges
