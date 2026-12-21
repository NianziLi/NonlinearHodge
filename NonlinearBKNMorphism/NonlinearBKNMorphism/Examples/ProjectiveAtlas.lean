import NonlinearBKNMorphism.Examples.ProjectiveRatio
import NonlinearBKNMorphism.Examples.ProjectiveHermitian
import NonlinearBKNMorphism.Examples.ProjectiveInverse
import NonlinearBKNMorphism.Examples.ProjectiveSeparation

/-!
# Affine atlas of a projectivized Hermitian subbundle

The fiberwise bijection is a homeomorphism by compactness. The Chern
curvature formula and positivity give injectivity of each affine
differential, and the inverse function theorem supplies smooth inverses.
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

namespace SubbundleLines

open Affine

variable {A : AmbientLines P K Ω} (C : SubbundleLines F A j)

def t (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) : T → W₀ := affineChart e ∘ C.point s

omit [IsManifold 𝓘(ℂ,B × Affine.Model k) 1 T] in
theorem coordinate (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) (x : T)
    (hx : (π₀) x = s) (hy : C.point s x ∈ (affineChart e).source) :
    ContMDiffAt 𝓘(ℝ,D₀) 𝓘(ℝ,W₀) ∞ (C.t s e) x ∧
      (∀ v, F.π x v = 0 → D D₀ W₀ (C.t s e) x (Complex.I • v) =
        Complex.I • D D₀ W₀ (C.t s e) x v) ∧
      ∀ u v, F.pullForm Ω x u v = chernForm ((-1 : ℝ) • coefficient (induced (K s) (j s)))
        (0,e (Affine.representative (C.t s e x)))
        (F.π x u,e (direction (D D₀ W₀ (C.t s e) x u)))
        (F.π x v,e (direction (D D₀ W₀ (C.t s e) x v))) := by
  obtain ⟨r,hr,he,hl,hc⟩ := C.local_lift s x hx
  obtain ⟨hn,hx'⟩ := he.self_of_nhds
  rw [hx'] at hy
  have hw := (chart_source e _ _).mp hy
  have hR : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,W₀) ∞ (ratioCoord e) (r x) :=
    contMDiffAt_iff_contDiffAt.mpr ((ratio_smooth e _ hw).restrict_scalars ℝ)
  have h : C.t s e =ᶠ[𝓝 x] ratioCoord e ∘ r := by
    filter_upwards [he] with y hy
    obtain ⟨hz,hy'⟩ := hy
    exact (congrArg (affineChart e) hy').trans (chart_read e _ hz)
  have hd := h.mfderiv_eq (I := 𝓘(ℝ,D₀)) (I' := 𝓘(ℝ,W₀))
  rw [mfderiv_comp x (hR.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd
  have hv (v : D₀) : D D₀ W₀ (C.t s e) x v =
      fderiv ℝ (ratioCoord e) (r x) (D D₀ G r x v) := DFunLike.congr_fun hd v
  refine ⟨(hR.comp x hr).congr_of_eventuallyEq h,?_,?_⟩
  · intro v hπ
    rw [hv,hv,hl _ hπ,ratio_linear e _ hw]
  · intro u v
    rw [hc,hv,hv,show C.t s e x = ratioCoord e (r x) from h.eq_of_nhds]
    exact (ratio_curvature e _ (induced_differentiable _ _ (A.diff s)) _ hw hn _ _ _ _).symm

omit [IsManifold 𝓘(ℂ,B × Affine.Model k) 1 T] in
theorem point_continuous (s : S) (x : T) (hx : (π₀) x = s) :
    ContinuousAt (C.point s) x := by
  obtain ⟨e,he⟩ := chart_cover C.dim (C.point s x)
  obtain ⟨r,hr,hp,-⟩ := C.local_lift s x hx
  obtain ⟨hn,hx'⟩ := hp.self_of_nhds
  have hw := (chart_source e _ hn).mp (hx' ▸ he)
  apply ((continuous_point e).continuousAt.comp
    ((C.coordinate s e x hx he).1.continuousAt)).congr
  filter_upwards [hp,((index_smooth e).continuous.continuousAt.comp
    hr.continuousAt).eventually_ne hw] with y hy h
  obtain ⟨hn,hy⟩ := hy
  exact (affineChart e).left_inv (show C.point s y ∈ (affineChart e).source by
    rw [hy]; exact (chart_source e _ hn).mpr h)

omit [IsManifold 𝓘(ℂ,B × Affine.Model k) 1 T] in
private theorem mem (s : S) (y : F.Fiber s) : (π₀) (J₀ s y) = s :=
  (show {x // (π₀) x = s} from y).property

variable [CompactSpace T]

local instance atlasT2 : T2Space (ℙ ℂ G) := projective_t2

def homeo (s : S) : F.Fiber s ≃ₜ ℙ ℂ G :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (C.bijective s))
    (continuous_iff_continuousAt.mpr (fun y => (C.point_continuous s _ (mem s y)).comp
      ((F.fiber_smooth s).continuous.continuousAt)))

def chart (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) : OpenPartialHomeomorph (F.Fiber s) W₀ :=
  (C.homeo s).toOpenPartialHomeomorph.trans (affineChart e)

theorem full (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) : (C.chart s e).target = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨trivial,trivial⟩


theorem forward (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) :
    ContMDiffOn 𝓘(ℝ,W₀) 𝓘(ℝ,W₀) ∞ (C.chart s e) (C.chart s e).source := by
  intro y hy
  exact ((C.coordinate s e _ (mem s y) hy.2).1.comp y
    ((F.fiber_smooth s) y)).contMDiffWithinAt

theorem calc_deriv (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) (y : F.Fiber s)
    (hy : y ∈ (C.chart s e).source) (v : W₀) :
    D W₀ W₀ (C.chart s e) y v = D D₀ W₀ (C.t s e) (J₀ s y) (D W₀ D₀ (J₀ s) y v) :=
  DFunLike.congr_fun (mfderiv_comp y
    ((C.coordinate s e _ (mem s y) hy.2).1.mdifferentiableAt (by simp))
    (((F.fiber_smooth s) y).mdifferentiableAt (by simp))) v

theorem linear (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) (y : F.Fiber s)
    (hy : y ∈ (C.chart s e).source) (v : W₀) :
    D W₀ W₀ (C.chart s e) y (Complex.I • v) =
      Complex.I • D W₀ W₀ (C.chart s e) y v := by
  rw [C.calc_deriv s e y hy,C.calc_deriv s e y hy,F.fiber_hol]
  exact (C.coordinate s e _ (mem s y) hy.2).2.1 _ (F.fiber_vertical s y v)

variable (ind : Induces g R (fun x => bilinear (val Ω x)))

include ind in
theorem injective (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) (y : F.Fiber s)
    (hy : y ∈ (C.chart s e).source) : Function.Injective (D W₀ W₀ (C.chart s e) y) := by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra h
  have hv := F.fiber_vertical s y (v-w)
  have hp := F.pull_positive (m := fiberHermitian P g)
    (fun x a b => (ind.restricts x a b).trans (fiberHermitian_im P g x a b).symm)
    _ _ hv (fun he => h (F.fiber_injective s y (he.trans (map_zero _).symm)))
  let a := D W₀ D₀ (J₀ s) y (v-w)
  change 0 < F.pullForm Ω (J₀ s y) a (Complex.I • a) at hp
  have ha : D D₀ W₀ (C.t s e) (J₀ s y) a = 0 :=
    (C.calc_deriv s e y hy (v-w)).symm.trans ((map_sub _ _ _).trans (sub_eq_zero.mpr hvw))
  have hb : F.π (J₀ s y) a = 0 := hv
  rw [(C.coordinate s e _ (mem s y) hy.2).2.2,ha,hb,
    show direction (0 : W₀) = 0 from rfl,map_zero,chernForm] at hp
  rw [ContinuousAlternatingMap.map_coord_zero _ 0] at hp
  · simp at hp
  · rfl


variable [MeasurableSpace T] [BorelSpace T] [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]

def measurable (s : S) : F.Fiber s ≃ᵐ ℙ ℂ G := (C.homeo s).toMeasurableEquiv

/-- All analytic conditions on the affine patch follow from the
ambient germ and positivity of the fiber form. -/
def patch (s : S) (e : Ambient k ≃ₗᵢ[ℂ] G) :
    AffinePatch (K s) (j s) (C.measurable s) Ω := by
  have hi := smooth_chart_inverse (C.chart s e) (C.forward s e)
    (C.injective ind s e) (C.linear s e)
  let c := C.chart s e
  have h (z : W₀) : z ∈ c.target := by rw [show c.target = _ from C.full s e]; trivial
  have hm (z : W₀) := C.coordinate s e _ (mem s (c.symm z)) (c.map_target (h z)).2
  have ht (z : W₀) : C.t s e (J₀ s (c.symm z)) = z := c.right_inv (h z)
  refine ⟨c,e,C.full s e,C.forward s e,hi.1,fun z => hi.2 z (h z),
    fun z => (C.homeo s).apply_symm_apply (Affine.point e z),
    C.t s e,fun z => (hm z).1,ht,?_⟩
  intro z u v
  dsimp only
  rw [(hm z).2.2,ht,inclusion_pullback (K s) (j s) (A.diff s) (frame_ne_zero e z)]

/-- An atlas and the measurable identification of each actual fiber
with the projective model, constructed simultaneously. -/
def atlas : AffineAtlas K j C.measurable Ω where
  diff := A.diff
  unitary := A.unitary
  patch s y := C.patch ind s (chart_cover C.dim (C.homeo s y)).choose
  mem s y := ⟨trivial,(chart_cover C.dim (C.homeo s y)).choose_spec⟩

end SubbundleLines
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
