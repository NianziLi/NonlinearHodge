import NonlinearBKNMorphism.Geometry.Linearization.RealGeometry
import NonlinearBKNMorphism.Geometry.Correspondence.ChartVelocity
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedMeasure
import Batteries.Tactic.OpenPrivate

/-!
Smooth product coordinates obtained from the right inverse of the
projection derivative, independent of compactness and complex structure.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 900000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)

/-- An ordinary smooth chart over a preferred base coordinate. -/
structure Patch (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type v} {S : Type w} [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] (f : X → S) where
  center : S
  c : OpenPartialHomeomorph X (B × V)
  forward : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source
  inverse : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target
  maps : ∀ x ∈ c.source, f x ∈ (chartAt B center).source
  projects : ∀ x ∈ c.source, (c x).1 = chartAt B center (f x)

namespace Patch
variable (C C' : Patch B V f) (u : SmoothSection B V f) (H : RealConnection B V f)
    {x : X} {y : B × V} {s : S}

abbrev d := chartAt B C.center
abbrev g (x : X) := (C.c x).2
def coords : Coordinates B V X S := ⟨C.d,C.d.symm,C.g,C.c.symm⟩

open private projection_coordinates from
  NonlinearBKNMorphism.Geometry.Correspondence.ImmersedMeasure

theorem exists_patch (x : X) (H : RealConnection B V f) :
    ∃ C : Patch B V f, x ∈ C.c.source := by
  let a := chartAt B (f x)
  have hx : f x ∈ a.source := mem_chart_source _ _
  have reg : ContMDiffOn IB IB ∞ a a.source := contMDiffOn_chart
  have inva : ContMDiffOn IB IB ∞ a.symm a.target := contMDiffOn_chart_symm
  have hf := H.smoothProjection
  have onto : Function.Surjective (D E B f x) := fun b => ⟨_,H.right x b⟩
  let c := chartAt E x
  have h₁ : ContMDiffOn IX IX ∞ c c.source := contMDiffOn_chart
  have h₂ : ContMDiffOn IX IX ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcx : x ∈ c.source := mem_chart_source _ _
  have hcy := c.map_source hcx
  let r : E → B := a ∘ f ∘ c.symm
  have ht : ∀ᶠ y in 𝓝 (c x), f (c.symm y) ∈ a.source ∧ ContDiffAt ℝ ∞ r y := by
    have hm : f (c.symm (c x)) ∈ a.source := by rwa [c.left_inv hcx]
    have hfc := hf.continuous.continuousAt.comp (c.continuousAt_symm hcy)
    filter_upwards [c.open_target.eventually_mem hcy,
      hfc.eventually (a.open_source.eventually_mem hm)] with y hy ha
    exact ⟨ha, ((reg.contMDiffAt (a.open_source.mem_nhds ha)).comp y
      ((hf _).comp y (h₂.contMDiffAt (c.open_target.mem_nhds hy)))).contDiffAt⟩
  have surj : Function.Surjective (fderiv ℝ r (c x)) := by
    have hcomp : r ∘ c =ᶠ[𝓝 x] a ∘ f := by
      filter_upwards [c.open_source.eventually_mem hcx] with y hy
      exact congrArg (a ∘ f) (c.left_inv hy)
    have h := hcomp.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,B))
    have hr := ht.self_of_nhds.2.contMDiffAt.mdifferentiableAt (by simp)
    have hc := (h₁.contMDiffAt (c.open_source.mem_nhds hcx)).mdifferentiableAt (by simp)
    rw [mfderiv_comp _ hr hc, mfderiv_comp _ ((reg.contMDiffAt (a.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      (hf.mdifferentiable (by simp) x), mfderiv_eq_fderiv (f := r)] at h
    intro b
    obtain ⟨v,hv⟩ := onto (D B B a.symm (a (f x)) b)
    have he : fderiv ℝ r (c x) (D E E c x v) = D B B a (f x) (D E B f x v) :=
      DFunLike.congr_fun h v
    exact ⟨_, he.trans ((congrArg (D B B a (f x)) hv).trans (chart_inverse a _ hx reg inva b))⟩
  obtain ⟨e,he,fr,inv,hm,pr⟩ := projection_coordinates ht surj
  refine ⟨⟨f x,c.trans e,?_,?_,?_,?_⟩, ⟨hcx,he⟩⟩
  · exact fr.contMDiffOn.comp (h₁.mono (fun _ h => h.1)) fun _ h => h.2
  · exact h₂.comp (inv.contMDiffOn.mono (fun _ h => h.1)) fun _ h => h.2
  · intro t ht
    have h := hm (c t) ht.2
    rwa [c.left_inv ht.1] at h
  · intro t ht
    exact (pr (c t)).trans (congrArg (a ∘ f) (c.left_inv ht.1))


omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IX ∞ X] [IsManifold IB ∞ S] in
theorem projection (hy : y ∈ C.c.target) : f (C.c.symm y) = C.d.symm y.1 := by
  have h := C.projects _ (C.c.map_target hy)
  rw [C.c.right_inv hy] at h
  change f _ = (chartAt B C.center).symm _
  rw [h,C.d.left_inv (C.maps _ (C.c.map_target hy))]

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IX ∞ X] [IsManifold IB ∞ S] in
theorem domain_base (hy : y ∈ C.c.target) : y.1 ∈ C.d.target := by
  have h := C.projects _ (C.c.map_target hy)
  rw [C.c.right_inv hy] at h
  rw [h]
  exact C.d.map_source (C.maps _ (C.c.map_target hy))

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IX ∞ X] [IsManifold IB ∞ S] in
theorem point (hs : u.map s ∈ C.c.source) : (C.d s,localSection u C.coords (C.d s)) = C.c (u.map s) := by
  have hx := C.maps _ hs
  rw [u.right] at hx
  refine Prod.ext ?_ ?_
  · exact ((C.projects _ hs).trans (congrArg C.d (u.right s))).symm
  · change C.g (u.map (C.d.symm (C.d s))) = C.g (u.map s)
    rw [C.d.left_inv hx]


end Patch
end NonlinearBKNMorphism.Linearization.RealChart
