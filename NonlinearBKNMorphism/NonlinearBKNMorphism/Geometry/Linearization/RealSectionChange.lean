import NonlinearBKNMorphism.Geometry.Linearization.RealLocalLift

/-!
Coordinate transformations of vertical sections and lifted base directions.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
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
namespace Patch
variable (C C' : Patch B V f) (u : SmoothSection B V f) (H : RealConnection B V f)
    {x : X} {y : B × V} {s : S}

abbrev τ : B → B := C'.d ∘ C.d.symm
abbrev velocity (s : S) := D B B C.d s

variable (σ : ∀ s, verticalSpace B V f (u.map s))

def components (t : B) := D E V C.g (u.map (C.d.symm t)) (σ (C.d.symm t)).val

section
omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IX ∞ X]

omit [IsManifold IB ∞ S] in
theorem tau_at (hs : u.map s ∈ C.c.source) : C.τ C' (C.d s) = C'.d s :=
  congrArg C'.d (C.d.left_inv (C.in_base u hs))

theorem tau_diff (hs : u.map s ∈ C.c.source) (hs' : u.map s ∈ C'.c.source) :
    DifferentiableAt ℝ (C.τ C') (C.d s) := by
  have h : ContMDiffAt IB IB ∞ C'.d (C.d.symm (C.d s)) := by
    rw [C.d.left_inv (C.in_base u hs)]
    exact C'.base_forward.contMDiffAt (C'.d.open_source.mem_nhds (C'.in_base u hs'))
  exact (h.comp _ (C.base_inverse.contMDiffAt
    (C.d.open_target.mem_nhds (C.d.map_source (C.in_base u hs))))).contDiffAt.differentiableAt (by simp)

theorem tau_velocity (hs : u.map s ∈ C.c.source) (hs' : u.map s ∈ C'.c.source) (v : B) :
    fderiv ℝ (C.τ C') (C.d s) (C.velocity s v) = C'.velocity s v := by
  have he : C.τ C' ∘ C.d =ᶠ[𝓝 s] C'.d :=
    (C.d.open_source.eventually_mem (C.in_base u hs)).mono fun _ hz =>
      congrArg C'.d (C.d.left_inv hz)
  have h := he.mfderiv_eq (I := IB) (I' := IB)
  rw [mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.mpr (C.tau_diff C' u hs hs'))
    ((C.base_forward.contMDiffAt
      (C.d.open_source.mem_nhds (C.in_base u hs))).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

omit [IsManifold IB ∞ S] in
theorem graph_change (hs : u.map s ∈ C.c.source) (hs' : u.map s ∈ C'.c.source) :
    C.K C' (C.d s,localSection u C.coords (C.d s)) = localSection u C'.coords (C'.d s) := by
  rw [C.point u hs]
  change C'.g (C.c.symm (C.c (u.map s))) = C'.g (u.map (C'.d.symm (C'.d s)))
  rw [C.c.left_inv hs,C'.d.left_inv (C'.in_base u hs')]

end

section
omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

theorem components_at (hs : u.map s ∈ C.c.source) :
    C.components u σ (C.d s) = C.frame H hs (σ s) := by
  unfold components
  rw [C.d.left_inv (C.in_base u hs)]
  rfl

include H in
theorem components_change (hs : u.map s ∈ C.c.source) (hs' : u.map s ∈ C'.c.source) :
    C'.components u σ ∘ C.τ C' =ᶠ[𝓝 (C.d s)]
      changeFrame (C.K C') (localSection u C.coords) (C.components u σ) := by
  have h : u.map (C.d.symm (C.d s)) ∈ C'.c.source := by
    rwa [C.d.left_inv (C.in_base u hs)]
  have ht := (C.d.map_source (C.in_base u hs))
  filter_upwards [C.graph_near u hs, (u.smooth.continuous.continuousAt.comp
    (C.d.symm.continuousAt ht)).eventually (C'.c.open_source.eventually_mem h)] with z hz hz'
  obtain ⟨hz₁,hz₂⟩ := hz
  let p := C.d.symm z
  have q := C.point u hz₁
  rw [hz₂] at q
  change C'.components u σ (C'.d p) =
    fderiv ℝ (C.K C') (z,localSection u C.coords z) (0,C.components u σ z)
  have hw := C.components_at u H σ hz₁
  rw [hz₂] at hw
  rw [q,hw,C'.components_at u H σ hz']
  exact (C.frame_change C' H hz₁ hz' (σ p)).symm

end

omit [FiniteDimensional ℝ V] in
theorem lift_change (hs : u.map s ∈ C.c.source) (hs' : u.map s ∈ C'.c.source) (v : B) :
    ∀ᶠ z in 𝓝 (localSection u C.coords (C.d s)),
      localLift H C'.coords (C'.d s,C.K C' (C.d s,z)) (C'.velocity s v) =
        fderiv ℝ (C.K C') (C.d s,z)
          (C.velocity s v,localLift H C.coords (C.d s,z) (C.velocity s v)) := by
  have ht : (C.d s,localSection u C.coords (C.d s)) ∈ C.c.target := by
    rw [C.point u hs]
    exact C.c.map_source hs
  have hx : C.c.symm (C.d s,localSection u C.coords (C.d s)) ∈ C'.c.source := by
    rwa [C.point u hs,C.c.left_inv hs]
  have hp : ContinuousAt (fun z : V => (C.d s,z)) (localSection u C.coords (C.d s)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hp.eventually (C.c.open_target.eventually_mem ht),
    (C.c.symm.continuousAt ht |>.comp hp).eventually (C'.c.open_source.eventually_mem hx)] with z hz hz'
  let a := C.c.symm (C.d s,z)
  have ha : a ∈ C.c.source := C.c.map_target hz
  have ha' : a ∈ C'.c.source := hz'
  have hf : f a = s := (C.projection hz).trans (C.d.left_inv (C.in_base u hs))
  have e := C.transition_deriv C' ha ha' (H.lift a v)
  rw [C.axis H ha, hf,show C.c a = (C.d s,z) from C.c.right_inv hz] at e
  have q := congrArg Prod.snd (C'.axis H ha' v)
  have h₂ : C'.c a = (C'.d s,C.K C' (C.d s,z)) :=
    Prod.ext ((C'.projects _ ha').trans (congrArg C'.d hf)) rfl
  rw [hf,h₂] at q
  exact q.symm.trans ((C'.fiber_deriv ha' (H.lift a v)).symm.trans e.symm)

end Patch
end NonlinearBKNMorphism.Linearization.RealChart
