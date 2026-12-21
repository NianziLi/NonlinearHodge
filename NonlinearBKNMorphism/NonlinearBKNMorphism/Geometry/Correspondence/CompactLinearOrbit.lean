import NonlinearBKNMorphism.Geometry.Correspondence.CompactGerm
import NonlinearBKNMorphism.Geometry.Correspondence.KernelContinuation
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitEquations

/-!
# Passing projective linearity from a compact real form to the group

The collinearity equations are linear in the unknown matrix. Their
kernel has constant dimension on the real form. A holomorphic family
through the identity matrix therefore satisfies the equations there.
Analytic continuation gives invertible solutions near the identity.
-/

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set Metric
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I J : Type} [Fintype I] [Fintype J] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}

open OrbitChart

/-- Even the representatives on the real form may be chosen separately
at each group element, with no compatibility imposed on the scalars. -/
theorem linear_of_compact (H : Subgroup L.G.Points)
    (hk : L.G.CompactRealForm (H : Set L.G.Points))
    (h : ∀ g ∈ H, Realizes L c g) :
    LinearOrbits L c := by
  apply L.G.of_local_monoid L.connected.isPreconnected (Realizes L c)
    (fun _ _ => Realizes.mul)
  let S := {z : L.G.Lie | L.G.param 1 z ∈ H}
  have h₀ : 0 ∈ S := by
    have he : L.G.param 1 0 = 1 :=
      L.G.coord_injective ((L.G.coord_param 1 0).trans (L.G.ambientLaw.chart_zero _))
    exact show L.G.param 1 0 ∈ H by rw [he]; exact H.one_mem
  obtain ⟨f,e,df,hf⟩ := kernel_continuation 0 S h₀ (test L c 0)
    (test_near L c 0) (fun z hz => test_rank L c z (h _ hz)) 1 (test_zero L c)
  have hz (i) : ∀ᶠ z in 𝓝 0, test L c 0 z i (f z) = 0 := by
    apply L.G.germ_zero H hk (fun z => test L c 0 z i (f z))
    · filter_upwards [test_near L c 0 i,df] with z h₁ h₂
      exact h₁.clm_apply h₂
    · filter_upwards [hf] with z hg hz
      exact hg hz i
  have hi : ∀ᶠ z in 𝓝 0, IsUnit (f z) :=
    df.self_of_nhds.continuousAt.eventually
      (Units.isOpen.eventually_mem (show IsUnit (f 0) by rw [e]; exact isUnit_one))
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp df
  have hd : DifferentiableOn ℂ f (ball 0 r) := fun _ ht => (hb ht).differentiableWithinAt
  filter_upwards [hi,ball_mem_nhds 0 hr] with z hu hz'
  exact propagate L c isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hr)
    f hd hz z hz' (ContinuousLinearMap.isUnit_iff_bijective.mp hu)

/-- Isomorphisms of the restricted hyperplane line bundle are required
only on the compact real form. -/
def PolarizedOn (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)
    (H : Subgroup L.G.Points) : Prop :=
  ∀ g ∈ H, ∃ a, c.LineLift (L.act g) a

namespace PolarizedOn

variable {H : Subgroup L.G.Points} (h : PolarizedOn L c H)
    (hk : L.G.CompactRealForm (H : Set L.G.Points))

include h hk in
theorem linear (b : Module.Basis J ℂ c.sections) :
    LinearOrbits L (c.completeEmbedding b) := by
  apply linear_of_compact H hk
  intro g hg
  obtain ⟨a,ha⟩ := h g hg
  obtain ⟨R,hR⟩ := Polarized.complete_element b g ha
  exact ⟨R,fun y => ⟨a y,ha.1 y,hR y⟩⟩

include h hk in
theorem regular [CompactSpace L.Y.carrier] : RegularOrbits (L := L) c := by
  let _ := c.finite_sections
  let b := Module.finBasis ℂ c.sections
  exact Polarized.regular_of_complete b (h.linear hk b)

end PolarizedOn
end NonlinearBKNMorphism.ProjectiveMonodromy
