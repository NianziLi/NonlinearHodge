import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedRotation
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatOverlap

/-!
# Invariance of the product Kähler form under the fibre rotations

On either split chart the local action is a unitary multiplication in
the second variable. The overlap rule for Kähler forms then propagates
the equality to every holomorphic patch.
-/

noncomputable section

open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

variable (u : ℂ)

theorem spin_change (i : Bool) (s : ℝ) :
    spin i s = FlatFS.changeChart i i 0 (multiplier i s) := by
  funext x
  simp [spin,FlatFS.changeChart]

theorem rotate_product_patch (s : ℝ) {a b : ℝ} {om : Forms 2 (Twisted u)} (ho : Kahler om)
    (hl : ∀ i z x, x ∈ (patch u i z).dom → om (patch u i z) x = FlatFS.metric a b x)
    (i : Bool) (z : ℂ) (x : Coord 2) (hx : x ∈ (patch u i z).dom) :
    pull (rotation u s) om (patch u i z) x = om (patch u i z) x := by
  have ht : spin i s x ∈ (patch u i z).dom := hx
  have hn : i ≠ i → x 1 ≠ 0 := fun h => (h rfl).elim
  have hd : DifferentiableAt ℂ (spin i s) x := by
    rw [spin_change]
    exact FlatFS.holomorphic _ _ _ _ _ hn
  have he : ∀ᶠ y in 𝓝 x,
      (move (rotation u s) (patch u i z)).param y = (patch u i z).param (spin i s y) :=
    Eventually.of_forall (rotate_param u s i)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [pull,ho.2 (move (rotation u s) (patch u i z)) _ _ _ hx ht hd he v w,hl i z _ ht,hl i z _ hx,spin_change]
  exact (FlatFS.overlap _ _ _ _ _ _ (multiplier_norm i s) _ hn _ _).symm

/-- The identity is in the space of forms on all patches, including their
zero extension away from the patch domains. -/
theorem rotate_product (s : ℝ) {a b : ℝ} {om : Forms 2 (Twisted u)} (ho : Kahler om)
    (hl : ∀ i z x, x ∈ (patch u i z).dom → om (patch u i z) x = FlatFS.metric a b x) :
    pull (rotation u s) om = om := by
  funext c x
  by_cases hx : x ∈ c.dom
  · obtain ⟨i,z,y,hy,hp⟩ := patch_surjective u (c.param x)
    have hs : c.param x ∈ (chart u i z).source := hp ▸ (chart u i z).map_target hy
    let g := chart u i z ∘ c.param
    have hg : g x ∈ (patch u i z).dom := (chart u i z).map_source hs
    have hd : DifferentiableAt ℂ g x :=
      mdifferentiableAt_iff_differentiableAt.mp
        (((chart_smooth u i z hs).mdifferentiableAt (by simp)).comp x (c.hol x hx))
    have he : ∀ᶠ y in 𝓝 x, c.param y = (patch u i z).param (g y) := by
      filter_upwards [(c.hol x hx).continuousAt.eventually
        ((chart u i z).open_source.eventually_mem hs)] with y hy
      exact ((chart u i z).left_inv hy).symm
    have he' : ∀ᶠ y in 𝓝 x, (move (rotation u s) c).param y =
        (move (rotation u s) (patch u i z)).param (g y) :=
      he.mono fun _ h => congrArg (rotation u s).e h
    have h := rotate_product_patch u s ho hl i z (g x) hg
    unfold pull at h ⊢
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [ho.2 (move (rotation u s) c) (move (rotation u s) (patch u i z))
      _ _ hx hg hd he' v w,h,ho.2 _ _ _ _ hx hg hd he v w]
  · exact ((ho.1 (move (rotation u s) c)).2.1 _ hx).trans ((ho.1 c).2.1 _ hx).symm

end NonlinearBKNMorphism.Polarized.Jumping.Twisted
