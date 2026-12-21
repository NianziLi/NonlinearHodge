import NonlinearBKNMorphism.Geometry.HarmonicMetric.PatchScalar
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKAntiTransition

/-!
# Testing constant scalar curvature on one covering family of patches

A positive source metric forces injectivity of the transition derivative.
This recovers the change of variables without an extra nonsingularity
hypothesis. One value from any one admissible chart at each point
then suffices to test scalar curvature on all patches.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] {om : Forms n Y}

theorem scalar_change (h : Kahler om) (c d : Patch n Y)
    (x : Coord n) (g : Coord n → Coord n)
    (hx : x ∈ c.dom) (hy : g x ∈ d.dom) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) :
    scalar (om c) x = scalar (om d) (g x) := by
  have h₁ := antiTransition_hol c d x g hx hy hg he
  have h₂ : ∀ᶠ z in 𝓝 x, ∀ v w, om c z v w =
      om d (g z) (fderiv ℝ g z v) (fderiv ℝ g z w) := by
    filter_upwards [c.openDom.eventually_mem hx,hg.continuousAt.eventually
      (d.openDom.eventually_mem hy),h₁,he.eventually_nhds] with z hz hz' hgz hez
    exact h.2 c d z g hz hz' hgz hez
  have hi : Function.Injective (fderiv ℂ g x).toLinearMap := by
    intro a b h₃
    change fderiv ℂ g x a = fderiv ℂ g x b at h₃
    by_contra hne
    have hp := ((h.1 c).2.2 _ hx).2.2.1 (a-b) (sub_ne_zero.mpr hne)
    have hz : fderiv ℝ g x (a-b) = 0 := by
      rw [hg.fderiv_restrictScalars ℝ]
      exact (map_sub (fderiv ℂ g x) a b).trans (sub_eq_zero.mpr h₃)
    rw [h₂.self_of_nhds,hz,map_zero] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  exact scalar_pullback d.openDom (h.1 d) x g h₁
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩ hy h₂

theorem scalar_same_point (h : Kahler om) {c d : Patch n Y} {x y : Coord n}
    (hx : x ∈ c.dom) (hy : y ∈ d.dom) (he : c.param x = d.param y) :
    scalar (om c) x = scalar (om d) y := by
  obtain ⟨r,hr⟩ := d.inverse
  let g := r ∘ c.param
  have hg : g x = y := by rw [show g x = r (c.param x) from rfl,he,(hr y hy).1]
  have h₁ : DifferentiableAt ℂ g x :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((hr y hy).2.comp_of_eq x (c.hol _ hx) he)
  have h₂ : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z) := by
    have hi : c.param x ∈ d.param '' d.dom := ⟨y,hy,he.symm⟩
    filter_upwards [(c.hol x hx).continuousAt.eventually (d.openImage.eventually_mem hi)]
      with z hz
    obtain ⟨w,hw,e⟩ := hz
    change c.param z = d.param (r (c.param z))
    rw [← e,(hr _ hw).1]
  have ht : g x ∈ d.dom := hg.symm ▸ hy
  exact (scalar_change h c d x g hx ht h₁ h₂).trans (congrArg (scalar (om d)) hg)

theorem scalar_of_cover (h : Kahler om) (r : ℝ)
    (hs : ∀ p : Y, ∃ d : Patch n Y, ∃ y ∈ d.dom, d.param y = p ∧ scalar (om d) y = r) :
    ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (om c) x = r := by
  intro c x hx
  obtain ⟨d,y,hy,he,hs⟩ := hs (c.param x)
  exact (scalar_same_point h hx hy he.symm).trans hs

theorem scalar_from_atlas (h : Kahler om) {ι : Type*} (a : ι → Patch n Y)
    (ha : ∀ p : Y, ∃ i, p ∈ (a i).param '' (a i).dom)
    (s : Y → ℝ) (hs : ∀ i, ∀ z ∈ (a i).dom, scalar (om (a i)) z = s ((a i).param z)) :
    ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (om c) x = s (c.param x) := by
  intro c x hx
  obtain ⟨i,z,hz,he⟩ := ha (c.param x)
  exact (scalar_same_point h hx hz he.symm).trans ((hs i z hz).trans (congrArg s he))

end NonlinearBKNMorphism.Polarized.Jumping
