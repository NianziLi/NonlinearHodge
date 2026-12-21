import NonlinearBKNMorphism.Geometry.Correspondence.MatrixHolomorphic

/-!
# Local analytic continuation and generation by an identity neighbourhood

The real form determines a holomorphic germ in the exponential chart.
A multiplicative property valid in that chart near zero then holds on
the whole connected group.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism GroupAtlas Set Filter
open scoped Topology

variable (G : ReductiveGroup)

local notation "E" => (Slot G.n → ℂ)

private theorem exp_coord (z : G.Lie) :
    G.coord (G.param 1 z) = G.ambientLaw.exponential z := by
  rw [G.coord_param]
  exact G.ambientLaw.left _

/-- Uniqueness of holomorphic germs on a compact real form. -/
theorem germ_zero (H : Subgroup G.Points) (hk : G.CompactRealForm (H : Set G.Points))
    (f : G.Lie → ℂ) (hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z)
    (hz : ∀ᶠ z in 𝓝 0, G.param 1 z ∈ H → f z = 0) :
    ∀ᶠ z in 𝓝 0, f z = 0 := by
  let A := G.coord '' (H : Set G.Points)
  have fs : G.ambientLaw.RealSpan A := fun _ hx _ hv => G.compact_tangent_span H hk hx hv
  obtain ⟨c⟩ := G.ambientLaw.exists_log
  have ht := G.ambientLaw.local_span c (image_subset_range _ _) fs
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hd.and (hz.and ht))
  have h₀ : G.ambientLaw.exponential 0 ∈ A := by
    rw [G.ambientLaw.exp_zero]
    exact ⟨1, H.one_mem, rfl⟩
  have hu := TotallyReal.eq_zero (A := G.ambientLaw.exponential ⁻¹' A)
    (f := f) Metric.isOpen_ball (convex_ball (0 : G.Lie) r).isPreconnected
    ⟨0, h₀, Metric.mem_ball_self hr⟩
    (fun _ hx => (h hx).1.differentiableWithinAt)
    (fun x hx => (h hx.2).2.1 (by
      obtain ⟨g, hg, he⟩ := hx.1
      exact G.coord_injective (he.trans (G.exp_coord x).symm) ▸ hg))
    (fun _ hx => (h hx.2).2.2 hx.1)
  exact Metric.eventually_nhds_iff.mpr ⟨r, hr, fun x hx => hu x hx⟩

/-- The inverse exchanges the forward and the backward matrix blocks. -/
private def swapBlocks (x : E) (i : Slot G.n) := x (!i.1, i.2)

private theorem swapBlocks_coord (g : G.Points) :
    G.swapBlocks (G.coord g) = G.coord g⁻¹ := by
  funext ⟨b, i, j⟩
  cases b <;> rfl

/-- The local logarithm takes all sufficiently small group elements
back to exponential parameters satisfying the given property. -/
private theorem local_coord (P : G.Points → Prop)
    (hp : ∀ᶠ z in 𝓝 0, P (G.param 1 z)) :
    ∀ᶠ x in 𝓝 (G.coord 1), ∀ g, G.coord g = x → P g := by
  obtain ⟨c⟩ := G.ambientLaw.exists_log
  have e : c.log G.ambientLaw.e = 0 := by
    simpa only [G.ambientLaw.exp_zero] using c.left.self_of_nhds
  have hl : Tendsto c.log (𝓝 G.ambientLaw.e) (𝓝 0) := by
    simpa only [e] using c.diff.continuousAt.tendsto
  filter_upwards [hl.eventually hp, c.right] with x hx hr g hg
  have hs : x ∈ G.ambientLaw.S := ⟨g, hg⟩
  have eq := G.coord_injective ((G.exp_coord (c.log x)).trans ((hr hs).trans hg.symm))
  exact eq ▸ hx

/-- A multiplicatively closed set containing an identity neighbourhood
contains the whole connected group. -/
theorem of_local_monoid (hc : IsPreconnected (Set.range G.coord))
    (P : G.Points → Prop) (hm : ∀ g h, P g → P h → P (g*h))
    (hp : ∀ᶠ z in 𝓝 0, P (G.param 1 z)) : ∀ g, P g := by
  have h₁ := G.local_coord P hp
  have hi : Tendsto G.swapBlocks (𝓝 (G.coord 1)) (𝓝 (G.coord 1)) := by
    have h : Continuous G.swapBlocks := continuous_pi fun i => continuous_apply _
    simpa only [G.swapBlocks_coord, inv_one] using h.continuousAt (x := G.coord 1)
      |>.tendsto
  have stable (g : G.Points) :
      ∀ᶠ x in 𝓝 (G.coord g), ∀ h, G.coord h = x → (P h ↔ P g) := by
    have ht : Tendsto (G.ambientMul (G.coord g⁻¹)) (𝓝 (G.coord g)) (𝓝 (G.coord 1)) := by
      simpa only [G.ambientMul_coord, inv_mul_cancel] using
        ((G.ambientMul (G.coord g⁻¹)).continuous.continuousAt (x := G.coord g)).tendsto
    filter_upwards [ht.eventually h₁, (hi.comp ht).eventually h₁] with x hf hb h hh
    subst x
    have pf := hf _ (G.ambientMul_coord g⁻¹ h).symm
    have pb := hb _ (by rw [Function.comp_apply, G.ambientMul_coord, G.swapBlocks_coord])
    exact ⟨fun ph => by simpa using hm _ _ ph pb, fun pg => by simpa using hm _ _ pg pf⟩
  let U := {x | ∀ᶠ y in 𝓝 x, ∀ g, G.coord g = y → P g}
  let V := {x | ∀ᶠ y in 𝓝 x, ∀ g, G.coord g = y → ¬ P g}
  have ou : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  have ov : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  have pos (g : G.Points) (h : P g) : G.coord g ∈ U :=
    (stable g).mono fun _ hx a ha => (hx a ha).mpr h
  have neg (g : G.Points) (h : ¬ P g) : G.coord g ∈ V :=
    (stable g).mono fun _ hx a ha => mt (hx a ha).mp h
  have cover : range G.coord ⊆ U ∪ V := by
    rintro _ ⟨g, rfl⟩
    exact (em (P g)).imp (pos g) (neg g)
  intro g
  by_contra hn
  obtain ⟨_, ⟨a, rfl⟩, hu, hv⟩ :=
    hc U V ou ov cover ⟨_, mem_range_self 1, h₁⟩ ⟨_, mem_range_self g, neg g hn⟩
  exact (show ∀ᶠ y in 𝓝 (G.coord a), ∀ b, G.coord b = y → ¬ P b from hv).self_of_nhds a rfl
    ((show ∀ᶠ y in 𝓝 (G.coord a), ∀ b, G.coord b = y → P b from hu).self_of_nhds a rfl)

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
