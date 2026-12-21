import NonlinearBKNMorphism.Geometry.Correspondence.GaugedAtlas

/-!
# Compatibility of gauges from holomorphic group transitions

In the product coordinates of two patches the base changes by the
ordinary chart transition. The second coordinate is obtained by
applying the inverse of the group transition to the fiber point.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.GaugePatch

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}

local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "IB" => 𝓘(ℂ,B)
local notation "IV" => 𝓘(ℂ,V)
local notation "IX" => 𝓘(ℂ,B × V)

/-- A holomorphic transition acting on each fiber gives exactly the
chart compatibility required by the gauged atlas. -/
theorem compatible_of_action {s t : K.S.carrier} (a : GaugePatch L s) (b : GaugePatch L t)
    (G : ComplexManifold.{0}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [MulAction G.carrier L.Y.carrier]
    (ha : MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,G.model) IV) IV
      (fun q : G.carrier × Y => q.1 • q.2))
    (hk : ∀ z ∈ a.domain, (chartAt B s).symm z ∈ b.baseDomain →
      ∃ k : B → G.carrier, MDifferentiableAt IB 𝓘(ℂ,G.model) k z ∧
        ∀ᶠ w in 𝓝 z, ∀ y, b.fiber (a.place w y) = (k w)⁻¹ • y) :
    ∀ y u z, z ∈ (a.coord y).target → (a.coord y).symm z ∈ (b.coord u).source →
      DifferentiableAt ℂ (b.coord u ∘ (a.coord y).symm) z := by
  intro y u z hz hu
  obtain ⟨hz₁,hz₂⟩ := (a.range y z).mp hz
  obtain ⟨hb,hv⟩ := (b.source u _).mp hu
  rw [a.inv_apply,a.proj_place hz₁] at hb
  obtain ⟨k,hd,he⟩ := hk z.1 hz₁ hb
  rw [a.inv_apply,he.self_of_nhds] at hv
  have hf : MDifferentiableAt IX IB Prod.fst z := differentiableAt_fst.mdifferentiableAt
  have hs : MDifferentiableAt IX IV Prod.snd z := differentiableAt_snd.mdifferentiableAt
  have h₁ := (mdifferentiable_chart (I := IB) s).symm.mdifferentiableAt (a.target hz₁)
  have h₂ := (mdifferentiable_chart (I := IB) t).mdifferentiableAt hb.1
  have hbase : DifferentiableAt ℂ
      (fun w : B × V => chartAt B t ((chartAt B s).symm w.1)) z :=
    ((h₂.comp z.1 h₁).comp z hf).differentiableAt
  have hi : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (fun m : G.carrier => m⁻¹) :=
    (contMDiff_inv (I := 𝓘(ℂ,G.model)) (n := ∞)).mdifferentiable (by simp)
  have hk' : MDifferentiableAt IX 𝓘(ℂ,G.model) (fun w : B × V => (k w.1)⁻¹) z :=
    (hi _).comp z (hd.comp z hf)
  have hy := (mdifferentiable_chart (I := IV) y).symm.mdifferentiableAt hz₂
  have hact : MDifferentiableAt IX IV
      (fun w : B × V => (k w.1)⁻¹ • (chartAt V y).symm w.2) z :=
    (ha _).comp z (hk'.prodMk (hy.comp z hs))
  have htarget := (mdifferentiable_chart (I := IV) u).mdifferentiableAt hv
  have hfiber : DifferentiableAt ℂ
      (fun w : B × V => chartAt V u ((k w.1)⁻¹ • (chartAt V y).symm w.2)) z :=
    (htarget.comp z hact).differentiableAt
  refine (hbase.prodMk hfiber).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := z)).eventually (a.isOpen.eventually_mem hz₁),
    (continuousAt_fst (p := z)).eventually he] with w hw hw'
  rw [Function.comp_apply,a.inv_apply,b.coord_apply,a.proj_place hw,hw']

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.GaugePatch
