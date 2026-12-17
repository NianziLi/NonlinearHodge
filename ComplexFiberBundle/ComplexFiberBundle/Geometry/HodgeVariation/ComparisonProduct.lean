import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonWithin

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


private theorem d_comp_id {M N : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    {a : M → N} {b : N → M} {x : M}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b (a x))
    (he : ∀ᶠ z in 𝓝 x, b (a z) = z) (v : M) :
    fderiv ℝ b (a x) (fderiv ℝ a x v) = v := by
  have e : id =ᶠ[𝓝 x] b ∘ a := he.mono fun _ h => h.symm
  have eq := ((hb.hasFDerivAt.comp x ha.hasFDerivAt).congr_of_eventuallyEq e).unique
    (hasFDerivAt_id _)
  exact DFunLike.congr_fun eq v

/-- The differential remains invertible after writing the de Rham
point in arbitrary local product coordinates. The differential of
the coordinate change is computed from its two inverse identities. -/
theorem differential_product
    [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G)
    (H : D ≃ SmoothPart L (curveCoordinates A)) (p : D → S)
    (ho : ∀ z, (H z).val.1 = p z)
    (hsec : Sections (A := A) plots p) (hf : Forward H plots) (hr : WithinFiber H plots)
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts) (h : H (C.c x) = chartPoint B y)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : Coord B.D.dim → Coord (A.baseDimension (p (C.c x))) × V)
    (σ : Coord (A.baseDimension (p (C.c x))) × V → Coord B.D.dim)
    (hτ : DifferentiableAt ℝ τ y.val) (hσ : DifferentiableAt ℝ σ (τ y.val))
    (hL : ∀ᶠ z in 𝓝 y.val, σ (τ z) = z)
    (hR : ∀ᶠ z in 𝓝 (τ y.val), τ (σ z) = z)
    (hπ : ∀ᶠ z in 𝓝 y.val, (τ z).1 = projectionIn B (p (C.c x)) z) :
    ∃ F : Coord C.D.dim → Coord B.D.dim, F x.val = y.val ∧ Presents H C B x F ∧
      (∀ᶠ z in 𝓝 x.val, (τ (F z)).1 = projectionIn B (p (C.c x)) (F z)) ∧
      Function.Bijective (fderiv ℝ (τ ∘ F) x.val) := by
  obtain ⟨F,hc,hF,he⟩ := hf C B x y h
  obtain ⟨r,hd,hi⟩ := fixed_of_within H hr C B x y h
  have hπ' : (B.c y).1 = p (C.c x) := by rw [← ho,h];rfl
  have hs := hsec C x
  rw [← hπ'] at hs
  have hb := differential H C B x y genus hsemi p ho rfl hc hs hF hd he hi
  have ht : Tendsto F (𝓝 x.val) (𝓝 y.val) := hc ▸ hF.continuousAt.tendsto
  refine ⟨F,hc,he,ht.eventually hπ,?_⟩
  have ht' : DifferentiableAt ℝ τ (F x.val) := hc.symm ▸ hτ
  rw [fderiv_comp x.val ht' (hF.differentiableAt (by simp)),hc]
  have h₁ := d_comp_id hτ hσ hL
  have h' : DifferentiableAt ℝ τ (σ (τ y.val)) := by rwa [hL.self_of_nhds]
  have h₂ := d_comp_id hσ h' hR
  rw [hL.self_of_nhds] at h₂
  exact (show Function.Bijective (fderiv ℝ τ y.val) from
    ⟨Function.LeftInverse.injective h₁,Function.RightInverse.surjective h₂⟩).comp hb


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
