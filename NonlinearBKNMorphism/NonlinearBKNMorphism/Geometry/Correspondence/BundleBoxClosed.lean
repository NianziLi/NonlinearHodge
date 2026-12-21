import NonlinearBKNMorphism.Geometry.Correspondence.ProductBox

/-!
# Testing closedness on bundle charts

A plot through any point of the total space factors locally through
a smooth product box there. Pulling back the exterior derivative in
the box tests closedness on all Euclidean plots, including those of
different dimension.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Subfibrations
open scoped Manifold ContDiff Topology
open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

universe u v w z

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  [IsManifold 𝓘(ℝ,E) ∞ N] [FiniteDimensional ℝ E]

/-- To prove a smooth two-form closed on the total space, it suffices
to check the exterior derivative in product boxes. -/
theorem closed_of_bundle_boxes (P : ComplexFiberBundleOver E F Z N Y)
    {Ω : Subfibrations.TwoForm (E × F) Z} (hs : SmoothTwo Ω)
    (hc : ∀ {s : N} (d : Coordinates E F P.f s) (t : E × F),
      t ∈ d.c.O ×ˢ d.c.Df → extDeriv (plot Ω d.c.p) t = 0) :
    ClosedTwo Ω := by
  intro n p U ho hp x hx
  let s := P.f (p x)
  obtain ⟨d,hd⟩ := bundle_coordinates P s ⟨p x,rfl⟩
  obtain ⟨z,hz,hz'⟩ := hd.self_of_nhds
  let t := (d.c.k s,z)
  have ht : t ∈ d.c.O ×ˢ d.c.Df := ⟨d.c.sectionMap d.c.mem,hz⟩
  have he : d.c.p t = p x := hz'
  have hsrc : p x ∈ d.q.source := he ▸ d.source ht
  let q := d.q ∘ p
  have hread : q x = t := (congrArg d.q he.symm).trans (d.read ht)
  let R := U ∩ p ⁻¹' d.q.source
  have hr : IsOpen R := hp.continuousOn.isOpen_inter_preimage ho d.q.open_source
  have hxr : x ∈ R := ⟨hx,hsrc⟩
  have hq : ContDiffOn ℝ ∞ q R :=
    contMDiffOn_iff_contDiffOn.mp (d.reg.comp (hp.mono inter_subset_left) inter_subset_right)
  have hqx := hq.contDiffAt (hr.mem_nhds hxr)
  have hqt : q x ∈ d.c.O ×ˢ d.c.Df := hread.symm ▸ ht
  have hn := (d.c.openO.prod d.c.openDf).mem_nhds hqt
  have eq : onPlot Ω p =ᶠ[𝓝 x]
      (fun y => (plot Ω d.c.p (q y)).compContinuousLinearMap (fderiv ℝ q y)) := by
    filter_upwards [hr.mem_nhds hxr,hqx.continuousAt.preimage_mem_nhds hn] with y hy hy'
    have ej : d.c.p ∘ q =ᶠ[𝓝 y] p := by
      filter_upwards [hr.mem_nhds hy] with u hu
      rw [Function.comp_apply,d.inv]
      exact d.q.left_inv hu.2
    have hplot : plot Ω p y = plot Ω (d.c.p ∘ q) y := by
      have hder : D (Fin n → ℝ) (E × F) (d.c.p ∘ q) y = D (Fin n → ℝ) (E × F) p y :=
        ej.mfderiv_eq (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ,E × F))
      apply two_ext
      intro a b
      rw [plot_eval,plot_eval,hder,ej.eq_of_nhds]
    exact hplot.trans (plot_comp Ω ((d.p_smooth hy').mdifferentiableAt (by simp))
      ((hq.contDiffAt (hr.mem_nhds hy)).differentiableAt (by simp)))
  have hdif := ((regularity_plot hs (d.c.openO.prod d.c.openDf) d.c.smooth).1.contDiffAt
    hn).differentiableAt (by simp)
  rw [eq.extDeriv_eq,extDeriv_pullback hdif hqx (by simp),hc d _ hqt]
  exact ContinuousAlternatingMap.ext fun _ => rfl

end NonlinearBKNMorphism.Coupling.Global
