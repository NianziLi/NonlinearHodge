import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleLocalSystem

/-! # Uniqueness of horizontal section germs

The Betti coordinate of a horizontal section has zero differential.
On a sufficiently small coordinate ball it is therefore constant, and
the section agrees with the slice of the marking through its initial point.
-/

noncomputable section

open Filter Metric Set
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2600000

universe u v w
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)

/-- A real differentiable map on a complex manifold whose derivative
vanishes in a neighborhood is constant as a germ there. -/
theorem eventually_const_of_mfderiv_zero {f : S.carrier → V} {s : S.carrier}
    (hf : ∀ᶠ t in 𝓝 s, MDifferentiableAt IB IV f t ∧ mfderiv IB IV f t = 0) :
    f =ᶠ[𝓝 s] fun _ => f s := by
  let e := chartAt S.model s
  let p := e s
  have hs : s ∈ e.source := mem_chart_source _ _
  have hp : p ∈ e.target := e.map_source hs
  have he : e.symm p = s := e.left_inv hs
  have ht : Tendsto e.symm (𝓝 p) (𝓝 s) := by
    simpa only [he] using (e.symm.continuousAt hp).tendsto
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds hp) (ht.eventually hf))
  have hd (t : S.model) (h : t ∈ ball p r) : MDifferentiableAt IB IB e.symm t :=
    (ChernConnection.mfderiv_real_of_holomorphic
      ((mdifferentiable_chart (I := 𝓘(ℂ,S.model)) s).mdifferentiableAt_symm
        (hsub h).1)).mdifferentiableAt
  have diff : DifferentiableOn ℝ (f ∘ e.symm) (ball p r) := by
    intro t h
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((hsub h).2.1.comp t (hd t h))).differentiableWithinAt
  have zero : EqOn (fderiv ℝ (f ∘ e.symm)) 0 (ball p r) := by
    intro t h
    have hD := mfderiv_comp t (hsub h).2.1 (hd t h)
    rw [mfderiv_eq_fderiv, (hsub h).2.2] at hD
    exact hD
  filter_upwards [e.open_source.mem_nhds hs, (e.continuousAt hs) (ball_mem_nhds p hr)] with t h h'
  have eq := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
    diff zero h' (mem_ball_self hr)
  simpa only [Function.comp_apply, e.left_inv h, he] using eq

namespace VariationAtlas

variable {ι : Type w} (a : VariationAtlas.{u,v,w} D ι)

/-- In a fixed local marking, all horizontal sections through the
specified point agree with its constant Betti slice as germs. -/
theorem horizontal_section_eq_slice (M : LocalMarking D V)
    (hm : ∀ᶠ y in 𝓝 x, a.MarkedAt M y) {σ : S.carrier → D.total.carrier}
    (hσ : σ (D.projection x) = x)
    (dσ : ∀ᶠ s in 𝓝 (D.projection x), D.projection (σ s) = s ∧ ContMDiffAt IB IX ∞ σ s ∧
      ∀ μ : S.model, mfderiv IB IX σ s μ = (a.descend (σ s)).gm.val μ) :
    σ =ᶠ[𝓝 (D.projection x)] M.slice x := by
  have ht : Tendsto σ (𝓝 (D.projection x)) (𝓝 x) := by
    simpa only [hσ] using dσ.self_of_nhds.2.1.continuousAt.tendsto
  have hβ : M.betti ∘ σ =ᶠ[𝓝 (D.projection x)] fun _ => M.betti x := by
    have hd : ∀ᶠ t in 𝓝 (D.projection x), MDifferentiableAt IB IV (M.betti ∘ σ) t ∧
        mfderiv IB IV (M.betti ∘ σ) t = 0 := by
      filter_upwards [dσ, ht.eventually hm] with t h hM
      have hs := h.2.1.mdifferentiableAt (by simp)
      have hb := (M.betti_smooth hM.1).mdifferentiableAt (by simp)
      refine ⟨hb.comp t hs, ?_⟩
      ext μ
      rw [mfderiv_comp_apply t hb hs]
      exact (a.gm_horizontal_iff M hM _).mp ⟨μ,(h.2.2 μ).symm⟩
    simpa only [Function.comp_apply, hσ] using eventually_const_of_mfderiv_zero hd
  filter_upwards [dσ, ht.eventually hm, hβ] with t h hM hb
  change M.betti (σ t) = M.betti x at hb
  have he : M.chart (σ t) = (t, M.betti x) := Prod.ext ((M.over _ hM.1).trans h.1) hb
  exact (M.chart.left_inv hM.1).symm.trans (congrArg M.chart.symm he)

/-- Two smooth horizontal sections through the same point coincide
in some neighborhood of its projection. -/
theorem horizontal_section_unique (h : a.LocallyMarked) {σ τ : S.carrier → D.total.carrier}
    (hσ : σ (D.projection x) = x) (hτ : τ (D.projection x) = x)
    (dσ : ∀ᶠ s in 𝓝 (D.projection x), D.projection (σ s) = s ∧ ContMDiffAt IB IX ∞ σ s ∧
      ∀ μ : S.model, mfderiv IB IX σ s μ = (a.descend (σ s)).gm.val μ)
    (dτ : ∀ᶠ s in 𝓝 (D.projection x), D.projection (τ s) = s ∧ ContMDiffAt IB IX ∞ τ s ∧
      ∀ μ : S.model, mfderiv IB IX τ s μ = (a.descend (τ s)).gm.val μ) :
    σ =ᶠ[𝓝 (D.projection x)] τ := by
  obtain ⟨i,hi,M,hm⟩ := h x
  exact (a.horizontal_section_eq_slice M hm hσ dσ).trans
    (a.horizontal_section_eq_slice M hm hτ dτ).symm

/-- Existence and uniqueness in the space of section germs at the base point. -/
theorem existsUnique_horizontal_germ (h : a.LocallyMarked) (x : D.total.carrier) :
    ∃! g : Germ (𝓝 (D.projection x)) D.total.carrier, ∃ σ : S.carrier → D.total.carrier,
      g = σ ∧ σ (D.projection x) = x ∧
      ∀ᶠ s in 𝓝 (D.projection x), D.projection (σ s) = s ∧ ContMDiffAt IB IX ∞ σ s ∧
      ∀ μ : S.model, mfderiv IB IX σ s μ = (a.descend (σ s)).gm.val μ := by
  obtain ⟨σ,hσ,dσ⟩ := a.exists_horizontal_section h x
  refine ⟨σ, ⟨σ,rfl,hσ,dσ⟩, ?_⟩
  rintro g ⟨τ,rfl,hτ,dτ⟩
  exact (a.horizontal_section_unique h hτ hσ dτ dσ).germ_eq

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
