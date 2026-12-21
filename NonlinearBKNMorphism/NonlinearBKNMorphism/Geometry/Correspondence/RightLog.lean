import NonlinearBKNMorphism.Geometry.Correspondence.GroupFlatAt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Right logarithmic differentials of smooth frames

Two frames with equal right logarithmic Dolbeault derivatives have
holomorphic transition functions. In a chart the transition factors
through a holomorphic function constant on the diagonal.
-/

noncomputable section

open Filter Set
open NonlinearHodge.PaperGeometry.LocalDolbeault
open scoped Topology ContDiff Manifold

namespace NonlinearBKNMorphism.Dolbeault

variable {E V H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [Group H] [TopologicalSpace H] [ChartedSpace V H]
    {x : E} {g k : E → H}

local notation "W" => chartAt V (1 : H)
local notation "𝓥" => 𝓘(ℂ,V)
local notation "𝓡" => 𝓘(ℝ,V)
local notation "𝓔" => 𝓘(ℝ,E)

variable [LieGroup 𝓘(ℝ,V) ∞ H]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem right_log_smooth (hg : ContMDiffAt 𝓔 𝓡 ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => W (g y * (g x)⁻¹)) x := by
  let u := fun y => g y * (g x)⁻¹
  have hu : ContMDiffAt 𝓔 𝓡 ∞ u x := hg.mul contMDiffAt_const
  have hx : u x ∈ (W).source := by
    simp only [u,mul_inv_cancel]
    exact mem_chart_source _ _
  have hw : ContMDiffOn 𝓡 𝓡 ∞ W (W).source := contMDiffOn_chart
  exact contMDiffAt_iff_contDiffAt.mp ((hw.contMDiffAt ((W).open_source.mem_nhds hx)).comp x hu)

theorem right_log_comp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] {f : B → E} {z : B}
    (hg : ContMDiffAt 𝓔 𝓡 ∞ g (f z)) (hf : DifferentiableAt ℂ f z) (v : B) :
    barD (fun y => W (g (f y) * (g (f z))⁻¹)) z v =
      barD (fun y => W (g y * (g (f z))⁻¹)) (f z) (fderiv ℝ f z v) := by
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact barD_comp_holomorphic ((right_log_smooth hg).differentiableAt (by simp)) hf v

variable [LieGroup 𝓘(ℂ,V) ∞ H]

omit [LieGroup 𝓘(ℝ,V) ∞ H] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem transition_coord_diff (a b : H) :
    DifferentiableAt ℂ (fun p : V × V =>
      chartAt V (a⁻¹ * b) (a⁻¹ * ((W).symm p.1)⁻¹ * (W).symm p.2 * b)) (W 1,W 1) := by
  let C := chartAt V (a⁻¹ * b)
  let f : V × V → H := fun p => a⁻¹ * ((W).symm p.1)⁻¹ * (W).symm p.2 * b
  have hx : (W).symm (W 1) = 1 := (W).left_inv (mem_chart_source _ _)
  have hw : ContMDiffOn 𝓥 𝓥 ∞ (W).symm (W).target := contMDiffOn_chart_symm
  have hs := hw.contMDiffAt ((W).open_target.mem_nhds ((W).map_source (mem_chart_source _ _)))
  have h₁ : ContMDiffAt 𝓘(ℂ,V × V) 𝓥 ∞ (fun p : V × V => (W).symm p.1) (W 1,W 1) :=
    hs.comp (f := Prod.fst) (W 1,W 1) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
  have h₂ : ContMDiffAt 𝓘(ℂ,V × V) 𝓥 ∞ (fun p : V × V => (W).symm p.2) (W 1,W 1) :=
    hs.comp (f := Prod.snd) (W 1,W 1) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  have hf : ContMDiffAt 𝓘(ℂ,V × V) 𝓥 ∞ f (W 1,W 1) :=
    ((contMDiffAt_const.mul h₁.inv).mul h₂).mul contMDiffAt_const
  have hh : f (W 1,W 1) ∈ C.source := by
    simp only [f,hx,inv_one,mul_one]
    exact mem_chart_source _ _
  have hc : ContMDiffOn 𝓥 𝓥 ∞ C C.source := contMDiffOn_chart
  exact (contMDiffAt_iff_contDiffAt.mp
    ((hc.contMDiffAt (C.open_source.mem_nhds hh)).comp _ hf)).differentiableAt (by simp)

omit [LieGroup 𝓘(ℝ,V) ∞ H] [LieGroup 𝓘(ℂ,V) ∞ H] in
private theorem diagonal_deriv {u v : E → V} {F : V × V → V}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hf : DifferentiableAt ℂ F (u x,v x)) (hx : u x = v x)
    (he : ∀ w, barD u x w = barD v x w) (h₀ : ∀ z, F (z,z) = F (u x,u x)) :
    DifferentiableAt ℂ (fun y => F (u y,v y)) x := by
  apply differentiableAt_of_barD_eq_zero ((hf.restrictScalars ℝ).comp x (hu.prodMk hv))
  intro w
  have hd : DifferentiableAt ℂ F (u x,u x) := by rw [← hx] at hf; exact hf
  have h₁ := barD_holomorphic_comp (f := fun y => (u y,v y)) hf (hu.prodMk hv) w
  have h₂ := barD_holomorphic_comp (f := fun y => (u y,u y)) hd (hu.prodMk hu) w
  have heq : barD (fun y => (u y,v y)) x w = barD (fun y => (u y,u y)) x w := by
    simp only [barD_eq_dbar,dbar_prodMk hu hv,dbar_prodMk hu hu]
    rw [← barD_eq_dbar,← barD_eq_dbar,he]
  change barD (fun y => F (u y,v y)) x w =
    fderiv ℂ F (u x,v x) (barD (fun y => (u y,v y)) x w) at h₁
  rw [← hx,heq,← h₂] at h₁
  refine h₁.trans ?_
  have hc : F ∘ (fun y => (u y,u y)) = fun _ => F (u x,u x) :=
    funext fun y => h₀ (u y)
  rw [hc,barD_const]

theorem right_log_transition (hg : ContMDiffAt 𝓔 𝓡 ∞ g x)
    (hk : ContMDiffAt 𝓔 𝓡 ∞ k x)
    (he : ∀ v, barD (fun y => W (g y * (g x)⁻¹)) x v =
      barD (fun y => W (k y * (k x)⁻¹)) x v) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓥 (fun y => (g y)⁻¹ * k y) x := by
  let u := fun y => W (g y * (g x)⁻¹)
  let v := fun y => W (k y * (k x)⁻¹)
  let C := chartAt V ((g x)⁻¹ * k x)
  let F := fun p : V × V => C ((g x)⁻¹ * ((W).symm p.1)⁻¹ * (W).symm p.2 * k x)
  have hu : u x = W 1 := by simp [u]
  have hv : v x = W 1 := by simp [v]
  have hd : DifferentiableAt ℂ F (u x,v x) := by
    rw [hu,hv]
    exact transition_coord_diff (V := V) (g x) (k x)
  have hf := diagonal_deriv ((right_log_smooth hg).differentiableAt (by simp))
    ((right_log_smooth hk).differentiableAt (by simp)) hd (hu.trans hv.symm) he
    (fun z => by simp [F,mul_assoc])
  have hc : ContinuousAt (fun y => (g y)⁻¹ * k y) x := (hg.inv.mul hk).continuousAt
  refine ⟨hc.continuousWithinAt,?_⟩
  have hp (a : E → H) (ha : ContMDiffAt 𝓔 𝓡 ∞ a x) :
      ∀ᶠ y in 𝓝 x, a y * (a x)⁻¹ ∈ (W).source := by
    have hh : ContMDiffAt 𝓔 𝓡 ∞ (fun y => a y * (a x)⁻¹) x := ha.mul contMDiffAt_const
    exact hh.continuousAt.eventually ((W).open_source.eventually_mem (by
      change a x * (a x)⁻¹ ∈ (W).source
      rw [mul_inv_cancel]
      exact mem_chart_source _ _))
  have eq : (fun y => C ((g y)⁻¹ * k y)) =ᶠ[𝓝 x] fun y => F (u y,v y) := by
    filter_upwards [hp g hg,hp k hk] with y hy hz
    simp [F,u,v,(W).left_inv hy,(W).left_inv hz,mul_assoc]
  exact (hf.congr_of_eventuallyEq eq).differentiableWithinAt

end NonlinearBKNMorphism.Dolbeault
